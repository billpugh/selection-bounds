//! Phi* (Cremer 2026) of a problem and of ALL children P+(u>v), from one depth-first enumeration of
//! the up-sets. The identity is proved in the paper. New here: the rectangle updates are
//! pushed up the enumeration tree, so one tree node costs O(1) vector additions instead of O(n).
use crate::poset::*;
pub trait T: Copy + Default { fn add(&mut self, o: Self); fn sub(self, o: Self) -> Self; fn p2(k: u32) -> Self; fn less(self, k: u32) -> Self; fn f(self) -> f64; fn mask(m: u32) -> Self; fn and(self, m: Self) -> Self; }
impl T for u32 {
    #[inline(always)] fn add(&mut self, o: u32) { *self = self.wrapping_add(o) }
    #[inline(always)] fn sub(self, o: u32) -> u32 { self.wrapping_sub(o) }
    #[inline(always)] fn p2(k: u32) -> u32 { 1 << k }
    #[inline(always)] fn less(self, k: u32) -> u32 { self - k }
    #[inline(always)] fn f(self) -> f64 { self as f64 }
    #[inline(always)] fn mask(b: u32) -> u32 { 0u32.wrapping_sub(b) }
    #[inline(always)] fn and(self, m: u32) -> u32 { self & m }
}
impl T for u64 {
    #[inline(always)] fn add(&mut self, o: u64) { *self = self.wrapping_add(o) }
    #[inline(always)] fn sub(self, o: u64) -> u64 { self.wrapping_sub(o) }
    #[inline(always)] fn p2(k: u32) -> u64 { 1 << k }
    #[inline(always)] fn less(self, k: u32) -> u64 { self - k as u64 }
    #[inline(always)] fn f(self) -> f64 { self as f64 }
    #[inline(always)] fn mask(b: u32) -> u64 { 0u64.wrapping_sub(b as u64) }
    #[inline(always)] fn and(self, m: u64) -> u64 { self & m }
}
impl T for f32 {
    #[inline(always)] fn add(&mut self, o: f32) { *self += o }
    #[inline(always)] fn sub(self, o: f32) -> f32 { self - o }
    #[inline(always)] fn p2(k: u32) -> f32 { (1u64 << k) as f32 }
    #[inline(always)] fn less(self, k: u32) -> f32 { self - k as f32 }
    #[inline(always)] fn f(self) -> f64 { self as f64 }
    #[inline(always)] fn mask(b: u32) -> f32 { f32::from_bits(0u32.wrapping_sub(b)) }
    #[inline(always)] fn and(self, m: f32) -> f32 { f32::from_bits(self.to_bits() & m.to_bits()) }
}
#[derive(Clone, Copy)] #[repr(align(16))] struct V<W, const L: usize>([W; L]);
impl<W: T, const L: usize> V<W, L> {
    #[inline(always)] fn z() -> Self { V([W::default(); L]) }
    #[inline(always)] fn add(&mut self, o: &Self) { for x in 0..L { self.0[x].add(o.0[x]); } }
    #[inline(always)] fn sel(m: u32, w: W) -> Self { let mut r = Self::z(); for x in 0..L { r.0[x] = w.and(W::mask(m >> x & 1)); } r }
    #[inline(always)] fn sel2(m: u32, w: W, m2: u32, h: W) -> Self { // disjoint masks
        let mut r = Self::z(); for x in 0..L { let mut a = w.and(W::mask(m >> x & 1)); a.add(h.and(W::mask(m2 >> x & 1))); r.0[x] = a; } r }
}
struct Ctx<'a, W, const L: usize> { p: &'a P, all: u32, phi: W, sets: u64, t: [V<W, L>; MX], tt: [V<W, L>; MX] }
impl<'a, W: T, const L: usize> Ctx<'a, W, L> {
    /// sets L of size i-1: returns (sum of wl*[M], sum of w*[Max M])
    fn rl(&mut self, l: u32, cand: u32, left: u32) -> (V<W, L>, V<W, L>) {
        let c = cand.count_ones();
        if left == 0 || c == left {
            let l2 = if left == 0 { l } else { l | cand }; let m = self.all & !l2;
            let mut mm = 0u32; for x in 0..self.p.n { mm |= (((m >> x) & 1 != 0 && self.p.above[x] & m == 0) as u32) << x; }
            let b = mm.count_ones() - 1; self.sets += 1;
            let wl = W::p2(b).less(b + 1); self.phi.add(wl);
            let c1 = V::sel(m, wl); let c2 = V::sel(mm, if b >= 1 { W::p2(b - 1).less(1) } else { W::default() });
            if left == 0 { for u in Bits(cand) { self.tt[u].add(&c2); } } else { for v in Bits(cand) { self.t[v].add(&c1); } }
            return (c1, c2)
        }
        let x = cand.trailing_zeros() as usize; let bx = 1u32 << x; let gone = (self.p.below[x] | bx) & cand;
        let (mut a1, mut a2) = self.rl(l | bx, cand & !bx, left - 1); self.t[x].add(&a1);
        if c - gone.count_ones() >= left {
            let (e1, e2) = self.rl(l, cand & !gone, left);
            for u in Bits(gone) { self.tt[u].add(&e2); }
            a1.add(&e1); a2.add(&e2);
        }
        (a1, a2)
    }
    /// sets A of size i: returns sum of 2^a*[not A] + 2^(a-1)*[Min A]
    fn ra(&mut self, l: u32, mn: u32, cand: u32, left: u32) -> V<W, L> {
        let c = cand.count_ones();
        if left == 0 || c == left {
            let mut mn = mn; let mut a2 = l;
            if left > 0 { a2 |= cand; for x in Bits(cand) { mn = mn & !self.p.above[x] | 1 << x; } }
            let a = mn.count_ones() - 1; let w = W::p2(a); self.phi.add(w); self.sets += 1;
            let c1 = if a >= 1 { V::sel2(self.all & !a2, w, mn, W::p2(a - 1)) } else { V::sel(self.all & !a2, w) };
            if left > 0 { for v in Bits(cand) { self.t[v].add(&c1); } }
            return c1
        }
        let x = cand.trailing_zeros() as usize; let bx = 1u32 << x; let gone = (self.p.below[x] | bx) & cand;
        let mut a1 = self.ra(l | bx, mn & !self.p.above[x] | bx, cand & !bx, left - 1); self.t[x].add(&a1);
        if c - gone.count_ones() >= left { let e = self.ra(l, mn, cand & !gone, left); a1.add(&e); }
        a1
    }
}
pub struct All { pub par: f64, pub phi: [[f32; MX]; MX], pub sets: u64 }
fn run<W: T, const L: usize>(p: &P, r: &mut All) {
    let mut c: Ctx<W, L> = Ctx { p, all: p.all(), phi: W::default(), sets: 0, t: [V::z(); MX], tt: [V::z(); MX] };
    c.rl(0, p.all(), p.i as u32 - 1); c.ra(0, 0, p.all(), p.i as u32);
    r.par = c.phi.f(); r.sets = c.sets;
    for v in 0..p.n { for u in 0..p.n { let mut s = c.t[v].0[u]; s.add(c.tt[u].0[v]); r.phi[v][u] = c.phi.sub(s).f() as f32; } }
}
/// phi(u>v) = r.phi[v][u]; `est` = upper estimate of log2 Phi* (picks 32-bit integers or floats)
pub fn all_children(p: &P, small: bool) -> All {
    let mut r = All { par: 0.0, phi: [[0.0; MX]; MX], sets: 0 };
    match (small, p.n) {
        (true, 0..=8) => run::<u32, 8>(p, &mut r), (true, 9..=12) => run::<u32, 12>(p, &mut r), (true, 13..=16) => run::<u32, 16>(p, &mut r),
        (true, 17..=24) => run::<u32, 24>(p, &mut r), (true, _) => run::<u32, 32>(p, &mut r),
        (false, 0..=16) => run::<f32, 16>(p, &mut r), (false, 17..=24) => run::<f32, 24>(p, &mut r), (false, _) => run::<f32, 32>(p, &mut r),
    }
    r
}
/// Phi* from the definition, for tests
pub fn single(p: &P) -> f64 {
    let (n, all) = (p.n, p.all()); let mut phi = 0u64;
    for l in 0..=all { if l.count_ones() as usize != p.i - 1 || (0..n).any(|x| l >> x & 1 != 0 && p.above[x] & !l != 0) { continue }
        let m = all & !l; let mm = (0..n).filter(|&x| m >> x & 1 != 0 && p.above[x] & m == 0).count(); phi += (1u64 << (mm - 1)) - mm as u64; }
    for a in 0..=all { if a.count_ones() as usize != p.i || (0..n).any(|x| a >> x & 1 != 0 && p.above[x] & !a != 0) { continue }
        let mn = (0..n).filter(|&x| a >> x & 1 != 0 && p.below[x] & a == 0).count(); phi += 1u64 << (mn - 1); }
    phi as f64
}
/// smallest b with phi <= 2^b (tolerant for floats)
#[inline] pub fn clog2(phi: f32) -> u32 { if phi <= 1.0 { 0 } else { let l = phi.log2(); (l - 2e-5).ceil() as u32 } }

/// The count C used by our earlier search program: the pairs (answer, set of the i-1 elements above it) still possible,
/// which is the sum over the up-sets A of size i of the number of minimal elements of A.
/// `all_counts` gives it for the position and for every child: C(u>v) = r.1[v][u].
/// Adding u>v removes the sets with v and without u, and u stops being minimal where v is present.
struct Cc<'a, const L: usize> { p: &'a P, all: u32, tot: u64, t: [V<u64, L>; MX] }
impl<'a, const L: usize> Cc<'a, L> {
    fn rc(&mut self, l: u32, mn: u32, cand: u32, left: u32) -> V<u64, L> {
        let c = cand.count_ones();
        if left == 0 || c == left {
            let mut mn = mn; let mut a2 = l;
            if left > 0 { a2 |= cand; for x in Bits(cand) { mn = mn & !self.p.above[x] | 1 << x; } }
            let w = mn.count_ones() as u64; self.tot += w;
            let c1 = V::sel2(self.all & !a2, w, mn, 1u64);
            if left > 0 { for v in Bits(cand) { self.t[v].add(&c1); } }
            return c1
        }
        let x = cand.trailing_zeros() as usize; let bx = 1u32 << x; let gone = (self.p.below[x] | bx) & cand;
        let mut a1 = self.rc(l | bx, mn & !self.p.above[x] | bx, cand & !bx, left - 1); self.t[x].add(&a1);
        if c - gone.count_ones() >= left { let e = self.rc(l, mn, cand & !gone, left); a1.add(&e); }
        a1
    }
}
fn runc<const L: usize>(p: &P, r: &mut (u64, Box<[[u64; MX]; MX]>)) {
    let mut c: Cc<L> = Cc { p, all: p.all(), tot: 0, t: [V::z(); MX] }; c.rc(0, 0, p.all(), p.i as u32);
    r.0 = c.tot; for v in 0..p.n { for u in 0..p.n { r.1[v][u] = c.tot.wrapping_sub(c.t[v].0[u]); } }
}
pub fn all_counts(p: &P) -> (u64, Box<[[u64; MX]; MX]>) {
    let mut r = (0, Box::new([[0u64; MX]; MX]));
    match p.n { 0..=8 => runc::<8>(p, &mut r), 9..=12 => runc::<12>(p, &mut r), 13..=16 => runc::<16>(p, &mut r), 17..=24 => runc::<24>(p, &mut r), _ => runc::<32>(p, &mut r) }
    r
}
/// the count from the definition, for tests
pub fn count1(p: &P) -> u64 {
    let (n, all) = (p.n, p.all()); let mut c = 0u64;
    for a in 0..=all { if a.count_ones() as usize != p.i || (0..n).any(|x| a >> x & 1 != 0 && p.above[x] & !a != 0) { continue }
        c += (0..n).filter(|&x| a >> x & 1 != 0 && p.below[x] & a == 0).count() as u64; }
    c
}

/// KEY of Cremer's bound for one position, from the definition (as in the exhaustive search): a diagnostic for KEYLOG=1.
/// The maximum, over up-sets L of size i-1 and maximal elements e of the rest, of
/// |minimal elements of L not above e| + |maximal elements of the rest| - 1.
pub fn key1(p: &P) -> u32 {
    let mut o: Vec<usize> = (0..p.n).collect(); o.sort_by_key(|&x| p.above[x].count_ones()); let all = p.all(); let mut key = 0u32;
    fn rec(p: &P, o: &[usize], j: usize, l: u32, left: usize, all: u32, key: &mut u32) {
        if left == 0 { let m = all & !l; let (mut mm, mut ml) = (0u32, 0u32);
            for x in 0..p.n { if m >> x & 1 != 0 && p.above[x] & m == 0 { mm |= 1 << x; } if l >> x & 1 != 0 && p.below[x] & l == 0 { ml |= 1 << x; } }
            let b = mm.count_ones() - 1; for e in Bits(mm) { *key = (*key).max((ml & !p.above[e]).count_ones() + b); } return }
        if o.len() - j < left { return }
        let x = o[j]; if p.above[x] & !l == 0 { rec(p, o, j + 1, l | 1 << x, left - 1, all, key) } rec(p, o, j + 1, l, left, all, key) }
    rec(p, &o, 0, 0, p.i - 1, all, &mut key); key }
