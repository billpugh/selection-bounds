//! Phi* and KEY (Cremer 2026, Sec. 5) for one problem, and -- the new part -- for ALL
//! children P+(u>v) from a single enumeration of the up-sets of the parent.
use crate::poset::*;
#[cfg(not(feature = "w64"))] pub type W = u32;
#[cfg(feature = "w64")] pub type W = u64;
pub const LN: usize = MX;
pub fn clog2(x: u64) -> u32 { if x <= 1 { 0 } else { 64 - (x - 1).leading_zeros() } }
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct B { pub phi: u64, pub key: u32 }
impl B { #[inline] pub fn lb(&self) -> u32 { clog2(self.phi).max(self.key) } }
fn order(p: &P) -> Vec<usize> { let mut o: Vec<usize> = (0..p.n).collect(); o.sort_by_key(|&x| p.above[x].count_ones()); o }
/// visit every up-set of size k (a set that contains everything above each of its members)
#[inline] fn upsets<F: FnMut(u32)>(p: &P, k: usize, f: &mut F) {
    let o = order(p);
    fn rec<F: FnMut(u32)>(p: &P, o: &[usize], j: usize, l: u32, left: usize, f: &mut F) {
        if left == 0 { return f(l) }
        if o.len() - j < left { return }
        let x = o[j];
        if p.above[x] & !l == 0 { rec(p, o, j + 1, l | 1 << x, left - 1, f) }
        rec(p, o, j + 1, l, left, f) }
    rec(p, &o, 0, 0, k, f) }
#[inline] fn maxs(p: &P, m: u32) -> u32 { let mut r = 0; for x in 0..p.n { r |= ((m >> x & 1 != 0 && p.above[x] & m == 0) as u32) << x; } r }
#[inline] fn mins(p: &P, l: u32) -> u32 { let mut r = 0; for x in 0..p.n { r |= ((l >> x & 1 != 0 && p.below[x] & l == 0) as u32) << x; } r }
/// baseline: bound of a single problem (same algorithm as Cremer's lb_info, re-implemented)
pub fn single(p: &P) -> B {
    let (mut phi, mut key) = (0u64, 0u32); let all = p.all();
    upsets(p, p.i - 1, &mut |l| {
        let m = all & !l; let mm = maxs(p, m); let ml = mins(p, l); let b = mm.count_ones() - 1;
        phi += (1u64 << b) - (b as u64 + 1);
        for e in Bits(mm) { let rest = ml & !p.above[e]; let a = rest.count_ones(); key = key.max(a + b);
            if rest >> e == 0 { phi += 1u64 << a; } } });
    B { phi, key } }
/// single() that gives up once LB > cap is certain (as in Cremer's lb_info_capped)
pub fn capped(p: &P, cap: u32) -> Option<B> {
    fn rec(p: &P, o: &[usize], j: usize, l: u32, left: usize, cap: u32, r: &mut B) -> bool {
        if left == 0 { let m = p.all() & !l; let mm = maxs(p, m); let ml = mins(p, l); let b = mm.count_ones() - 1;
            r.phi += (1u64 << b) - (b as u64 + 1);
            for e in Bits(mm) { let rest = ml & !p.above[e]; let a = rest.count_ones(); r.key = r.key.max(a + b); if rest >> e == 0 { r.phi += 1u64 << a; } }
            return r.key <= cap && r.phi <= 1u64 << cap }
        if o.len() - j < left { return true }
        let x = o[j];
        (p.above[x] & !l != 0 || rec(p, o, j + 1, l | 1 << x, left - 1, cap, r)) && rec(p, o, j + 1, l, left, cap, r) }
    let mut r = B::default(); if rec(p, &order(p), 0, 0, p.i - 1, cap, &mut r) { Some(r) } else { None } }
pub struct All { pub par: B, pub phi: [[W; LN]; MX], pub key: [[u8; LN]; MX] }
#[inline] fn lanes(m: u32) -> [W; LN] { let mut r = [0; LN]; for x in 0..LN { r[x] = (0 as W).wrapping_sub((m >> x & 1) as W); } r }
#[inline] fn sub(t: &mut [W; LN], l: &[W; LN], w: W) { for x in 0..LN { t[x] = t[x].wrapping_add(l[x] & w); } }
/// phi[v][u], key[v][u] = Phi*, KEY of P + (u>v), for every incomparable pair u,v.
pub fn all_children(p: &P, want_key: bool) -> All {
    let all = p.all(); let n = p.n;
    let mut t = [[0 as W; LN]; MX];              // amount to subtract from the parent's Phi*
    let mut kb = [[0u32; MX]; 64];               // kb[t][v] = set of u with KEY(P+(u>v)) >= t witnessed
    let (mut phi, mut key) = (0u64, 0u32);
    let mut hopeless = 0u32;                     // every pair already has KEY >= hopeless
    let mut cnt = 0u32;
    let mut inc = [0u32; MX]; for v in 0..n { inc[v] = all & !(p.below[v] | p.above[v] | 1 << v); }
    upsets(p, p.i - 1, &mut |l| {
        let m = all & !l; let mm = maxs(p, m); let ml = mins(p, l); let b = mm.count_ones() - 1;
        let wl = (1u64 << b) - (b as u64 + 1); phi += wl;
        let lm = lanes(m);
        // L dies if v in L, u not in L; b(L) drops by one if v in Max(M), u in M
        if wl != 0 { for v in Bits(l) { sub(&mut t[v], &lm, wl as W); } }
        if b >= 1 { let w = (1u64 << (b - 1)) - 1; if w != 0 { for v in Bits(mm) { sub(&mut t[v], &lm, w as W); } } }
        for e in Bits(mm) {
            let rest = ml & !p.above[e]; let a = rest.count_ones(); let s = a + b; key = key.max(s);
            let ma = rest | 1 << e;              // Min(A), A = L+e
            if rest >> e == 0 { let w = 1u64 << a; phi += w; let aa = l | 1 << e;
                // A dies if v in A, u not in A; a(A) drops by one if u in Min(A), v in A
                let mut c = lanes(all & !aa); for x in 0..LN { c[x] = c[x] & (w as W); }
                if a >= 1 { let h = (w >> 1) as W; for x in Bits(ma) { c[x] = h; } }
                for v in Bits(aa) { for x in 0..LN { t[v][x] = t[v][x].wrapping_add(c[x]); } } }
            if want_key && s > hopeless {
                let k = &mut kb[s as usize];
                for v in Bits(l) { k[v] |= l & !ma; }              k[e] |= l & !ma;
                for v in Bits(m & !mm) { k[v] = !0; }
                for v in Bits(mm & !(1 << e)) { k[v] |= l; }
                let k = &mut kb[s as usize - (s > 0) as usize];    // one unit lost
                for v in Bits(l) { k[v] |= l & ma; }               k[e] |= l & ma;
                for v in Bits(mm & !(1 << e)) { k[v] |= m; }
            } }
        cnt += 1;
        if want_key && cnt & 63 == 0 { // raise the floor below which solutions are irrelevant
            loop { let h = hopeless as usize + 1; if h >= 63 { break }
                let mut ok = true; for v in 0..n { let mut g = 0; for q in h..=(key as usize) { g |= kb[q][v]; } if inc[v] & !g != 0 { ok = false; break } }
                if ok { hopeless += 1 } else { break } } } });
    let mut r = All { par: B { phi, key }, phi: [[0; LN]; MX], key: [[0; LN]; MX] };
    for v in 0..n { for u in Bits(inc[v]) { r.phi[v][u] = (phi as W).wrapping_sub(t[v][u]); }
        if want_key { let mut left = inc[v]; for q in (0..=key as usize).rev() { for u in Bits(left & kb[q][v]) { r.key[v][u] = q as u8; } left &= !kb[q][v]; if left == 0 { break } } } }
    r }
impl All { #[inline] pub fn child(&self, u: usize, v: usize) -> B { B { phi: self.phi[v][u] as u64, key: self.key[v][u] as u32 } } }
