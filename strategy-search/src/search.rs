use crate::{bound::*, poset::*};
use std::collections::HashMap; use std::hash::{BuildHasherDefault, Hasher}; use std::io::Write; use std::time::Instant;
#[derive(Default)] pub struct Id(u64);
impl Hasher for Id { fn finish(&self) -> u64 { self.0 } fn write(&mut self, _: &[u8]) { unreachable!() } fn write_u64(&mut self, x: u64) { self.0 = x } }
pub type Map = HashMap<u64, u8, BuildHasherDefault<Id>>;
#[derive(Clone, Debug)] pub struct Cfg { pub mode: u8, pub score: u8, pub wsmall: u8, pub nsmall: usize, pub prune: f32, pub k: usize, pub deep: u8, pub samp: u64, pub we: u8, pub bonus: f32, pub c: [f32; 8] }
#[derive(Clone, Copy, Default)] pub struct Mv { pub s: f32, pub fq: f32, pub fs: f32, pub u: u8, pub v: u8 }
pub struct S { pub ok: Map, pub fail: Map, pub nodes: u64, pub sets: u64, pub t0: Instant, pub limit: f64, pub cap: usize, pub out: bool, pub cfg: Cfg, pub byn: [u64; 33], pub log: Vec<(P, u8)>, pub pd: HashMap<u64, (f32, f32), BuildHasherDefault<Id>> }
pub struct Kid { pub p: P, pub h: u64, pub f: f32, pub easy: bool }
/// log2 with absolute error below 1e-4
#[inline(always)] pub fn flog2(x: f32) -> f32 { let b = x.max(1.0).to_bits(); let e = (b >> 23) as f32 - 127.0; let m = f32::from_bits(b & 0x7fffff | 0x3f800000) - 1.0;
    e + m * (1.4416 + m * (-0.7079 + m * (0.4147 + m * (-0.1922 + m * 0.0438)))) }
#[inline] fn fk(h: u64, b: u8) -> u64 { mix(h ^ (b as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)) }
/// positions whose exact cost is ceil(log2 Phi*) (ranks 1 and 2, Floyd/Knuth)
#[inline] pub fn easy(p: &P) -> bool { p.i <= 2 || p.i + 1 >= p.n }
/// For a reduced position of rank 1, 2, n-1 or n: can it be won within b comparisons?  There the counting bound is the
/// exact value, and it is computed here in integers: 2^(n-1) for rank 1, and for rank 2 the sum over the m maximal
/// elements of 2^(m-2+d), d being the number of elements below that one.  Ranks n-1 and n are the duals.
pub fn easy_within(p: &P, b: u8) -> bool { let q = if p.i <= 2 { *p } else { p.dual() }; if b >= 63 { return true }
    let phi: u64 = if q.i <= 1 { 1u64 << (q.n.max(1) - 1) } else { let m = (0..q.n).filter(|&x| q.above[x] == 0).count().max(2);
        (0..q.n).filter(|&x| q.above[x] == 0).map(|x| 1u64 << (m - 2 + q.below[x].count_ones() as usize)).sum() };
    phi <= 1u64 << b }
impl S {
    pub fn new(limit: f64, cap: usize, cfg: Cfg) -> S { S { ok: Map::default(), fail: Map::default(), nodes: 0, sets: 0, t0: Instant::now(), limit, cap, out: false, cfg, byn: [0; 33], log: vec![], pd: Default::default() } }
    fn score(&self, _p: &P, b: u8, hi: f32, lo: f32) -> f32 {
        let c = &self.cfg.c;
        match self.cfg.score {
            0 => hi + lo * 1e-6 ,                                      // max child Phi*
            1 => { let (x, y) = (flog2(hi), flog2(lo)); x + c[0] * y }  // weighted logs
            _ => self.cost(b - 1, hi, 0, 0, 0) + self.cost(b - 1, lo, 0, 0, 0),
        }
    }
    /// -log of the fitted probability that a problem with this Phi* is solvable in b comparisons
    #[inline] fn cost(&self, b: u8, phi: f32, n: usize, j: usize, inc: u32) -> f32 { let c = &self.cfg.c;
        let l = phi.max(1.0).log2(); let z = c[0] + c[1] * (b as f32 - l) + c[2] * l + c[3] * n as f32 + c[4] * j as f32 + c[5] * inc as f32;
        if z > 20.0 { 0.0 } else if z < -20.0 { -z } else { (1.0 + (-z).exp()).ln() } }
    #[inline] pub fn pcost(&self, p: &P, b: u8, phi: f32) -> f32 {
        if easy(p) { return 0.0 }
        let r: u32 = p.below[..p.n].iter().map(|x| x.count_ones()).sum(); self.cost(b, phi, p.n, p.i.min(p.n + 1 - p.i), (p.n * (p.n - 1) / 2) as u32 - r) }
    pub fn moves(&mut self, p: &P, b: u8, phi: f64) -> Vec<Mv> {
        let r = all_children(p, phi < 4e9); self.sets += r.sets; let mut m = vec![];
        if b == 0 || r.par > (1u64 << b) as f64 * 1.0001 { return m }
        for x in 0..p.n { for y in x + 1..p.n { if !p.cmp(x, y) {
            let (f, g) = (r.phi[y][x], r.phi[x][y]);
            if clog2(f) < b as u32 && clog2(g) < b as u32 {
                let (hi, lo, u, v) = if f >= g { (f, g, x, y) } else { (g, f, y, x) };
                m.push(Mv { s: self.score(p, b, hi, lo), fq: hi, fs: lo, u: u as u8, v: v as u8 });
            } } } }
        // sort by score; ties keep the scan order
        let mut o: Vec<u64> = m.iter().enumerate().map(|(k, z)| (((z.s * 65536.0) as i64 + (1 << 40)) as u64) << 16 | k as u64).collect(); o.sort_unstable();
        o.iter().map(|&k| m[(k & 0xffff) as usize]).collect()
    }
    #[inline] fn known(&self, p: &P, h: u64, b: u8) -> bool { p.n == 1 || if easy(p) { easy_within(p, b) } else { self.ok.get(&h).map_or(false, |&u| u <= b) } }
    /// is the problem solvable within b comparisons, searching with effort e? caller has checked Phi* <= 2^b
    pub fn solve(&mut self, p: &P, h: u64, b: u8, e: u8, phi: f64) -> bool {
        if self.known(p, h, b) { return true }
        if let Some(&w) = self.fail.get(&fk(h, b)) { if w >= e { return false } }
        if self.cfg.deep > 0 && e > self.cfg.deep && self.solve(p, h, b, e - 1, phi) { return true }
        self.nodes += 1; self.byn[p.n] += 1;
        if self.nodes & 255 == 0 && (self.t0.elapsed().as_secs_f64() > self.limit || self.fail.len() + self.ok.len() > self.cap) { self.out = true; }
        if self.out { return false }
        let m = self.moves(p, b, phi); if m.is_empty() { self.fail.insert(fk(h, b), 255); return false }
        if self.cfg.samp > 0 && mix(h ^ 0x1357) % self.cfg.samp == 0 { self.log.push((*p, b)); }
        if self.cfg.k > 0 { return self.solve2(p, h, b, e, m) }
        let mut seen: Vec<(u64, u64)> = vec![]; let small = p.n <= self.cfg.nsmall; let mut complete = true;
        let (_, col, comp) = P::colors(p.n, p.i, &p.below, &p.above); let mut done: Vec<u64> = vec![];
        for mv in &m {
            // moves between equally colored elements are treated as the same move
            let mk = mix(col[mv.u as usize] ^ (comp[mv.u as usize] == comp[mv.v as usize]) as u64).wrapping_add(col[mv.v as usize]); if done.contains(&mk) { continue } done.push(mk);
            let k = seen.len() as u8;
            let e2 = if self.cfg.mode == 0 { if k >= if small { e.max(self.cfg.wsmall) } else { e } { complete = false; break } e }
                else { let c = if small && k < self.cfg.wsmall { 0 } else { 8 - k.leading_zeros() as u8 }; if c > e { complete = false; break } e - c };
            let q = p.with(mv.u as usize, mv.v as usize).reduce().0; let s = p.with(mv.v as usize, mv.u as usize).reduce().0;
            let hh = (q.hash(), s.hash()); if seen.contains(&hh) || seen.contains(&(hh.1, hh.0)) { continue } seen.push(hh);
            if let Some(&w) = self.fail.get(&fk(hh.1, b - 1)) { if w >= e2 && !easy(&s) { continue } }
            if self.solve(&q, hh.0, b - 1, e2, mv.fq as f64) && self.solve(&s, hh.1, b - 1, e2, mv.fs as f64) { let o = self.ok.entry(h).or_insert(b); *o = b.min(*o); return true }
            if self.out { return false }
        }
        let _ = complete; self.fail.insert(fk(h, b), e); false
    }
    /// as `solve`, but looks at the k best distinct moves first: finishes at once if both outcomes of one
    /// are already solved, and moves with one solved outcome get a bonus (cfg.bonus, in bits of Phi*)
    fn solve2(&mut self, p: &P, h: u64, b: u8, e: u8, m: Vec<Mv>) -> bool {
        struct C { s: f32, q: P, r: P, hq: u64, hr: u64, fq: f32, fr: f32 }
        let mut c: Vec<C> = Vec::with_capacity(self.cfg.k); let (_, col, comp) = P::colors(p.n, p.i, &p.below, &p.above); let mut done: Vec<u64> = vec![]; let mut s0 = f32::NAN;
        for mv in &m { if c.len() >= self.cfg.k.max(e as usize) { break }
            if s0.is_nan() { s0 = mv.s; } if c.len() >= e as usize && mv.s > s0 + self.cfg.prune { break }
            let mk = mix(col[mv.u as usize] ^ (comp[mv.u as usize] == comp[mv.v as usize]) as u64).wrapping_add(col[mv.v as usize]); if done.contains(&mk) { continue } done.push(mk);
            let q = p.with(mv.u as usize, mv.v as usize).reduce().0; let r = p.with(mv.v as usize, mv.u as usize).reduce().0; let (hq, hr) = (q.hash(), r.hash());
            if c.iter().any(|z| z.hq == hq && z.hr == hr || z.hq == hr && z.hr == hq) { continue }
            let (kq, kr) = (self.known(&q, hq, b - 1), self.known(&r, hr, b - 1)); if kq && kr { let o = self.ok.entry(h).or_insert(b); *o = b.min(*o); return true }
            if c.len() >= e as usize && !kq && !kr && self.cfg.bonus > 0.0 { done.pop(); done.push(mk); }
            c.push(C { s: mv.s - if kq || kr { self.cfg.bonus } else { 0.0 }, q, r, hq, hr, fq: mv.fq, fr: mv.fs }); }
        c.sort_by(|a, b| a.s.partial_cmp(&b.s).unwrap());
        for (k, z) in c.iter().enumerate() { if k >= e as usize { break }
            if let Some(&w) = self.fail.get(&fk(z.hr, b - 1)) { if w >= e && !easy(&z.r) { continue } }
            if self.solve(&z.q, z.hq, b - 1, e, z.fq as f64) && self.solve(&z.r, z.hr, b - 1, e, z.fr as f64) { let o = self.ok.entry(h).or_insert(b); *o = b.min(*o); return true }
            if self.out { return false } }
        self.fail.insert(fk(h, b), e); false
    }
    // ---- df-pn over the k best moves (SCORE order); a "disproof" only means the beam is exhausted
    fn init(&self, b: u8, phi: f32) -> (f32, f32) { let c = &self.cfg.c; let slack = b as f32 - phi.max(1.0).log2(); // small slack: hard to prove, easy to refute
        ((c[1] * b as f32 + c[2] * (c[3] - slack)).exp2(), (c[1] * b as f32 + c[4] * (slack - c[5])).exp2()) }
    fn pdn(&self, z: &Kid, b: u8) -> (f32, f32) {
        if (z.easy && (z.p.n == 1 || easy_within(&z.p, b))) || self.ok.get(&z.h).map_or(false, |&u| u <= b) { return (0.0, f32::INFINITY) }
        let k = fk(z.h, b); if self.fail.contains_key(&k) { return (f32::INFINITY, 0.0) }
        self.pd.get(&k).copied().unwrap_or_else(|| self.init(b, z.f)) }
    /// distinct children of the k best moves: (harder, easier)
    pub fn kids(&mut self, p: &P, b: u8, phi: f64, k: usize) -> Vec<(Kid, Kid, Mv)> {
        let m = self.moves(p, b, phi); let mut c: Vec<(Kid, Kid, Mv)> = Vec::with_capacity(k);
        for mv in &m { if c.len() >= k { break }
            let mk = |u: u8, v: u8, f: f32| { let q = p.with(u as usize, v as usize).reduce().0; Kid { h: q.hash(), easy: q.n == 1 || easy(&q), p: q, f } };
            let (q, r) = (mk(mv.u, mv.v, mv.fq), mk(mv.v, mv.u, mv.fs));
            if c.iter().any(|z| z.0.h == q.h && z.1.h == r.h || z.0.h == r.h && z.1.h == q.h) { continue } c.push((q, r, *mv)); }
        c }
    pub fn mid(&mut self, p: &P, h: u64, b: u8, phi: f64, tp: f32, td: f32, depth: u32) {
        self.nodes += 1; self.byn[p.n] += 1;
        if self.nodes & 255 == 0 && (self.t0.elapsed().as_secs_f64() > self.limit || self.fail.len() + self.ok.len() + self.pd.len() > self.cap) { self.out = true; }
        if self.out { return }
        let key = fk(h, b); let c = self.kids(p, b, phi, self.cfg.k);
        loop {
            let (mut p1, mut p2, mut best, mut dmax, mut dsum, mut bd) = (f32::INFINITY, f32::INFINITY, 0, 0f32, 0f32, 0f32);
            for (k, (q, r, _)) in c.iter().enumerate() {
                let (a, z) = (self.pdn(q, b - 1), self.pdn(r, b - 1)); if a.0 == 0.0 && z.0 == 0.0 { let o = self.ok.entry(h).or_insert(b); *o = b.min(*o); self.pd.remove(&key); return }
                let d = a.1.min(z.1); let pn = if d == 0.0 { f32::INFINITY } else { a.0.max(z.0) + self.cfg.c[6] * a.0.min(z.0) + self.cfg.c[7] * k as f32 };
                if d > 0.0 { dsum += d; dmax = dmax.max(d); }
                if pn < p1 { p2 = p1; p1 = pn; best = k; bd = d; } else if pn < p2 { p2 = pn; } }
            if p1.is_infinite() { self.fail.insert(key, 1); self.pd.remove(&key); return }
            let _ = dmax;
            if p1 >= tp || dsum >= td { self.pd.insert(key, (p1, dsum)); return }
            let (q, r, _) = &c[best]; let (a, z) = (self.pdn(q, b - 1), self.pdn(r, b - 1));
            // most likely to fail first
            let (x, me, ot) = if a.0 > 0.0 && (a.1 <= z.1 || z.0 == 0.0) { (q, a, z) } else { (r, z, a) };
            let lim = tp.min(p2 * 1.25 + 1.0); let tp2 = (lim - self.cfg.c[7] * best as f32 - self.cfg.c[6] * ot.0).max(me.0 * 1.0001 + 1e-3).max(if me.0 >= ot.0 { 0.0 } else { ot.0 }); let td2 = (td - (dsum - bd)).min(if ot.0 == 0.0 { f32::INFINITY } else { ot.1 * 1.25 + 1.0 });
            let (xp, xh, xf) = (x.p, x.h, x.f as f64); self.mid(&xp, xh, b - 1, xf, tp2, td2, depth + 1);
            if self.out { return }
        }
    }
    /// certificate in the format of verifiers/check_strategy.py. Nodes are shared only if exactly isomorphic.
    pub fn cert(&mut self, root: &P, b: u8, e: u8, f: &mut dyn Write) -> Result<usize, String> {
        let mut id: HashMap<(u128, u8), usize> = HashMap::new(); let mut st = vec![(*root, b)]; id.insert((root.canon(), b), 0); let mut k = 0; let mut redo = 0;
        while k < st.len() {
            let (p, b) = st[k]; let masks: Vec<String> = (0..p.n).map(|x| format!("{:x}", p.below[x])).collect();
            if p.n == 1 { writeln!(f, "{} 1 1 {} 0 | solved", k, b).unwrap(); k += 1; continue }
            let m = self.moves(&p, b, if b <= 31 { 1.0 } else { 1e18 }); let mut best: Option<(usize, P, P, Mv)> = None;
            for pass in 0..2 {
                if pass == 1 { if best.is_some() { break } redo += 1; let h = p.hash(); self.ok.remove(&h); self.fail.remove(&fk(h, b)); self.nodes = 0; if !self.solve(&p, h, b, e + 1, if b <= 31 { 1.0 } else { 1e18 }) { return Err(format!("node {} n={} i={} b={} cannot be solved again", k, p.n, p.i, b)) } }
                let mut seen: Vec<(u64, u64)> = vec![];
                for mv in &m {
                    let q = p.with(mv.u as usize, mv.v as usize).reduce().0; let s = p.with(mv.v as usize, mv.u as usize).reduce().0;
                    let hh = (q.hash(), s.hash()); if seen.contains(&hh) { continue } seen.push(hh);
                    if self.known(&q, hh.0, b - 1) && self.known(&s, hh.1, b - 1) {
                        let new = !id.contains_key(&(q.canon(), b - 1)) as usize + !id.contains_key(&(s.canon(), b - 1)) as usize;
                        if best.as_ref().map_or(true, |z| new < z.0) { best = Some((new, q, s, *mv)); if new == 0 { break } }
                    }
                    if seen.len() > 8 && best.is_some() { break }
                }
            }
            let (_, q, s, mv) = best.ok_or_else(|| format!("no witness at node {}", k))?;
            let mut g = |c: P| { let l = st.len(); *id.entry((c.canon(), b - 1)).or_insert_with(|| { st.push((c, b - 1)); l }) };
            let a = g(q); let z = g(s); writeln!(f, "{} {} {} {} {} | {} {} {} {}", k, p.n, p.i, b, masks.join(","), mv.u, mv.v, a, z).unwrap(); k += 1;
        }
        if redo > 0 { println!("  {} nodes solved again (hash collisions)", redo); }
        Ok(k)
    }
}
