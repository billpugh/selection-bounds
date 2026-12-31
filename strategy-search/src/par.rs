//! Production search: width-limited AND/OR search on a shared, lock-free table (8 bytes per position).
//! Threads run the same search; they differ in which outcome of a comparison they examine first.
use crate::{bound::*, poset::*, search::{easy, easy_within, flog2, Mv}};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed}; use std::time::Instant;
pub const B: usize = 8;
/// bits for a budget in a table entry: 7, so budgets up to 126 (the feature `b127` once selected this and is now a no-op)
pub const OB: u32 = 7;
/// "no solved budget"; also one more than the largest budget the table can hold
pub const NONE: u8 = (1 << OB) - 1;
const BM: u64 = NONE as u64; const OS: u32 = 4 + OB; const TS: u32 = 4 + 2 * OB;
/// entry: tag (64 - TS bits) | smallest solved budget (OB bits, NONE = none) | largest failed budget (OB) | width at which it failed (4)
pub struct Table { pub t: Vec<AtomicU64>, mask: u64, pub used: AtomicU64, pub lost: AtomicU64 }
impl Table {
    pub fn new(log2: u32) -> Table { let mut t = Vec::with_capacity(1 << log2); t.resize_with(1 << log2, || AtomicU64::new(0)); Table { t, mask: (1u64 << log2) - 1, used: AtomicU64::new(0), lost: AtomicU64::new(0) } }
    #[inline] fn slot(&self, h: u64) -> (usize, u64) { (((h.wrapping_mul(0x9e3779b97f4a7c15) >> 8) & self.mask) as usize & !(B - 1), (h >> TS).max(1) << TS) }
    /// (solved budget or NONE, failed budget, failed width)
    #[inline] pub fn get(&self, h: u64) -> (u8, u8, u8) { let (s, tag) = self.slot(h);
        for k in s..s + B { let e = self.t[k].load(Relaxed); if e >> TS << TS == tag { return ((e >> OS & BM) as u8, (e >> 4 & BM) as u8, (e & 15) as u8) } if e == 0 { break } } (NONE, 0, 0) }
    pub fn put(&self, h: u64, ok: Option<u8>, fail: Option<(u8, u8)>) { let (s, tag) = self.slot(h);
        let upd = |e: u64| { let (mut o, mut fb, mut fw) = ((e >> OS & BM) as u8, (e >> 4 & BM) as u8, (e & 15) as u8);
            if let Some(b) = ok { o = o.min(b); } if let Some((b, w)) = fail { if !(fw >= w && fb >= b) { fb = b; fw = w; } } tag | (o as u64) << OS | (fb as u64) << 4 | fw as u64 };
        let mut victim = usize::MAX;
        for k in s..s + B { loop { let e = self.t[k].load(Relaxed);
            if e == 0 || e >> TS << TS == tag { let n = upd(if e == 0 { tag | BM << OS } else { e }); if self.t[k].compare_exchange(e, n, Relaxed, Relaxed).is_ok() { if e == 0 { self.used.fetch_add(1, Relaxed); } return } continue }
            if e >> OS & BM == BM && (victim == usize::MAX || (h >> 3) as usize % B == k - s) { victim = k; } break } }
        // bucket full: overwrite a failure, or a pseudo-random entry
        let k = if victim != usize::MAX { victim } else { s + (h >> 3) as usize % B }; self.lost.fetch_add(1, Relaxed); self.t[k].store(upd(tag | BM << OS), Relaxed); }
}
#[derive(Clone, Copy, Debug)] pub struct Par { pub c: f32, pub nsmall: usize, pub wsmall: u8, pub d: f32, pub t0: f32, pub t1: f32, pub m: f32, pub fit: u8, pub k: usize, pub ntop: usize, pub btop: u8, pub wtop: u8,
    /// the opening: OPEN=2 (the default) pairs off single elements while three or more remain, the weaker pairing rule; OPEN=1 pairs them all; OPEN=0 lets the search choose the first comparisons itself
    pub open: u8,
    /// OPENMIN=k: the opening applies only at positions with at least k elements and budget above k (20 in records made before 2026-12-29)
    pub openmin: u8,
    /// CNT=1: rank comparisons by the count C of the worse outcome (the ranking of our earlier search program) in place of the score from Phi*
    pub cnt: u8,
    /// SYM: of the comparisons within D of the best, those between two elements of the same color get this bonus, so they are tried first
    pub sym: f32,
    /// BEST1=1: when the width is used up without trying the comparison of lowest score (symmetric ones went first), try that one too
    pub best1: u8,
    /// KEYLOG=1: count the positions expanded whose KEY bound exceeds the budget (the search does not use KEY); KEYLOG=2: also refuse them
    pub keylog: u8,
    /// set by the strategy writer only: drop the margin T0 + T1*b from the test of the two outcomes
    pub relax: bool }
/// counts for the question "do symmetric comparisons crowd the lowest-score comparison out of the width?" (printed with BESTLOG=1):
/// positions ranked; lowest-score comparison is same-color; positions that failed; failed with the width used up;
/// of those, the lowest-score comparison's class never tried ("crowded out"); BEST1 tries of it; BEST1 tries that won
pub static CROWD: [AtomicU64; 7] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
/// with KEYLOG=1: positions expanded; of those, KEY above the budget
pub static KEYC: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
pub struct W<'a> { pub t: &'a Table, pub stop: &'a AtomicBool, pub par: Par, pub id: u64, pub nodes: u64, pub t0: Instant, pub limit: f64, pub maxload: u64, pub byn: [u64; 33],
    /// for the strategy writer: a position whose own table entry `solve` must ignore once, and the comparison that last solved a position
    pub force: Option<u64>, pub wit: (u64, u8, u8) }
impl<'a> W<'a> {
    pub fn moves(&self, p: &P, b: u8, small: bool, m: &mut Vec<(u64, Mv)>) {
        if self.par.open > 0 && p.n >= self.par.openmin as usize && b > self.par.openmin && (0..p.n).all(|x| (p.below[x] | p.above[x]).count_ones() <= 1) { let mut z = (0..p.n).filter(|&x| p.below[x] | p.above[x] == 0);
            if let (Some(u), Some(v), true) = (z.next(), z.next(), self.par.open == 1 || z.next().is_some()) { m.clear(); m.push((0, Mv { s: 0.0, fq: 1e18, fs: 1e18, u: u as u8, v: v as u8 })); return } }
        let r = all_children(p, small); m.clear(); if b == 0 { return }
        let lim = (2f64.powi(b as i32) * 1.00001) as f32; if r.par as f32 > lim { return } let half = lim * 0.5 * if self.par.relax { 1.0 } else { (-(self.par.t0 + self.par.t1 * (b as f32 - 1.0)).max(0.0)).exp2() }; // heuristic: solvable positions have slack at least t0 + t1*b
        let cn = if self.par.cnt > 0 { Some(all_counts(p)) } else { None };
        for x in 0..p.n { let inc = p.all() & !(p.below[x] | p.above[x]) & !((2u64 << x) - 1) as u32; for y in Bits(inc) {
            let (f, g) = (r.phi[y][x], r.phi[x][y]);
            if f <= half && g <= half { let (hi, lo, u, v) = if f >= g { (f, g, x, y) } else { (g, f, y, x) };
                let s = match &cn { Some(k) => (k.1[y][x].max(k.1[x][y]).max(1) as f64).log2() as f32, None => flog2(hi) + self.par.c * flog2(lo) }; m.push((((s * 65536.0) as i64 + (1 << 40)) as u64, Mv { s, fq: hi, fs: lo, u: u as u8, v: v as u8 })); } } }
    }
    /// fitted low quantile of b - log2 Phi* over solved positions (the give-up rule of the paper)
    #[inline] fn need(&self, p: &P, b: u8) -> f32 { let (b, n, j) = (b as f32, p.n as f32, p.i.min(p.n + 1 - p.i) as f32);
        if self.par.fit == 0 || b < 9.0 { 0.087 * b + 0.211 * b * j / n + 0.038 * n - 1.049 }
        else { 0.278 * b + 0.003 * b * j / n + 0.082 * n - 0.00783 * b * b + 0.01477 * b * b * j / n - 2.578 } }
    /// below the fitted slack minus a margin a position is given up (never affects validity of what is found)
    #[inline] fn hopeless(&self, p: &P, b: u8, phi: f32) -> bool { !(self.par.m > 50.0 || easy(p) || b < 4) && (b as f32) - flog2(phi) < self.need(p, b) - self.par.m }
    #[inline] pub fn known(&self, p: &P, h: u64, b: u8) -> bool { if easy(p) { easy_within(p, b) } else { self.t.get(h).0 <= b } }
    pub fn solve(&mut self, p: &P, h: u64, b: u8, w: u8, phi: f32) -> bool {
        if easy(p) { return easy_within(p, b) }
        let (o, fb, fw) = self.t.get(h); if self.force == Some(h) { self.force = None; } else { if o <= b { return true } if fw >= w && fb >= b { return false } }
        self.nodes += 1; self.byn[p.n] += 1;
        if self.par.keylog >= 1 && p.i >= 2 { KEYC[0].fetch_add(1, Relaxed); if crate::bound::key1(p) > b as u32 { KEYC[1].fetch_add(1, Relaxed); if self.par.keylog == 2 { self.t.put(h, None, Some((b, 15))); return false } } }
        if self.nodes & 255 == 0 && (self.stop.load(Relaxed) || self.t0.elapsed().as_secs_f64() > self.limit || self.t.used.load(Relaxed) > self.maxload) { self.stop.store(true, Relaxed); }
        if self.stop.load(Relaxed) { return false }
        if self.par.open > 0 && p.n >= self.par.openmin as usize && b > self.par.openmin && (0..p.n).all(|x| (p.below[x] | p.above[x]).count_ones() <= 1) { // opening: while only singletons and pairs exist, pair two singletons (bound too expensive here)
            let mut z = (0..p.n).filter(|&x| p.below[x] | p.above[x] == 0); if let (Some(u), Some(v), true) = (z.next(), z.next(), self.par.open == 1 || z.next().is_some()) { let q = p.with(u, v).reduce().0;
                let ok = self.solve(&q, q.hash(), b - 1, w, 1e18); if self.stop.load(Relaxed) && !ok { return false } if ok { self.wit = (h, u as u8, v as u8); } self.t.put(h, if ok { Some(b) } else { None }, if ok { None } else { Some((b, w)) }); return ok } }
        let mut m = Vec::with_capacity(p.n * p.n / 2); self.moves(p, b, phi < 4e9, &mut m); if m.is_empty() { self.t.put(h, None, Some((b, 15))); return false }
        let (_, col, comp) = P::colors(p.n, p.i, &p.below, &p.above); let mut done = [0u64; 64]; let mut nd = 0; let mut seen = [(0u64, 0u64); 16]; let mut k = 0u8;
        let top = p.n >= self.par.ntop && b >= self.par.btop; let width = if top { self.par.wtop.min(15) } else if p.n <= self.par.nsmall { w.max(self.par.wsmall) } else { w }; let mut s0 = 0.0;
        if self.par.k > 0 { // re-rank the K best moves by log2 Phi* + needed slack of both outcomes
            m.sort_unstable_by_key(|z| z.0); let mut c = 0; let mut above: Vec<u64> = Vec::with_capacity(16); let mut j = 0;
            while j < m.len() && c < self.par.k { let mv = m[j].1; let (u, v) = (mv.u as usize, mv.v as usize);
                let mk = mix(col[u] ^ (comp[u] == comp[v]) as u64).wrapping_add(col[v]); if above.contains(&mk) { m[j].0 = u64::MAX; j += 1; continue } above.push(mk); c += 1;
                let q = p.with(u, v).reduce().0; let r = p.with(v, u).reduce().0; let f = |z: &P, phi: f32| if easy(z) { flog2(phi) } else { flog2(phi) + self.need(z, b - 1) };
                let (x, y) = (f(&q, mv.fq), f(&r, mv.fs)); let s = x.max(y) + self.par.c * x.min(y); m[j].0 = ((s * 65536.0) as i64 + (1 << 40)) as u64; m[j].1.s = s; j += 1; }
            for z in &mut m[j..] { z.0 = u64::MAX; } }
        let sym = self.par.sym; let mut smin = f32::MAX; let mut low: Option<Mv> = None;
        if sym != 0.0 { for z in m.iter() { if z.0 != u64::MAX && z.1.s < smin { smin = z.1.s; low = Some(z.1); } }
            CROWD[0].fetch_add(1, Relaxed); if let Some(l) = low { if col[l.u as usize] == col[l.v as usize] { CROWD[1].fetch_add(1, Relaxed); } }
            for z in m.iter_mut() { let (u, v) = (z.1.u as usize, z.1.v as usize); if z.0 != u64::MAX && col[u] == col[v] && (top || z.1.s <= smin + self.par.d) { z.0 = (((z.1.s - sym) * 65536.0) as i64 + (1 << 40)) as u64; } } }
        while k < width && nd < 64 && nd < 8 * width as usize {
            // next best move not between the same pair of colors as an earlier one
            let mut best = (u64::MAX, 0); for (j, z) in m.iter().enumerate() { if z.0 < best.0 { best = (z.0, j); } } if best.0 == u64::MAX { break }
            let mv = m[best.1].1; m[best.1].0 = u64::MAX; let (u, v) = (mv.u as usize, mv.v as usize);
            if k == 0 { s0 = if sym != 0.0 { smin } else { mv.s }; } else if mv.s > s0 + self.par.d && !top { break }
            let mk = mix(col[u] ^ (comp[u] == comp[v]) as u64).wrapping_add(col[v]); if done[..nd].contains(&mk) { continue } done[nd] = mk; nd += 1;
            let q = p.with(u, v).reduce().0; let r = p.with(v, u).reduce().0;
            if self.hopeless(&q, b - 1, mv.fq) || self.hopeless(&r, b - 1, mv.fs) { continue }
            let (hq, hr) = (q.hash(), r.hash());
            if seen[..k as usize].iter().any(|z| *z == (hq, hr) || *z == (hr, hq)) { continue } seen[k as usize & 15] = (hq, hr); k += 1;
            if !easy(&r) { let (o, fb, fw) = self.t.get(hr); if o > b - 1 && fw >= w && fb >= b - 1 { continue } }
            let ok = if self.id > 0 && mix(h ^ self.id) & 1 == 1 { self.solve(&r, hr, b - 1, w, mv.fs) && self.solve(&q, hq, b - 1, w, mv.fq) } else { self.solve(&q, hq, b - 1, w, mv.fq) && self.solve(&r, hr, b - 1, w, mv.fs) };
            if ok { self.wit = (h, mv.u, mv.v); self.t.put(h, Some(b), None); return true }
            if self.stop.load(Relaxed) { return false }
        }
        if sym != 0.0 { CROWD[2].fetch_add(1, Relaxed); if k >= width { CROWD[3].fetch_add(1, Relaxed);
            if let Some(mv) = low { let (u, v) = (mv.u as usize, mv.v as usize); let mk = mix(col[u] ^ (comp[u] == comp[v]) as u64).wrapping_add(col[v]);
                if !done[..nd].contains(&mk) { CROWD[4].fetch_add(1, Relaxed);
                    if self.par.best1 == 1 { let q = p.with(u, v).reduce().0; let r = p.with(v, u).reduce().0;
                        if !(self.hopeless(&q, b - 1, mv.fq) || self.hopeless(&r, b - 1, mv.fs)) { CROWD[5].fetch_add(1, Relaxed); let (hq, hr) = (q.hash(), r.hash());
                            let ok = self.solve(&q, hq, b - 1, w, mv.fq) && self.solve(&r, hr, b - 1, w, mv.fs);
                            if ok { CROWD[6].fetch_add(1, Relaxed); self.wit = (h, mv.u, mv.v); self.t.put(h, Some(b), None); return true }
                            if self.stop.load(Relaxed) { return false } } } } } } }
        self.t.put(h, None, Some((b, w))); false
    }
}
use std::collections::HashMap; use std::io::Write;
/// a position's canonical form and budget, packed: 24 bytes per entry of the writer's map instead of 48
#[derive(Clone, Copy, PartialEq, Eq, Hash)] #[repr(packed)] struct Key(u128, u8);
/// certificate in the format of verifiers/check_strategy.py; nodes are shared only if exactly isomorphic
pub fn cert(wk: &mut W, root: &P, b: u8, w: u8, f: &mut dyn Write) -> Result<(usize, usize), String> {
    let mut id: HashMap<Key, u32> = HashMap::new(); // positions waiting to be written, in order: a header word (n, i, budget) and then the n rows of `below`
    let mut st: std::collections::VecDeque<u32> = std::collections::VecDeque::new(); let put = |st: &mut std::collections::VecDeque<u32>, c: &P, b: u8| { st.push_back(c.n as u32 | (c.i as u32) << 8 | (b as u32) << 16); st.extend(&c.below[..c.n]); }; put(&mut st, root, b); id.insert(Key(root.canon(), b), 0);
    let (mut k, mut next, mut redo, mut again) = (0usize, 1u32, 0, 0usize); let mut m = vec![]; wk.stop.store(false, Relaxed); wk.limit = 1e18; wk.maxload = u64::MAX;
    while let Some(hd) = st.pop_front() { let (n, i, b) = ((hd & 255) as usize, (hd >> 8 & 255) as usize, (hd >> 16) as u8); let below: Vec<u32> = st.drain(..n).collect(); let p = P::from_below(i, &below);
        let masks: Vec<String> = (0..p.n).map(|x| format!("{:x}", p.below[x])).collect();
        if p.n == 1 { writeln!(f, "{} 1 1 {} 0 | solved", k, b).unwrap(); k += 1; continue }
        let small = b <= 31; wk.moves(&p, b, small, &mut m); m.sort_by_key(|z| z.0); let mut best: Option<(usize, P, P, Mv)> = None;
        for pass in 0..3u8 {
            if pass > 0 { if best.is_some() { break } redo += 1; // hash collision or overwritten entry: solve the children again
                let mut tried = 0; for (_, mv) in &m { if tried > 12 { break } tried += 1; let (u, v) = (mv.u as usize, mv.v as usize); let q = p.with(u, v).reduce().0; let s = p.with(v, u).reduce().0;
                    if wk.solve(&q, q.hash(), b - 1, w + pass - 1, mv.fq) && wk.solve(&s, s.hash(), b - 1, w + pass - 1, mv.fs) { break } } }
            let mut seen: Vec<(u64, u64)> = vec![];
            for (_, mv) in &m { let (u, v) = (mv.u as usize, mv.v as usize); let q = p.with(u, v).reduce().0; let s = p.with(v, u).reduce().0;
                let hh = (q.hash(), s.hash()); if seen.contains(&hh) { continue } seen.push(hh);
                if wk.known(&q, hh.0, b - 1) && wk.known(&s, hh.1, b - 1) {
                    let new = !id.contains_key(&Key(q.canon(), b - 1)) as usize + !id.contains_key(&Key(s.canon(), b - 1)) as usize;
                    if best.as_ref().map_or(true, |z| new < z.0) { best = Some((new, q, s, *mv)); if new == 0 { break } } }
                if seen.len() > 6 && best.is_some() { break } }
        }
        if best.is_none() { // the entries that solved this position are gone from the table: search it again, ignoring its own entry, and take the comparison that works
            let h = p.hash(); let o = wk.t.get(h).0; let phi = if small { 1.0 } else { 1e18 };
            'again: for ww in w..=(w + 3).min(15) { for bb in std::iter::once(o).filter(|&x| x < b).chain((b.saturating_sub(3).max(1)..=b).rev()) {
                wk.force = Some(h); let ok = wk.solve(&p, h, bb, ww, phi); wk.force = None;
                if ok && wk.wit.0 == h { let (u, v) = (wk.wit.1 as usize, wk.wit.2 as usize);
                    best = Some((0, p.with(u, v).reduce().0, p.with(v, u).reduce().0, Mv { s: 0.0, fq: 0.0, fs: 0.0, u: u as u8, v: v as u8 })); again += 1; break 'again } } } }
        if best.is_none() && easy(&p) { // rank 1 or 2: the bound is exact there, so the margin the search asks of other positions must not be asked here
            wk.par.relax = true; wk.moves(&p, b, small, &mut m); wk.par.relax = false; m.sort_by_key(|z| z.0);
            if let Some((_, mv)) = m.first() { let (u, v) = (mv.u as usize, mv.v as usize); best = Some((0, p.with(u, v).reduce().0, p.with(v, u).reduce().0, *mv)); } }
        let (_, q, s, mv) = best.ok_or_else(|| format!("no witness at node {} n={} i={} b={}", k, p.n, p.i, b))?;
        let mut g = |c: P| *id.entry(Key(c.canon(), b - 1)).or_insert_with(|| { put(&mut st, &c, b - 1); next += 1; next - 1 });
        let a = g(q); let z = g(s); writeln!(f, "{} {} {} {} {} | {} {} {} {}", k, p.n, p.i, b, masks.join(","), mv.u, mv.v, a, z).unwrap(); k += 1;
    }
    if again > 0 { println!("  {} positions searched again for a comparison (table entries lost)", again); }
    Ok((k, redo))
}
