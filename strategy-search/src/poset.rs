//! Strict partial orders on <= 32 elements and "select the i-th largest" problems.
//! below[x] is the set of elements known to be smaller than x, above[x] the set known to be larger.
//! Labels are kept topologically sorted (if x is above y in the order, the label of x is the smaller).
pub const MX: usize = 32;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct P { pub n: usize, pub i: usize, pub below: [u32; MX], pub above: [u32; MX] }
pub struct Bits(pub u32);
impl Iterator for Bits {
    type Item = usize;
    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 { None } else { let x = self.0.trailing_zeros() as usize; self.0 &= self.0 - 1; Some(x) }
    }
}
#[inline(always)]
pub fn mix(mut x: u64) -> u64 {
    x ^= x >> 32; x = x.wrapping_mul(0xd6e8feb86659fd93); x ^= x >> 32; x = x.wrapping_mul(0xd6e8feb86659fd93); x ^ (x >> 32)
}
impl P {
    pub fn empty(n: usize, i: usize) -> P { P { n, i, below: [0; MX], above: [0; MX] } }
    #[inline] pub fn all(&self) -> u32 { ((1u64 << self.n) - 1) as u32 }
    #[inline] pub fn cmp(&self, a: usize, b: usize) -> bool { a == b || (self.below[a] | self.above[a]) >> b & 1 != 0 }
    pub fn from_below(i: usize, below: &[u32]) -> P {
        let mut p = P::empty(below.len(), i);
        for a in 0..below.len() { p.below[a] = below[a]; for b in Bits(below[a]) { p.above[b] |= 1 << a; } }
        p
    }
    /// add u > v, transitively closed; labels may stop being topological until `reduce`
    pub fn with(&self, u: usize, v: usize) -> P {
        let mut q = *self;
        let hi = self.above[u] | 1 << u; let lo = self.below[v] | 1 << v;
        for x in Bits(hi) { q.below[x] |= lo; }
        for y in Bits(lo) { q.above[y] |= hi; }
        q
    }
    /// delete elements that cannot be the answer, relabel topologically; returns kept old labels
    pub fn reduce(&self) -> (P, [u8; MX]) {
        let (mut alive, mut n, mut i) = (self.all(), self.n, self.i);
        loop {
            let (mut lo, mut hi) = (0u32, 0u32);
            for x in Bits(alive) {
                if (self.above[x] & alive).count_ones() as usize >= i { lo |= 1 << x }
                else if (self.below[x] & alive).count_ones() as usize >= n - i + 1 { hi |= 1 << x }
            }
            if lo | hi == 0 { break }
            alive &= !(lo | hi); n -= (lo | hi).count_ones() as usize; i -= hi.count_ones() as usize;
        }
        // counting sort by the number of alive elements above gives a topological order
        let mut keep = [0u8; MX]; let mut pos = [0u8; MX]; let mut k = 0;
        let mut cnt = [0u8; MX]; let mut left = alive;
        for x in Bits(alive) { cnt[x] = (self.above[x] & alive).count_ones() as u8; }
        let mut c = 0; while left != 0 { for x in Bits(left) { if cnt[x] == c { keep[k] = x as u8; pos[x] = k as u8; k += 1; left &= !(1 << x); } } c += 1; }
        let mut q = P::empty(n, i);
        for a in 0..n {
            let x = keep[a] as usize;
            let mut m = 0; for y in Bits(self.below[x] & alive) { m |= 1u32 << pos[y]; } q.below[a] = m;
            let mut m = 0; for y in Bits(self.above[x] & alive) { m |= 1u32 << pos[y]; } q.above[a] = m;
        }
        (q, keep)
    }
    pub fn dual(&self) -> P { P { n: self.n, i: self.n + 1 - self.i, below: self.above, above: self.below } }
    /// color refinement hash, component by component (collisions possible; certificates are checked)
    fn hash1(n: usize, i: usize, below: &[u32; MX], above: &[u32; MX]) -> u64 { P::colors(n, i, below, above).0 }
    pub fn colors(n: usize, i: usize, below: &[u32; MX], above: &[u32; MX]) -> (u64, [u64; MX], [u8; MX]) {
        let mut comp = [0u8; MX]; let mut nc = 0;
        let mut c = [0u64; MX];
        for x in 0..n { c[x] = mix((below[x].count_ones() as u64) << 8 | above[x].count_ones() as u64 | 77 << 20); }
        // numbers of elements below both and above both, for every pair: separates most posets that plain refinement merges
        for x in 0..n { let (a, b) = (below[x], above[x]); let mut s = 0u64; for y in 0..n {
            let k = ((a & below[y]).count_ones() * 33 + (b & above[y]).count_ones()) as u64; s = s.wrapping_add((k + 0x1234567).wrapping_mul(k.wrapping_mul(0x9e3779b97f4a7c15) ^ 0xd6e8feb86659fd93)); }
            c[x] ^= mix(s); }
        for r in 0..3u64 {
            let mut o = [0u64; MX]; for x in 0..n { o[x] = mix(c[x] ^ 0x51 ^ r); }
            for x in 0..n {
                let (mut s, mut t) = (0u64, 0u64);
                for y in Bits(below[x]) { s = s.wrapping_add(o[y]); }
                for y in Bits(above[x]) { t = t.wrapping_add(o[y]); }
                c[x] = mix(c[x] ^ s.wrapping_mul(0xff51afd7ed558ccd).rotate_left(17) ^ t.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(41));
            }
        }
        let mut left = ((1u64 << n) - 1) as u32; let mut a = 0u64;
        while left != 0 {
            let mut m = left & left.wrapping_neg(); let mut f = m;
            while f != 0 { let mut g = 0; for x in Bits(f) { g |= below[x] | above[x]; } f = g & !m; m |= g; }
            left &= !m; let mut s = 0u64; nc += 1; for x in Bits(m) { comp[x] = nc; s = s.wrapping_add(mix(c[x] ^ 0x77)); }
            a = a.wrapping_add(mix(s ^ (m.count_ones() as u64) << 50));
        }
        (mix(a ^ mix((n as u64) << 8 | i as u64)), c, comp)
    }
    pub fn hash_plain(&self) -> u64 { P::hash1(self.n, self.i, &self.below, &self.above) }
    /// hash of the problem up to isomorphism and duality
    pub fn hash(&self) -> u64 {
        let j = self.n + 1 - self.i;
        if self.i < j { P::hash1(self.n, self.i, &self.below, &self.above) }
        else if self.i > j { P::hash1(self.n, j, &self.above, &self.below) }
        else { P::hash1(self.n, j, &self.above, &self.below).min(P::hash1(self.n, j, &self.below, &self.above)) }
    }
}
// exact canonical form, copied from exhaustive-search (used only for certificates)
impl P {
    fn refine(&self, m: u32, c: &mut [u64; MX]) { let cells = |c: &[u64; MX]| { let mut v: Vec<u64> = Bits(m).map(|x| c[x]).collect(); v.sort(); v.dedup(); v.len() }; let mut k = cells(c);
        loop { let o = *c; for x in Bits(m) { let (mut s, mut t) = (0u64, 0u64);
                for y in Bits(self.below[x]) { s = s.wrapping_add(mix(o[y] ^ 0x51)); } for y in Bits(self.above[x]) { t = t.wrapping_add(mix(o[y] ^ 0xa7a7)); }
                c[x] = mix(o[x] ^ mix(s).rotate_left(17) ^ mix(t ^ 0x99).rotate_left(41)); }
            let q = cells(c); if q <= k { break } k = q; } }
    fn leaves(&self, m: u32, mut c: [u64; MX], best: &mut Option<Vec<u32>>) { self.refine(m, &mut c);
        let mut o: Vec<usize> = Bits(m).collect(); o.sort_by_key(|&x| c[x]);
        // first color cell that is not a set of twins (same sets below and above) must be split
        let mut a = 0; while a < o.len() { let mut z = a; let mut tw = true; while z < o.len() && c[o[z]] == c[o[a]] { tw &= self.below[o[z]] == self.below[o[a]] && self.above[o[z]] == self.above[o[a]]; z += 1; }
            if !tw { for &x in &o[a..z] { let mut d = c; d[x] = mix(c[x] ^ 0x1234567); self.leaves(m, d, best); } return } a = z; }
        let mut pos = [0u32; MX]; for (k, &x) in o.iter().enumerate() { pos[x] = k as u32; }
        let e: Vec<u32> = o.iter().map(|&x| Bits(self.below[x]).fold(0, |r, y| r | 1 << pos[y])).collect();
        if best.as_ref().map_or(true, |b| e < *b) { *best = Some(e) } }
    /// Exact canonical form (component by component, individualization-refinement, no pruning),
    /// folded to 128 bits. Non-isomorphic problems collide only by a 128-bit accident.
    pub fn canon(&self) -> u128 { let mut left = self.all(); let mut cs: Vec<Vec<u32>> = vec![];
        while left != 0 { let mut m = left & left.wrapping_neg(); loop { let g = Bits(m).fold(m, |r, x| r | self.below[x] | self.above[x]); if g == m { break } m = g; }
            left &= !m; let mut b = None; self.leaves(m, [1; MX], &mut b); cs.push(b.unwrap()); }
        cs.sort(); let (mut a, mut b) = (mix((self.n * 64 + self.i) as u64), mix((self.n * 64 + self.i) as u64 ^ 0xabcdef));
        for c in &cs { for &w in std::iter::once(&(c.len() as u32 | 1 << 31)).chain(c) { a = mix(a ^ w as u64); b = mix(b.rotate_left(23) ^ w as u64 ^ 0x5555_0000_0000); } }
        (a as u128) << 64 | b as u128 }
}
