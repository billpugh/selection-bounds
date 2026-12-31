//! check_strategy.rs: a function-by-function transliteration of check_strategy.py into Rust.
//!
//!     rustc -O -o check_strategy check_strategy.rs
//!     ./check_strategy FILE n i budget
//!
//! check_strategy.py is the reference verifier for strategy files.  This file exists only because
//! Python needs about ten minutes and several gigabytes per million positions.  The functions
//! `bit`, `closed`, `child`, `cols`, `iso`, `go`, `read` and `check` below, and `run` for Python's `main`, stand for the
//! Python functions of the same names and follow them statement by statement; each Python
//! statement is quoted in a comment above the Rust that stands for it.
//! verifiers/verifier-translation.md gives the correspondence and the argument that
//!
//!     if this program prints VALID for a file, check_strategy.py prints VALID for it too.
//!
//! Only that direction matters: a verifier that wrongly rejects costs a result, never admits one.
//! Where the two differ, this program is the stricter one.  The differences are listed in that
//! note and marked STRICTER or REPRESENTATION below.  Standard library only; shares no code with
//! the search programs.  CHECK_STRATEGY_THREADS sets the number of threads (default: all cores).
//!
//! Line: id n i budget below0,below1,.. | u v id_if_u>v id_if_v>u      (below = hex mask of elements known smaller)

use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::process::exit;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;

/// REPRESENTATION: Python integers are unbounded; here a mask is 32 bits, so n is at most 32.
const MAXN: usize = 32;
type Mask = u32;

/// def bit(mask, k): return mask >> k & 1
fn bit(m: Mask, k: usize) -> bool {
    m >> k & 1 == 1
}

/// REPRESENTATION: a Python set of element numbers is a Mask here; this lists its members in
/// increasing order, which is the order of `sorted(set)`.
fn members(set: Mask) -> impl Iterator<Item = usize> {
    (0..MAXN).filter(move |&x| bit(set, x))
}

// def closed(n, below):
fn closed(n: usize, below: &[Mask]) -> bool {
    // for a in range(n):
    //     if bit(below[a], a): return False
    //     for b in range(n):
    //         if bit(below[a], b) and below[b] & ~below[a] != 0: return False
    // return True
    // (the same test written as one expression: true exactly when no a and b make the loops return False)
    (0..n).all(|a| !bit(below[a], a) && (0..n).filter(|&b| bit(below[a], b)).all(|b| below[b] & !below[a] == 0))
}

// def child(n, i, below, u, v):
/// None stands for the Python's failed `require(not small & big, ...)`.
fn child(n: usize, mut i: i64, below0: &[Mask], u: usize, v: usize) -> Option<(usize, i64, [Mask; MAXN])> {
    // v_and_below = below[v] | 1 << v
    // below = [below[x] | v_and_below if x == u or bit(below[x], u) else below[x] for x in range(n)]
    let mut below = [0 as Mask; MAXN];
    for x in 0..n {
        below[x] = below0[x] | if x == u || bit(below0[x], u) { below0[v] | 1 << v } else { 0 };
    }
    // alive = set(range(n))
    let mut alive: Mask = 0;
    for x in 0..n {
        alive |= 1 << x;
    }
    // while True:
    loop {
        let len_alive = members(alive).count() as i64;
        // small = {x for x in alive if sum(bit(below[y], x) for y in alive) >= i}
        let mut small: Mask = 0;
        for x in members(alive) {
            if members(alive).filter(|&y| bit(below[y], x)).count() as i64 >= i {
                small |= 1 << x;
            }
        }
        // big = {x for x in alive if sum(bit(below[x], y) for y in alive) >= len(alive) - i + 1}
        let mut big: Mask = 0;
        for x in members(alive) {
            if members(alive).filter(|&y| bit(below[x], y)).count() as i64 >= len_alive - i + 1 {
                big |= 1 << x;
            }
        }
        // if not small | big: break
        if small | big == 0 {
            break;
        }
        // require(not small & big, ...); alive -= small | big; i -= len(big)
        if small & big != 0 {
            return None;
        }
        alive &= !(small | big);
        i -= members(big).count() as i64;
    }
    // order = sorted(alive)
    // new_below = [sum(1 << b for b, y in enumerate(order) if bit(below[x], y)) for x in order]
    // return len(order), i, new_below
    let mut out = [0 as Mask; MAXN];
    for (k, x) in members(alive).enumerate() {
        for (b, y) in members(alive).enumerate() {
            if bit(below[x], y) {
                out[k] |= 1 << b;
            }
        }
    }
    Some((members(alive).count(), i, out))
}

/// REPRESENTATION: stands for Python's `hash()` of the tuple (own color, sorted colors below,
/// sorted colors above).  Any deterministic function of that tuple serves: colors only prune
/// the search in `iso`, which accepts on the explicit mapping alone.
fn hash3(own: u64, below: &[u64], above: &[u64]) -> u64 {
    fn mix(mut z: u64) -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    let mut h = mix(own.wrapping_add(0x9e3779b97f4a7c15));
    for part in [below, above] {
        h = mix(h ^ (part.len() as u64).wrapping_add(0x632be59bd9b4e019));
        for &c in part {
            h = mix(h.wrapping_add(c));
        }
    }
    h
}

// def cols(n, below):      (cb and ca are the sorted colors below and above)
fn cols(n: usize, below: &[Mask]) -> [u64; MAXN] {
    // above = [sum(1 << y for y in range(n) if bit(below[y], x)) for x in range(n)]
    let mut above = [0 as Mask; MAXN];
    for x in 0..n {
        for y in 0..n {
            if bit(below[y], x) {
                above[x] |= 1 << y;
            }
        }
    }
    // color = [(bin(below[x]).count("1"), bin(above[x]).count("1")) for x in range(n)]
    // REPRESENTATION: the pair of counts (each at most 32) is packed into one number.
    let mut c = [0u64; MAXN];
    for x in 0..n {
        c[x] = (below[x].count_ones() as u64) << 8 | above[x].count_ones() as u64;
    }
    // for _ in range(3):
    //     color = [hash((color[x], tuple(sorted(color[y] for y in range(n) if bit(below[x], y))),
    //                                tuple(sorted(color[y] for y in range(n) if bit(above[x], y))))) for x in range(n)]
    for _ in 0..3 {
        let mut next = [0u64; MAXN];
        for x in 0..n {
            let (mut cb, mut nb, mut ca, mut na) = ([0u64; MAXN], 0, [0u64; MAXN], 0);
            for y in 0..n {
                if bit(below[x], y) {
                    cb[nb] = c[y];
                    nb += 1;
                }
                if bit(above[x], y) {
                    ca[na] = c[y];
                    na += 1;
                }
            }
            cb[..nb].sort_unstable();
            ca[..na].sort_unstable();
            next[x] = hash3(c[x], &cb[..nb], &ca[..na]);
        }
        c = next;
    }
    // return color
    c
}

// def iso(n, A, B):
fn iso(n: usize, a: &[Mask], b: &[Mask]) -> bool {
    // ca, cb = cols(n, A), cols(n, B)
    let (ca, cb) = (cols(n, a), cols(n, b));
    // if sorted(ca) != sorted(cb): return False
    let (mut sa, mut sb) = (ca, cb);
    sa[..n].sort_unstable();
    sb[..n].sort_unstable();
    if sa[..n] != sb[..n] {
        return false;
    }
    // order = sorted(range(n), key=lambda x: (ca.count(ca[x]), -bin(A[x]).count("1"))); f = {}      (od below is the Python's order)
    let mut od = [0usize; MAXN];
    for x in 0..n {
        od[x] = x;
    }
    od[..n].sort_by_key(|&x| (ca[..n].iter().filter(|&&c| c == ca[x]).count(), -(a[x].count_ones() as i64)));
    // REPRESENTATION: the dict f is the array f (f[x] = y) with `used` = the set f.values();
    // its keys at depth k are od[0..k].
    let mut f = [usize::MAX; MAXN];
    let mut used: Mask = 0;
    // def go(k):
    fn go(k: usize, n: usize, a: &[Mask], b: &[Mask], ca: &[u64; MAXN], cb: &[u64; MAXN], od: &[usize; MAXN], f: &mut [usize; MAXN], used: &mut Mask) -> bool {
        // if k == n: return True
        if k == n {
            return true;
        }
        // x = order[k]
        let x = od[k];
        // for y in range(n):
        for y in 0..n {
            // if y in f.values() or cb[y] != ca[x]: continue
            // if all(bit(A[x], p) == bit(B[y], q) and bit(A[p], x) == bit(B[q], y) for p, q in f.items()):
            if !bit(*used, y)
                && cb[y] == ca[x]
                && od[..k].iter().all(|&p| {
                    let q = f[p];
                    bit(a[x], p) == bit(b[y], q) && bit(a[p], x) == bit(b[q], y)
                })
            {
                // f[x] = y
                f[x] = y;
                *used |= 1 << y;
                // if go(k + 1): return True
                if go(k + 1, n, a, b, ca, cb, od, f, used) {
                    return true;
                }
                // del f[x]
                f[x] = usize::MAX;
                *used &= !(1 << y);
            }
        }
        // return False
        false
    }
    // return go(0)
    go(0, n, a, b, &ca, &cb, &od, &mut f, &mut used)
}

/// One entry of the Python dict `positions`: (n, i, budget, below, move).
struct Node {
    id: u64,
    n: u8,
    i: u8,
    budget: u16,
    off: usize,                     // REPRESENTATION: the masks are all_masks[off .. off + n]
    mv: Option<(u8, u8, u64, u64)>, // None is the Python's None, for a line that says "solved"
}

/// The Python dict `positions` (N below).
struct Nodes {
    list: Vec<Node>,
    all_masks: Vec<Mask>,
    by_id: Option<HashMap<u64, usize>>, // REPRESENTATION: not built when every id is its line number
}

impl Nodes {
    /// N[id]; None stands for the Python's KeyError.
    fn get(&self, id: u64) -> Option<&Node> {
        match &self.by_id {
            None => (id <= usize::MAX as u64).then(|| id as usize).and_then(|k| self.list.get(k)),
            Some(m) => m.get(&id).map(|&k| &self.list[k as usize]),
        }
    }
    fn below(&self, nd: &Node) -> &[Mask] {
        &self.all_masks[nd.off..nd.off + nd.n as usize]
    }
}

// def read(filename):
//     positions = {}
//     for line in open(filename):
//         head, tail = line.split("|"); fields = head.split(); ident = int(fields[0])
//         require(ident not in positions, ...)
//         below = [int(mask, 16) for mask in fields[4].split(",")]
//         move = None if tail.split() == ["solved"] else tuple(map(int, tail.split()))
//         positions[ident] = (int(fields[1]), int(fields[2]), int(fields[3]), below, move)
//     return positions
/// STRICTER than the Python in every respect in which it differs: the head must have exactly five
/// fields, numbers must be plain unsigned digits that fit their type, n must be at most 32 and
/// equal to the number of masks, no mask may have a bit at or above n, the tail must be exactly
/// "solved" or four numbers, an id may appear only once, and a line may hold only printable ASCII,
/// spaces and tabs (so Python's reading of a lone carriage return as a line end cannot differ).
fn read(path: &str) -> Result<Nodes, String> {
    let file = File::open(path).map_err(|e| format!("cannot open {path}: {e}"))?;
    let (mut list, mut all_masks, mut dense) = (Vec::new(), Vec::new(), true);
    for (ln, line) in BufReader::with_capacity(1 << 20, file).lines().enumerate() {
        let line = line.map_err(|e| format!("line {}: {e}", ln + 1))?;
        let bad = |what: &str| format!("line {}: {what}", ln + 1);
        if !line.bytes().all(|c| c == b' ' || c == b'\t' || c.is_ascii_graphic()) {
            return Err(bad("a character that is not printable ASCII, space or tab"));
        }
        let (head, tail) = line.split_once('|').ok_or_else(|| bad("no '|'"))?;
        if tail.contains('|') {
            return Err(bad("more than one '|'"));
        }
        let h: Vec<&str> = head.split_whitespace().collect();
        if h.len() != 5 {
            return Err(bad("expected: id n i budget masks"));
        }
        // STRICTER: no leading zeros, so no number is longer than its type allows (Python's int() refuses more than 4300 digits)
        let plain = |s: &str| !s.is_empty() && (s == "0" || !s.starts_with('0')) && s.bytes().all(|c| c.is_ascii_digit());
        if !h[..4].iter().all(|s| plain(s)) {
            return Err(bad("a number is not plain digits"));
        }
        let id: u64 = h[0].parse().map_err(|_| bad("bad id"))?;
        let n: usize = h[1].parse().map_err(|_| bad("bad n"))?;
        let i: u8 = h[2].parse().map_err(|_| bad("bad i"))?;
        let budget: u16 = h[3].parse().map_err(|_| bad("bad budget"))?;
        if n > MAXN {
            return Err(bad("more than 32 elements"));
        }
        let off = all_masks.len();
        for m in h[4].split(',') {
            if m.is_empty() || !m.bytes().all(|c| c.is_ascii_hexdigit()) {
                return Err(bad("a mask is not plain hexadecimal"));
            }
            let mask = Mask::from_str_radix(m, 16).map_err(|_| bad("bad mask"))?;
            if n < MAXN && mask >> n != 0 {
                return Err(bad("a mask has a bit at or above n"));
            }
            all_masks.push(mask);
        }
        // require(len(below) == n ...)        (from the Python's check; budget >= 0 holds by type)
        if all_masks.len() - off != n {
            return Err(bad("the number of masks is not n"));
        }
        let t: Vec<&str> = tail.split_whitespace().collect();
        let mv = if t == ["solved"] {
            None
        } else if t.len() == 4 && t.iter().all(|s| plain(s)) {
            Some((
                t[0].parse().map_err(|_| bad("bad element"))?,
                t[1].parse().map_err(|_| bad("bad element"))?,
                t[2].parse().map_err(|_| bad("bad child id"))?,
                t[3].parse().map_err(|_| bad("bad child id"))?,
            ))
        } else {
            return Err(bad("expected 'solved' or: u v child child"));
        };
        dense &= id == ln as u64;
        list.push(Node { id, n: n as u8, i, budget, off, mv });
    }
    let by_id = if dense {
        None
    } else {
        let mut m = HashMap::with_capacity(list.len());
        for (k, nd) in list.iter().enumerate() {
            if m.insert(nd.id, k).is_some() {
                return Err(format!("id {} appears twice", nd.id));
            }
        }
        Some(m)
    };
    Ok(Nodes { list, all_masks, by_id })
}

/// def check(positions, ident):      (n1, i1, b1, mv below are the Python's n, i, budget, move)
fn check(nodes: &Nodes, nd: &Node) -> Result<(), String> {
    let (n1, i1, b1, below, mv) = (nd.n as usize, nd.i as i64, nd.budget as i64, nodes.below(nd), nd.mv);
    // n, i, budget, below, move = positions[ident]
    // require(len(below) == n and budget >= 0 and closed(n, below), ...)
    if !closed(n1, below) {
        return Err("the masks are not a strict partial order".into());
    }
    // if move is None: require(n == 1 and i == 1, ...); return
    let Some((u, v, p, q)) = mv else {
        return if n1 == 1 && i1 == 1 { Ok(()) } else { Err("marked solved, but it is not one element with i = 1".into()) };
    };
    let (u, v) = (u as usize, v as usize);
    // u, v, id_if_u_larger, id_if_v_larger = move
    // require(0 <= u < n and 0 <= v < n and u != v, ...)
    // require(budget >= 1, ...)
    // require(not bit(below[u], v) and not bit(below[v], u), ...)
    if u >= n1 || v >= n1 {
        return Err("the comparison names an element that is not there".into());
    }
    if !(u != v && b1 >= 1 && !(bit(below[u], v) || bit(below[v], u))) {
        return Err("not a comparison of two different unordered elements with budget left".into());
    }
    // for larger, smaller, next_id in ((u, v, id_if_u_larger), (v, u, id_if_v_larger)):
    for (x, y, c) in [(u, v, p), (v, u, q)] {
        // require(next_id in positions, ...)
        // n2, i2, budget2, below2, _ = positions[next_id]; require(budget2 == budget - 1, ...)
        let ch = nodes.get(c).ok_or_else(|| format!("child {c} is not in the file"))?;
        let (n2, i2, b2, below2) = (ch.n as usize, ch.i as i64, ch.budget as i64, nodes.below(ch));
        if b2 != b1 - 1 {
            return Err(format!("child {c} does not have budget one less"));
        }
        // n1, i1, below1 = child(n, i, below, larger, smaller)
        // require((n1, i1) == (n2, i2) and iso(n1, below1, below2), ...)
        let Some((nc, ic, uc)) = child(n1, i1, below, x, y) else {
            return Err(format!("the answer leading to child {c} is contradictory"));
        };
        if !((nc, ic) == (n2, i2) && iso(nc, &uc[..nc], below2)) {
            return Err(format!("child {c} is not the position this answer leads to"));
        }
    }
    Ok(())
}

// def main(filename, n, i, budget):
fn run(path: &str, n: usize, i: usize, b: usize) -> Result<usize, String> {
    let nodes = read(path)?;
    // positions = read(filename)
    // require(0 in positions and positions[0][:4] == (n, i, budget, [0] * n), ...)
    let root = nodes.get(0).ok_or("no position with id 0")?;
    if !((root.n as usize, root.i as usize, root.budget as usize) == (n, i, b) && nodes.below(root).iter().all(|&m| m == 0)) {
        return Err("root is not the empty problem".into());
    }
    // for ident in positions: check(positions, ident)
    // REPRESENTATION: the entries are checked by several threads.  Each check reads N only, so
    // the order does not matter; the run fails if any entry fails.
    let threads = env::var("CHECK_STRATEGY_THREADS").ok().and_then(|t| t.parse().ok())
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, |p| p.get())).max(1);
    let (next, stop, first) = (AtomicUsize::new(0), AtomicBool::new(false), Mutex::new(None::<String>));
    const CHUNK: usize = 4096;
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let from = next.fetch_add(CHUNK, Ordering::Relaxed);
                if from >= nodes.list.len() || stop.load(Ordering::Relaxed) {
                    break;
                }
                for nd in &nodes.list[from..nodes.list.len().min(from + CHUNK)] {
                    if let Err(e) = check(&nodes, nd) {
                        stop.store(true, Ordering::Relaxed);
                        first.lock().unwrap().get_or_insert(format!("position {}: {e}", nd.id));
                        break;
                    }
                }
            });
        }
    });
    match first.into_inner().unwrap() {
        Some(e) => Err(e),
        None => Ok(nodes.list.len()),
    }
}

// try: main(sys.argv[1], *map(int, sys.argv[2:5]))
// except (Invalid, ValueError, IndexError) as fault: print(f"INVALID: {fault}"); sys.exit(1)
fn main() {
    let a: Vec<String> = env::args().collect();
    let num = |k: usize| a.get(k).filter(|x| x.len() <= 9 && x.bytes().all(|c| c.is_ascii_digit())).and_then(|x| x.parse::<usize>().ok());
    let (Some(path), Some(n), Some(i), Some(b)) = (a.get(1), num(2), num(3), num(4)) else {
        eprintln!("usage: check_strategy FILE n i budget");
        exit(2);
    };
    let name = path.rsplit('/').next().unwrap_or(path);
    match run(path, n, i, b) {
        // print(f"VALID: V_{i}({n}) <= {budget}   ({len(positions)} nodes, {name})")
        Ok(count) => println!("VALID: V_{i}({n}) <= {b}   ({count} nodes, {name})"),
        Err(e) => {
            println!("INVALID: V_{i}({n}) <= {b} not shown by {name}: {e}");
            exit(1);
        }
    }
}
