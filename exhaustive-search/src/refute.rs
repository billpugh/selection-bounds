//! Write a finished refutation as a file that check_refutation.cpp can verify on its own.
//! Line: "n i b below0,below1,.. | u v child perm | ..."  (line number = node id, below = hex mask of smaller elements).
//! Meaning: (P,i) needs more than b comparisons. An entry covers the pair {u,v}: the outcome u>v leads,
//! after elimination, to node `child` (budget b-1); perm[k] is the element of `child`, as a letter, matching
//! the k-th kept element. Pairs without an entry have an outcome that the Phi*/KEY bound already kills.
//! With EXHAUSTIVE_PAIR=1 the file is a refutation only if the weaker pairing rule is true; check_refutation.cpp reads it with `pairing`.
use crate::{bound::*, poset::*, search::S}; use std::collections::HashMap; use std::io::Write;
pub fn write(s: &S, root: &P, b: u8, f: &mut dyn Write) -> (usize, usize) {
    let mut id: HashMap<(u128, u8), usize> = HashMap::new(); let mut st = vec![(*root, b, root.canon_order())]; id.insert((root.canon(), b), 0);
    let (mut k, mut entries) = (0, 0);
    while k < st.len() { let (p, b) = (st[k].0, st[k].1); let masks: Vec<String> = (0..p.n).map(|x| format!("{:x}", p.below[x])).collect();
        write!(f, "{} {} {} {}", p.n, p.i, b, masks.join(",")).unwrap();
        if b > 0 { let r = all_children(&p, true);
            // under the weaker pairing rule (EXHAUSTIVE_PAIR=1) a node with three or more fresh elements lists one pair of them only
            let free: Vec<usize> = if s.pair { (0..p.n).filter(|&x| p.below[x] | p.above[x] == 0).collect() } else { vec![] }; let forced = free.len() >= 3;
            for x in 0..p.n { for y in x + 1..p.n { if (forced && (x, y) != (free[0], free[1])) || p.cmp(x, y) || r.child(x, y).lb() >= b as u32 || r.child(y, x).lb() >= b as u32 { continue }
                let (u, v, q, h) = [(x, y), (y, x)].iter().map(|&(u, v)| { let q = p.with(u, v).reduce().0; (u, v, q, q.canon()) })
                    .find(|t| s.fail.get(&(t.3, b - 1)) == Some(&255)).expect("pair without a refuted outcome");
                let o = q.canon_order(); let l = st.len();
                let c = *id.entry((h, b - 1)).or_insert_with(|| { st.push((q, b - 1, o.clone())); l });
                let mut perm = vec![0u8; q.n]; for (a, z) in o.iter().zip(&st[c].2) { perm[*a] = b'a' + *z as u8; }
                write!(f, " | {} {} {} {}", u, v, c, String::from_utf8(perm).unwrap()).unwrap(); entries += 1; } } }
        writeln!(f).unwrap(); k += 1; }
    (k, entries) }
