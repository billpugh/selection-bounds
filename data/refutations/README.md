# Checked refutations: V_3(23) > 29, V_4(19) > 27, V_4(23) > 32, V_5(18) > 28, V_4(28) > 38, V_5(22) > 33, V_5(21) > 32

`exhaustive-search refute` writes the positions it refuted to a file. `verifiers/check_refutation.cpp`,
which shares no code with it, verifies the file. The first four were accepted on 2026-12-23, V_4(28) > 38 and V_5(22) > 33 on 2026-12-27, V_5(21) > 32 on 2026-12-28.

| claim | positions | pairs dead by the bound | pairs leading to a listed position | file |
|---|---|---|---|---|
| V_3(23) > 29 | 6,737 | 1,090,118 | 175,621 | 6.6 MB; `data/refutations/r-23-3-29.txt.gz` |
| V_4(19) > 27 | 197,760 | 23,437,006 | 2,392,853 | 90 MB, not stored |
| V_4(23) > 32 | 2,518,574 | 440,910,076 | 32,865,025 | 1.4 GB, not stored |
| V_5(18) > 28 | 22,558,558 | 2,439,855,203 | 183,572,789 | 7.6 GB, not stored |
| V_4(28) > 38 | 15,967,530 | 4,399,536,924 | 306,517,172 | 14.7 GB, not stored |
| V_5(22) > 33 | 56,439,869 | 9,736,041,378 | 624,849,735 | 28.3 GB, not stored |
| V_5(21) > 32 | 157,888,237 | 24,187,950,201 | 1,476,231,277 | 67.0 GB, not stored |

`manifest.json` in this folder gives, for each file, the command that writes it, its size and
SHA-256, and the time and memory that the search and the check used.

SHA-256 of the uncompressed files:

    d7d98a7c24ebfd452fc6c9091a24f0f95fbe9dcbd2363cf1e33aaa451399075f  r-23-3-29.txt
    6c18c417c4ba63688c6dc49bb721c555e08c9580af07d9fe4841a021e9d89df8  r-19-4-27.txt
    396826e0c6122c6300f2280182f783b0ae9ce17abc200c972a325cf8e5aadf32  r-23-4-32.txt
    0094bcfc5f0cdf9b1d8aaab7bebf0c1705b025e1a1a4ad224ae67e76466e31b1  r-18-5-28.txt
    a2b8b9c5a4282650dec92d0e82982f0e681c34e00c9bcc3bcbe28f905a4dd3de  r-28-4-38.txt
    11e2e54f6776ee7a67fa6d87c15236aa32987cb57bc51adda21f98f9197209d2  r-22-5-33.txt
    d15e900fa452ac9a94f65793925421dc303aeb78d595c6ec4551fa4503cbc282  r-21-5-32.txt

V_4(23) ran on an AWS m8g.8xlarge (`refute_23_4_32.log`): 11 minutes to search and write, then 3.6
minutes to check with 18 threads. V_5(18) ran on the same machine (`refute_18_5_28.log`): 53 minutes
to search and write, 18 minutes to check (321 CPU-minutes); an earlier run of the same search
(24,207,668 positions, 25 minutes) gave the same answer. The other two ran on the laptop.

**V_4(28) > 38 (2026-12-27).** First a plain search: `exhaustive-search solve 28 4 38 255 43200 file 255` (feature
`w64`, `EXHAUSTIVE_CAP=400000000`, no pairing rule) on an AWS r8g core: no strategy, 17,922,403
positions, 3,703 s. Width 255 means every comparison at every position.
The same search restricted to strategies that pair first visits 2,563,677 positions and agrees.
Then `exhaustive-search refute 28 4 38` (it now accepts n ≤ 30, the checker's limit) on the same machine
(`refute_28_4_38.log`): 2 h 16 min to search and write, 11.6 GB; then 2 h 49 min to check with
8 threads (22.5 CPU-hours, 19.7 GB). The checker accepted the file.

**V_5(22) > 33 (2026-12-27).** First a plain search: `exhaustive-search solve 22 5 33 255 43200 file 255` (feature
`w64`, `EXHAUSTIVE_CAP=400000000`, no pairing rule) on an AWS r8g core: no strategy, 62,935,459
positions, 8,107 s. Under the pairing rule: 12,640,666 positions, same answer. Then
`exhaustive-search refute 22 5 33` on the same machine (`refute_22_5_33.log`): 4 h 39 min to search and
write, 36.8 GB; then 3 h 16 min to check with 16 threads (51.9 CPU-hours, 45.2 GB). The checker
accepted the file.

**V_5(21) > 32 (2026-12-27, checked 2026-12-28).** First a plain search: `exhaustive-search solve 21 5 32 255 43200 file 255` (feature
`w64`, `EXHAUSTIVE_CAP=500000000`, no pairing rule) on an AWS r8g core: no strategy, 172,857,609
positions, 17,027 s. Under the pairing rule: 17,190,014 positions, same answer. Then
`exhaustive-search refute 21 5 32` on the same machine (`refute_21_5_32.log`): 9 h 54 min to search and
write, 100.4 GB; then 3 h 48 min to check with 24 threads (88.6 CPU-hours, 114.9 GB). The checker
accepted the file. It is the largest so far.

**What a checked refutation still relies on:** the Φ*/KEY theorem (Cremer's Lean proof, whose
statements we read but did not build), elimination (the removal of decided elements, proved in the
paper), the fact that comparing an already ordered pair cannot help (Cremer's Lean `pruning`), and
the checker. It does not rely on the search, its bound code or its canonical form.

To rebuild one, from `exhaustive-search`:

    cargo build --release && ./target/release/exhaustive-search refute 23 4 32 3000 r.txt
    c++ -O2 -std=c++20 -pthread ../verifiers/check_refutation.cpp -o ckr && ./ckr r.txt 23 4 32 8

## A second program for V_5(18) > 28 and V_4(19) > 27

Cremer's df-pn solver v1.0.0, run by us in an offline container on 2026-12-23, also answers
`DISPROVED` for V_5(18) ≤ 28 (18,458 s, 73,982,159 expansions) and for V_5(19) ≤ 29 (10,365 s).
The first and last lines of its logs are in `dfpn_18_5_28.log` and `dfpn_19_5_29.log`. On 2026-12-22 the
same solver answered `DISPROVED` for V_4(19) ≤ 27, in 313 s and, with a second search order, in
332 s; that was the first evidence for V_4(19) ≥ 28. It shares no
code with `exhaustive-search` or `check_refutation.cpp`; it relies on the same bound theorem.

## Rechecks with the present verifier (29 and 30 December 2026)

The verifier was rewritten for readability on 28 December. Each of the five large files was
then regenerated on one AWS machine (32 cores, 247 GB) with the present search program, its
SHA-256 compared with the recorded one, and the file run through the present verifier on 6
threads. All five hashes match and all five are VALID. Times are h:mm:ss; memory is the peak
of the verifier.

| Claim | File | Search | Check | Verifier memory |
|---|---:|---:|---:|---:|
| V_4(23) > 32 | 1.4 GB | 0:11:43 | 0:11:05 | 2.2 GB |
| V_5(18) > 28 | 7.6 GB | 0:56:08 | 0:54:20 | 13.9 GB |
| V_4(28) > 38 | 14.7 GB | 2:11:18 | 3:45:06 | 19.7 GB |
| V_5(22) > 33 | 28.3 GB | 4:39:07 | 8:42:56 | 45.2 GB |
| V_5(21) > 32 | 67.0 GB | 9:53:47 | 14:52:54 | 114.9 GB |

The two small files, V_3(23) > 29 and V_4(19) > 27, are checked by `replicate.py quick` on every run.
