# Minimum leaky forcing sets need not contain minimum zero forcing sets

**dIHlHIb** · [Markdown](note.md) · [Six-page PDF](note.pdf)

**Question.** A blue vertex turns its only white neighbor blue. A leak can receive a force but cannot send one. Can a smallest seed set that colors the whole graph despite ℓ leaks always contain a smallest ordinary seed set?

**No.** One 11-vertex graph has 16 ordinary minimum triples. Its unique one-leak minimum, **{2, 6, 8, 9}**, contains none. For each ℓ ≥ 2 there is a connected counterexample on 4ℓ + 1 vertices.

**Why it matters.** In [§4](note.md#4-retaining-the-initial-set-on-a-path-of-hubs), each of t hubs on a path is adjacent to every vertex of its own copy of the 11-vertex graph. For t ≥ 2, the one-leak minimum is 4t + 2. If a prescribed ordinary minimum must be retained, the least total ranges from 5t to 6t + 1, depending on that minimum.

## Replay

In the unpacked, writable directory, with Python 3.10+, Lean 4.19.0 and Typst 0.15.1 on PATH, run

```sh
python3 check.py
```

Expect **PASS** within a minute. No downloads. You can also set `LEAN` and `TYPST` to executable paths. The command checks hashes, enumerations, 48,128 plays, certificates and path examples, then rebuilds the PDF, SVG and Lean proofs.

Alameda et al. posed [Problem 5.1](https://arxiv.org/pdf/2008.06552#page=20). Herrman proved [special cases](LITERATURE.md). Lean covers the 11-vertex graph. The families have written proofs. Theorem 4 also uses local enumeration. No priority or smallest-order claim is made.

AI assisted the research, writing, proofs and code. **No human review.** [Changes](CHANGES.md) · [MIT for code and Lean proofs, CC BY 4.0 for text and figures](LICENSE.md)
