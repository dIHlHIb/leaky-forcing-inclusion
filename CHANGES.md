# Changes and verification notes

Section numbers refer to the [note](note.md).

## Mathematical and evidentiary issues

1. **A prescribed minimum can cost more (§§4–5).** Theorems 3 and 4 distinguish the best choice of an ordinary minimum from a prescribed one. The best choice requires 2t − 1 additions. Seeding {0, 5, 10} in every copy and retaining the first hub requires 3t additions. The local table and the polynomial give the intervening costs. The two-site check simulates all seven-seed starts that survive local projection, then minimizes over active robust supersets at each endpoint.
2. **The two-site boundary matters (§§4–5).** Both hubs have degree 12 when t = 2. The maximum is 13 for t ≥ 3. The two minima can be nested at t = 2. The path family defeats inclusion starting at t = 3. The replay checks the degrees and all 896 minimum starts at t = 2.
3. **Scope of the computations (§§4–6).** The arguments for all t use local restriction, endpoint activation, counting and explicit constructions. The replay enumerates all seed masks on G and H and compares each of the 48,128 individual plays against the fort criterion for that exact leak placement. For t = 2 through 6 it tests one arrangement per frontier point and the costly prescribed start.
4. **Which minima are quantified (§1).** Both can be chosen in Problem 5.1. Added a worked 4-by-5 grid check to [the literature review](LITERATURE.md) to show how a particular start can fail while another works.
5. **The intersection table gives sufficient witnesses (§2).** Clarified that each cell selects missed forts. For instance, `725` misses F, J, L, N, O and S. The disjoint pair J and L suffices. The nineteen forts and fourteen intersections are unchanged.
6. **Attribution (§3).** Added Wang’s preprint, equation (10), which already gives the general clique boundary formula. Retained the direct derivation, the particular construction and the proof of noncontainment. Updated the grid-subgraph reference to the diamond-rectangle terminology in version 3. The literature review paraphrases the original question and separates the two counting polynomials. No priority claim is made.
7. **Lean obstruction (§2).** The comment on `Block` describes the exact condition used in the proof. A nonleaking external source cannot have exactly one neighbor in the fort. Having no neighbor in it is allowed.

## Reproduction and presentation

- Run `python3 check.py` to check the release manifest, drawing inputs, neighborhood masks, local cost rows and the three local counts underlying the polynomial. The replay rejects disabled assertions and runs both supporting scripts, including a check of all 8,192 masks on the three-leak expansion.
- `Forcing.lean` defines the forcing rules and proves the general lemmas for the calculation on G. `Certificates.lean` validates 15 ordinary obstructions, the 19 one-leak certificates in §2 and the forcing sequences. `Counterexample.lean` checks coverage of all 2,048 starts and proves the minimum-set characterizations and noncontainment. Section 6 counts all inclusion-minimal forts, including those redundant for proving the minima. The replay checks the axiom reports, including `propext` and `Quot.sound` for the final theorem.
- Added a complete Markdown edition with a text alternative to the graphs. The PDF and SVG are regenerated from the same Typst drawings using the embedded fonts and no date stamp. The replay compares the rebuilt files byte for byte.
- The [licences](LICENSE.md) distinguish Lean proofs from written proofs. The PDF uses the same subscripts as the Markdown edition in Theorem 2 and its boundary calculation. Git checkout preserves the line endings used by the SHA-256 manifest.
