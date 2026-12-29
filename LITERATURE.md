# The question and its context

## Which sets may be chosen?

[Alameda, Kritschgau, Warnberg and Young, Problem 5.1, p. 20](https://arxiv.org/pdf/2008.06552#page=20) ask whether every graph has **some** minimum ℓ-leaky forcing set containing **some** minimum ordinary zero forcing set. Both sets may be chosen. The two examples just before the problem prescribe one of the minima. Each example still admits a compatible pair if both choices are free.

For example, number the vertices of their 4-by-5 grid by rows from 0 through 19. The first column {0, 5, 10, 15} is an ordinary minimum that cannot extend to a one-leak minimum. But {0, 1, 2, 7} can, by adding 4. The supplementary grid check in [simulate.py](simulate.py) verifies the minimum sizes and both claims. For their second graph the authors give a compatible pair just after Figure 9.

The [definition on p. 2](https://arxiv.org/pdf/2008.06552#page=2) fixes the initial blue set before the adversary picks the leak vertices. Leaks can receive forces. Only their ability to force is lost. We use this vertex rule throughout. For fixed ℓ, the counterexample must defeat every pair of minima on a single graph. The graph may depend on ℓ. The cases ℓ = 0 and ℓ = |V| on any given graph are trivial. Page and problem numbers here refer to the preprint of [*On leaky forcing and resilience*](https://doi.org/10.1016/j.dam.2021.09.005).

## Closest follow-up

Herrman repeats the inclusion question as [Question 1.3 in the journal article](https://www.sciencedirect.com/science/article/abs/pii/S1572528622000494). The [preprint, §§4–5](https://arxiv.org/pdf/2202.12671#page=5) states inclusion for trees, complete bipartite graphs and wheels (Corollaries 4.1, 4.2 and 4.5) and leaves the general case for future work. Our argument does not use the formula for wheels in Proposition 4.4. The published and preprint titles differ.

The one-leak example also prevents a chain of nested minima beginning at level zero and reaching level one, as in [preprint Question 5.5](https://arxiv.org/pdf/2202.12671#page=7). For Question 5.4 it rules out requiring inclusion for **all** pairs of levels. The weaker interpretation asking for **some** pair survives. On any nonempty graph, if ℓ = |V| is allowed, take k = ℓ and the full vertex set at level ℓ. These two question numbers refer only to the preprint.

## Methods used in the note

- The fort criterion is prior work. See [Dillman and Kenter, Proposition 2.7](https://arxiv.org/pdf/1910.00168#page=4), and [Bjorkman et al., Proposition 2.5](https://arxiv.org/pdf/2508.02564#page=3), which cites the published treatment by Alameda, Dillman and Kenter. Section 1 proves the criterion briefly in the vertex-leak convention.
- The clique calculation in Section 3 specializes [Wang, *Modular Compression of Leaky Forts and Leaky Forcing Polynomials*, §5, Eq. (10)](https://www.researchgate.net/publication/405317381_Modular_Compression_of_Leaky_Forts_and_Leaky_Forcing_Polynomials) (May 2026 preprint). With at most one white vertex per class, a class of size ℓ − 1 contributes ℓ − 2 extra witnesses if its closed neighborhood in the base graph meets the chosen labels exactly once. The note derives the formula and checks the specific base graph, four enlarged classes and obstruction lists needed for noncontainment.
- Wang counts successful sets by size. The polynomial in Section 5 of this note counts **minimum ordinary starts** by the **least size of a robust superset**. Each start contributes once even when it has several optimal extensions.

## Scope of the search

The review on 2026-12-29 used public web and arXiv searches combining the article titles, problem numbers and author names with “leaky forcing”, “leaky zero forcing”, “robust zero forcing”, “minimum zero forcing set”, “contains”, “nested”, “counterexample”, “augmentation”, “leaky forts” and “true twins”. The search included work from 2025–26.

Other material screened includes work on [generalized leaks](https://arxiv.org/abs/2009.07073), [products](https://arxiv.org/abs/2411.03178), [fault tolerance](https://arxiv.org/abs/2508.02564), [diamond rectangles](https://arxiv.org/abs/2509.21529v3), [common-clique unions](https://www.researchgate.net/publication/405320126_Leaky_Forts_and_l-Leaky_Forcing_in_Common_t-Clique_Unions_of_Complete_Graphs) and the [ILAS 2026 programme](https://indico.math.vt.edu/event/2/timetable/?view=standard).

No general answer surfaced in the passages reviewed. The search did not cover all citation indexes or paywalled full texts, or test every published example for an implicit counterexample. Priority remains unverified.
