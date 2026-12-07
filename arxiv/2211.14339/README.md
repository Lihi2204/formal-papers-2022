# Incidence-Free Sets and Edge Domination in Incidence Graphs (`arXiv:2211.14339v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Incidence-free sets and edge domination in incidence graphs* by Sam Spiro,
Sam Adriaensen, and Sam Mattheus (`arXiv:2211.14339v1`).

## Source & Attribution

- **Title**: *Incidence-free sets and edge domination in incidence graphs*
- **Author(s)**: Sam Spiro, Sam Adriaensen, Sam Mattheus
- **Copyright**: Copyright © 2022 Sam Spiro, Sam Adriaensen, Sam Mattheus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14339 (`arXiv:2211.14339`, formalized version `arXiv:2211.14339v1`); DOI: https://doi.org/10.1002/jcd.21925; *Journal of Combinatorial Designs* (Wiley Mathematics)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and formalizable
mathematical remark in Sections 1–6 of `main.tex`
(`arXiv:2211.14339v1`) is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all paper declarations isolated inside
`namespace Papers.arxiv_2211_14339` and exported via `Papers/arxiv_2211_14339.lean`. No external
megatheorem axioms or conditional conjecture hypotheses are used. Section 7
consists solely of open research problems and contains no theorem
statements. Four minor source statement refinements, together with compiling counterexamples
and sharp repaired theorems (plus all downstream results), are documented below under
`## Formalization Notes`.

## Formalization Notes

Four minor statement discrepancies in `arXiv:2211.14339v1` were identified during formalization.
Each is accompanied by a compiling Lean 4 counterexample on canonical carriers satisfying all
standing hypotheses, together with the sharp repaired statement and all downstream dependents proved
under standard Lean axioms:

1. **Nonemptiness condition in the equality case of Lemma 3.2** —
   `main.tex:260-265` (`arXiv:2211.14339v1`):
   - *Source statement*: For any subset `S` of points in an incidence structure of type
     `(v, b, k, r, λ)`, at least `r^2 |S| / (r + (|S| - 1)λ)` blocks intersect `S`, and equality
     holds in designs if and only if `S` is a maximal arc of order `1 + ((|S| - 1)/r)λ`.
   - *Note*: Definition 3.1 (`main.tex:242-246`) requires a maximal
     arc to be a nonempty set of points (`S.Nonempty`). When `S = ∅` in an incomplete design
     (`r > λ`), `0` blocks intersect `S` and `r^2 * 0 / (r - λ) = 0`, so equality holds even
     though `∅` is not a maximal arc of any order.
   - *Counterexample*: `Papers.arxiv_2211_14339.lemBlocksThroughPoints_equality_false_at_empty`
     (`Papers/arxiv_2211_14339/GeneralBounds.lean`), instantiated on the cyclic Fano plane
     `(ZMod 7, Configuration.FanoCyclicLine)` (`(v, k, λ) = (7, 3, 1)`).
   - *Repaired theorem and dependents*:
     `Papers.arxiv_2211_14339.card_blocksIntersecting_eq_iff_isMaximalArc`
     (`Papers/arxiv_2211_14339/GeneralBounds.lean`), proved for every `S.Nonempty`, together with
     all downstream design and maximal-arc characterization theorems
     (`Papers.arxiv_2211_14339.card_le_of_isIncidenceFree_design`,
     `Papers.arxiv_2211_14339.card_eq_iff_of_isIncidenceFree_design`,
     `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_design`,
     `Papers.arxiv_2211_14339.edgeDominationNumber_eq_iff_of_design`).

2. **Nonemptiness condition in the Kővári–Sós–Turán incidence bound (Lemma 5.3)** —
   `main.tex:557-562` (`arXiv:2211.14339v1`):
   - *Source statement*: For any `S ⊆ P` and `T ⊆ L`, states
     `e(S, T) ≤ √λ (|S| - 1) √|T| + |T|`.
   - *Note*: With real subtraction `(|S| : ℝ) - 1`, at `S = ∅` the RHS becomes `-√(λ|T|) + |T|`,
     which is strictly negative whenever `1 ≤ |T| < λ`, while `e(∅, T) = 0`. Both
     `card_edges_between_le_kst` and `card_le_card_neighborBlocks_of_kst` (Lemma 5.4, which
     divides by `|S|`) therefore require `S.Nonempty`.
   - *Counterexample*: `Papers.arxiv_2211_14339.card_edges_between_le_kst_false_at_empty`
     (`Papers/arxiv_2211_14339/SymmetricMatching.lean`), instantiated on the complement of the
     cyclic Fano plane `(ZMod 7, Configuration.FanoComplLine)` (`(v, k, λ) = (7, 4, 2)`) with
     `S = ∅` and `T = {⟨0⟩}` (`0 > 1 - √2`).
   - *Repaired theorem and dependents*:
     `Papers.arxiv_2211_14339.card_edges_between_le_kst`
     (`Papers/arxiv_2211_14339/SymmetricMatching.lean`), proved for all nonempty `S` with real
     subtraction `(|S| : ℝ) - 1`, together with all downstream Section 5 Hall/matching theorems
     (`Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_kst`,
     `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_large`,
     `Papers.arxiv_2211_14339.card_le_card_neighborBlocks_of_medium`,
     `Papers.arxiv_2211_14339.exists_perfect_matching_compl_of_symmetric_design`,
     `Papers.arxiv_2211_14339.edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree`).

3. **Linear term in the even-square projective plane formula (Corollary 6.3)** —
   `main.tex:717-720` (`arXiv:2211.14339v1`):
   - *Source statement*: For `D = PG(2, q)` with `q = 2^(2h)`, states
     `γ_e(D) = q^2 - q√q + √q + 1`.
   - *Note*: Substituting `k = q + 1` and `λ = 1` into the symmetric-design lower bound
     `(q + 1)(q + 1 - √q)` of Corollary 3.5(2) (attained with
     equality via Denniston maximal arcs of order `√q = 2^h`; cf. Remark 3.6(2) at
     `main.tex:385`, which gives `n^2 - n√n + 2n - √n + 1`)
     gives `q^2 - q√q + 2q - √q + 1`, exceeding `q^2 - q√q + √q + 1` by `2(q - √q) > 0` for
     all `h ≥ 1` (in particular, for `h = 1`, `γ_e(PG(2, 4)) = 15 ≠ 11`).
   - *Counterexamples*: `Papers.arxiv_2211_14339.projPlane_even_square_source_formula_ne` (for
     every finite field of order `2^(2h)` with `h ≥ 1`) and
     `Papers.arxiv_2211_14339.projPlane_galoisField_two_two_source_formula_ne` (concrete
     evaluation on `GaloisField 2 2`, where `edgeDominationNumber = 15 ≠ 11`) in
     `Papers/arxiv_2211_14339/ProjectiveSpace.lean`.
   - *Repaired theorems*: `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_even_square_nat`
     and `Papers.arxiv_2211_14339.edgeDominationNumber_projPlane_even_square` in
     `Papers/arxiv_2211_14339/ProjectiveSpace.lean`.

4. **Missing exponent on `λ₂` in Remark 6.14 following Proposition 6.13** —
   `main.tex:1021-1023` (`arXiv:2211.14339v1`):
   - *Source statement*: For the incidence matrix `N` of a symmetric incidence structure of type
     `(v, k, λ)` and second-largest adjacency eigenvalue `λ₂` of `I(D)`, writes
     `vk = Tr(NN^t) ≤ k^2 + (v - 1)λ₂` and deduces `λ₂ = Ω(√k)`.
   - *Note*: The eigenvalues of `NN^t` are the squares of the nonnegative adjacency eigenvalues of
     `I(D)`, namely `k^2` and `v - 1` eigenvalues bounded by `λ₂^2`, yielding
     `vk = Tr(NN^t) ≤ k^2 + (v - 1)λ₂^2` (and hence `λ₂ = Ω(√k)`). The un-squared inequality
     fails whenever `λ₂ < k(v - k)/(v - 1)`, for instance on the cyclic Fano plane `PG(2, 2)`
     (`(v, k, λ) = (7, 3, 1)`), where `λ₂ = √2` and `21 > 9 + 6√2`.
   - *Counterexample*: `Papers.arxiv_2211_14339.sis_trace_le_secondEigenvalue_linear_false_fano` in
     `Papers/arxiv_2211_14339/SemiBiplanes.lean`, evaluated on
     `(ZMod 7, Configuration.FanoCyclicLine)`.
   - *Repaired theorem and remark witness*:
     `Papers.arxiv_2211_14339.sis_trace_le_secondEigenvalue_sq` and
     `Papers.arxiv_2211_14339.secondEigenvalue_leviGraph_disjointUnion_fanoCyclic` in
     `Papers/arxiv_2211_14339/SemiBiplanes.lean`.

## Shared Mathematical Foundations

General paper-independent combinatorial and spectral prerequisites are developed in `PaperLib`:

- `PaperLib.Combinatorics.Configuration.IncidenceStructure`: incidence structures of type
  `(v, b, k, r, λ)`, symmetric incidence structures, incidence-free and equinumerous incidence-free
  pairs, maximal `n`-arcs and dual arcs, and polarity graphs and polarity cocliques on canonical
  `Configuration` carriers `(P, L)` with `[Membership P L]`.
- `PaperLib.Combinatorics.Domination.EdgeDomination`: edge dominating sets, edge domination
  numbers on `SimpleGraph`, the Yannakakis–Gavril maximal-matching characterization, biregular
  matching covers, and Ehrenborg's unbiased marriage theorem.
- `PaperLib.Combinatorics.SpectralGraph.BipartiteMixing`: block bipartite characteristic
  polynomials, biadjacency singular-value spectra, ordered adjacency eigenvalue bounds, and
  Haemers' bipartite expander mixing lemma (`SimpleGraph.bipartite_expander_mixing`).

## Section-to-Module Mapping

| Paper section | Module | Main formalized results |
| :--- | :--- | :--- |
| Sec. 2 & Sec. 3 (Def. 3.1, Lemmas 3.2–3.3) | `GeneralBounds.lean` | Lemma 2.1 (`exists_isIncidenceFree_of_edgeDominationNumber`), Lemma 2.2 (`exists_matching_covering_left_of_biregular`), Lemma 2.3 (`edgeDominationNumber_le_card_points`, `edgeDominationNumber_eq_card_points_iff`), Lemma 3.2 (`card_blocksIntersecting_ge_of_isIncidenceType`, `card_blocksIntersecting_eq_iff_isMaximalArc`, `lemBlocksThroughPoints_equality_false_at_empty`), Lemma 3.3 (`card_blocksIntersecting_ge_linear_of_isIncidenceType`, `card_blocksIntersecting_eq_linear_iff_no_three_collinear`) |
| Sec. 3 (Prop. 3.4, Cor. 3.5, Rmk. 3.6) | `DesignBounds.lean` | Proposition 3.4 (`card_le_of_isIncidenceFree_design`, `card_eq_iff_of_isIncidenceFree_design`, `card_le_of_isIncidenceFree_symmetric_design`, `card_eq_iff_of_isIncidenceFree_symmetric_design`), Corollary 3.5 (`edgeDominationNumber_ge_of_design`, `edgeDominationNumber_eq_iff_of_design`, `edgeDominationNumber_ge_of_symmetric_design`, `edgeDominationNumber_eq_iff_of_symmetric_design`), Remark 3.6 (`edgeDominationNumber_ge_sub_of_symmetric_design`, `edgeDominationNumber_ge_of_projective_plane`) |
| Sec. 4 | `Probabilistic.lean` | Proposition 4.1 (`exists_equinumerous_incidenceFree_of_le_div_log`), Lemma 4.3 (`isEquinumerousIncidenceFree_of_polarity_coclique`) |
| Sec. 1 & Sec. 5 | `SymmetricMatching.lean` | Lemma 5.2 (`unbiased_marriage_theorem`), Lemma 5.3 (`card_edges_between_le_kst`, `card_edges_between_le_kst_false_at_empty`), Lemma 5.4 (`card_le_card_neighborBlocks_of_kst`), Corollary 5.5 (`card_le_card_neighborBlocks_of_large`), Corollary 5.6 (`card_le_card_neighborBlocks_of_medium`), Lemma 5.7 (`card_neighborBlocks_ge_of_small`), Proposition 5.1 (`exists_perfect_matching_compl_of_symmetric_design`), Theorem 1.2 (`edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree`), Theorem 5.8 (`edgeDominationNumber_le_card_sub_of_sis`) |
| Sec. 6.1 (setup & `q = 2^(2h)`) | `ProjectiveSpace.lean` | `ProjPoint`, `ProjSubspace` on `Projectivization`, `isBlockDesign_projSubspace`, `projPolarity`, `isPolarity_projPolarity`, exact even-square plane evaluation `edgeDominationNumber_projPlane_even_square` and counterexamples `projPlane_even_square_source_formula_ne`, `projPlane_galoisField_two_two_source_formula_ne` |
| Sec. 6.1 (`PG(2, q)` polarities) | `ProjectivePolarity.lean` | Theorem 6.1 (`polarityCocliqueConst`, `exists_polarityCoclique_projPlane`), Corollary 6.2 (`edgeDominationNumber_projPlane_bounds`, `edgeDominationNumber_projPlane_zmod101_witness`) |
| Sec. 6.1 (`PG(n, q)` subspaces) | `ProjectiveDesigns.lean` | Theorem 6.4 (`exists_equinumerous_incidenceFree_hyperplane`), point-hyperplane bounds (`edgeDominationNumber_projHyperplane_ge`, `edgeDominationNumber_projHyperplane_bounds`, `edgeDominationNumber_projHyperplane_bounds_all`, `edgeDominationNumber_projHyperplane_asymptotic_field`, `edgeDominationNumber_projHyperplane_asymptotic_dim`), exact point-`k`-space formula (`edgeDominationNumber_projSubspace_eq`) |
| Sec. 6.2.1 | `HadamardDesigns.lean` | `IsNormalizedHadamard`, `isBlockDesign_hadamardBlock`, `edgeDominationNumber_ge_of_hadamard_design`, `edgeDominationNumber_ge_of_hadamard_design_zmod5_witness`, Paley Hadamard design `HD(q)` (`isBlockDesign_paleyDesign`, `isPolarityCoclique_paleyPolarity_iff`, `exists_isEdgeDominatingSet_paleyDesign_of_isClique`, `edgeDominationNumber_paleyDesign_bounds_of_sq`, `edgeDominationNumber_paleyDesign_theta_sqrt`) |
| Sec. 6.2.2 | `MenonDesigns.lean` | `IsRegularHadamard`, `isBlockDesign_menonPosBlock`, `isBlockDesign_menonNegBlock`, `edgeDominationNumber_ge_of_menonNeg_design`, `edgeDominationNumber_ge_of_menonPos_design`, `IsBushTypeHadamard`, `edgeDominationNumber_menonNeg_of_isBushTypeHadamard`, `isBlockDesign_and_edgeDominationNumber_menonNeg_of_isBushTypeHadamard`, infinite Walsh family `bushWalshHadamard` |
| Sec. 6.3 & Sec. 6.3.1 | `SemiBiplanes.lean` | `IsSemiBiplane`, `collinearityGraph`, `IsDivisibleSemiBiplane`, Lemma 6.12 (`bipartite_expander_mixing_recall`, `leviGraph_expander_mixing`, recalling `SimpleGraph.bipartite_expander_mixing`), Proposition 6.13 (`edgeDominationNumber_ge_of_sis_secondEigenvalue`), `sis_trace_le_secondEigenvalue_sq`, `sis_trace_le_secondEigenvalue_linear_false_fano`, `secondEigenvalue_leviGraph_disjointUnion_fanoCyclic`, Lemma 6.15 (`roots_charpoly_adjMatrix_leviGraph_of_isDivisibleSemiBiplane`), Corollary 6.17 (`edgeDominationNumber_ge_of_isDivisibleSemiBiplane`) |
| Sec. 6.3.2 (setup & Case 1) | `SemiBiplanesPG.lean`, `SemiBiplanesPGElation.lean` | `ProjPlaneInvolution`, `InvolutionOrbitPoint`, `InvolutionOrbitLine`, `elationInvolution`, `elationSBP_iso`, `isDivisibleSemiBiplane_elationInvolution`, `edgeDominationNumber_elationInvolution_bounds`, `edgeDominationNumber_elationInvolution_bounds_isSquare`, `edgeDominationNumber_elationInvolution_bounds_galoisField_witness` |
| Sec. 6.3.2 (Case 2) | `SemiBiplanesPGHomology.lean` | `homologyInvolution`, `homologySBP_iso`, `isDivisibleSemiBiplane_homologyInvolution`, `edgeDominationNumber_homologyInvolution_bounds`, `edgeDominationNumber_homologyInvolution_bounds_galoisField_witness` |
| Sec. 6.3.2 (Case 3) | `SemiBiplanesPGBaer.lean` | `baerInvolution`, `isDivisibleSemiBiplane_baerInvolution`, `edgeDominationNumber_baerInvolution_bounds`, `edgeDominationNumber_baerInvolution_bounds_galoisField_witness` |
| Sec. 6.3.3 | `SemiBiplanesAG.lean`, `SemiBiplanesAGCounterexample.lean` | `EvenWeightPoint`, `OddWeightPoint`, `IsAffinePlaneFree`, `isSemiBiplane_ag`, `roots_charpoly_adjMatrix_leviGraph_ag`, `edgeDominationNumber_ge_of_agSemiBiplane`, Remark 6.24 (`isSemiBiplane_ag_weightOneSet`, `exists_equinumerous_counterexample_no_compl_matching`) |
