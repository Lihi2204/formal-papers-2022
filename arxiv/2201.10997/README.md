# Linear Branching Programs and Directional Affine Extractors (`arXiv:2201.10997v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard,
*"Linear Branching Programs and Directional Affine Extractors"* (`arXiv:2201.10997v1`, CCC 2022).

## Source & Attribution

- **Title**: *Linear Branching Programs and Directional Affine Extractors*
- **Author(s)**: Svyatoslav Gryaznov, Pavel Pudlák, Navid Talebanfard
- **Copyright**: Copyright © 2022 Svyatoslav Gryaznov, Pavel Pudlák, Navid Talebanfard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10997 (`arXiv:2201.10997v1`); DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4; Published (cs.CC, DOI 10.4230/LIPIcs.CCC.2022.4)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Result Mapping

All declarations live in `namespace Papers.arxiv_2201_10997` across the leaf modules in
`Papers/arxiv_2201_10997/`.

| Paper Result | Section | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Trace duality for linear forms over `GF(2^n)` (Proposition 4) | §2.1 | `traceDualEquiv`, `exists_eq_trace_mul` | `AffineExtractor.lean` |
| Trace representation of linear Boolean functions (Proposition 5) | §2.1 | `exists_eq_trace_mul_comp` | `AffineExtractor.lean` |
| Read-once linear branching programs (weakly & strongly read-once), `pre`, `post`, canonical shifts (Definitions 1–3) | §1.2, §2 | `LinearBP`, `LinearBP.IsWeaklyReadOnce`, `LinearBP.IsStronglyReadOnce`, `LinearBP.IsStronglyReadOnce.exists_canonicalShift` | `LinearBP.lean` |
| `d`-mixed and `d`-affine mixed Boolean functions; shift characterization (Definitions 6 & 9, Lemma 8) | §3 | `IsMixed`, `isMixed_iff_exists_shift`, `IsAffineMixed`, `IsAffineMixed.isMixed` | `LinearBP.lean` |
| Worst-case lower bound for standard read-once BPs (Theorem 7) | §3 | `IsMixed.le_size_standardBP` | `LinearBP.lean` |
| Worst-case lower bound for strongly read-once linear BPs (Theorem 10) | §3 | `IsAffineMixed.le_size_stronglyReadOnce`, `IsAffineMixed.le_size_stronglyReadOnce_fin` | `LinearBP.lean` |
| Bent functions as affine extractors (Lemma 12) | §2.2, §4 | `IsBent`, `sum_fourierCoeff_sq`, `IsBent.isAffineExtractor` | `AffineExtractor.lean` |
| Quadratic trace affine extractor (Lemma 13) | §4 | `traceQuad`, `traceQuad_isBent`, `traceQuad_isAffineExtractor` | `AffineExtractor.lean` |
| Explicit directional affine extractor (Theorem 14) | §4 | `traceTriple`, `traceTriple_isDirectionalAffineExtractor`, `traceTripleFin` | `AffineExtractor.lean` |
| Directional affine dispersers are affine mixed & explicit worst-case lower bound | §4 → §3 | `IsDirectionalAffineDisperser.isAffineMixed`, `traceTriple_isAffineMixed`, `traceTripleFin_worstCase_size_le` | `AverageCase.lean` |
| Full read-once linear BPs, antichains, and multipath completion (Lemma 15) | §5 | `LinearBP.IsFull`, `LinearBP.IsAntichain`, `LinearBP.toFull`, `LinearBP.toFull_eval`, `LinearBP.toFull_isWeaklyReadOnce`, `LinearBP.toFull_isFull`, `LinearBP.toFull_isEffectivelyStronglyReadOnce`, `LinearBP.toFull_card_le`, `LinearBP.toFull_card_le_three_mul`, `LinearBP.toFull_antichain_card_le` | `FullBP.lean` |
| Uniform leaf depth extension to depth `m` | §5 | `LinearBP.extendToDepth`, `LinearBP.extendToDepth_eval`, `LinearBP.extendToDepth_isFull`, `LinearBP.extendToDepth_depthLayer_card_le` | `DepthExtension.lean` |
| Nodewise wrong-input bound (Claim 17) | §5 | `wrongInputs_node_lower_bound` | `AverageCase.lean` |
| Average-case lower bound for strongly read-once linear BPs (Theorem 16) | §5 | `IsDirectionalAffineExtractor.avgCase_lower_bound`, `IsDirectionalAffineExtractor.avgCase_lower_bound_fin` | `AverageCase.lean` |
| Explicit average-case lower bound for `traceTripleFin` (Corollary 18) | §5 | `traceTripleFin_avgCase_lower_bound`, `traceTripleFin_avgCase_lower_bound_half`, `traceTripleFin_avgCase_nonvacuous` | `AverageCase.lean` |
| Equivalence between regular `Res(⊕)` refutations and weakly read-once linear BPs (Theorem 19) | §6 | `ResLinRefutation`, `ResLinRefutation.IsRegular`, `ResLinRefutation.toLinearBP`, `LinearBP.toRegularResLin`, `LinearBP.toRegularResLin_isRegular`, `LinearBP.toRegularResLin_card_le`, `LinearBP.toRegularResLin_card_le_ten_mul`, `resLin_correspondence_nonvacuous`, `resLin_dag_reuse_nonvacuous` | `ResLin.lean` |

## Formalization Notes

During formalization, subtle details in the intermediate constructions of Sections 5 and 6 required careful treatment; all main theorems (Theorem 7, Theorem 10, Theorem 14, Theorem 16, and Theorem 19) hold unconditionally with full mathematical fidelity under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Lemma 15 (`mixedness.tex:485-497`, `n = 0` boundary and ignored multipath queries in `post`)**:
   - *Boundary `n = 0`*: In the proof of Lemma 15 (`mixedness.tex:494`), the inequality `s + 2 * n * s ≤ 3 * n * s` holds for all `n ≥ 1`, while for `n = 0` we have `3 * 0 * s = 0` whereas every linear branching program has at least one vertex (`source`). We prove `toFull_card_le` (`≤ s + 2 * n * s`) unconditionally, `toFull_card_le_three_mul` (`≤ 3 * n * s`) under `1 ≤ finrank E`, and record the `n = 0` counterexample in `exists_stronglyReadOnce_n0_no_size_le_three_mul_zero` (`FullBPNotes.lean`).
   - *Multipath queries and strong read-onceness*: Replacing an edge `u → w` by a dummy multipath (`mixedness.tex:462-483`, whose `0`- and `1`-children coincide at every internal node) whose queries complete `pre(u) ⊔ span {q_u}` to `pre(w)` can interact with `pre(v)` at ancestors `v` of `u` if those dummy multipath queries are counted in `post(v)`. In `exists_stronglyReadOnce_no_literal_edgeMultipath` (`FullBPNotes.lean`), we exhibit a 15-vertex strongly read-once linear branching program on `(Fin 8 → ZMod 2)` in which no query `r ∈ pre(12)` completing the edge `10 → 12` satisfies `pre(v) ⊓ (post(v) ⊔ span {r}) = ⊥` simultaneously for both ancestors `v = 4` and `v = 7`. Because dummy multipath nodes ignore their query outcome (`zero = one`), excluding them from `post(v)` yields `LinearBP.effectivePost` and `LinearBP.IsEffectivelyStronglyReadOnce`: every strongly read-once linear BP is effectively strongly read-once, both `toFull` and `extendToDepth` preserve `IsEffectivelyStronglyReadOnce`, and effective canonical shifts leave `evalFrom` invariant. Consequently, `IsDirectionalAffineExtractor.avgCase_lower_bound` (Theorem 16, `mixedness.tex:501-503`) is proved unconditionally for literally `IsStronglyReadOnce` linear branching programs.

2. **Theorem 19 (`mixedness.tex:623-665`, unordered clause resolution and projection onto `pre(v)`)**:
   - *Order-independent `Res(⊕)` clauses*: In `ResLinRefutation.valid` (`ResLin.lean`), axiom and linear resolution steps check literal membership (`∀ lit, ... ↔ ...`) rather than ordered list equality, so a multi-literal DAG clause can be reused directly across resolution steps on distinct literals without inserting `.weaken` reordering vertices (`resLin_dag_reuse_nonvacuous`).
   - *Projection onto `pre(v)` in Part 2 (`mixedness.tex:627, 643-663`)*: In the bottom-up conversion from a weakly read-once linear BP solving the falsified-clause search problem of an unsatisfiable linear CNF `F` to a regular `Res(⊕)` refutation, the clause `C_v` assigned to vertex `v` satisfies `rowSpace(C_v) ≤ pre(v)` (as noted by the leaf clauses `C_l`, whose row spaces need only be contained in `pre(l)`). At an internal vertex `v` querying `q` with children `u₀, u₁`, checking only `¬C_{u_b} ⊭ (q = b)` can leave a literal of the form `q + r` (with `r ∈ pre(v)`) inside `C_{u_b}`, which would still violate `rowSpace(C_v) ≤ pre(v)`. We resolve this uniformly via `projectClause` (`ResLin.lean`), which replaces each literal `(ℓ, a)` with `ℓ ∉ pre(v)` by `(ℓ + q, a + b)` (guaranteed to lie in `pre(v)` since `pre(u_b) = pre(v) ⊔ span {q}` in characteristic 2). This yields valid weakenings `C_{u_b} ⊨ (q = b + 1) ∨ D_b` with `rowSpace(D_b) ≤ pre(v)` and a single resolution step on `q` producing `C_v := D₀ ++ D₁` with `rowSpace(C_v) ≤ pre(v)` in at most `10 * n * s` proof-DAG vertices (`toRegularResLin_card_le_ten_mul`, for `1 ≤ n`; unconditionally `3 * (s + 2 * n * s) + 1` in `toRegularResLin_card_le`), uniformly for arbitrary unsatisfiable linear CNFs (including standard CNFs).
