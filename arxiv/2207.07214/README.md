# More on Minors of Hermitian (Quasi-)Laplacian Matrix of the Second Kind for Mixed Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qi Xiong, Gui-Xian Tian, and Shu-Yu Cui, *More on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs* (`arXiv:2207.07214`, 2022-07-14), built on canonical `MixedGraph`, `SimpleGraph`, and `Matrix` structures from `Mathlib`, `TauCeti`, and `PaperLib`.

All declarations live strictly in `namespace Papers.arxiv_2207_07214`, compile with zero `sorry`, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every compiled example, lemma, theorem, and remark in the paper is formalized; five local statement discrepancies in the source text are repaired sharply in the main modules and refuted in their literal form by explicit finite connected counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *More on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs*
- **Author(s)**: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui
- **Copyright**: Copyright © 2022 Qi Xiong, Gui-Xian Tian, Shu-Yu Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07214 (`arXiv:2207.07214v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standing assumptions**: Section 1 (line 48) restricts attention throughout to finite simple connected graphs. Results that require connectedness (the line-391 singularity remarks `det_hermitianLapSecond_eq_zero_iff_forall_cycle_phi4` / `det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4` and Theorem 2.11 `isSP_iff_det_hermitianLapSecond_eq_zero`, as well as Theorem 3.7/3.8 trivial `0 = 0` behavior when disconnected) include explicit `(hconn : X.underlyingGraph.Connected)` hypotheses where needed; all other combinatorial and determinant formulas hold for arbitrary finite mixed graphs.
- **Repaired statement discrepancies**: Five local statement discrepancies in `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex` (head/tail labels in special-case `S`/`T`, shortest-path vs. walk-step distance counts, `E₁` vs. `E` in off-diagonal factorizations, and swapped `a`/`b` exponents and omitted `(-1)^(m - 1)` / `ε(Γ)` signs in Lemmas 3.3–3.4 and Theorems 3.5–3.6) are resolved via sharp repairs in the main theorems and accompanied by finite connected counterexamples in `ErrataIncidenceWalks.lean`, `ErrataMatchingsMinors.lean`, and `ErrataMatchingPerms.lean`; see [Formalization Notes](#formalization-notes).

## Module Map

Root import: `Papers/arxiv_2207_07214.lean`.

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §1 (lines 48–59): `ω₂`, `N(M_G)`, `L(M_G)`, `Q(M_G)` | `omega2`, `hermitianAdjSecond`, `hermitianLapSecond`, `hermitianQuasiLapSecond` |
| `Incidence.lean` | §2 (lines 168–206): `S(M_G)`, `T(M_G)`, `L = S Sᴴ`, `Q = T Tᴴ`, PSD | `DigonOrientation`, `IsIncidenceS`, `IsIncidenceT`, `incidenceS`, `incidenceT`, `isIncidenceS_mul_conjTranspose`, `isIncidenceT_mul_conjTranspose`, `posSemidef_hermitianLapSecond`, `posSemidef_hermitianQuasiLapSecond`, `isIncidenceS_col_gauge`, `isIncidenceT_col_gauge` |
| `Substructures.lean` | §2 (lines 208, 239, 300, 347, 393, 400): walk counts, `Φ₁–Φ₄`, `Ψ₁–Ψ₄`, `SI`/`SII`, `SP` | `walkForwardCount`, `walkBackwardCount`, `walkDigonCount`, `PhiClass`, `PsiClass`, `walkPhiClass`, `walkPsiClass`, `edgeSubgraph`, `compGraph`, `IsRootlessTreeComp`, `IsUnicyclicComp`, `IsSubstructureI`, `IsSubstructureII`, `countPhiComps`, `countPsiComps`, `IsSP` |
| `RootlessTrees.lean` | §2 (lines 208–237): rootless mixed trees, Lemmas 2.1–2.2 | `treePath`, `treeDepth`, `treeParent`, `treeParentEdgeEquiv`, `det_incidenceS_rootlessTree`, `norm_det_isIncidenceS_rootlessTree`, `det_incidenceT_rootlessTree`, `norm_det_isIncidenceT_rootlessTree` |
| `Cycles.lean` | §2 (lines 241–345): mixed cycles, Lemmas 2.3–2.4 | `det_cyclicBidiagonal`, `norm_det_isIncidenceS_cycle`, `norm_det_isIncidenceT_cycle` |
| `Unicyclic.lean` | §2 (lines 300, 359–371): unicyclic extensions | `norm_det_of_unique_nonzero_in_row`, `unicyclic_cycle_class_unique`, `norm_det_isIncidenceS_unicyclic`, `norm_det_isIncidenceT_unicyclic` |
| `ComponentBlocks.lean` | Block-partition determinant and component-card lemmas | `det_eq_zero_of_block_card_lt`, `det_eq_sign_mul_prod_blocks`, `norm_det_eq_prod_blocks`, `isSubstructureI_card_eq`, `isSubstructureII_card_eq` |
| `PrincipalMinors.lean` | §2 (lines 349–389): Lemmas 2.5–2.6, Theorems 2.7–2.8 | `norm_det_isIncidenceS_substructure`, `norm_det_isIncidenceT_substructure`, `substructureIFinset`, `substructureIIFinset`, `det_hermitianLapSecond_principalMinor`, `det_hermitianQuasiLapSecond_principalMinor` |
| `SingularityRemarks.lean` | §2 (line 391): singularity remarks | `exists_spanning_unicyclic_of_cycle`, `det_hermitianLapSecond_eq_zero_iff_forall_cycle_phi4`, `det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4` |
| `SPCharacterization.lean` | §2 (lines 402–467): Lemma 2.9, Theorems 2.10–2.11 | `walk_zmod6_eq_of_isSP`, `walk_sub_mod_six_eq_zero_of_isSP`, `isSP_iff_forall_cycle_phi4`, `hermitianLapSecond_mulVec_eq_zero_iff`, `isSP_iff_det_hermitianLapSecond_eq_zero` |
| `GeneralizedMatching.lean` | §3 (lines 471–480): Lemmas 3.1–3.2, matching sign `ε(Γ)` | `IsGeneralizedMatchingI`, `IsGeneralizedMatchingII`, `IsMatchingTreeComp`, `IsMatchingComponents`, `isGeneralizedMatchingI_iff_components`, `isGeneralizedMatchingII_iff_components`, `matchingVertexEquiv`, `matchingSign` |
| `TreeMatchingContrib.lean` | §3 (lines 481–503): Lemmas 3.3–3.4 (repaired) | `swapRootEquiv`, `det_mul_star_isIncidenceS_tree`, `det_mul_star_isIncidenceS_tree_simplified`, `det_mul_star_isIncidenceS_tree_general`, `det_mul_star_isIncidenceT_tree`, `det_mul_star_isIncidenceT_tree_general` |
| `NonPrincipalMinors.lean` | §3 (lines 507–521): Theorems 3.5–3.6 (repaired) | `matchingTreePath`, `matchingTreeArcDiff`, `matchingTreeDigonCount`, `matchingTreePathLength`, `matchingTreeComps`, `det_hermitianLapSecond_nonPrincipalMinor`, `det_hermitianLapSecond_nonPrincipalMinor_simplified`, `det_hermitianQuasiLapSecond_nonPrincipalMinor` |
| `MatrixTreeTheorems.lean` | §3 (lines 525–531): Matrix-Tree Theorems 3.7–3.8 | `cofactor_hermitianLapSecond_diag_eq_spanningTreeCount`, `norm_cofactor_hermitianLapSecond_eq_spanningTreeCount`, `norm_cofactor_hermitianLapSecond_eq`, `cofactor_hermitianQuasiLapSecond_diag_eq_spanningTreeCount`, `norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount`, `norm_cofactor_hermitianQuasiLapSecond_eq` |
| `Examples.lean` | §1 (lines 84–163, Figs. 1–2) & §3 (line 533), non-vacuity | `ex11G`, `ex11M'`, `ex11M''`, `norm_cofactor_ex11M'_eq_eight`, `ex11M''_cofactor_ne`, `ex12G`, `ex12M'`, `ex12M''`, `norm_cofactor_ex12M'_eq_four`, `ex12M''_cofactor_ne`, `nonvacuity_isSP_connected`, `nonvacuity_psi4_connected` |
| `ErrataIncidenceWalks.lean` | Errata 1–2 counterexamples | `arc2Graph`, `litIncidenceS`, `litIncidenceT`, `erratum1_*`, `spC5`, `spC5Walk`, `distArcCount`, `distStepCount`, `erratum2_*` |
| `ErrataMatchingsMinors.lean` | Errata 3–4 counterexamples | `dirP3`, `erratum3_submatrix_L_ne`, `erratum3_submatrix_Q_ne`, `digP3`, `erratum4_lemma33_*`, `erratum4_lemma34_*` |
| `ErrataMatchingPerms.lean` | Erratum 5 counterexamples | `litThm35Sum`, `litThm36Sum`, `erratum5_thm35_swap_ne`, `erratum5_thm36_swap_ne`, `digC4`, `erratum5_thm35_permSign_ne`, `erratum5_thm36_permSign_ne` |

## Reused Canonical Carriers

- `MixedGraph`, `MixedGraph.underlyingGraph`, `MixedGraph.hermitianAdjMatrix`, `MixedGraph.walkWeight`, `SimpleGraph.walkProd`, `SimpleGraph.exists_walkProd_potential_of_forall_isCycle` (`PaperLib.Combinatorics.MixedGraph.{Basic,HermitianSpectrum}`)
- `SimpleGraph.degMatrix`, `SimpleGraph.lapMatrix`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic` (`Mathlib.Combinatorics.SimpleGraph.{LapMatrix,Acyclic}`)
- `SimpleGraph.IsUnicyclic`, `SimpleGraph.IsPendant`, `SimpleGraph.deletePendants` (`PaperLib.Combinatorics.SimpleGraph.PendantPruning`)
- `SimpleGraph.SpanningTree`, `SimpleGraph.spanningTreeCount`, `SimpleGraph.adjugate_lapMatrix_eq_spanningTreeCount` (`PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff`)
- `Matrix.det_mul_eq_sum_orderEmb`, `Matrix.cofactor`, `Matrix.cofactor_eq_sign_mul_minor_det` (`PaperLib.LinearAlgebra.Matrix.{Adjugate,CofactorMinor}`)
- `Matrix.det_blockDiagonal'` (`TauCeti.LinearAlgebra.Matrix.Block`)

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2207_07214'`
- `lake exe axioms --module 'Papers.arxiv_2207_07214'`

## Formalization Notes

This document records the five statement discrepancies identified while formalizing Qi Xiong, Gui-Xian Tian, and Shu-Yu Cui, *More on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs* (`arXiv:2207.07214`, `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`).

Every discrepancy is minor and locally repairable; all downstream theorems are proved in full from the sharp repairs, and every literal statement discrepancy is accompanied by a finite, simple, connected counterexample satisfying all standing assumptions of Section 1 (line 48) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Erratum 1 — Swapped Head/Tail Labels in the Special-Case `S(M_G)` and `T(M_G)` Definitions

- **Source location**: `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex:181-184` and `201-202` (`arXiv:2207.07214`).
- **Discrepancy**: The special-case formulas assign `1` to the *head* `v_i` and `-(1 - √3 i)/2` (resp. `(1 - √3 i)/2`) to the *tail* `v_i` of a directed edge `v_j → v_i`. This swaps head and tail relative to the paper's general recurrences (lines `170-175` and `190-195`) — under which `s_{ie} = -((1 + √3 i)/2) s_{je}` when `v_i → v_j`, so setting `s_{ie} = 1` at the tail `v_i` yields `s_{je} = -(1 - √3 i)/2` at the head `v_j` — and causes `S S* ≠ L(M_G)` and `T T* ≠ Q(M_G)` (contradicting line `206` and Examples 1.1–1.2).
- **Repair**: `incidenceSEntry` / `incidenceS` and `incidenceTEntry` / `incidenceT` (`Papers/arxiv_2207_07214/Incidence.lean`) follow the general recurrences (lines `170-175` and `190-195`), placing `1` at the tail `u` and `-star omega2` (resp. `star omega2`) at the head `v` for each directed edge `u → v`. Theorems `isIncidenceS_mul_conjTranspose`, `isIncidenceT_mul_conjTranspose`, `incidenceS_mul_conjTranspose`, and `incidenceT_mul_conjTranspose` establish `S Sᴴ = L` and `T Tᴴ = Q`.
- **Counterexample (`ErrataIncidenceWalks.lean`)**: On the connected 2-vertex directed arc `arc2Graph` (`0 → 1`, proved connected in `arc2Graph_connected`):
  - `erratum1_litIncidenceS_not_isIncidenceS : ¬ IsIncidenceS arc2Graph litIncidenceS`
  - `erratum1_litIncidenceS_mul_conjTranspose_ne : litIncidenceS * litIncidenceSᴴ ≠ hermitianLapSecond arc2Graph`
  - `erratum1_litIncidenceT_not_isIncidenceT : ¬ IsIncidenceT arc2Graph litIncidenceT`
  - `erratum1_litIncidenceT_mul_conjTranspose_ne : litIncidenceT * litIncidenceTᴴ ≠ hermitianQuasiLapSecond arc2Graph`

---

### Erratum 2 — Shortest-Path Distance Forward/Backward Definition Fails Lemma 2.9 on Closed Walks

- **Source location**: `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex:400` vs. Lemma 2.9 (`lines 402-404`, `arXiv:2207.07214`).
- **Discrepancy**: Line `400` defines a directed edge `v_i → v_j` in a walk `W = v_1 v_2 ⋯ v_k` to be forward (resp. backward) when `d_{v_1 v_j} = d_{v_1 v_i} + 1` (resp. `- 1`) in the underlying graph of `W`. On closed walks (as needed in Theorem 2.10, line `442`), shortest-path distance from `v_1` can decrease or stay equal along a walk edge because of shortcuts through the return path, breaking Lemma 2.9 (`a - b ≡ 0 (mod 6)`).
- **Repair**: `walkForwardCount` and `walkBackwardCount` (`Papers/arxiv_2207_07214/Substructures.lean`) count forward and backward arcs according to walk traversal step orientation along `W` (matching the walk-difference argument used in the proof of Lemma 2.9 and Theorem 2.10), proved in `walk_sub_mod_six_eq_zero_of_isSP` (`SPCharacterization.lean`).
- **Counterexample (`ErrataIncidenceWalks.lean`)**: On the connected `SP` 5-cycle `spC5` (`0 ↔ 1 → 2 → 3 ← 4 ← 0`, `spC5_connected`, `spC5_isSP`) with closed walk `spC5Walk` (`0 → 1 → 2 → 3 → 4 → 0` connecting `0` to `0` in the same partition part), shortest-path distances from `0` in the underlying 5-cycle are `(0, 1, 2, 2, 1)`, whereas traversal step counts satisfy `a - b = 2 - 2 ≡ 0 (mod 6)` (`spC5Walk_walkSubModSix`):
  - `erratum2_litDist_ne_zero_mod_six` (`3 - 0 = 3 ≢ 0 mod 6` for endpoint-distance counts `distArcCount`)
  - `erratum2_stepDist_ne_zero_mod_six` (`1 - 2 = -1 ≢ 0 mod 6` for step-oriented distance counts `distStepCount`)

---

### Erratum 3 — Off-Diagonal Factorization Over Edge Subset `E₁` Rather Than Full Edge Set `E`

- **Source location**: `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex:471` and `473` (`arXiv:2207.07214`).
- **Discrepancy**: Section 3 states `L[V₁, V₂] = S[V₁, E₁] S[V₂, E₁]*` and `Q[V₁, V₂] = T[V₁, E₁] T[V₂, E₁]*` for an arbitrary substructure edge subset `E₁ ⊆ E` with `|V₁| = |V₂| = |E₁|`, rather than over the full edge set `E` (i.e., `L[V₁, V₂] = S[V₁, E] S[V₂, E]*` and `Q[V₁, V₂] = T[V₁, E] T[V₂, E]*`), which is the identity actually needed by Cauchy–Binet in Theorems 3.5–3.6.
- **Repair**: `NonPrincipalMinors.lean` expands `L[V₁, V₂] = (S * Sᴴ)[V₁, V₂]` and `Q[V₁, V₂] = (T * Tᴴ)[V₁, V₂]` over the full edge set `X.underlyingGraph.edgeFinset` via Cauchy–Binet (`det_submatrix_mul_conjTranspose_nonPrincipal`), summing over all edge subsets `E₁` of cardinality `|V₁|`.
- **Counterexample (`ErrataMatchingsMinors.lean`)**: On the connected directed 3-vertex path `dirP3` (`0 → 1 → 2`, `dirP3_connected`) with `V₁ = {0}`, `V₂ = {1}`, and `E₁ = {s(1, 2)}`:
  - `erratum3_submatrix_L_ne` (`S[V₁, E₁] * S[V₂, E₁]ᴴ = 0 ≠ -omega2 = L[V₁, V₂]`)
  - `erratum3_submatrix_Q_ne` (`T[V₁, E₁] * T[V₂, E₁]ᴴ = 0 ≠ omega2 = Q[V₁, V₂]`)

---

### Erratum 4 — Swapped `a`/`b` Exponent and Missing `(-1)^(m - 1)` Sign in Lemmas 3.3 and 3.4

- **Source location**: Lemmas 3.3 and 3.4, `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex:481-503` (`arXiv:2207.07214`).
- **Discrepancies**: Two independent sign/exponent issues appear in the statements of Lemmas 3.3 and 3.4:
  1. **Swapped `a`/`b` roles**: The statements define `a, b` as the counts of directed edges away from `V₁ \ V₂` and `V₂ \ V₁` respectively, but write `(-ω₂)^(b - a)` / `ω₂^(b - a)`, whereas lines `487-495` of the proof take `a₁, a` away from `v ∈ V₂ \ V₁` (root of `M_T \ {v}` for `S[V₁, E₁]`) and `b₁, b` away from `u ∈ V₁ \ V₂` (root of `M_T \ {u}` for `S[V₂, E₁]*`), swapping the roles relative to the statement and giving the true exponent `a - b` (with `a` away from `u ∈ V₁ \ V₂` along the `u`-to-`v` path, i.e., `walkForwardCount`).
  2. **Omitted cyclic row-alignment sign `(-1)^(m - 1)`**: When aligning rows `T \ {v}` against `T \ {u}` via the unique `u`-to-`v` path `u = x₀ - x₁ - ⋯ - x_m = v` of length `m = a + b + c`, substituting `u` for `v` along the parent edges of the path produces a cycle permutation of length `m` on the `m` path vertices `{x₁, …, x_m}` vs. `{x₀, …, x_{m-1}}`, contributing a factor `(-1)^(m - 1)`. Thus for `swapRootEquiv u v`:
     - **Repaired Lemma 3.3 (`det_mul_star_isIncidenceS_tree`)**:
       `(-1)^(m - 1) * (-1)^c * (-omega2)^(a - b)` (which simplifies algebraically to `-omega2^(a - b)` in `det_mul_star_isIncidenceS_tree_simplified` since `m = a + b + c`).
     - **Repaired Lemma 3.4 (`det_mul_star_isIncidenceT_tree`)**:
       `(-1)^(m - 1) * omega2^(a - b)`.
     - General arbitrary-bijection forms (`det_mul_star_isIncidenceS_tree_general`, `det_mul_star_isIncidenceT_tree_general`, `TreeMatchingContrib.lean`) additionally record the relative row-permutation sign `Equiv.Perm.sign σ`.
- **Counterexamples (`ErrataMatchingsMinors.lean`)**:
  - **Swapped `a`/`b` (`dirP3`, `0 → 1 → 2`, `m = 2`, `a = 2`, `b = 0`, `c = 0`)**:
    - `erratum4_lemma33_swap_ne`: paired `S` minor product is `-omega2 ^ 2`, whereas `(-omega2) ^ (b - a) * (-1) ^ c = omega2 ^ (-2)`.
    - `erratum4_lemma34_swap_ne`: paired `T` minor product is `-omega2 ^ 2`, whereas `omega2 ^ (b - a) = omega2 ^ (-2)`.
  - **Missing `(-1)^(m - 1)` sign (`digP3`, pure-digon tree `0 ↔ 1 ↔ 2`, `digP3_connected`, `a = b = 0`, `c = m = 2`)**:
    - `erratum4_lemma33_sign_ne`: paired `S` minor product is `-1`, whereas `(-omega2) ^ (b - a) * (-1) ^ c = 1`.
    - `erratum4_lemma34_sign_ne`: paired `T` minor product is `-1`, whereas `omega2 ^ (b - a) = 1`.

---

### Erratum 5 — Swapped Exponent, Missing `(-1)^(m - 1)`, and Omitted Matching Permutation Sign `ε(Γ)` in Theorems 3.5 and 3.6

- **Source location**: Theorems 3.5 and 3.6, `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex:507-521` (`arXiv:2207.07214`).
- **Discrepancies**:
  1. Theorems 3.5 and 3.6 inherit Erratum 4's swapped `b - a` exponent and missing `(-1)^(m - 1)` factor from Lemmas 3.3 and 3.4.
  2. Each summand in the Cauchy–Binet expansion of `det L[V₁, V₂]` and `det Q[V₁, V₂]` (for fixed vertex orderings `e₁ : α ≃ V₁` and `e₂ : α ≃ V₂`) also carries the relative matching permutation sign `ε(Γ) = matchingSign X V₁ V₂ E₁ hM e₁ e₂` comparing `e₁` to `e₂` via the canonical component-preserving vertex bijection `matchingVertexEquiv` (which swaps `u_T ∈ V₁ \ V₂` with `v_T ∈ V₂ \ V₁` on each matching tree `T` and acts as the identity on `V₁ ∩ V₂`). Even when `a = b = 0` and `m = 1` on every matching tree, two matchings with opposite permutation signs cancel (`det = 0`) rather than summing positively.
- **Repair**: `det_hermitianLapSecond_nonPrincipalMinor` (and simplified form `det_hermitianLapSecond_nonPrincipalMinor_simplified`) and `det_hermitianQuasiLapSecond_nonPrincipalMinor` (`NonPrincipalMinors.lean`) include `matchingSign`, `(-1)^(m - 1)`, and `a - b` in every summand, and Theorem 3.7/3.8 (`MatrixTreeTheorems.lean`) follow intact because for `V₁ = V \ {u}`, `V₂ = V \ {v}` all summands share a constant phase/sign of modulus `1`.
- **Counterexamples (`ErrataMatchingPerms.lean`)**: Against literal right-hand sides `litThm35Sum` and `litThm36Sum`, quantified over *all* vertex orderings `e₁ : Fin 2 ≃ V₁` and `e₂ : Fin 2 ≃ V₂`:
  - **Swapped `b - a` and missing `(-1)^(m - 1)` on `dirP3` (`0 → 1 → 2`, `V₁ = {0, 1}`, `V₂ = {1, 2}`)**:
    - `erratum5_thm35_swap_ne`: `det L[V₁, V₂] = ± omega2 ^ 2 ≠ omega2 ^ (-2) = litThm35Sum dirP3 V₁ V₂`.
    - `erratum5_thm36_swap_ne`: `det Q[V₁, V₂] = ± omega2 ^ 2 ≠ omega2 ^ (-2) = litThm36Sum dirP3 V₁ V₂`.
  - **Omitted matching permutation sign `ε(Γ)` on pure-digon 4-cycle `digC4` (`0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`, `digC4_connected`, `V₁ = {0, 2}`, `V₂ = {1, 3}`, where `a = b = 0` and every matching tree has `m = 1`)**:
    - `erratum5_thm35_permSign_ne`: `det L[V₁, V₂] = 0 ≠ 2 = litThm35Sum digC4 V₁ V₂`.
    - `erratum5_thm36_permSign_ne`: `det Q[V₁, V₂] = 0 ≠ 2 = litThm36Sum digC4 V₁ V₂`.

---

### Formalization Notes (Standing Connectedness Hypothesis)

- Section 1 (line 48) assumes throughout the paper that all graphs considered are simple, finite, and connected. The Lean formalization preserves this standing hypothesis explicitly in `det_hermitianLapSecond_eq_zero_iff_forall_cycle_phi4`, `det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4` (`SingularityRemarks.lean`, line 391), and `isSP_iff_det_hermitianLapSecond_eq_zero` (`SPCharacterization.lean`, Theorem 2.11, line 446), where disconnected graphs with a tree component can have singular `L(M_G)` without all cycles being in `Φ₄` / `Ψ₄`. Theorems 3.7 and 3.8 remain valid even without explicit `Connected` hypotheses since both cofactor moduli and `spanningTreeCount` vanish on disconnected graphs.
