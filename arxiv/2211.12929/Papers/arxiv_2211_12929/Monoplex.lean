module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?",
   arXiv:2211.12929, https://arxiv.org/abs/2211.12929, DOI: https://doi.org/10.1063/5.0156226.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?"
("Parametric control of PageRank centrality rankings: a geometrical approach"),
arXiv:2211.12929 (v2), https://arxiv.org/abs/2211.12929, DOI: 10.1063/5.0156226,
Chaos 33, 083152 (2023). Original paper copyright (c) 2022 Gonzalo Contreras-Aso,
Regino Criado, Miguel Romance, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12929.Preliminaries
import Mathlib.Tactic.Linarith

/-!
# Standard (Monoplex) PageRank Vector and Constraints on the Personalization Vector

Formalization of Section 3 (opening definitions, remarks, Figure 1) and Section 3.1
("Constraints on the personalization vector") of G. Contreras-Aso, R. Criado, and M. Romance,
*Can the PageRank centrality be manipulated to obtain any desired ranking?* (`arXiv:2211.12929v2`).

We formalize:
1. **Google Matrix, Dangling-Node Adjustment, and the PageRank Vector**:
   - The Google matrix `googleMatrix` ($\mathcal{G} = \alpha P + (1 - \alpha) e v^T$), its strict
     positivity for $v \in \mathbb{R}^n_+$, and row-stochasticity.
   - The rank-1 dangling-node adjustment `danglingAdjustedMatrix` ($P + d u^T$) and its
     row-stochasticity.
   - The PageRank vector predicate `IsPageRankVec`, Boldi's resolvent identity
     $\pi^T(I_n - \alpha P) = (1 - \alpha) v^T$ (`vecMul_googleMatrix_eq_iff_of_sum_eq_one`),
     the explicit PageRank formula `pageRankVec`, existence and uniqueness of the PageRank vector
     in the open probability simplex $\Delta_n$, and weight-invariance of PageRank on directed
     cycles $C_n$ and $C_6$.
2. **Constraints on the Personalization Vector**:
   - The inverse personalization-vector formula `personalizationVec`
     ($v^T = \frac{1}{1 - \alpha} \pi_0^T (I_n - \alpha P)$) and its two-sided inversion with
     `pageRankVec`.
   - Necessary and sufficient characterization of achievable PageRank vectors $\pi_0 \in \Delta_n$
     by $\langle \pi_0, e_j \rangle > \alpha \pi_0^T P e_j$
     (`exists_isPosProbVec_pageRankVec_eq_iff` and
     `exists_isPosProbVec_pageRankVec_eq_iff_dotProduct_single`).
   - Impossibility of canonical basis PageRank vectors $e_i$
     (`not_exists_isPosProbVec_pageRankVec_eq_single` and
     `not_exists_isProbVec_pageRankVec_eq_single_of_diag_eq_zero`).
   - Sufficient damping-factor bounds $\alpha \le \min_j (\pi_0)_j$ on loopless networks and
     $\alpha < \min_j (\pi_0)_j$ on general row-stochastic matrices
     (`exists_isPosProbVec_pageRankVec_eq_of_le_min_of_diag_eq_zero`,
     `exists_isPosProbVec_pageRankVec_eq_of_lt_min`).

## Main declarations

- `Papers.arxiv_2211_12929.googleMatrix`, `Papers.arxiv_2211_12929.googleMatrix_pos`,
  `Papers.arxiv_2211_12929.googleMatrix_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.danglingAdjustedMatrix`,
  `Papers.arxiv_2211_12929.danglingAdjustedMatrix_mem_rowStochastic`.
- `Papers.arxiv_2211_12929.IsPageRankVec`,
  `Papers.arxiv_2211_12929.vecMul_googleMatrix_eq_iff_of_sum_eq_one`,
  `Papers.arxiv_2211_12929.pageRankVec`, `Papers.arxiv_2211_12929.isPosProbVec_pageRankVec`,
  `Papers.arxiv_2211_12929.isPageRankVec_pageRankVec`,
  `Papers.arxiv_2211_12929.isPageRankVec_iff_eq_pageRankVec`,
  `Papers.arxiv_2211_12929.existsUnique_isPageRankVec`,
  `Papers.arxiv_2211_12929.pageRankVec_rowNormalizedAdj_directedCycleAdj_eq_of_pos`,
  `Papers.arxiv_2211_12929.pageRankVec_rowNormalizedAdj_directedCycleAdj_six_eq_of_pos`.
- `Papers.arxiv_2211_12929.personalizationVec`,
  `Papers.arxiv_2211_12929.sum_personalizationVec_eq_one`,
  `Papers.arxiv_2211_12929.pageRankVec_personalizationVec`,
  `Papers.arxiv_2211_12929.personalizationVec_pageRankVec`,
  `Papers.arxiv_2211_12929.isPosProbVec_personalizationVec_iff`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_pageRankVec_eq_iff`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_pageRankVec_eq_iff_dotProduct_single`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_isPageRankVec_iff`,
  `Papers.arxiv_2211_12929.not_exists_isPosProbVec_pageRankVec_eq_single`,
  `Papers.arxiv_2211_12929.not_exists_isProbVec_pageRankVec_eq_single_of_diag_eq_zero`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_pageRankVec_eq_of_le_min_of_diag_eq_zero`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_pageRankVec_eq_of_lt_min`.

## Source correspondence

- `main.tex` and
  `monoplex.tex`:
  - Definition 3.1 (`\label{eq-PageRank}`, lines 4–11), Remark 3.2 (lines 13–15), and Remark 3.3
    (lines 17–19): `googleMatrix`, `googleMatrix_pos`, `googleMatrix_mem_rowStochastic`,
    `danglingAdjustedMatrix`, `danglingAdjustedMatrix_mem_rowStochastic`, `IsPageRankVec`,
    `pageRankVec`, `existsUnique_isPageRankVec`.
  - Figure 1 (`\label{fig:ring-graph}`, lines 35–43):
    `pageRankVec_rowNormalizedAdj_directedCycleAdj_eq_of_pos`,
    `pageRankVec_rowNormalizedAdj_directedCycleAdj_six_eq_of_pos`.
  - Equation III.2 (`\label{eq-boldi}`, lines 53–56) and Equation III.3
    (`\label{eq-personalization}`, lines 58–61): `vecMul_googleMatrix_eq_iff_of_sum_eq_one`,
    `personalizationVec`, `pageRankVec_personalizationVec`, `personalizationVec_pageRankVec`.
  - Theorem 3.6 (`\label{prop-existencev}`, lines 73–91):
    `exists_isPosProbVec_pageRankVec_eq_iff`,
    `exists_isPosProbVec_pageRankVec_eq_iff_dotProduct_single`,
    `exists_isPosProbVec_isPageRankVec_iff`.
  - Corollary 3.7 (lines 95–105): `not_exists_isPosProbVec_pageRankVec_eq_single`,
    `not_exists_isProbVec_pageRankVec_eq_single_of_diag_eq_zero`.
  - Corollary 3.8 (`\label{cor-minalpha}`, lines 107–120):
    `vecMul_apply_le_one_of_mem_rowStochastic`, `vecMul_apply_lt_one_of_diag_eq_zero`,
    `exists_isPosProbVec_pageRankVec_eq_of_le_min_of_diag_eq_zero`,
    `exists_isPosProbVec_pageRankVec_eq_of_lt_min`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_12929

open Matrix

@[expose] public section

/-! ### 1. Google Matrix, Dangling-Node Adjustment, and the PageRank Vector -/

section GoogleMatrix

variable {V : Type*}

/-- The Google matrix $\mathcal{G} = \alpha P + (1 - \alpha) e v^T$ associated with a transition
matrix `P`, damping factor `α`, and personalization vector `v`. -/
def googleMatrix (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) : Matrix V V ℝ :=
  α • P + (1 - α) • vecMulVec (1 : V → ℝ) v

/-- Definitional formula for `googleMatrix`. -/
theorem googleMatrix_def (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) :
    googleMatrix P α v = α • P + (1 - α) • vecMulVec (1 : V → ℝ) v :=
  rfl

@[simp, grind =]
theorem googleMatrix_apply (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) (i j : V) :
    googleMatrix P α v i j = α * P i j + (1 - α) * v j := by
  simp [googleMatrix_def]

/-- Rank-1 dangling-node correction $P + d u^T$ replacing zero rows of dangling nodes by an
imposed outgoing distribution `u`. -/
def danglingAdjustedMatrix (P : Matrix V V ℝ) (d u : V → ℝ) : Matrix V V ℝ :=
  P + vecMulVec d u

/-- Definitional formula for `danglingAdjustedMatrix`. -/
theorem danglingAdjustedMatrix_def (P : Matrix V V ℝ) (d u : V → ℝ) :
    danglingAdjustedMatrix P d u = P + vecMulVec d u :=
  rfl

@[simp, grind =]
theorem danglingAdjustedMatrix_apply (P : Matrix V V ℝ) (d u : V → ℝ) (i j : V) :
    danglingAdjustedMatrix P d u i j = P i j + d i * u j := by
  simp [danglingAdjustedMatrix_def, vecMulVec_apply]

variable [Fintype V] [DecidableEq V]

/-- For a row-stochastic matrix `P`, damping factor $\alpha \in (0, 1)$, and strictly positive
personalization vector $v \in \mathbb{R}^n_+$, every entry of the Google matrix
$\mathcal{G} = \alpha P + (1 - \alpha) e v^T$ is strictly positive. -/
theorem googleMatrix_pos {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) {v : V → ℝ} (hv : IsPosVec v) (i j : V) :
    0 < googleMatrix P α v i j := by
  rw [googleMatrix_apply]
  have h1 : 0 ≤ α * P i j := mul_nonneg hα_pos.le (nonneg_of_mem_rowStochastic hP)
  have h2 : 0 < (1 - α) * v j := mul_pos (by linarith) (isPosVec_iff.mp hv j)
  linarith

/-- For a row-stochastic matrix `P`, damping factor $\alpha \in [0, 1]$, and probability vector
`v`, the Google matrix $\mathcal{G} = \alpha P + (1 - \alpha) e v^T$ is row-stochastic. -/
theorem googleMatrix_mem_rowStochastic {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_le : α ≤ 1) {v : V → ℝ} (hv : IsProbVec v) :
    googleMatrix P α v ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [googleMatrix_apply]
    exact add_nonneg (mul_nonneg hα_nn (nonneg_of_mem_rowStochastic hP))
      (mul_nonneg (by linarith) (hv.nonneg j))
  · simp only [googleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_row_of_mem_rowStochastic hP, hv.sum_eq_one, mul_one, add_sub_cancel]

/-- If `P` and `d` are entrywise nonnegative, `u` is a probability vector, and the dangling
indicator `d` satisfies $\sum_j P_{ij} + d_i = 1$ for every node `i`, then the adjusted
transition matrix $P + d u^T$ is row-stochastic. -/
theorem danglingAdjustedMatrix_mem_rowStochastic {P : Matrix V V ℝ} {d u : V → ℝ}
    (hP_nn : ∀ i j, 0 ≤ P i j) (hd_nn : ∀ i, 0 ≤ d i) (hu : IsProbVec u)
    (hrow : ∀ i, (∑ j, P i j) + d i = 1) :
    danglingAdjustedMatrix P d u ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [danglingAdjustedMatrix_apply]
    exact add_nonneg (hP_nn i j) (mul_nonneg (hd_nn i) (hu.nonneg j))
  · simp only [danglingAdjustedMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu.sum_eq_one, mul_one, hrow]

end GoogleMatrix

section PageRankVec

variable {V : Type*} [Fintype V]

/-- A vector $\pi \in \mathbb{R}^V$ is a PageRank vector for transition matrix `P`, damping factor
`α`, and personalization vector `v` if $\pi \in \Delta_n$ is a strictly positive probability
vector satisfying the stationary equation $\pi^T = \pi^T (\alpha P + (1 - \alpha) e v^T)$. -/
def IsPageRankVec (P : Matrix V V ℝ) (α : ℝ) (v π : V → ℝ) : Prop :=
  IsPosProbVec π ∧ π ᵥ* googleMatrix P α v = π

/-- Definitional unfolding of `IsPageRankVec`. -/
theorem isPageRankVec_def (P : Matrix V V ℝ) (α : ℝ) (v π : V → ℝ) :
    IsPageRankVec P α v π ↔ IsPosProbVec π ∧ π ᵥ* googleMatrix P α v = π :=
  Iff.rfl

@[simp, grind =]
theorem isPageRankVec_iff {P : Matrix V V ℝ} {α : ℝ} {v π : V → ℝ} :
    IsPageRankVec P α v π ↔ IsPosProbVec π ∧ π ᵥ* googleMatrix P α v = π :=
  Iff.rfl

variable [DecidableEq V]

/-- For any vector $\pi$ whose coordinates sum to $1$, the Google-matrix fixed-point equation
$\pi^T (\alpha P + (1 - \alpha) e v^T) = \pi^T$ is equivalent to Boldi's linear system
$\pi^T (I_n - \alpha P) = (1 - \alpha) v^T$. -/
theorem vecMul_googleMatrix_eq_iff_of_sum_eq_one {P : Matrix V V ℝ} {α : ℝ} {v π : V → ℝ}
    (hsum : ∑ i, π i = 1) :
    π ᵥ* googleMatrix P α v = π ↔ π ᵥ* ((1 : Matrix V V ℝ) - α • P) = (1 - α) • v := by
  have hG : π ᵥ* googleMatrix P α v = α • (π ᵥ* P) + (1 - α) • v := by
    ext j
    simp only [vecMul, dotProduct, googleMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hexp :
        (∑ i : V, π i * (α * P i j + (1 - α) * v j)) =
          α * (∑ i : V, π i * P i j) + (1 - α) * (∑ i : V, π i) * v j := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc,
        mul_left_comm]
    rw [hexp, hsum, mul_one]
  rw [hG, vecMul_sub, vecMul_one, vecMul_smul, add_comm, eq_comm, sub_eq_iff_eq_add]

/-- Explicit damped-resolvent formula for the PageRank vector:
$\pi(G, \alpha, v)^T = (1 - \alpha) v^T (I_n - \alpha P)^{-1}$. -/
noncomputable def pageRankVec (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) : V → ℝ :=
  (1 - α) • (v ᵥ* ((1 : Matrix V V ℝ) - α • P)⁻¹)

/-- Definitional formula for `pageRankVec`. -/
theorem pageRankVec_def (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) :
    pageRankVec P α v = (1 - α) • (v ᵥ* ((1 : Matrix V V ℝ) - α • P)⁻¹) :=
  rfl

/-- For `P ∈ Matrix.rowStochastic ℝ V`, $\alpha \in [0, 1)$, and a probability vector `v`, the
PageRank vector `pageRankVec P α v` is a probability vector. -/
theorem isProbVec_pageRankVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) {v : V → ℝ} (hv : IsProbVec v) :
    IsProbVec (pageRankVec P α v) := by
  rw [pageRankVec_def]
  exact isProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic hα_nn hα_lt hP hv

/-- For `P ∈ Matrix.rowStochastic ℝ V`, $\alpha \in (0, 1)$, and a strictly positive probability
vector $v \in \Delta_n$, the PageRank vector `pageRankVec P α v` lies in the open probability
simplex $\Delta_n$. -/
theorem isPosProbVec_pageRankVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPosProbVec (pageRankVec P α v) := by
  rw [pageRankVec_def]
  exact isPosProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic hα_pos.le hα_lt hP hv

/-- The explicit PageRank vector `pageRankVec P α v` satisfies Boldi's linear equation
$\pi^T (I_n - \alpha P) = (1 - \alpha) v^T$. -/
theorem pageRankVec_vecMul_one_sub_smul {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1) (v : V → ℝ) :
    pageRankVec P α v ᵥ* ((1 : Matrix V V ℝ) - α • P) = (1 - α) • v := by
  have hdet : IsUnit ((1 : Matrix V V ℝ) - α • P).det :=
    isUnit_det_one_sub_smul_of_mem_rowStochastic hα_nn hα_lt hP
  rw [pageRankVec_def, smul_vecMul, vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]

/-- For `P ∈ Matrix.rowStochastic ℝ V`, $\alpha \in (0, 1)$, and $v \in \Delta_n$,
`pageRankVec P α v` satisfies the PageRank specification `IsPageRankVec P α v`. -/
theorem isPageRankVec_pageRankVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPageRankVec P α v (pageRankVec P α v) := by
  have hpos : IsPosProbVec (pageRankVec P α v) :=
    isPosProbVec_pageRankVec hP hα_pos hα_lt hv
  rw [isPageRankVec_iff]
  refine ⟨hpos, ?_⟩
  rw [vecMul_googleMatrix_eq_iff_of_sum_eq_one hpos.sum_eq_one]
  exact pageRankVec_vecMul_one_sub_smul hP hα_pos.le hα_lt v

/-- A vector $\pi$ satisfies `IsPageRankVec P α v π` if and only if
$\pi = \mathrm{pageRankVec}\, P\, \alpha\, v$. -/
theorem isPageRankVec_iff_eq_pageRankVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) {v : V → ℝ} (hv : IsPosProbVec v) (π : V → ℝ) :
    IsPageRankVec P α v π ↔ π = pageRankVec P α v := by
  refine ⟨fun hπ ↦ ?_, fun h ↦ h ▸ isPageRankVec_pageRankVec hP hα_pos hα_lt hv⟩
  rw [isPageRankVec_iff] at hπ
  have hboldi : π ᵥ* ((1 : Matrix V V ℝ) - α • P) = (1 - α) • v :=
    (vecMul_googleMatrix_eq_iff_of_sum_eq_one hπ.1.sum_eq_one).mp hπ.2
  have hdet : IsUnit ((1 : Matrix V V ℝ) - α • P).det :=
    isUnit_det_one_sub_smul_of_mem_rowStochastic hα_pos.le hα_lt hP
  have hmul := congr_arg (· ᵥ* ((1 : Matrix V V ℝ) - α • P)⁻¹) hboldi
  rw [vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one, smul_vecMul, ← pageRankVec_def] at hmul
  exact hmul

/-- Existence and uniqueness of the PageRank vector $\pi = \pi(G, \alpha, v) \in \Delta_n$ for any
row-stochastic transition matrix `P`, damping factor $\alpha \in (0, 1)$, and personalization
vector $v \in \Delta_n$. -/
theorem existsUnique_isPageRankVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) {v : V → ℝ} (hv : IsPosProbVec v) :
    ∃! π : V → ℝ, IsPageRankVec P α v π :=
  ⟨pageRankVec P α v, isPageRankVec_pageRankVec hP hα_pos hα_lt hv,
    fun π hπ ↦ (isPageRankVec_iff_eq_pageRankVec hP hα_pos hα_lt hv π).mp hπ⟩

/-- On the directed `n`-cycle $C_n$, any modification of strictly positive edge weights leaves the
PageRank vector completely unchanged. -/
theorem pageRankVec_rowNormalizedAdj_directedCycleAdj_eq_of_pos {n : ℕ} [NeZero n]
    {w₁ w₂ : Fin n → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i) (α : ℝ)
    (v : Fin n → ℝ) :
    pageRankVec (rowNormalizedAdj (directedCycleAdj n w₁)) α v =
      pageRankVec (rowNormalizedAdj (directedCycleAdj n w₂)) α v := by
  rw [rowNormalizedAdj_directedCycleAdj_eq_of_pos hw₁ hw₂]

/-- Concrete specialization of `pageRankVec_rowNormalizedAdj_directedCycleAdj_eq_of_pos` to the
6-node directed cycle $C_6$. -/
theorem pageRankVec_rowNormalizedAdj_directedCycleAdj_six_eq_of_pos {w₁ w₂ : Fin 6 → ℝ}
    (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i) (α : ℝ) (v : Fin 6 → ℝ) :
    pageRankVec (rowNormalizedAdj (directedCycleAdj 6 w₁)) α v =
      pageRankVec (rowNormalizedAdj (directedCycleAdj 6 w₂)) α v :=
  pageRankVec_rowNormalizedAdj_directedCycleAdj_eq_of_pos hw₁ hw₂ α v

end PageRankVec

/-! ### 2. Constraints on the Personalization Vector -/

section PersonalizationVec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The personalization vector $v^T = \frac{1}{1 - \alpha} \pi_0^T (I_n - \alpha P)$ required to
produce a target PageRank centrality vector $\pi_0$ for transition matrix `P` and damping factor
`α`. -/
noncomputable def personalizationVec (P : Matrix V V ℝ) (α : ℝ) (π₀ : V → ℝ) : V → ℝ :=
  (1 - α)⁻¹ • (π₀ ᵥ* ((1 : Matrix V V ℝ) - α • P))

/-- Definitional formula for `personalizationVec`. -/
theorem personalizationVec_def (P : Matrix V V ℝ) (α : ℝ) (π₀ : V → ℝ) :
    personalizationVec P α π₀ = (1 - α)⁻¹ • (π₀ ᵥ* ((1 : Matrix V V ℝ) - α • P)) :=
  rfl

@[simp, grind =]
theorem personalizationVec_apply (P : Matrix V V ℝ) (α : ℝ) (π₀ : V → ℝ) (j : V) :
    personalizationVec P α π₀ j = (1 - α)⁻¹ * (π₀ j - α * (π₀ ᵥ* P) j) := by
  rw [personalizationVec_def, vecMul_sub, vecMul_one, vecMul_smul]
  rfl

/-- For any row-stochastic matrix `P`, $\alpha \neq 1$, and vector $\pi_0$ with
$\sum_i (\pi_0)_i = 1$, the coordinates of `personalizationVec P α π₀` sum to $1$. -/
theorem sum_personalizationVec_eq_one {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα : α ≠ 1) {π₀ : V → ℝ} (hπ₀ : ∑ i, π₀ i = 1) :
    ∑ j, personalizationVec P α π₀ j = 1 := by
  have hsumP : ∑ j : V, (π₀ ᵥ* P) j = 1 := by
    have hdot : (π₀ ᵥ* P) ⬝ᵥ (1 : V → ℝ) = 1 :=
      vecMul_dotProduct_one_eq_one_rowStochastic hP (by simpa [dotProduct] using hπ₀)
    simpa [dotProduct] using hdot
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [personalizationVec_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hπ₀, hsumP,
    mul_one, inv_mul_cancel₀ hne]

/-- Right-inverse identity: applying `pageRankVec P α` to `personalizationVec P α π₀` recovers
$\pi_0$. -/
theorem pageRankVec_personalizationVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1) (π₀ : V → ℝ) :
    pageRankVec P α (personalizationVec P α π₀) = π₀ := by
  have hdet : IsUnit ((1 : Matrix V V ℝ) - α • P).det :=
    isUnit_det_one_sub_smul_of_mem_rowStochastic hα_nn hα_lt hP
  have hne : 1 - α ≠ 0 := by linarith
  rw [pageRankVec_def, personalizationVec_def, smul_vecMul, smul_smul, mul_inv_cancel₀ hne,
    one_smul, vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one]

/-- Left-inverse identity: applying `personalizationVec P α` to `pageRankVec P α v` recovers
`v`. -/
theorem personalizationVec_pageRankVec {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1) (v : V → ℝ) :
    personalizationVec P α (pageRankVec P α v) = v := by
  have hne : 1 - α ≠ 0 := by linarith
  rw [personalizationVec_def, pageRankVec_vecMul_one_sub_smul hP hα_nn hα_lt, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- For a normalized target vector $\pi_0$ and $\alpha < 1$, the associated personalization vector
`personalizationVec P α π₀` lies in the open simplex $\Delta_n$ if and only if
$\alpha (\pi_0^T P)_j < (\pi_0)_j$ for every node $j$. -/
theorem isPosProbVec_personalizationVec_iff {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {α : ℝ} (hα_lt : α < 1) {π₀ : V → ℝ} (hπ₀ : ∑ i, π₀ i = 1) :
    IsPosProbVec (personalizationVec P α π₀) ↔ ∀ j : V, α * (π₀ ᵥ* P) j < π₀ j := by
  have hpos_inv : 0 < (1 - α)⁻¹ := inv_pos.mpr (by linarith)
  rw [isPosProbVec_iff, sum_personalizationVec_eq_one hP hα_lt.ne hπ₀, and_iff_left rfl]
  refine forall_congr' fun j ↦ ?_
  rw [personalizationVec_apply, mul_pos_iff_of_pos_left hpos_inv, sub_pos]

/-- Characterization of achievable PageRank vectors: given a row-stochastic transition matrix `P`,
damping factor $\alpha \in (0, 1)$, and target centrality vector $\pi_0 \in \Delta_n$, there exists
a strictly positive probability vector $v \in \Delta_n$ such that $\pi(G, \alpha, v) = \pi_0$ if
and only if $(\pi_0)_j > \alpha (\pi_0^T P)_j$ for all $j \in V$. -/
theorem exists_isPosProbVec_pageRankVec_eq_iff {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) {π₀ : V → ℝ}
    (hπ₀ : IsPosProbVec π₀) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ pageRankVec P α v = π₀) ↔
      ∀ j : V, α * (π₀ ᵥ* P) j < π₀ j := by
  rw [← isPosProbVec_personalizationVec_iff hP hα_lt hπ₀.sum_eq_one]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [personalizationVec_pageRankVec hP hα_pos.le hα_lt v]
  · intro hv
    exact ⟨personalizationVec P α π₀, hv, pageRankVec_personalizationVec hP hα_pos.le hα_lt π₀⟩

/-- Inner-product formulation of the personalization-vector existence theorem matching
$\langle \pi_0, e_j \rangle > \alpha \pi_0^T P e_j$. -/
theorem exists_isPosProbVec_pageRankVec_eq_iff_dotProduct_single {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) {π₀ : V → ℝ}
    (hπ₀ : IsPosProbVec π₀) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ pageRankVec P α v = π₀) ↔
      ∀ j : V, α * (π₀ ⬝ᵥ (P *ᵥ Pi.single j 1)) < π₀ ⬝ᵥ Pi.single j 1 := by
  rw [exists_isPosProbVec_pageRankVec_eq_iff hP hα_pos hα_lt hπ₀]
  refine forall_congr' fun j ↦ ?_
  rw [dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one]

/-- Stationary-equation formulation of the personalization-vector existence theorem in terms of
`IsPageRankVec`. -/
theorem exists_isPosProbVec_isPageRankVec_iff {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) {π₀ : V → ℝ}
    (hπ₀ : IsPosProbVec π₀) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ IsPageRankVec P α v π₀) ↔
      ∀ j : V, α * (π₀ ᵥ* P) j < π₀ j := by
  rw [← exists_isPosProbVec_pageRankVec_eq_iff hP hα_pos hα_lt hπ₀]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [isPageRankVec_iff_eq_pageRankVec hP hα_pos hα_lt hv, eq_comm]

/-- Impossibility of canonical basis PageRank vectors (positive personalization form): on any
graph with at least two vertices, no strictly positive personalization vector $v \in \Delta_n$ can
produce a canonical basis vector $e_i$ as its PageRank vector. -/
theorem not_exists_isPosProbVec_pageRankVec_eq_single [Nontrivial V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) (i : V) :
    ¬ ∃ v : V → ℝ, IsPosProbVec v ∧ pageRankVec P α v = Pi.single i 1 := by
  rintro ⟨v, hv, heq⟩
  have hpos : IsPosProbVec (Pi.single i (1 : ℝ)) :=
    heq ▸ isPosProbVec_pageRankVec hP hα_pos hα_lt hv
  rcases exists_ne i with ⟨j, hji⟩
  have hj := hpos.pos j
  rw [Pi.single_eq_of_ne hji] at hj
  exact lt_irrefl 0 hj

/-- Impossibility of canonical basis PageRank vectors (nonnegative personalization form): if
node `i` has no self-loop ($P_{ii} = 0$), then not even a nonnegative probability personalization
vector `v` can produce the canonical basis vector $e_i$ as its PageRank vector. -/
theorem not_exists_isProbVec_pageRankVec_eq_single_of_diag_eq_zero {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {i : V} (hdiag : P i i = 0) {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < 1) :
    ¬ ∃ v : V → ℝ, IsProbVec v ∧ pageRankVec P α v = Pi.single i 1 := by
  rintro ⟨v, hv, heq⟩
  have hv_eq : personalizationVec P α (Pi.single i 1) = v := by
    rw [← heq, personalizationVec_pageRankVec hP hα_pos.le hα_lt v]
  have hrow_zero : ∀ j : V, P i j = 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      exact hdiag
    · have hj_nn : 0 ≤ personalizationVec P α (Pi.single i 1) j := by
        rw [hv_eq]
        exact hv.nonneg j
      rw [personalizationVec_apply, Pi.single_eq_of_ne hji, single_vecMul, one_smul,
        zero_sub] at hj_nn
      have hpos_inv : 0 < (1 - α)⁻¹ := inv_pos.mpr (by linarith)
      have h_nonpos : -(α * P i j) ≥ 0 := nonneg_of_mul_nonneg_right hj_nn hpos_inv
      have hP_nn : 0 ≤ P i j := nonneg_of_mem_rowStochastic hP
      nlinarith
  have hsum : ∑ j : V, P i j = 1 := sum_row_of_mem_rowStochastic hP i
  simp [hrow_zero] at hsum

/-- Every component of $\pi_0^T P$ is bounded above by $1$ when $P$ is row-stochastic and $\pi_0$
is a probability vector. -/
theorem vecMul_apply_le_one_of_mem_rowStochastic {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {π₀ : V → ℝ} (hπ₀ : IsProbVec π₀) (j : V) :
    (π₀ ᵥ* P) j ≤ 1 :=
  (hπ₀.vecMul_of_mem_rowStochastic hP).le_one j

/-- When $P$ is row-stochastic with $P_{jj} = 0$ (no self-loop at node $j$) and
$\pi_0 \in \Delta_n$ is a strictly positive probability vector, the $j$-th component of
$\pi_0^T P$ is strictly less than $1$. -/
theorem vecMul_apply_lt_one_of_diag_eq_zero {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {π₀ : V → ℝ} (hπ₀ : IsPosProbVec π₀) {j : V} (hdiag : P j j = 0) :
    (π₀ ᵥ* P) j < 1 := by
  have hP_le_one : ∀ i : V, P i j ≤ 1 := fun i ↦ by
    rw [← sum_row_of_mem_rowStochastic hP i]
    exact Finset.single_le_sum (f := fun k ↦ P i k)
      (fun k _ ↦ nonneg_of_mem_rowStochastic hP) (Finset.mem_univ j)
  rw [vecMul, dotProduct, ← hπ₀.sum_eq_one]
  refine Finset.sum_lt_sum
    (fun i _ ↦ mul_le_of_le_one_right (hπ₀.nonneg i) (hP_le_one i))
    ⟨j, Finset.mem_univ j, ?_⟩
  rw [hdiag, mul_zero]
  exact hπ₀.pos j

/-- Relation between damping factor and personalization vector (weak inequality form
$\alpha \le \min_j (\pi_0)_j$ on loopless networks): if $P$ is row-stochastic with zero diagonal
($P_{jj} = 0$ for all $j$), $\pi_0 \in \Delta_n$, and $0 < \alpha \le (\pi_0)_j$ for all $j$, then
$\alpha < 1$ automatically and there exists $v \in \Delta_n$ such that
$\pi(G, \alpha, v) = \pi_0$. -/
theorem exists_isPosProbVec_pageRankVec_eq_of_le_min_of_diag_eq_zero {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) (hdiag : ∀ j, P j j = 0) {π₀ : V → ℝ}
    (hπ₀ : IsPosProbVec π₀) {α : ℝ} (hα_pos : 0 < α) (hα_min : ∀ j, α ≤ π₀ j) :
    ∃ v : V → ℝ, IsPosProbVec v ∧ pageRankVec P α v = π₀ := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := hπ₀.sum_eq_one
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  rcases hne with ⟨i, _⟩
  have hex_ne : ∃ j : V, j ≠ i := by
    by_contra hall
    push Not at hall
    have hsum : ∑ j : V, P i j = 1 := sum_row_of_mem_rowStochastic hP i
    have hzero : ∑ j : V, P i j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [hall j, hdiag i]
    linarith
  rcases hex_ne with ⟨j, hji⟩
  have hpair_le : π₀ i + π₀ j ≤ 1 := by
    have hsub : ({i, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hπ₀.nonneg k)
    rw [Finset.sum_pair hji.symm, hπ₀.sum_eq_one] at hle
    exact hle
  have hα_lt : α < 1 := by linarith [hα_min i, hα_min j]
  rw [exists_isPosProbVec_pageRankVec_eq_iff hP hα_pos hα_lt hπ₀]
  intro k
  have hlt : (π₀ ᵥ* P) k < 1 := vecMul_apply_lt_one_of_diag_eq_zero hP hπ₀ (hdiag k)
  calc
    α * (π₀ ᵥ* P) k < α * 1 := mul_lt_mul_of_pos_left hlt hα_pos
    _ = α := mul_one α
    _ ≤ π₀ k := hα_min k

/-- Relation between damping factor and personalization vector (strict inequality form
$\alpha < \min_j (\pi_0)_j$ for arbitrary row-stochastic matrices): if
$P \in \mathrm{rowStochastic}\,\mathbb{R}\,V$, $\pi_0 \in \Delta_n$, and
$0 < \alpha < (\pi_0)_j$ for all $j$, then $\alpha < 1$ automatically and there exists
$v \in \Delta_n$ such that $\pi(G, \alpha, v) = \pi_0$. -/
theorem exists_isPosProbVec_pageRankVec_eq_of_lt_min {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {π₀ : V → ℝ} (hπ₀ : IsPosProbVec π₀) {α : ℝ}
    (hα_pos : 0 < α) (hα_min : ∀ j, α < π₀ j) :
    ∃ v : V → ℝ, IsPosProbVec v ∧ pageRankVec P α v = π₀ := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := hπ₀.sum_eq_one
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  rcases hne with ⟨i, _⟩
  have hα_lt : α < 1 := lt_of_lt_of_le (hα_min i) (hπ₀.isProbVec.le_one i)
  rw [exists_isPosProbVec_pageRankVec_eq_iff hP hα_pos hα_lt hπ₀]
  intro j
  have hle : (π₀ ᵥ* P) j ≤ 1 := vecMul_apply_le_one_of_mem_rowStochastic hP hπ₀.isProbVec j
  calc
    α * (π₀ ᵥ* P) j ≤ α * 1 := mul_le_mul_of_nonneg_left hle hα_pos.le
    _ = α := mul_one α
    _ < π₀ j := hα_min j

end PersonalizationVec

end

end Papers.arxiv_2211_12929
