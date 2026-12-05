module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SubspaceProximal
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2205_10027.FreeSetAndBounds

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Preconditioned Subproblem, Subgradient Inclusion, and Exact pISTA Direction

Formalizes Sections 4.2, 4.3, and the opening of Section 5 of Shalom, Treister, and Yavneh
(`arXiv:2205.10027v2`), introducing the preconditioned quasi-Newton subproblem $P(\Delta; t)$,
the $\ell_1$ subdifferential $G(D) = \partial \|A + D\|_1$, and the exact step direction
$D_t^{*(k)}$.

1. **Preconditioned subproblem** (Eqs. `\ref{eq:eq_quasi_newton}`): `precondSubproblemObj` in
   $\Delta$ and `precondDirObj` in $D = A \Delta A$, related by `precondDirObj_conj` and
   `isMinOn_precondSubproblemObj_iff`.
2. **$\ell_1$ subdifferential and optimality inclusion** (Eqs. `\ref{eq:l1_grad}`,
   `\ref{eq:quasi_grad}`, `\ref{eq:delta_grad}`, `\ref{eq:d_grad}`, `\ref{eq:d_grad2}`,
   `\ref{eq:d_grad3}`): `l1SubdiffSet`, `mem_l1SubdiffSet_iff_mem_clarkeGradSubdiff`,
   `l1SubdiffSet_eq_clarkeGradSubdiff` (identifying `l1SubdiffSet` with
   `VariationalAnalysis.clarkeGradSubdiff`), `abs_add_subgrad_le`, `pistaResidual`, `IsPistaDir`,
   `isPistaDir_iff_isMinOn_precondDirObj`, and
   `isPistaDir_conj_iff_isMinOn_precondSubproblemObj`.
3. **Existence, uniqueness, and symmetry of the exact pISTA direction**:
   `existsUnique_pistaExactDir`, `existsUnique_isMinOn_precondSubproblemObj`, `pistaExactDir`,
   `pistaExactDir_spec`, `eq_pistaExactDir_of_isPistaDir`, `isSymm_pistaExactDir`,
   `pistaExactSubgrad`, `pistaExactSubgrad_spec`, and
   `isSymm_pistaExactSubgrad_hadamard_freeMask`.

## Main declarations

- `Papers.arxiv_2205_10027.precondSubproblemObj`,
  `Papers.arxiv_2205_10027.precondDirObj`,
  `Papers.arxiv_2205_10027.precondDirObj_conj`,
  `Papers.arxiv_2205_10027.isMinOn_precondSubproblemObj_iff`.
- `Papers.arxiv_2205_10027.l1SubdiffSet`,
  `Papers.arxiv_2205_10027.mem_l1SubdiffSet_iff_mem_clarkeGradSubdiff`,
  `Papers.arxiv_2205_10027.l1SubdiffSet_eq_clarkeGradSubdiff`,
  `Papers.arxiv_2205_10027.abs_add_subgrad_le`,
  `Papers.arxiv_2205_10027.pistaResidual`, `Papers.arxiv_2205_10027.IsPistaDir`,
  `Papers.arxiv_2205_10027.isPistaDir_iff_isMinOn_precondDirObj`,
  `Papers.arxiv_2205_10027.isPistaDir_conj_iff_isMinOn_precondSubproblemObj`.
- `Papers.arxiv_2205_10027.existsUnique_pistaExactDir`,
  `Papers.arxiv_2205_10027.existsUnique_isMinOn_precondSubproblemObj`,
  `Papers.arxiv_2205_10027.pistaExactDir`,
  `Papers.arxiv_2205_10027.pistaExactDir_spec`,
  `Papers.arxiv_2205_10027.eq_pistaExactDir_of_isPistaDir`,
  `Papers.arxiv_2205_10027.isSymm_pistaExactDir`,
  `Papers.arxiv_2205_10027.pistaExactSubgrad`,
  `Papers.arxiv_2205_10027.pistaExactSubgrad_spec`,
  `Papers.arxiv_2205_10027.isSymm_pistaExactSubgrad_hadamard_freeMask`.

## Source correspondence

- `ex_article.tex`:
  - Eqs. `\ref{eq:pre_newton}`, `\ref{eq:relax}`, `\ref{eq:eq_quasi_newton}`:
    `precondSubproblemObj`, `precondDirObj`, `precondDirObj_conj`,
    `isMinOn_precondSubproblemObj_iff`, `existsUnique_isMinOn_precondSubproblemObj`.
  - Eqs. `\ref{eq:l1_grad}`, `\ref{eq:quasi_grad}`, `\ref{eq:delta_grad}`, `\ref{eq:d_grad}`,
    `\ref{eq:d_grad2}`, `\ref{eq:d_grad3}`: `l1SubdiffSet`,
    `mem_l1SubdiffSet_iff_mem_clarkeGradSubdiff`, `l1SubdiffSet_eq_clarkeGradSubdiff`,
    `pistaResidual`, `IsPistaDir`, `isPistaDir_conj_iff_isMinOn_precondSubproblemObj`,
    `pistaExactDir`, `pistaExactSubgrad`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2205_10027

/-! ### 1. Elementwise $\ell_1$ Subdifferential -/

section L1Subdiff

variable {n : Type*}

/-- Elementwise subdifferential set of the $\ell_1$ norm at `A + D`. -/
def l1SubdiffSet (A D : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {G : Matrix n n ℝ | ∀ i j : n,
    (A i j + D i j ≠ 0 → G i j = Real.sign (A i j + D i j)) ∧
      (A i j + D i j = 0 → G i j ∈ Set.Icc (-1 : ℝ) 1)}

/-- Unfolded definition of `l1SubdiffSet`. -/
theorem l1SubdiffSet_def (A D : Matrix n n ℝ) :
    l1SubdiffSet A D = {G : Matrix n n ℝ | ∀ i j : n,
      (A i j + D i j ≠ 0 → G i j = Real.sign (A i j + D i j)) ∧
        (A i j + D i j = 0 → G i j ∈ Set.Icc (-1 : ℝ) 1)} := by rfl

/-- Membership characterization for `l1SubdiffSet`. -/
theorem mem_l1SubdiffSet_iff {A D G : Matrix n n ℝ} :
    G ∈ l1SubdiffSet A D ↔ ∀ i j : n,
      (A i j + D i j ≠ 0 → G i j = Real.sign (A i j + D i j)) ∧
        (A i j + D i j = 0 → G i j ∈ Set.Icc (-1 : ℝ) 1) := by rfl

/-- Subgradient pairing inequality for `l1SubdiffSet`: for every `G ∈ l1SubdiffSet A D` and
any `Y`, `|A i j + D i j| + G i j * (Y i j - D i j) ≤ |A i j + Y i j|`. -/
theorem abs_add_subgrad_le {A D G : Matrix n n ℝ} (hG : G ∈ l1SubdiffSet A D) (Y : Matrix n n ℝ)
    (i j : n) :
    |A i j + D i j| + G i j * (Y i j - D i j) ≤ |A i j + Y i j| := by
  have hent := hG i j
  have habs_le : |G i j| ≤ 1 := by
    by_cases h0 : A i j + D i j = 0
    · exact abs_le.mpr (hent.2 h0)
    · rw [hent.1 h0]
      rcases Real.sign_apply_eq_of_ne_zero (A i j + D i j) h0 with h | h <;> simp [h]
  have hprod : G i j * (A i j + D i j) = |A i j + D i j| := by
    by_cases h0 : A i j + D i j = 0
    · simp [h0]
    · rw [hent.1 h0]
      rcases lt_trichotomy (A i j + D i j) 0 with hlt | h0' | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · exact absurd h0' h0
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hlin : |A i j + D i j| + G i j * (Y i j - D i j) = G i j * (A i j + Y i j) := by
    linarith
  rw [hlin]
  exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
    mul_le_of_le_one_left (abs_nonneg _) habs_le

open scoped Matrix.Norms.Frobenius

/-- Membership in `l1SubdiffSet A D` coincides with membership in the Frobenius-space Clarke
generalized gradient `VariationalAnalysis.clarkeGradSubdiff` of `X ↦ 1 * X.entryL1Norm` at
`A + D` (Eq. `\ref{eq:l1_grad}`). -/
theorem mem_l1SubdiffSet_iff_mem_clarkeGradSubdiff [Fintype n] (A D G : Matrix n n ℝ) :
    G ∈ l1SubdiffSet A D ↔
      G ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun X : Matrix n n ℝ ↦ (1 : ℝ) * X.entryL1Norm) (A + D) := by
  rw [mem_l1SubdiffSet_iff,
    Matrix.mem_clarkeGradSubdiff_mul_entryL1Norm_iff_sign zero_le_one (A + D) G]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.add_apply]
  constructor
  · intro h
    refine ⟨?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · by_cases h0 : A i j + D i j = 0
      · exact abs_le.mpr (h.2 h0)
      · rw [h.1 h0]
        rcases Real.sign_apply_eq_of_ne_zero (A i j + D i j) h0 with hs | hs <;> simp [hs]
    · rw [h.1 hpos.ne', Real.sign_of_pos hpos]
    · rw [h.1 hneg.ne, Real.sign_of_neg hneg]
  · intro h
    refine ⟨fun hne ↦ ?_, fun _ ↦ abs_le.mp h.1⟩
    rcases lt_trichotomy (A i j + D i j) 0 with hneg | h0 | hpos
    · rw [h.2.2 hneg, Real.sign_of_neg hneg]
    · exact absurd h0 hne
    · rw [h.2.1 hpos, Real.sign_of_pos hpos]

/-- Equality of `l1SubdiffSet A D` with the Clarke generalized gradient of
`X ↦ 1 * X.entryL1Norm` at `A + D` (Eq. `\ref{eq:l1_grad}`). -/
theorem l1SubdiffSet_eq_clarkeGradSubdiff [Fintype n] (A D : Matrix n n ℝ) :
    l1SubdiffSet A D =
      VariationalAnalysis.clarkeGradSubdiff
        (fun X : Matrix n n ℝ ↦ (1 : ℝ) * X.entryL1Norm) (A + D) :=
  Set.ext (mem_l1SubdiffSet_iff_mem_clarkeGradSubdiff A D)

end L1Subdiff

/-! ### 2. Preconditioned Subproblem Objectives and Exact pISTA Direction -/

section Subproblem

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Preconditioned quasi-Newton objective $P(\Delta; t)$ in the preconditioned variable
$\Delta$. -/
def precondSubproblemObj (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) (t : ℝ)
    (Δ : Matrix n n ℝ) : ℝ :=
  glassoSmooth S A + ⟪glassoGrad S A, freeMask S A α ⊙ (A * Δ * A)⟫_ℝ +
    (1 / (2 * t)) * ⟪A * Δ * A, Δ⟫_ℝ + α * (A + freeMask S A α ⊙ (A * Δ * A)).entryL1Norm

/-- Unfolded definition of `precondSubproblemObj`. -/
theorem precondSubproblemObj_def (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) (t : ℝ)
    (Δ : Matrix n n ℝ) :
    precondSubproblemObj S α A t Δ =
      glassoSmooth S A + ⟪glassoGrad S A, freeMask S A α ⊙ (A * Δ * A)⟫_ℝ +
        (1 / (2 * t)) * ⟪A * Δ * A, Δ⟫_ℝ +
          α * (A + freeMask S A α ⊙ (A * Δ * A)).entryL1Norm := by rfl

/-- Preconditioned objective expressed in the step variable $D = A \Delta A$. -/
def precondDirObj (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) (t : ℝ)
    (D : Matrix n n ℝ) : ℝ :=
  glassoSmooth S A + ⟪glassoGrad S A, freeMask S A α ⊙ D⟫_ℝ +
    (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ + α * (A + freeMask S A α ⊙ D).entryL1Norm

/-- Unfolded definition of `precondDirObj`. -/
theorem precondDirObj_def (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) (t : ℝ)
    (D : Matrix n n ℝ) :
    precondDirObj S α A t D =
      glassoSmooth S A + ⟪glassoGrad S A, freeMask S A α ⊙ D⟫_ℝ +
        (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ + α * (A + freeMask S A α ⊙ D).entryL1Norm := by rfl

/-- Equivalence under the change of variables $D = A \Delta A$ for positive-definite `A`. -/
theorem precondDirObj_conj (S : Matrix n n ℝ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) (t : ℝ)
    (Δ : Matrix n n ℝ) :
    precondDirObj S α A t (A * Δ * A) = precondSubproblemObj S α A t Δ := by
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinv : A⁻¹ * (A * Δ * A) * A⁻¹ = Δ := by
    calc A⁻¹ * (A * Δ * A) * A⁻¹ = (A⁻¹ * A) * Δ * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * Δ * 1 := by rw [nonsing_inv_mul A hunit, mul_nonsing_inv A hunit]
      _ = Δ := by rw [one_mul, mul_one]
  rw [precondDirObj_def, precondSubproblemObj_def, hinv]

/-- Change-of-variables equivalence for minimizers of `precondSubproblemObj` and
`precondDirObj`. -/
theorem isMinOn_precondSubproblemObj_iff (S : Matrix n n ℝ) (α : ℝ) {A : Matrix n n ℝ}
    (hA : A.PosDef) (t : ℝ) (Δ : Matrix n n ℝ) :
    IsMinOn (precondSubproblemObj S α A t) Set.univ Δ ↔
      IsMinOn (precondDirObj S α A t) Set.univ (A * Δ * A) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  refine ⟨fun h D _ ↦ ?_, fun h Δ' _ ↦ ?_⟩
  · have hD : A * (A⁻¹ * D * A⁻¹) * A = D := by
      calc A * (A⁻¹ * D * A⁻¹) * A = (A * A⁻¹) * D * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = 1 * D * 1 := by rw [mul_nonsing_inv A hunit, nonsing_inv_mul A hunit]
        _ = D := by rw [one_mul, mul_one]
    have hm := h (Set.mem_univ (A⁻¹ * D * A⁻¹))
    change precondSubproblemObj S α A t Δ ≤ precondSubproblemObj S α A t (A⁻¹ * D * A⁻¹) at hm
    rwa [← precondDirObj_conj S α hA t Δ, ← precondDirObj_conj S α hA t (A⁻¹ * D * A⁻¹), hD] at hm
  · have hm := h (Set.mem_univ (A * Δ' * A))
    change precondDirObj S α A t (A * Δ * A) ≤ precondDirObj S α A t (A * Δ' * A) at hm
    rwa [precondDirObj_conj S α hA t Δ, precondDirObj_conj S α hA t Δ'] at hm

/-- Preconditioned subgradient residual operator
$\frac{1}{t} D + A (g \odot \mathcal{M}_A) A + \alpha A (G \odot \mathcal{M}_A) A$. -/
def pistaResidual (S A : Matrix n n ℝ) (α t : ℝ) (D G : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / t) • D + A * (glassoGrad S A ⊙ freeMask S A α) * A +
    α • (A * (G ⊙ freeMask S A α) * A)

/-- Unfolded definition of `pistaResidual`. -/
theorem pistaResidual_def (S A : Matrix n n ℝ) (α t : ℝ) (D G : Matrix n n ℝ) :
    pistaResidual S A α t D G =
      (1 / t) • D + A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (G ⊙ freeMask S A α) * A) := by rfl

/-- Exact pISTA optimality inclusion: existence of a valid $\ell_1$ subgradient
`G ∈ l1SubdiffSet A (freeMask S A α ⊙ D)` solving `pistaResidual S A α t D G = 0`. -/
def IsPistaDir (S A : Matrix n n ℝ) (α t : ℝ) (D : Matrix n n ℝ) : Prop :=
  ∃ G ∈ l1SubdiffSet A (freeMask S A α ⊙ D), pistaResidual S A α t D G = 0

/-- Unfolded definition of `IsPistaDir`. -/
theorem isPistaDir_def (S A : Matrix n n ℝ) (α t : ℝ) (D : Matrix n n ℝ) :
    IsPistaDir S A α t D =
      (∃ G ∈ l1SubdiffSet A (freeMask S A α ⊙ D), pistaResidual S A α t D G = 0) := by rfl

private lemma frobenius_inner_inv_conj_symm {A : Matrix n n ℝ} (hA : A.IsSymm)
    (X Y : Matrix n n ℝ) : ⟪X, A⁻¹ * Y * A⁻¹⟫_ℝ = ⟪A⁻¹ * X * A⁻¹, Y⟫_ℝ := by
  have hAinv : A⁻¹ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hA.eq]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, hAinv]
  calc (Xᵀ * (A⁻¹ * Y * A⁻¹)).trace
      = ((A⁻¹ * Y * A⁻¹) * Xᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (A⁻¹ * (Y * (A⁻¹ * Xᵀ))).trace := by simp only [Matrix.mul_assoc]
    _ = (Y * (A⁻¹ * Xᵀ) * A⁻¹).trace := Matrix.trace_mul_comm _ _
    _ = (Y * (A⁻¹ * (Xᵀ * A⁻¹))).trace := by simp only [Matrix.mul_assoc]
    _ = ((A⁻¹ * (Xᵀ * A⁻¹)) * Y).trace := Matrix.trace_mul_comm _ _

private lemma inv_conj_quad_nonneg {A : Matrix n n ℝ} (hA : A.PosDef) (X : Matrix n n ℝ) :
    0 ≤ ⟪X, A⁻¹ * X * A⁻¹⟫_ℝ := by
  by_cases hn : Nonempty n
  · exact le_trans (by positivity) (inner_inv_sandwich_bounds_of_mem_loewnerBox
      hA.minEigenvalue_pos (loewnerBox_of_posDef hA) X).1
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [Subsingleton.elim X 0, inner_zero_left]

private lemma inv_conj_residual_eq {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ}
    {D G : Matrix n n ℝ} (hres : pistaResidual S A α t D G = 0) :
    glassoGrad S A ⊙ freeMask S A α + (1 / t) • (A⁻¹ * D * A⁻¹) +
      α • (G ⊙ freeMask S A α) = 0 := by
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmul := congrArg (fun X ↦ A⁻¹ * X * A⁻¹) hres
  rw [Matrix.mul_zero, Matrix.zero_mul] at hmul
  simp only [pistaResidual_def, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
    mul_smul_comm] at hmul
  have hcancel : ∀ X : Matrix n n ℝ, A⁻¹ * (A * X * A) * A⁻¹ = X := fun X ↦ by
    calc A⁻¹ * (A * X * A) * A⁻¹ = (A⁻¹ * A) * X * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [nonsing_inv_mul A hunit, mul_nonsing_inv A hunit]
      _ = X := by rw [one_mul, mul_one]
  rw [hcancel, hcancel] at hmul
  simpa only [add_comm, add_left_comm, add_assoc] using hmul

private lemma sum_sum_ite_and (i j : n) (v : ℝ) :
    (∑ a : n, ∑ b : n, if a = i ∧ b = j then v else 0) = v := by
  have hrow : ∀ a : n, (∑ b : n, if a = i ∧ b = j then v else 0) = if a = i then v else 0 :=
    fun a ↦ by
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
  simp [hrow]

private lemma single_entry_update_sum (f : n → n → ℝ) (i j : n) (x y : ℝ) :
    (∑ p : n, ∑ q : n, if p = i ∧ q = j then x else f p q) -
      (∑ p : n, ∑ q : n, if p = i ∧ q = j then y else f p q) = x - y := by
  rw [← Finset.sum_sub_distrib]
  trans ∑ p : n, ∑ q : n, if p = i ∧ q = j then x - y else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  · exact sum_sum_ite_and i j (x - y)

private lemma inner_single_entry (M : Matrix n n ℝ) (i j : n) (c : ℝ) :
    ⟪M, Matrix.single i j c⟫_ℝ = M i j * c := by
  rw [frobenius_real_inner_eq_sum_mul]
  trans ∑ a : n, ∑ b : n, if a = i ∧ b = j then M i j * c else 0
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · have hab' : ¬(i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ hab ⟨ha.symm, hb.symm⟩
      simp only [Matrix.single_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab', ite_eq_right_iff.mpr fun h ↦ absurd h hab,
        mul_zero]
  · exact sum_sum_ite_and i j (M i j * c)

/-- Exact equivalence between solving the subgradient inclusion `IsPistaDir S A α t D` and
minimizing the preconditioned convex subproblem `precondDirObj S α A t`. -/
theorem isPistaDir_iff_isMinOn_precondDirObj {S A : Matrix n n ℝ} (hA : A.PosDef)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (D : Matrix n n ℝ) :
    IsPistaDir S A α t D ↔ IsMinOn (precondDirObj S α A t) Set.univ D := by
  classical
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let g := glassoGrad S A
  let M := freeMask S A α
  have h_smul_l : ∀ r : ℝ, ∀ X Y : Matrix n n ℝ, ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := fun r X Y ↦ by
    rw [frobenius_inner_smul_left, conj_trivial]
  have h_smul_r : ∀ r : ℝ, ∀ X Y : Matrix n n ℝ, ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := fun r X Y ↦ by
    rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  constructor
  · rintro ⟨G, hG, hres⟩ Y _
    change precondDirObj S α A t D ≤ precondDirObj S α A t Y
    have hinv_res := inv_conj_residual_eq hA hres
    have hquad_conv : 0 ≤ ⟪Y - D, A⁻¹ * (Y - D) * A⁻¹⟫_ℝ :=
      inv_conj_quad_nonneg hA (Y - D)
    have hquad_expand :
        ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ + 2 * ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ ≤ ⟪Y, A⁻¹ * Y * A⁻¹⟫_ℝ := by
      have hexp : ⟪Y - D, A⁻¹ * (Y - D) * A⁻¹⟫_ℝ =
          ⟪Y, A⁻¹ * Y * A⁻¹⟫_ℝ - 2 * ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ - ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ := by
        rw [Matrix.mul_sub A⁻¹ Y D, Matrix.sub_mul, inner_sub_left, inner_sub_right,
          inner_sub_right]
        have hsym : ⟪D, A⁻¹ * Y * A⁻¹⟫_ℝ = ⟪A⁻¹ * D * A⁻¹, Y⟫_ℝ :=
          frobenius_inner_inv_conj_symm hAsymm D Y
        have hsym' : ⟪Y, A⁻¹ * D * A⁻¹⟫_ℝ = ⟪A⁻¹ * D * A⁻¹, Y⟫_ℝ := real_inner_comm _ _
        have h1 : ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ = ⟪A⁻¹ * D * A⁻¹, Y⟫_ℝ - ⟪A⁻¹ * D * A⁻¹, D⟫_ℝ :=
          inner_sub_right _ _ _
        have h2 : ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ = ⟪A⁻¹ * D * A⁻¹, D⟫_ℝ := real_inner_comm _ _
        linarith
      linarith
    have hl1_sub : α * (A + M ⊙ D).entryL1Norm + ⟪α • (G ⊙ M), Y - D⟫_ℝ ≤
        α * (A + M ⊙ Y).entryL1Norm := by
      rw [entryL1Norm_def, entryL1Norm_def, frobenius_real_inner_eq_sum_mul, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change α * |A i j + (M ⊙ D) i j| + (α • (G ⊙ M)) i j * (Y i j - D i j) ≤
        α * |A i j + (M ⊙ Y) i j|
      have h1d := abs_add_subgrad_le hG (M ⊙ Y) i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.hadamard_apply] at h1d ⊢
      have hm := mul_le_mul_of_nonneg_left h1d hα.le
      nlinarith
    have hgrad_inner : ⟪g, M ⊙ Y⟫_ℝ - ⟪g, M ⊙ D⟫_ℝ = ⟪g ⊙ M, Y - D⟫_ℝ := by
      dsimp only [M]
      rw [real_inner_comm (freeMask S A α ⊙ Y) g, frobenius_inner_hadamard_freeMask_left,
        real_inner_comm (freeMask S A α ⊙ D) g, frobenius_inner_hadamard_freeMask_left,
        real_inner_comm (freeMask S A α ⊙ g) Y, real_inner_comm (freeMask S A α ⊙ g) D,
        ← inner_sub_right, hadamard_comm (freeMask S A α) g]
    have hsum_zero : ⟪g ⊙ M, Y - D⟫_ℝ + (1 / t) * ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ +
        ⟪α • (G ⊙ M), Y - D⟫_ℝ = 0 := by
      have heq : ⟪g ⊙ M + (1 / t) • (A⁻¹ * D * A⁻¹) + α • (G ⊙ M), Y - D⟫_ℝ = 0 := by
        rw [hinv_res, inner_zero_left]
      rwa [inner_add_left, inner_add_left, h_smul_l] at heq
    have hq_mul : (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ + (1 / t) * ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ ≤
        (1 / (2 * t)) * ⟪Y, A⁻¹ * Y * A⁻¹⟫_ℝ := by
      have hpos : 0 < 1 / (2 * t) := by positivity
      have hm := mul_le_mul_of_nonneg_left hquad_expand hpos.le
      have htwo : (1 / (2 * t)) * (2 * ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ) =
          (1 / t) * ⟪A⁻¹ * D * A⁻¹, Y - D⟫_ℝ := by
        field_simp [ht.ne']
      linarith
    rw [precondDirObj_def, precondDirObj_def]
    change glassoSmooth S A + ⟪g, M ⊙ D⟫_ℝ + (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ +
        α * (A + M ⊙ D).entryL1Norm ≤
      glassoSmooth S A + ⟪g, M ⊙ Y⟫_ℝ + (1 / (2 * t)) * ⟪Y, A⁻¹ * Y * A⁻¹⟫_ℝ +
        α * (A + M ⊙ Y).entryL1Norm
    linarith
  · intro hmin
    let C : Matrix n n ℝ := g ⊙ M + (1 / t) • (A⁻¹ * D * A⁻¹)
    have h1d_min : ∀ (i j : n) (x : ℝ),
        C i j * D i j + α * |A i j + M i j * D i j| ≤
          C i j * x + α * |A i j + M i j * x| := by
      intro i j x
      have hlim_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          C i j * D i j + α * |A i j + M i j * D i j| ≤
            C i j * x + α * |A i j + M i j * x| +
              (ε / (2 * t)) * ⟪Matrix.single i j (x - D i j),
                A⁻¹ * Matrix.single i j (x - D i j) * A⁻¹⟫_ℝ := fun ε hε hε1 ↦ by
        let H : Matrix n n ℝ := Matrix.single i j (x - D i j)
        let Y : Matrix n n ℝ := D + ε • H
        have hY : precondDirObj S α A t D ≤ precondDirObj S α A t Y := hmin (Set.mem_univ Y)
        rw [precondDirObj_def, precondDirObj_def] at hY
        change glassoSmooth S A + ⟪g, M ⊙ D⟫_ℝ + (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ +
            α * (A + M ⊙ D).entryL1Norm ≤
          glassoSmooth S A + ⟪g, M ⊙ (D + ε • H)⟫_ℝ +
            (1 / (2 * t)) * ⟪D + ε • H, A⁻¹ * (D + ε • H) * A⁻¹⟫_ℝ +
            α * (A + M ⊙ (D + ε • H)).entryL1Norm at hY
        have hlin_g : ⟪g, M ⊙ (D + ε • H)⟫_ℝ - ⟪g, M ⊙ D⟫_ℝ =
            ε * (g i j * M i j * (x - D i j)) := by
          rw [hadamard_add, inner_add_right, hadamard_smul, h_smul_r]
          have hgm : ⟪g, M ⊙ H⟫_ℝ = g i j * M i j * (x - D i j) := by
            dsimp only [M]
            rw [real_inner_comm (freeMask S A α ⊙ H) g, frobenius_inner_hadamard_freeMask_left,
              real_inner_comm (freeMask S A α ⊙ g) H, hadamard_comm (freeMask S A α) g,
              inner_single_entry, hadamard_apply]
          rw [hgm]; ring
        have hquad : (1 / (2 * t)) * ⟪D + ε • H, A⁻¹ * (D + ε • H) * A⁻¹⟫_ℝ -
            (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ =
            ε * ((1 / t) * (A⁻¹ * D * A⁻¹) i j * (x - D i j)) +
              (ε ^ 2 / (2 * t)) * ⟪H, A⁻¹ * H * A⁻¹⟫_ℝ := by
          simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
            inner_add_left, inner_add_right]
          rw [h_smul_r, h_smul_l, h_smul_l, h_smul_r]
          have hsym : ⟪H, A⁻¹ * D * A⁻¹⟫_ℝ = ⟪A⁻¹ * D * A⁻¹, H⟫_ℝ := real_inner_comm _ _
          have hsym2 : ⟪D, A⁻¹ * H * A⁻¹⟫_ℝ = ⟪A⁻¹ * D * A⁻¹, H⟫_ℝ :=
            frobenius_inner_inv_conj_symm hAsymm D H
          have hinner_H : ⟪A⁻¹ * D * A⁻¹, H⟫_ℝ = (A⁻¹ * D * A⁻¹) i j * (x - D i j) :=
            inner_single_entry _ i j _
          rw [hsym, hsym2, hinner_H]
          field_simp [ht.ne']
          ring
        have hl1_diff :
            (A + M ⊙ (D + ε • H)).entryL1Norm - (A + M ⊙ D).entryL1Norm =
              |A i j + M i j * (D i j + ε * (x - D i j))| - |A i j + M i j * D i j| := by
          rw [entryL1Norm_def, entryL1Norm_def]
          simp_rw [Matrix.add_apply]
          have heq1 : (∑ p : n, ∑ q : n, |A p q + (M ⊙ (D + ε • H)) p q|) =
              ∑ p : n, ∑ q : n, if p = i ∧ q = j then
                |A i j + M i j * (D i j + ε * (x - D i j))| else |A p q + M p q * D p q| := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hpq : p = i ∧ q = j
            · obtain ⟨rfl, rfl⟩ := hpq
              simp [H, hadamard_apply]
            · have hpq' : ¬(i = p ∧ j = q) := fun ⟨ha, hb⟩ ↦ hpq ⟨ha.symm, hb.symm⟩
              have hH0 : H p q = 0 := by simp [H, hpq']
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, hadamard_apply, Matrix.add_apply,
                Matrix.smul_apply, smul_eq_mul, hH0, mul_zero, add_zero]
          have heq2 : (∑ p : n, ∑ q : n, |A p q + (M ⊙ D) p q|) =
              ∑ p : n, ∑ q : n, if p = i ∧ q = j then
                |A i j + M i j * D i j| else |A p q + M p q * D p q| := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hpq : p = i ∧ q = j
            · obtain ⟨rfl, rfl⟩ := hpq; simp [hadamard_apply]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, hadamard_apply]
          rw [heq1, heq2]
          exact single_entry_update_sum _ i j _ _
        have hconv_eps : |A i j + M i j * (D i j + ε * (x - D i j))| - |A i j + M i j * D i j| ≤
            ε * (|A i j + M i j * x| - |A i j + M i j * D i j|) := by
          have hlin : A i j + M i j * (D i j + ε * (x - D i j)) =
              (1 - ε) * (A i j + M i j * D i j) + ε * (A i j + M i j * x) := by ring
          rw [hlin]
          have htri := abs_add_le ((1 - ε) * (A i j + M i j * D i j)) (ε * (A i j + M i j * x))
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1), abs_of_nonneg hε.le] at htri
          linarith
        have hC_ij : ε * (C i j * (x - D i j)) =
            ε * (g i j * M i j * (x - D i j)) +
              ε * ((1 / t) * (A⁻¹ * D * A⁻¹) i j * (x - D i j)) := by
          simp only [C, Matrix.add_apply, hadamard_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hlin_l1 : α * (A + M ⊙ (D + ε • H)).entryL1Norm - α * (A + M ⊙ D).entryL1Norm ≤
            ε * (α * (|A i j + M i j * x| - |A i j + M i j * D i j|)) := by
          rw [← mul_sub, hl1_diff]
          linarith [mul_le_mul_of_nonneg_left hconv_eps hα.le]
        have hcomb : 0 ≤ ε * (C i j * (x - D i j)) +
            ε * (α * (|A i j + M i j * x| - |A i j + M i j * D i j|)) +
            (ε ^ 2 / (2 * t)) * ⟪H, A⁻¹ * H * A⁻¹⟫_ℝ := by
          linarith [hY, hlin_g, hquad, hlin_l1, hC_ij]
        have hpos_div : 0 ≤ C i j * (x - D i j) +
            α * (|A i j + M i j * x| - |A i j + M i j * D i j|) +
            (ε / (2 * t)) * ⟪H, A⁻¹ * H * A⁻¹⟫_ℝ := by
          have heq : ε * (C i j * (x - D i j) +
              α * (|A i j + M i j * x| - |A i j + M i j * D i j|) +
              (ε / (2 * t)) * ⟪H, A⁻¹ * H * A⁻¹⟫_ℝ) =
              ε * (C i j * (x - D i j)) +
              ε * (α * (|A i j + M i j * x| - |A i j + M i j * D i j|)) +
              (ε ^ 2 / (2 * t)) * ⟪H, A⁻¹ * H * A⁻¹⟫_ℝ := by ring
          exact nonneg_of_mul_nonneg_right (heq ▸ hcomb) hε
        linarith
      by_contra hlt
      push Not at hlt
      let q : ℝ := ⟪Matrix.single i j (x - D i j),
        A⁻¹ * Matrix.single i j (x - D i j) * A⁻¹⟫_ℝ / (2 * t)
      have hq_nonneg : 0 ≤ q :=
        div_nonneg (inv_conj_quad_nonneg hA (Matrix.single i j (x - D i j))) (by positivity)
      let gap : ℝ := C i j * (D i j - x) + α * (|A i j + M i j * D i j| - |A i j + M i j * x|)
      have hgap_pos : 0 < gap := by dsimp [gap]; linarith
      let ε : ℝ := min 1 (gap / (2 * q + 2))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hgap_pos (by linarith))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_le_gap : ε ≤ gap / (2 * q + 2) := min_le_right _ _
      have hεq : ε * q < gap := by
        have h1 : ε * (2 * q + 2) ≤ gap := (le_div_iff₀ (by linarith)).mp hε_le_gap
        linarith
      have hmain := hlim_eps ε hε_pos hε_le1
      have hq_eq : (ε / (2 * t)) * ⟪Matrix.single i j (x - D i j),
          A⁻¹ * Matrix.single i j (x - D i j) * A⁻¹⟫_ℝ = ε * q := by
        dsimp [q]; ring
      rw [hq_eq] at hmain
      linarith
    let G : Matrix n n ℝ := Matrix.of fun i j ↦
      if (i, j) ∈ freeSet S A α then -(C i j) / α else 0
    have hG_mem : G ∈ l1SubdiffSet A (M ⊙ D) := by
      rw [mem_l1SubdiffSet_iff]
      intro i j
      by_cases hmem : (i, j) ∈ freeSet S A α
      · have hM1 : M i j = 1 := freeMask_apply_of_mem hmem
        have hGij : G i j = -(C i j) / α := by simp only [G, Matrix.of_apply, hmem, ↓reduceIte]
        have h1d_up := h1d_min i j (D i j + 1)
        have h1d_dn := h1d_min i j (D i j - 1)
        rw [hM1, one_mul, one_mul] at h1d_up h1d_dn
        have habs_up : |A i j + (D i j + 1)| - |A i j + D i j| ≤ 1 := by
          have := abs_add_le (A i j + D i j) 1
          rw [abs_one, show A i j + D i j + 1 = A i j + (D i j + 1) by ring] at this
          linarith
        have habs_dn : |A i j + (D i j - 1)| - |A i j + D i j| ≤ 1 := by
          have := abs_add_le (A i j + D i j) (-1)
          rw [abs_neg, abs_one, show A i j + D i j + -1 = A i j + (D i j - 1) by ring] at this
          linarith
        have hC_le : |C i j| ≤ α := abs_le.mpr
          ⟨by nlinarith [h1d_up, habs_up], by nlinarith [h1d_dn, habs_dn]⟩
        have hG_abs : |G i j| ≤ 1 := by
          rw [hGij, abs_div, abs_neg, abs_of_pos hα]
          exact (div_le_one hα).mpr hC_le
        refine ⟨fun hne ↦ ?_, fun _ ↦ abs_le.mp hG_abs⟩
        rw [hadamard_apply] at hne ⊢
        have h0 := h1d_min i j (-A i j)
        rw [hM1, one_mul, one_mul, add_neg_cancel, abs_zero, mul_zero, add_zero] at h0
        rw [hM1, one_mul] at hne ⊢
        have hle_prod : |A i j + D i j| ≤ G i j * (A i j + D i j) := by
          have hGmul : α * G i j = -(C i j) := by rw [hGij]; field_simp [hα.ne']
          have hmul : α * |A i j + D i j| ≤ α * (G i j * (A i j + D i j)) := by
            have heq : α * (G i j * (A i j + D i j)) = -C i j * A i j - C i j * D i j := by
              rw [← mul_assoc, hGmul]; ring
            linarith
          exact le_of_mul_le_mul_left hmul hα
        rcases lt_trichotomy (A i j + D i j) 0 with hlt | h0' | hgt
        · rw [Real.sign_of_neg hlt]
          rw [abs_of_neg hlt] at hle_prod
          have hG_ge : -1 ≤ G i j := (abs_le.mp hG_abs).1
          nlinarith
        · exact absurd h0' hne
        · rw [Real.sign_of_pos hgt]
          rw [abs_of_pos hgt] at hle_prod
          have hG_le : G i j ≤ 1 := (abs_le.mp hG_abs).2
          nlinarith
      · have hM0 : M i j = 0 := freeMask_apply_of_notMem hmem
        have hA0 : A i j = 0 := by
          by_contra hne
          exact hmem (mem_freeSet_iff.mpr (Or.inl hne))
        have hG0 : G i j = 0 := by simp only [G, Matrix.of_apply, hmem, ↓reduceIte]
        rw [hadamard_apply, hM0, zero_mul, hA0, add_zero, hG0]
        exact ⟨fun hne ↦ absurd rfl hne, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
    refine ⟨G, hG_mem, ?_⟩
    have hinv_zero : C + α • (G ⊙ M) = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply,
        Matrix.zero_apply]
      by_cases hmem : (i, j) ∈ freeSet S A α
      · have hM1 : M i j = 1 := freeMask_apply_of_mem hmem
        have hGij : G i j = -(C i j) / α := by simp only [G, Matrix.of_apply, hmem, ↓reduceIte]
        rw [hM1, mul_one, hGij]
        field_simp [hα.ne']
        ring
      · have hM0 : M i j = 0 := freeMask_apply_of_notMem hmem
        have h1d_up := h1d_min i j (D i j + 1)
        have h1d_dn := h1d_min i j (D i j - 1)
        simp only [hM0, zero_mul, add_zero] at h1d_up h1d_dn
        have hC0 : C i j = 0 := by linarith
        rw [hC0, hM0, mul_zero, mul_zero, add_zero]
    have hmul := congrArg (fun X ↦ A * X * A) hinv_zero
    rw [Matrix.mul_zero, Matrix.zero_mul] at hmul
    simp only [C, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm] at hmul
    have hcancel : A * (A⁻¹ * D * A⁻¹) * A = D := by
      calc A * (A⁻¹ * D * A⁻¹) * A = (A * A⁻¹) * D * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = 1 * D * 1 := by rw [mul_nonsing_inv A hunit, nonsing_inv_mul A hunit]
        _ = D := by rw [one_mul, mul_one]
    rw [hcancel] at hmul
    rw [pistaResidual_def]
    simpa only [g, M, add_comm, add_left_comm, add_assoc] using hmul

/-- **Existence and uniqueness of the exact pISTA direction** solving `IsPistaDir S A α t D`
for `A.PosDef`, `0 < α`, and `0 < t`. -/
theorem existsUnique_pistaExactDir {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) :
    ∃! D : Matrix n n ℝ, IsPistaDir S A α t D := by
  have huniq : ∀ D₁ D₂ : Matrix n n ℝ, IsPistaDir S A α t D₁ → IsPistaDir S A α t D₂ → D₁ = D₂ := by
    intro D₁ D₂ ⟨G₁, hG₁, hres₁⟩ ⟨G₂, hG₂, hres₂⟩
    by_cases hn : Nonempty n
    · have h1 := inv_conj_residual_eq hA hres₁
      have h2 := inv_conj_residual_eq hA hres₂
      have hsub : (1 / t) • (A⁻¹ * (D₁ - D₂) * A⁻¹) +
          α • ((G₁ - G₂) ⊙ freeMask S A α) = 0 := by
        have hdiff := congrArg₂ (· - ·) h1 h2
        rw [sub_self] at hdiff
        have heq : (1 / t) • (A⁻¹ * (D₁ - D₂) * A⁻¹) + α • ((G₁ - G₂) ⊙ freeMask S A α) =
            (glassoGrad S A ⊙ freeMask S A α + (1 / t) • (A⁻¹ * D₁ * A⁻¹) +
              α • (G₁ ⊙ freeMask S A α)) -
            (glassoGrad S A ⊙ freeMask S A α + (1 / t) • (A⁻¹ * D₂ * A⁻¹) +
              α • (G₂ ⊙ freeMask S A α)) := by
          rw [Matrix.mul_sub A⁻¹ D₁ D₂, Matrix.sub_mul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            hadamard_apply]
          ring
        rw [heq, hdiff]
      have hpair := congrArg (fun X ↦ ⟪D₁ - D₂, X⟫_ℝ) hsub
      have h_smul_r : ∀ r : ℝ, ∀ X Y : Matrix n n ℝ, ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ :=
        fun r X Y ↦ by
          rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]
      rw [inner_zero_right, inner_add_right, h_smul_r, h_smul_r] at hpair
      have hl1_mono : 0 ≤ ⟪D₁ - D₂, (G₁ - G₂) ⊙ freeMask S A α⟫_ℝ := by
        rw [frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
        have hlin : (D₁ - D₂) i j * ((G₁ - G₂) ⊙ freeMask S A α) i j =
            (G₁ i j * (A i j + freeMask S A α i j * D₁ i j) -
              G₂ i j * (A i j + freeMask S A α i j * D₁ i j)) +
            (G₂ i j * (A i j + freeMask S A α i j * D₂ i j) -
              G₁ i j * (A i j + freeMask S A α i j * D₂ i j)) := by
          simp only [Matrix.sub_apply, hadamard_apply]
          ring
        have hself : ∀ {D G : Matrix n n ℝ}, G ∈ l1SubdiffSet A (freeMask S A α ⊙ D) →
            G i j * (A i j + freeMask S A α i j * D i j) =
              |A i j + freeMask S A α i j * D i j| ∧ |G i j| ≤ 1 := fun {D G} hG ↦ by
          have hg := hG i j
          rw [hadamard_apply] at hg
          refine ⟨?_, ?_⟩
          · by_cases h0 : A i j + freeMask S A α i j * D i j = 0
            · simp [h0]
            · rw [hg.1 h0]
              rcases lt_trichotomy (A i j + freeMask S A α i j * D i j) 0 with hlt | h0' | hgt
              · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
              · exact absurd h0' h0
              · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
          · by_cases h0 : A i j + freeMask S A α i j * D i j = 0
            · exact abs_le.mpr (hg.2 h0)
            · rw [hg.1 h0]
              rcases Real.sign_apply_eq_of_ne_zero _ h0 with h | h <;> simp [h]
        obtain ⟨heq1, hg1_abs⟩ := hself hG₁
        obtain ⟨heq2, hg2_abs⟩ := hself hG₂
        have hbd1 : G₂ i j * (A i j + freeMask S A α i j * D₁ i j) ≤
            |A i j + freeMask S A α i j * D₁ i j| :=
          (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
            mul_le_of_le_one_left (abs_nonneg _) hg2_abs
        have hbd2 : G₁ i j * (A i j + freeMask S A α i j * D₂ i j) ≤
            |A i j + freeMask S A α i j * D₂ i j| :=
          (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
            mul_le_of_le_one_left (abs_nonneg _) hg1_abs
        linarith
      have hquad_lb := (inner_inv_sandwich_bounds_of_mem_loewnerBox hA.minEigenvalue_pos
        (loewnerBox_of_posDef hA) (D₁ - D₂)).1
      have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
        hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
      have hc2_pos : 0 < (hA.isHermitian.maxEigenvalue⁻¹) ^ 2 := by positivity
      have h1t_pos : 0 < 1 / t := by positivity
      have hquad_le0 : ⟪D₁ - D₂, A⁻¹ * (D₁ - D₂) * A⁻¹⟫_ℝ ≤ 0 := by nlinarith
      have hnorm_zero : ‖D₁ - D₂‖ ^ 2 ≤ 0 := by nlinarith
      have hnorm : ‖D₁ - D₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm_zero (sq_nonneg _))
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    · have : IsEmpty n := not_nonempty_iff.mp hn
      exact Subsingleton.elim D₁ D₂
  by_cases hn : Nonempty n
  · have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
    have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
      hmin_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
    let c : ℝ := hA.isHermitian.maxEigenvalue⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hmax_pos
    let R : ℝ := (2 * t / c ^ 2) * (‖glassoGrad S A‖ + α * A.entryL1Norm + 1) + 1
    have hR_pos : 0 < R := by
      have hl1A := entryL1Norm_nonneg A
      positivity
    let K : Set (Matrix n n ℝ) := Metric.closedBall (0 : Matrix n n ℝ) R
    have hK_ne : K.Nonempty := ⟨0, by simp [K, hR_pos.le]⟩
    have hK_comp : IsCompact K := isCompact_closedBall (0 : Matrix n n ℝ) R
    have hcont : Continuous (precondDirObj S α A t) := by
      have heq : precondDirObj S α A t = fun D : Matrix n n ℝ ↦
          glassoSmooth S A + ⟪glassoGrad S A, freeMask S A α ⊙ D⟫_ℝ +
            (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ + α * (A + freeMask S A α ⊙ D).entryL1Norm :=
        funext fun D ↦ precondDirObj_def S α A t D
      rw [heq]
      have hhad : Continuous (fun D : Matrix n n ℝ ↦ freeMask S A α ⊙ D) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
      have hmul : Continuous (fun D : Matrix n n ℝ ↦ A⁻¹ * D * A⁻¹) :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      refine ((continuous_const.add (continuous_const.inner hhad)).add
        (continuous_const.mul (continuous_id.inner hmul))).add
        (continuous_const.mul (continuous_entryL1Norm.comp (continuous_const.add hhad)))
    obtain ⟨DStar, hDStar_K, hmin_K⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    have hmin_all : IsMinOn (precondDirObj S α A t) Set.univ DStar := fun D _ ↦ by
      by_cases hmem : D ∈ K
      · exact hmin_K hmem
      · change precondDirObj S α A t DStar ≤ precondDirObj S α A t D
        have hgt : R < ‖D‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hmem
        have h0_le : precondDirObj S α A t DStar ≤ precondDirObj S α A t 0 :=
          hmin_K (by simp [K, hR_pos.le])
        have h0_val : precondDirObj S α A t 0 = glassoSmooth S A + α * A.entryL1Norm := by
          rw [precondDirObj_def, hadamard_zero, inner_zero_right, Matrix.mul_zero, Matrix.zero_mul,
            inner_zero_right, mul_zero, add_zero, add_zero, add_zero]
        have hcs : -(‖glassoGrad S A‖ * ‖D‖) ≤ ⟪glassoGrad S A, freeMask S A α ⊙ D⟫_ℝ := by
          have h1 := real_inner_le_norm (-glassoGrad S A) (freeMask S A α ⊙ D)
          rw [inner_neg_left, norm_neg] at h1
          have h2 : ‖glassoGrad S A‖ * ‖freeMask S A α ⊙ D‖ ≤ ‖glassoGrad S A‖ * ‖D‖ :=
            mul_le_mul_of_nonneg_left (frobenius_norm_hadamard_freeMask_le S A α D) (norm_nonneg _)
          linarith
        have hquad : c ^ 2 / (2 * t) * ‖D‖ ^ 2 ≤
            (1 / (2 * t)) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ := by
          have hlb := (inner_inv_sandwich_bounds_of_mem_loewnerBox hmin_pos
            (loewnerBox_of_posDef hA) D).1
          have hp : 0 < 1 / (2 * t) := by positivity
          have hm := mul_le_mul_of_nonneg_left hlb hp.le
          have heq : (1 / (2 * t)) * (c ^ 2 * ‖D‖ ^ 2) = c ^ 2 / (2 * t) * ‖D‖ ^ 2 := by
            dsimp [c]; ring
          linarith
        have hl1_nn : 0 ≤ α * (A + freeMask S A α ⊙ D).entryL1Norm :=
          mul_nonneg hα.le (entryL1Norm_nonneg _)
        have hquad_dom : ‖glassoGrad S A‖ * ‖D‖ + α * A.entryL1Norm ≤
            c ^ 2 / (2 * t) * ‖D‖ ^ 2 := by
          have hc2t : 0 < c ^ 2 / (2 * t) := by positivity
          have hR1 : (2 * t / c ^ 2) * (‖glassoGrad S A‖ + α * A.entryL1Norm + 1) ≤ ‖D‖ := by
            have : (2 * t / c ^ 2) * (‖glassoGrad S A‖ + α * A.entryL1Norm + 1) < R := by
              dsimp [R]; linarith
            linarith
          have h1 : ‖glassoGrad S A‖ + α * A.entryL1Norm + 1 ≤ c ^ 2 / (2 * t) * ‖D‖ := by
            have hm := mul_le_mul_of_nonneg_left hR1 hc2t.le
            have hcancel : c ^ 2 / (2 * t) * ((2 * t / c ^ 2) *
                (‖glassoGrad S A‖ + α * A.entryL1Norm + 1)) =
                ‖glassoGrad S A‖ + α * A.entryL1Norm + 1 := by
              field_simp [ht.ne', hc_pos.ne']
            linarith
          have hl1A : 0 ≤ α * A.entryL1Norm := mul_nonneg hα.le (entryL1Norm_nonneg A)
          have hD_rhs : 0 ≤ (2 * t / c ^ 2) * (‖glassoGrad S A‖ + α * A.entryL1Norm + 1) := by
            positivity
          have hD1 : 1 ≤ ‖D‖ := by dsimp [R] at hgt; linarith
          have hmulD := mul_le_mul_of_nonneg_right h1 (norm_nonneg D)
          have hmul_sq : (c ^ 2 / (2 * t) * ‖D‖) * ‖D‖ = c ^ 2 / (2 * t) * ‖D‖ ^ 2 := by ring
          have h1_le : α * A.entryL1Norm ≤ (α * A.entryL1Norm + 1) * ‖D‖ := by
            nlinarith
          nlinarith
        have hobj_ge : precondDirObj S α A t 0 ≤ precondDirObj S α A t D := by
          rw [h0_val, precondDirObj_def]
          linarith
        exact h0_le.trans hobj_ge
    refine ⟨DStar, (isPistaDir_iff_isMinOn_precondDirObj hA hα ht DStar).mpr hmin_all,
      fun D hD ↦ huniq D DStar hD ((isPistaDir_iff_isMinOn_precondDirObj hA hα ht DStar).mpr
        hmin_all)⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hmin0 : IsMinOn (precondDirObj S α A t) Set.univ (0 : Matrix n n ℝ) := fun D _ ↦ by
      change precondDirObj S α A t 0 ≤ precondDirObj S α A t D
      rw [Subsingleton.elim D 0]
    exact ⟨0, (isPistaDir_iff_isMinOn_precondDirObj hA hα ht 0).mpr hmin0,
      fun D _ ↦ Subsingleton.elim D 0⟩

/-- Exact equivalence between the preconditioned subgradient inclusion
$0 \in \partial P(\Delta; t)$ (`IsPistaDir S A α t (A * Δ * A)`, Eqs. `\ref{eq:quasi_grad}`–
`\ref{eq:delta_grad}`) and global minimization of `precondSubproblemObj S α A t`
(Eq. `\ref{eq:eq_quasi_newton}`). -/
theorem isPistaDir_conj_iff_isMinOn_precondSubproblemObj {S A : Matrix n n ℝ} (hA : A.PosDef)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (Δ : Matrix n n ℝ) :
    IsPistaDir S A α t (A * Δ * A) ↔ IsMinOn (precondSubproblemObj S α A t) Set.univ Δ :=
  (isPistaDir_iff_isMinOn_precondDirObj hA hα ht (A * Δ * A)).trans
    (isMinOn_precondSubproblemObj_iff S α hA t Δ).symm

/-- **Existence and uniqueness of the preconditioned subproblem minimizer** $\Delta^{(k)}$
solving Eq. `\ref{eq:eq_quasi_newton}` for `A.PosDef`, `0 < α`, and `0 < t`. -/
theorem existsUnique_isMinOn_precondSubproblemObj {S A : Matrix n n ℝ} (hA : A.PosDef)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∃! Δ : Matrix n n ℝ, IsMinOn (precondSubproblemObj S α A t) Set.univ Δ := by
  obtain ⟨D, hD, hDuniq⟩ := existsUnique_pistaExactDir (S := S) hA hα ht
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hconj : A * (A⁻¹ * D * A⁻¹) * A = D := by
    calc A * (A⁻¹ * D * A⁻¹) * A = (A * A⁻¹) * D * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
      _ = 1 * D * 1 := by rw [mul_nonsing_inv A hunit, nonsing_inv_mul A hunit]
      _ = D := by rw [one_mul, mul_one]
  refine ⟨A⁻¹ * D * A⁻¹, ?_, fun Δ hΔ ↦ ?_⟩
  · refine (isPistaDir_conj_iff_isMinOn_precondSubproblemObj hA hα ht (A⁻¹ * D * A⁻¹)).mp ?_
    rwa [hconj]
  · have hD' : IsPistaDir S A α t (A * Δ * A) :=
      (isPistaDir_conj_iff_isMinOn_precondSubproblemObj hA hα ht Δ).mpr hΔ
    have heq : A * Δ * A = D := hDuniq (A * Δ * A) hD'
    calc Δ = 1 * Δ * 1 := by rw [one_mul, mul_one]
      _ = (A⁻¹ * A) * Δ * (A * A⁻¹) := by rw [nonsing_inv_mul A hunit, mul_nonsing_inv A hunit]
      _ = A⁻¹ * (A * Δ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * D * A⁻¹ := by rw [heq]

/-- The unique exact pISTA descent direction $D_t^*$ at iterate `A` (defined as `0` outside the
positive-definite / positive-parameter domain). -/
def pistaExactDir (S A : Matrix n n ℝ) (α t : ℝ) : Matrix n n ℝ := by
  classical
  exact if h : A.PosDef ∧ 0 < α ∧ 0 < t then
    (existsUnique_pistaExactDir (S := S) h.1 h.2.1 h.2.2).choose
  else 0

/-- Specification of `pistaExactDir`: when `A.PosDef`, `0 < α`, and `0 < t`, `pistaExactDir S A α t`
satisfies `IsPistaDir S A α t`. -/
theorem pistaExactDir_spec {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) : IsPistaDir S A α t (pistaExactDir S A α t) := by
  classical
  dsimp [pistaExactDir]
  split_ifs with h'
  · exact (existsUnique_pistaExactDir (S := S) h'.1 h'.2.1 h'.2.2).choose_spec.1
  · exact False.elim (h' ⟨hA, hα, ht⟩)

/-- Uniqueness characterization of `pistaExactDir`. -/
theorem eq_pistaExactDir_of_isPistaDir {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) {D : Matrix n n ℝ} (hD : IsPistaDir S A α t D) :
    D = pistaExactDir S A α t :=
  (existsUnique_pistaExactDir hA hα ht).unique hD (pistaExactDir_spec hA hα ht)

/-- When `S` is symmetric, `A` is positive definite, `0 < α`, and `0 < t`, the exact pISTA
direction `pistaExactDir S A α t` is symmetric. -/
theorem isSymm_pistaExactDir {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) : (pistaExactDir S A α t).IsSymm := by
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hM : (freeMask S A α).IsSymm := isSymm_freeMask hS hAsymm α
  have hG : (glassoGrad S A).IsSymm := isSymm_glassoGrad hS hAsymm
  have hAinv : A⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hAsymm.eq]
  have hobj_tr : ∀ X : Matrix n n ℝ,
      precondDirObj S α A t Xᵀ = precondDirObj S α A t X := fun X ↦ by
    have hin1 : ⟪glassoGrad S A, freeMask S A α ⊙ Xᵀ⟫_ℝ =
        ⟪glassoGrad S A, freeMask S A α ⊙ X⟫_ℝ := by
      rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hGij : glassoGrad S A i j = glassoGrad S A j i := by
        simpa [transpose_apply] using congrFun (congrFun hG.eq j) i
      have hMij : freeMask S A α i j = freeMask S A α j i := by
        simpa [transpose_apply] using congrFun (congrFun hM.eq j) i
      simp only [hadamard_apply, transpose_apply, hGij, hMij]
    have hin2 : ⟪Xᵀ, A⁻¹ * Xᵀ * A⁻¹⟫_ℝ = ⟪X, A⁻¹ * X * A⁻¹⟫_ℝ := by
      have htr_prod : (A⁻¹ * X * A⁻¹)ᵀ = A⁻¹ * Xᵀ * A⁻¹ := by
        rw [transpose_mul, transpose_mul, hAinv.eq, Matrix.mul_assoc]
      rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have he : (A⁻¹ * Xᵀ * A⁻¹) i j = (A⁻¹ * X * A⁻¹) j i := by
        simpa [transpose_apply] using congrFun (congrFun htr_prod.symm i) j
      rw [transpose_apply, he]
    have hl1 : (A + freeMask S A α ⊙ Xᵀ).entryL1Norm =
        (A + freeMask S A α ⊙ X).entryL1Norm := by
      rw [entryL1Norm_def, entryL1Norm_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hAij : A i j = A j i := by
        simpa [transpose_apply] using congrFun (congrFun hAsymm.eq j) i
      have hMij : freeMask S A α i j = freeMask S A α j i := by
        simpa [transpose_apply] using congrFun (congrFun hM.eq j) i
      simp only [Matrix.add_apply, hadamard_apply, transpose_apply, hAij, hMij]
    rw [precondDirObj_def, precondDirObj_def, hin1, hin2, hl1]
  have hmin : IsMinOn (precondDirObj S α A t) Set.univ (pistaExactDir S A α t) :=
    (isPistaDir_iff_isMinOn_precondDirObj hA hα ht _).mp (pistaExactDir_spec hA hα ht)
  have hmin_tr : IsMinOn (precondDirObj S α A t) Set.univ (pistaExactDir S A α t)ᵀ := by
    intro Y _
    change precondDirObj S α A t (pistaExactDir S A α t)ᵀ ≤ precondDirObj S α A t Y
    rw [hobj_tr]
    exact hmin (Set.mem_univ Y)
  have hdir_tr : IsPistaDir S A α t (pistaExactDir S A α t)ᵀ :=
    (isPistaDir_iff_isMinOn_precondDirObj hA hα ht _).mpr hmin_tr
  exact eq_pistaExactDir_of_isPistaDir hA hα ht hdir_tr

/-- Exact $\ell_1$ subgradient paired with `pistaExactDir S A α t` (defined as `0` outside the
positive-definite / positive-parameter domain). -/
def pistaExactSubgrad (S A : Matrix n n ℝ) (α t : ℝ) : Matrix n n ℝ := by
  classical
  exact if h : A.PosDef ∧ 0 < α ∧ 0 < t then
    (pistaExactDir_spec (S := S) h.1 h.2.1 h.2.2).choose
  else 0

/-- Specification of `pistaExactSubgrad`: it lies in `l1SubdiffSet A (M ⊙ D_t^*)` and satisfies
`pistaResidual S A α t D_t^* G_t^* = 0`. -/
theorem pistaExactSubgrad_spec {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    pistaExactSubgrad S A α t ∈
        l1SubdiffSet A (freeMask S A α ⊙ pistaExactDir S A α t) ∧
      pistaResidual S A α t (pistaExactDir S A α t) (pistaExactSubgrad S A α t) = 0 := by
  classical
  dsimp [pistaExactSubgrad]
  split_ifs with h'
  · exact (pistaExactDir_spec (S := S) h'.1 h'.2.1 h'.2.2).choose_spec
  · exact False.elim (h' ⟨hA, hα, ht⟩)

/-- When `S` is symmetric, `A.PosDef`, `0 < α`, and `0 < t`, the masked exact subgradient
`pistaExactSubgrad S A α t ⊙ freeMask S A α` is symmetric. -/
theorem isSymm_pistaExactSubgrad_hadamard_freeMask {S A : Matrix n n ℝ} (hS : S.IsSymm)
    (hA : A.PosDef) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (pistaExactSubgrad S A α t ⊙ freeMask S A α).IsSymm := by
  have hinv := inv_conj_residual_eq hA (pistaExactSubgrad_spec (S := S) hA hα ht).2
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hDsymm := isSymm_pistaExactDir hS hA hα ht
  have hAinv : A⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hAsymm.eq]
  have hGsymm : (glassoGrad S A).IsSymm := isSymm_glassoGrad hS hAsymm
  have hMsymm : (freeMask S A α).IsSymm := isSymm_freeMask hS hAsymm α
  have hsym_lhs :
      (glassoGrad S A ⊙ freeMask S A α + (1 / t) • (A⁻¹ * pistaExactDir S A α t * A⁻¹)).IsSymm := by
    refine IsSymm.add ?_ ?_
    · rw [IsSymm, transpose_hadamard, hGsymm.eq, hMsymm.eq]
    · rw [IsSymm, transpose_smul, transpose_mul, transpose_mul, hAinv.eq, hDsymm.eq,
        Matrix.mul_assoc]
  have heq : pistaExactSubgrad S A α t ⊙ freeMask S A α =
      -(α⁻¹) • (glassoGrad S A ⊙ freeMask S A α +
        (1 / t) • (A⁻¹ * pistaExactDir S A α t * A⁻¹)) := by
    have hneg : α • (pistaExactSubgrad S A α t ⊙ freeMask S A α) =
        -(glassoGrad S A ⊙ freeMask S A α + (1 / t) • (A⁻¹ * pistaExactDir S A α t * A⁻¹)) := by
      exact eq_neg_of_add_eq_zero_right hinv
    calc pistaExactSubgrad S A α t ⊙ freeMask S A α
        = α⁻¹ • (α • (pistaExactSubgrad S A α t ⊙ freeMask S A α)) := by
          rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      _ = α⁻¹ • -(glassoGrad S A ⊙ freeMask S A α +
            (1 / t) • (A⁻¹ * pistaExactDir S A α t * A⁻¹)) := by rw [hneg]
      _ = -(α⁻¹) • (glassoGrad S A ⊙ freeMask S A α +
            (1 / t) • (A⁻¹ * pistaExactDir S A α t * A⁻¹)) := by rw [smul_neg, neg_smul]
  rw [heq, IsSymm, transpose_smul, hsym_lhs.eq]

end Subproblem

end Papers.arxiv_2205_10027
