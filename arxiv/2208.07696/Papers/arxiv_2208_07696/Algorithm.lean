/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Oskar Mathiasen,
   "BBP-type formulas -- an elementary approach", arXiv:2208.07696,
   https://arxiv.org/abs/2208.07696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BBPFormula
public import PaperLib.NumberTheory.GeometryOfNumbers.LLLApprox
public import Mathlib.Algebra.Order.Round
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Integral

/-!
# An LLL-Based Algorithm for Searching BBP-Type Identities

This module formalizes Section 3 (together with the parameter-sensitivity remark in Section 4) of
S. Kristensen and O. Mathiasen, *"BBP-type formulas — an elementary approach"*
(`arXiv:2208.07696v1`), excluding the Lafont null formula (`\eqref{eq:lafont}`), which belongs to
`IntegerBases.lean`.

## Main declarations

* **LLL lattice & target approximations**:
  `Papers.arxiv_2208_07696.lllLatticeMatrix`,
  `Papers.arxiv_2208_07696.lllLatticeMatrix_def`,
  `Papers.arxiv_2208_07696.lllLatticeMatrix_apply`,
  `Papers.arxiv_2208_07696.bbpTargetVec`,
  `Papers.arxiv_2208_07696.bbpTargetVec_def`,
  `Papers.arxiv_2208_07696.bbpTargetVec_apply`,
  `Papers.arxiv_2208_07696.bbpTargetVec_eq_arg`,
  `Papers.arxiv_2208_07696.bbp_sum_ctb_eq_sum_bbpTargetVec`,
  `Papers.arxiv_2208_07696.bbpTargetApproxVec`,
  `Papers.arxiv_2208_07696.bbpTargetApproxVec_def`,
  `Papers.arxiv_2208_07696.bbpTargetApproxVec_apply`,
  `Papers.arxiv_2208_07696.bbpTargetExtVec`,
  `Papers.arxiv_2208_07696.bbpTargetExtVec_def`,
  `Papers.arxiv_2208_07696.bbpTargetExtVec_apply`,
  `Papers.arxiv_2208_07696.bbpTargetExtApproxVec`,
  `Papers.arxiv_2208_07696.bbpTargetExtApproxVec_def`,
  `Papers.arxiv_2208_07696.bbpTargetExtApproxVec_apply`,
  `Papers.arxiv_2208_07696.linearIndependent_colVec_lllLatticeMatrix`,
  `Papers.arxiv_2208_07696.comb_colVec_lllLatticeMatrix`,
  `Papers.arxiv_2208_07696.norm_sq_comb_colVec_lllLatticeMatrix`.
* **LLL existence & SVP bound**:
  `Papers.arxiv_2208_07696.exists_lllReduced_relation`,
  `Papers.arxiv_2208_07696.exists_lllReduced_relation_three_fourths`.
* **Rounding & linear-relation error bound**:
  `Papers.arxiv_2208_07696.lll_relation_abs_sum_le`,
  `Papers.arxiv_2208_07696.lll_step245_sum_abs_counterexample`.
* **Algebraic conjugate verification, algebraicity & branch-cut guard**:
  `Papers.arxiv_2208_07696.alg_verify_forward`,
  `Papers.arxiv_2208_07696.alg_verify_forward_circle`,
  `Papers.arxiv_2208_07696.alg_verify_sound_of_bound`,
  `Papers.arxiv_2208_07696.bbp_alg_verify_sound_of_bound`,
  `Papers.arxiv_2208_07696.bbp_alg_verify_sound_of_lll_bound`,
  `Papers.arxiv_2208_07696.alg_verify_localization_necessary`,
  `Papers.arxiv_2208_07696.arg_sum_branch_cut_counterexample`,
  `Papers.arxiv_2208_07696.isAlgebraic_exp_rat_mul_two_pi_I`,
  `Papers.arxiv_2208_07696.isAlgebraic_circle_point`,
  `Papers.arxiv_2208_07696.isAlgebraic_prod_zpow`,
  `Papers.arxiv_2208_07696.isAlgebraic_prod_conj_zpow`.
* **Gram-matrix independence check**:
  `Papers.arxiv_2208_07696.linearIndependent_iff_gram_det_ne_zero`,
  `Papers.arxiv_2208_07696.gram_matrix_ne_zero_of_dependent`.
* **Parameter sensitivity & joint intended-domain non-vacuity**:
  `Papers.arxiv_2208_07696.lll_param_sensitivity_exact_bound`,
  `Papers.arxiv_2208_07696.lll_param_sensitivity_witness`,
  `Papers.arxiv_2208_07696.algorithm_intended_domain_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 223–278) and
Section 4 (line 447):
* **Algorithm Steps 1–5 (L227–232)**:
  `bbpTargetVec`, `bbpTargetApproxVec`, `exists_lllReduced_relation`, `lll_relation_abs_sum_le`,
  `alg_verify_sound_of_bound`, `bbp_alg_verify_sound_of_lll_bound`.
* **Algorithm Step 6 (L233)**:
  `linearIndependent_iff_gram_det_ne_zero`, `gram_matrix_ne_zero_of_dependent`.
* **LLL lattice `Λ ⊆ ℝ^{n+1}` and extended lattice for constants like `π` (L237–242, L258)**:
  `lllLatticeMatrix`, `bbpTargetExtVec`, `bbpTargetExtApproxVec`,
  `linearIndependent_colVec_lllLatticeMatrix`, `comb_colVec_lllLatticeMatrix`,
  `norm_sq_comb_colVec_lllLatticeMatrix`, `exists_lllReduced_relation_three_fourths`.
* **Approximation error bound (L243–256)**:
  `lll_relation_abs_sum_le`, `lll_step245_sum_abs_counterexample`.
* **Exact algebraic conjugate verification & algebraicity (L260–274; L266, L274)**:
  `alg_verify_forward`, `alg_verify_forward_circle`, `alg_verify_sound_of_bound`,
  `bbp_alg_verify_sound_of_bound`, `alg_verify_localization_necessary`,
  `arg_sum_branch_cut_counterexample`, `isAlgebraic_exp_rat_mul_two_pi_I`,
  `isAlgebraic_circle_point`, `isAlgebraic_prod_zpow`, `isAlgebraic_prod_conj_zpow`.
* **Parameter sensitivity in `N` (L447)**:
  `lll_param_sensitivity_exact_bound`, `lll_param_sensitivity_witness`.
* **Joint non-vacuity on Ferguson–Bailey–Arno parameters (`b = 8, r = 1 / √2`)**:
  `algorithm_intended_domain_witness`.

## Formalization Notes

1. **Line 233 (Gram matrix "is zero" vs singular)**: The paper checks linear independence of
   vectors by asking "whether the Gram matrix of any selection of vectors is zero". The Gram
   matrix `Vᵀ * V` of linearly dependent nonzero vectors is singular (`(Vᵀ * V).det = 0`), not
   necessarily the zero matrix (`gram_matrix_ne_zero_of_dependent`), while linear independence is
   equivalent to `(Vᵀ * V).det ≠ 0` (`linearIndependent_iff_gram_det_ne_zero`).
2. **Lines 245–246 (`|∑ a_i|` vs `∑ |a_i|` in intermediate steps)**: The proof pulls `N * ε` and
   `1 / 2` outside `|∑ a_i * ...|` as `|∑ a_i|` rather than `∑ |a_i|`, which fails already for
   `a = ![1, -1]` (`lll_step245_sum_abs_counterexample`). The final bound at line 254
   (`|∑ a_i x_i| ≤ s / N + |s| * ε`) remains unconditionally true for integer vectors `a` via
   `|z| ≤ z ^ 2` for `z : ℤ` (`lll_relation_abs_sum_le`).
3. **Line 268 & line 272 (branch cut & `< π` localization)**: The intermediate equalities
   `∑ a_i * arg (c_i) = ∑ arg (c_i ^ a_i) = arg (∏ c_i ^ a_i)` fail modulo `2 * π` due to the
   principal branch cut of `Complex.arg` (`arg_sum_branch_cut_counterexample`). Moreover, the
   conjugate equality `∏ c_i ^ a_i = ∏ conj (c_i) ^ a_i` only guarantees `∑ a_i * arg (c_i) ∈ πℤ`
   (`alg_verify_localization_necessary`); concluding `∑ a_i * arg (c_i) = b * π` requires a strict
   localization bound `|∑ a_i * arg (c_i) - b * π| < π` (`alg_verify_sound_of_bound`).
-/

public section

namespace Papers.arxiv_2208_07696

open Real
open scoped Matrix

/-! ### LLL Lattice Matrix and BBP Target Vectors -/

section Lattice

/-- The integer basis matrix of the LLL search lattice `Λ ⊆ ℝ^{n+1}` associated to rounded
integer targets `m : Fin n → ℤ`: its `j`-th column has `1` in coordinate `j`, `m j` in the final
coordinate `n`, and `0` elsewhere. -/
def lllLatticeMatrix {n : ℕ} (m : Fin n → ℤ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of fun r j ↦ if r.1 = j.1 then 1 else if r.1 = n then m j else 0

/-- Definitional unfolding of `lllLatticeMatrix`. -/
theorem lllLatticeMatrix_def {n : ℕ} (m : Fin n → ℤ) :
    lllLatticeMatrix m =
      Matrix.of fun r j ↦ if r.1 = j.1 then 1 else if r.1 = n then m j else 0 := by rfl

/-- Entrywise evaluation of `lllLatticeMatrix`. -/
@[simp, grind =]
theorem lllLatticeMatrix_apply {n : ℕ} (m : Fin n → ℤ) (r : Fin (n + 1)) (j : Fin n) :
    lllLatticeMatrix m r j = if r.1 = j.1 then 1 else if r.1 = n then m j else 0 := by rfl

/-- The vector of target BBP values `x_i = Real.bbp 1 (1 / r ^ b) (Real.ctb b r (i + 1))` for
`i : Fin (b / 2 - 1)` (corresponding to `a = 1, ..., b / 2 - 1`). -/
noncomputable def bbpTargetVec (b : ℕ) (r : ℝ) : Fin (b / 2 - 1) → ℝ :=
  fun i ↦ Real.bbp 1 (1 / r ^ b) (Real.ctb b r ((i.1 + 1 : ℕ) : ℤ))

/-- Definitional unfolding of `bbpTargetVec`. -/
theorem bbpTargetVec_def (b : ℕ) (r : ℝ) :
    bbpTargetVec b r = fun i ↦ Real.bbp 1 (1 / r ^ b) (Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) := by
  rfl

/-- Coordinatewise evaluation of `bbpTargetVec`. -/
@[simp, grind =]
theorem bbpTargetVec_apply (b : ℕ) (r : ℝ) (i : Fin (b / 2 - 1)) :
    bbpTargetVec b r i = Real.bbp 1 (1 / r ^ b) (Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) := by rfl

/-- When `b > 0` is even and `0 < r < 1`, each entry of `bbpTargetVec b r` equals the complex
argument `Complex.arg (1 + r * exp (I * (i + 1) / b * 2π))`. -/
theorem bbpTargetVec_eq_arg {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (i : Fin (b / 2 - 1)) :
    bbpTargetVec b r i =
      Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I *
        ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / b * (2 * π)))) := by
  rw [bbpTargetVec_apply]
  exact (Real.arg_one_add_mul_exp_I_eq_bbp hb h2 hr0 hr1 ((i.1 + 1 : ℕ) : ℤ)).symm

/-- For `b > 0` and `0 < r < 1`, an integer linear combination of `Real.ctb b r (i + 1)` vectors
maps under `Real.bbp 1 (1 / r ^ b)` to the linear combination of `bbpTargetVec b r`. -/
theorem bbp_sum_ctb_eq_sum_bbpTargetVec {b : ℕ} (hb : 0 < b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : Fin (b / 2 - 1) → ℤ) :
    Real.bbp 1 (1 / r ^ b) (∑ i : Fin (b / 2 - 1),
        (a i : ℝ) • Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) =
      ∑ i : Fin (b / 2 - 1), (a i : ℝ) * bbpTargetVec b r i := by
  have hbase : 1 < |1 / r ^ b| := by
    rw [abs_of_pos (one_div_pos.mpr (pow_pos hr0 b))]
    exact one_lt_one_div (pow_pos hr0 b) (pow_lt_one₀ hr0.le hr1 hb.ne')
  rw [Real.bbp_sum 1 hbase Finset.univ (fun i ↦ (a i : ℝ))
    (fun i ↦ Real.ctb b r ((i.1 + 1 : ℕ) : ℤ))]
  simp only [bbpTargetVec_apply]

/-- The rounded integer vector `m_i = round (N * xhat_i)` built from rational approximations
`xhat : Fin (b / 2 - 1) → ℚ` and scaling integer `N`. -/
noncomputable def bbpTargetApproxVec (b : ℕ) (xhat : Fin (b / 2 - 1) → ℚ) (N : ℤ) :
    Fin (b / 2 - 1) → ℤ :=
  fun i ↦ round ((N : ℝ) * xhat i)

/-- Definitional unfolding of `bbpTargetApproxVec`. -/
theorem bbpTargetApproxVec_def (b : ℕ) (xhat : Fin (b / 2 - 1) → ℚ) (N : ℤ) :
    bbpTargetApproxVec b xhat N = fun i ↦ round ((N : ℝ) * xhat i) := by rfl

/-- Coordinatewise evaluation of `bbpTargetApproxVec`. -/
@[simp, grind =]
theorem bbpTargetApproxVec_apply (b : ℕ) (xhat : Fin (b / 2 - 1) → ℚ) (N : ℤ)
    (i : Fin (b / 2 - 1)) :
    bbpTargetApproxVec b xhat N i = round ((N : ℝ) * xhat i) := by rfl

/-- Extended target vector of length `b / 2` appending an extra target constant `c : ℝ` (such as
`π`) after the `b / 2 - 1` `bbpTargetVec` entries. -/
noncomputable def bbpTargetExtVec (b : ℕ) (r c : ℝ) : Fin (b / 2) → ℝ :=
  fun i ↦ if hi : i.1 < b / 2 - 1 then bbpTargetVec b r ⟨i.1, hi⟩ else c

/-- Definitional unfolding of `bbpTargetExtVec`. -/
theorem bbpTargetExtVec_def (b : ℕ) (r c : ℝ) :
    bbpTargetExtVec b r c =
      fun i ↦ if hi : i.1 < b / 2 - 1 then bbpTargetVec b r ⟨i.1, hi⟩ else c := by rfl

/-- Coordinatewise evaluation of `bbpTargetExtVec`. -/
@[simp, grind =]
theorem bbpTargetExtVec_apply (b : ℕ) (r c : ℝ) (i : Fin (b / 2)) :
    bbpTargetExtVec b r c i =
      if hi : i.1 < b / 2 - 1 then bbpTargetVec b r ⟨i.1, hi⟩ else c := by rfl

/-- Extended rounded integer vector of length `b / 2` appending `round (N * cHat)` for an extra
constant approximation `cHat : ℚ`. -/
noncomputable def bbpTargetExtApproxVec (b : ℕ) (xhat : Fin (b / 2 - 1) → ℚ) (cHat : ℚ)
    (N : ℤ) : Fin (b / 2) → ℤ :=
  fun i ↦ if hi : i.1 < b / 2 - 1 then round ((N : ℝ) * xhat ⟨i.1, hi⟩)
    else round ((N : ℝ) * cHat)

/-- Definitional unfolding of `bbpTargetExtApproxVec`. -/
theorem bbpTargetExtApproxVec_def (b : ℕ) (xhat : Fin (b / 2 - 1) → ℚ) (cHat : ℚ) (N : ℤ) :
    bbpTargetExtApproxVec b xhat cHat N =
      fun i ↦ if hi : i.1 < b / 2 - 1 then round ((N : ℝ) * xhat ⟨i.1, hi⟩)
        else round ((N : ℝ) * cHat) := by rfl

/-- Coordinatewise evaluation of `bbpTargetExtApproxVec`. -/
@[simp, grind =]
theorem bbpTargetExtApproxVec_apply (b : ℕ) (xhat : Fin (b / 2 - 1) → ℚ) (cHat : ℚ) (N : ℤ)
    (i : Fin (b / 2)) :
    bbpTargetExtApproxVec b xhat cHat N i =
      if hi : i.1 < b / 2 - 1 then round ((N : ℝ) * xhat ⟨i.1, hi⟩)
        else round ((N : ℝ) * cHat) := by rfl

private lemma comb_colVec_lllLatticeMatrix_real {n : ℕ} (m : Fin n → ℤ) (c : Fin n → ℝ) :
    (∀ (r : Fin (n + 1)) (hr : r.1 < n),
      (∑ j : Fin n, c j • (lllLatticeMatrix m).colVec j) r = c ⟨r.1, hr⟩) ∧
    (∑ j : Fin n, c j • (lllLatticeMatrix m).colVec j) (Fin.last n) =
      ∑ j : Fin n, c j * (m j : ℝ) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ⟨r.1, hr⟩]
    · simp [Matrix.colVec_apply, lllLatticeMatrix_apply]
    · intro j _ hjn
      have hne : r.1 ≠ j.1 := fun heq ↦ hjn (Fin.ext heq.symm)
      simp [Matrix.colVec_apply, lllLatticeMatrix_apply, hne, hr.ne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.colVec_apply, lllLatticeMatrix_apply, j.2.ne']

/-- The columns of `lllLatticeMatrix m` are linearly independent over `ℝ` for every `n` and `m`. -/
theorem linearIndependent_colVec_lllLatticeMatrix {n : ℕ} (m : Fin n → ℤ) :
    LinearIndependent ℝ (lllLatticeMatrix m).colVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcoord := (comb_colVec_lllLatticeMatrix_real m c).1 j.castSucc j.2
  rw [hc, PiLp.zero_apply] at hcoord
  simpa using hcoord.symm

/-- Any integer linear combination `∑ j, a j • v_j` of the columns of `lllLatticeMatrix m` has
entry `a j` in coordinates `< n` and `∑ j, a j * m j` in the final coordinate `n`. -/
theorem comb_colVec_lllLatticeMatrix {n : ℕ} (m a : Fin n → ℤ) :
    (∀ (r : Fin (n + 1)) (hr : r.1 < n),
      (∑ j : Fin n, (a j : ℝ) • (lllLatticeMatrix m).colVec j) r = (a ⟨r.1, hr⟩ : ℝ)) ∧
    (∑ j : Fin n, (a j : ℝ) • (lllLatticeMatrix m).colVec j) (Fin.last n) =
      ∑ j : Fin n, (a j : ℝ) * (m j : ℝ) :=
  comb_colVec_lllLatticeMatrix_real m (fun j ↦ (a j : ℝ))

/-- The squared Euclidean norm of `∑ j, a j • v_j` equals
`∑ j, (a j) ^ 2 + (∑ j, a j * m j) ^ 2`. -/
theorem norm_sq_comb_colVec_lllLatticeMatrix {n : ℕ} (m a : Fin n → ℤ) :
    ‖∑ j : Fin n, (a j : ℝ) • (lllLatticeMatrix m).colVec j‖ ^ 2 =
      ∑ j : Fin n, (a j : ℝ) ^ 2 + (∑ j : Fin n, (a j : ℝ) * (m j : ℝ)) ^ 2 := by
  have hcomb := comb_colVec_lllLatticeMatrix m a
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hcomb.1 j.castSucc j.2
    simp only [Fin.val_castSucc, Fin.eta] at hj
    rw [star_trivial, hj, sq]
  · rw [star_trivial, hcomb.2, sq]

end Lattice

/-! ### LLL Existence and SVP Approximation Bound for `Λ` -/

section LLLSearch

private lemma gl_col_ne_zero {n : ℕ} (hn : 0 < n) (U : GL (Fin n) ℤ) :
    (fun j : Fin n ↦ (U : Matrix (Fin n) (Fin n) ℤ) j ⟨0, hn⟩) ≠ 0 := by
  intro hzero
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M ⟨0, hn⟩ ⟨0, hn⟩) U.inv_mul
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hsum : ∑ k : Fin n, ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) ⟨0, hn⟩ k *
      (U : Matrix (Fin n) (Fin n) ℤ) k ⟨0, hn⟩ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := congrFun hzero k
    simp [hk]
  linarith

/-- For `n > 0`, `m : Fin n → ℤ`, and any Lovász parameter `δ ∈ (1 / 4, 1)`, there exists a
unimodular transformation `U ∈ GL_n(ℤ)` producing a `δ`-Lovász-reduced basis of `lllLatticeMatrix m`
whose first column `b₀` is a nonzero lattice vector with coefficients `a_j = U_{j,0}` satisfying
the `α(δ)^((n - 1) / 2)` shortest-vector approximation bound. -/
theorem exists_lllReduced_relation {n : ℕ} (hn : 0 < n) (m : Fin n → ℤ)
    {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ U : GL (Fin n) ℤ,
      ZLattice.IsLovaszReduced δ
        (lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ∧
      (fun j : Fin n ↦ (U : Matrix (Fin n) (Fin n) ℤ) j ⟨0, hn⟩) ≠ 0 ∧
      (lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩ =
        ∑ j : Fin n, ((U : Matrix (Fin n) (Fin n) ℤ) j ⟨0, hn⟩ : ℝ) •
          (lllLatticeMatrix m).colVec j ∧
      (fun r ↦ (lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩ r) ∈
        ((lllLatticeMatrix m).map (Int.cast : ℤ → ℝ)).colLattice ∧
      ∀ z : Fin n → ℤ, z ≠ 0 →
        ‖(lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩‖ ≤
          ZLattice.lovaszApproxBase δ ^ (((n - 1 : ℕ) : ℝ) / 2) *
            ‖∑ j : Fin n, (z j : ℝ) • (lllLatticeMatrix m).colVec j‖ := by
  obtain ⟨U, hred, hsvp⟩ := Matrix.exists_gl_isLovaszReduced_first_norm_le
    (lllLatticeMatrix m) (linearIndependent_colVec_lllLatticeMatrix m) hn hδ hδ1
  refine ⟨U, hred, gl_col_ne_zero hn U, ?_, ?_, hsvp⟩
  · exact Matrix.colVec_mul (lllLatticeMatrix m) (U : Matrix (Fin n) (Fin n) ℤ) ⟨0, hn⟩
  · rw [← Matrix.colLattice_map_mul_gl_eq (lllLatticeMatrix m) U, Matrix.mem_colLattice_iff]
    refine ⟨fun j ↦ if j = ⟨0, hn⟩ then 1 else 0, ?_⟩
    ext r
    simp [Matrix.mulVec, dotProduct, Matrix.colVec_apply]

/-- Classical `δ = 3 / 4` specialization of `exists_lllReduced_relation` (`lovaszApproxBase (3 / 4)
= 2`), giving both the `2^((n - 1) / 2)` norm bound and the `2^(n - 1)` squared-norm bound. -/
theorem exists_lllReduced_relation_three_fourths {n : ℕ} (hn : 0 < n) (m : Fin n → ℤ) :
    ∃ U : GL (Fin n) ℤ,
      ZLattice.IsLovaszReduced (3 / 4)
        (lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ∧
      (fun j : Fin n ↦ (U : Matrix (Fin n) (Fin n) ℤ) j ⟨0, hn⟩) ≠ 0 ∧
      (lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩ =
        ∑ j : Fin n, ((U : Matrix (Fin n) (Fin n) ℤ) j ⟨0, hn⟩ : ℝ) •
          (lllLatticeMatrix m).colVec j ∧
      (fun r ↦ (lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩ r) ∈
        ((lllLatticeMatrix m).map (Int.cast : ℤ → ℝ)).colLattice ∧
      (∀ z : Fin n → ℤ, z ≠ 0 →
        ‖(lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩‖ ≤
          (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) *
            ‖∑ j : Fin n, (z j : ℝ) • (lllLatticeMatrix m).colVec j‖) ∧
      ∀ z : Fin n → ℤ, z ≠ 0 →
        ‖(lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩‖ ^ 2 ≤
          (2 : ℝ) ^ (n - 1) *
            ‖∑ j : Fin n, (z j : ℝ) • (lllLatticeMatrix m).colVec j‖ ^ 2 := by
  obtain ⟨U, hred, hne, hmul, hmem, hsvp⟩ :=
    exists_lllReduced_relation hn m (δ := 3 / 4) (by norm_num) (by norm_num)
  rw [ZLattice.lovaszApproxBase_three_fourths] at hsvp
  refine ⟨U, hred, hne, hmul, hmem, hsvp, fun z hz ↦ ?_⟩
  have h1 := hsvp z hz
  have hsq : ‖(lllLatticeMatrix m * (U : Matrix (Fin n) (Fin n) ℤ)).colVec ⟨0, hn⟩‖ ^ 2 ≤
      ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) *
        ‖∑ j : Fin n, (z j : ℝ) • (lllLatticeMatrix m).colVec j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hpow : ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : (((n - 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((n - 1 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rwa [mul_pow, hpow] at hsq

end LLLSearch

/-! ### Rounding and Linear-Relation Error Bound (L243–255) -/

section ErrorBound

private lemma abs_int_cast_le_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    calc |(z : ℝ)| = 1 * |(z : ℝ)| := (one_mul _).symm
      _ ≤ |(z : ℝ)| * |(z : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (z : ℝ) ^ 2 := by rw [← sq, sq_abs]

/-- **LLL Rounding Error Bound**: For `N > 0`, `ε ≥ 0`, rational approximations `xhat` within
`ε` of `x`, rounded integer targets `m i = round (N * xhat i)`, and any integer coefficient vector
`a : Fin n → ℤ`, setting `s = ‖∑ i, a i • v_i‖ ^ 2` gives `|∑ i, a i * x i| ≤ s / N + |s| * ε`. -/
theorem lll_relation_abs_sum_le {n : ℕ} {N : ℤ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → ℝ) (xhat : Fin n → ℚ) (happrox : ∀ i : Fin n, |x i - xhat i| ≤ ε)
    (a : Fin n → ℤ) :
    let m : Fin n → ℤ := fun i ↦ round ((N : ℝ) * xhat i)
    let s : ℝ := ‖∑ i : Fin n, (a i : ℝ) • (lllLatticeMatrix m).colVec i‖ ^ 2
    |∑ i : Fin n, (a i : ℝ) * x i| ≤ s / (N : ℝ) + |s| * ε := by
  intro m s
  have hNpos : (0 : ℝ) < N := Int.cast_pos.mpr hN
  have hs_eq : s = ∑ i : Fin n, (a i : ℝ) ^ 2 + (∑ i : Fin n, (a i : ℝ) * (m i : ℝ)) ^ 2 :=
    norm_sq_comb_colVec_lllLatticeMatrix m a
  have hs_nonneg : 0 ≤ s := sq_nonneg _
  have hsum_abs_le : ∑ i : Fin n, |(a i : ℝ)| ≤ s := by
    calc ∑ i : Fin n, |(a i : ℝ)| ≤ ∑ i : Fin n, (a i : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ abs_int_cast_le_sq (a i)
      _ ≤ s := by rw [hs_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hdot_le : |∑ i : Fin n, (a i : ℝ) * (m i : ℝ)| ≤
      (∑ i : Fin n, (a i : ℝ) * (m i : ℝ)) ^ 2 := by
    have hcast : (∑ i : Fin n, (a i : ℝ) * (m i : ℝ)) = ((∑ i : Fin n, a i * m i : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact abs_int_cast_le_sq _
  have hmul : (N : ℝ) * |∑ i : Fin n, (a i : ℝ) * x i| ≤
      (N : ℝ) * ε * (∑ i : Fin n, |(a i : ℝ)|) +
      (1 / 2) * (∑ i : Fin n, |(a i : ℝ)|) +
      |∑ i : Fin n, (a i : ℝ) * (m i : ℝ)| := by
    rw [← abs_of_pos hNpos, ← abs_mul, Finset.mul_sum]
    have hsplit : ∑ i : Fin n, (N : ℝ) * ((a i : ℝ) * x i) =
        ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (x i - xhat i)) +
        ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * xhat i - m i) +
        ∑ i : Fin n, (a i : ℝ) * (m i : ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    have h1 : |∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (x i - xhat i))| ≤
        (N : ℝ) * ε * ∑ i : Fin n, |(a i : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_pos hNpos]
      calc |(a i : ℝ)| * ((N : ℝ) * |x i - xhat i|)
          ≤ |(a i : ℝ)| * ((N : ℝ) * ε) := by gcongr; exact happrox i
        _ = (N : ℝ) * ε * |(a i : ℝ)| := by ring
    have h2 : |∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * xhat i - m i)| ≤
        (1 / 2) * ∑ i : Fin n, |(a i : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_sub_round ((N : ℝ) * xhat i)) (abs_nonneg _)
    have htri := abs_add_le
      (∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (x i - xhat i)) +
        ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * xhat i - m i))
      (∑ i : Fin n, (a i : ℝ) * (m i : ℝ))
    have htri' := abs_add_le
      (∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (x i - xhat i)))
      (∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * xhat i - m i))
    rw [abs_of_pos hNpos]
    linarith
  have hhalf_sum : (1 / 2 : ℝ) * (∑ i : Fin n, |(a i : ℝ)|) +
      |∑ i : Fin n, (a i : ℝ) * (m i : ℝ)| ≤ s := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, |(a i : ℝ)| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hle1 : (1 / 2 : ℝ) * (∑ i : Fin n, |(a i : ℝ)|) ≤ ∑ i : Fin n, (a i : ℝ) ^ 2 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ abs_int_cast_le_sq (a i)
      linarith
    rw [hs_eq]
    exact add_le_add hle1 hdot_le
  have hcombined : (N : ℝ) * |∑ i : Fin n, (a i : ℝ) * x i| ≤ (N : ℝ) * ε * |s| + s := by
    rw [abs_of_nonneg hs_nonneg]
    have hNe_mul := mul_le_mul_of_nonneg_left hsum_abs_le (mul_nonneg hNpos.le hε)
    linarith
  have hdiv : |∑ i : Fin n, (a i : ℝ) * x i| ≤ (s + (N : ℝ) * ε * |s|) / (N : ℝ) :=
    (le_div_iff₀ hNpos).mpr (by linarith)
  have heq_rhs : (s + (N : ℝ) * ε * |s|) / (N : ℝ) = s / (N : ℝ) + |s| * ε := by
    field_simp [hNpos.ne']
  rwa [heq_rhs] at hdiv

/-- Counterexample showing that replacing `∑ |a_i|` with `|∑ a_i|` in intermediate rational
rounding bounds fails already for `n = 2`, `N = 1`, `ε = 1`, `a = ![1, -1]`, `x = ![1, 0]`,
`xhat = ![0, 0]`. -/
theorem lll_step245_sum_abs_counterexample :
    ∃ (N : ℤ) (ε : ℝ) (a : Fin 2 → ℤ) (x : Fin 2 → ℝ) (xhat : Fin 2 → ℚ),
      0 < N ∧ 0 < ε ∧ (∀ i : Fin 2, |x i - xhat i| ≤ ε) ∧
      (N : ℝ) * ε * |∑ i : Fin 2, (a i : ℝ)| + |∑ i : Fin 2, (a i : ℝ) * ((N : ℝ) * xhat i)| <
        (N : ℝ) * |∑ i : Fin 2, (a i : ℝ) * x i| ∧
      (N : ℝ) * ε * |∑ i : Fin 2, (a i : ℝ)| +
        |∑ i : Fin 2, (a i : ℝ) * (round ((N : ℝ) * xhat i) : ℝ)| +
        |∑ i : Fin 2, (a i : ℝ)| / 2 <
        (N : ℝ) * |∑ i : Fin 2, (a i : ℝ) * x i| := by
  refine ⟨1, 1, ![1, -1], ![1, 0], ![0, 0], by norm_num, by norm_num, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

end ErrorBound

/-! ### Exact Algebraic Verification Criterion and Branch-Cut Guard (L262–274) -/

section AlgVerify

/-- Forward direction of algebraic conjugate verification: if `c i ≠ 0` for all `i` and
`∑ i, a i * arg (c i) = b * π` for integers `a, b`, then `∏ i, c i ^ a i = ∏ i, conj (c i) ^ a i`.
-/
theorem alg_verify_forward {M : ℕ} {c : Fin M → ℂ} (hc : ∀ i, c i ≠ 0) (a : Fin M → ℤ) (b : ℤ)
    (hid : ∑ i : Fin M, (a i : ℝ) * Complex.arg (c i) = (b : ℝ) * π) :
    ∏ i : Fin M, c i ^ (a i) = ∏ i : Fin M, (starRingEnd ℂ (c i)) ^ (a i) :=
  (Real.prod_zpow_eq_conj_iff_exists_int_mul_pi hc a).mpr ⟨b, hid⟩

private lemma add_mul_exp_I_ne_zero {q : ℂ} {r : ℝ} (hr : |r| < ‖q‖) (θ : ℝ) :
    q + (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := by
  intro h
  have heq : (r : ℂ) * Complex.exp (Complex.I * θ) = -q := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = |r| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [heq, norm_neg] at hnorm
  linarith

/-- Circle specialization of `alg_verify_forward` for `c i = q + r * exp (I * θ i)` under the
nonvanishing disk guard `|r| < ‖q‖`. -/
theorem alg_verify_forward_circle {M : ℕ} (q : ℂ) {r : ℝ} (hr : |r| < ‖q‖) (θ : Fin M → ℝ)
    (a : Fin M → ℤ) (b : ℤ)
    (hid : ∑ i : Fin M, (a i : ℝ) *
      Complex.arg (q + (r : ℂ) * Complex.exp (Complex.I * θ i)) = (b : ℝ) * π) :
    ∏ i : Fin M, (q + (r : ℂ) * Complex.exp (Complex.I * θ i)) ^ (a i) =
      ∏ i : Fin M, (starRingEnd ℂ (q + (r : ℂ) * Complex.exp (Complex.I * θ i))) ^ (a i) :=
  alg_verify_forward (fun i ↦ add_mul_exp_I_ne_zero hr (θ i)) a b hid

/-- Soundness of algebraic conjugate verification under `< π` localization: conjugate product
equality together with `|∑ a_i arg (c_i) - b * π| < π` implies `∑ a_i arg (c_i) = b * π`. -/
theorem alg_verify_sound_of_bound {M : ℕ} {c : Fin M → ℂ} (hc : ∀ i, c i ≠ 0) (a : Fin M → ℤ)
    (b : ℤ)
    (hconj : ∏ i : Fin M, c i ^ (a i) = ∏ i : Fin M, (starRingEnd ℂ (c i)) ^ (a i))
    (hbound : |∑ i : Fin M, (a i : ℝ) * Complex.arg (c i) - (b : ℝ) * π| < π) :
    ∑ i : Fin M, (a i : ℝ) * Complex.arg (c i) = (b : ℝ) * π :=
  Real.sum_mul_arg_eq_int_mul_pi_of_prod_eq_conj hc a b hconj hbound

/-- BBP-series specialization of algebraic conjugate verification under `< π` localization. -/
theorem bbp_alg_verify_sound_of_bound {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : Fin (b / 2 - 1) → ℤ) (k : ℤ)
    (hconj :
      ∏ i : Fin (b / 2 - 1),
        (1 + (r : ℂ) * Complex.exp (Complex.I *
          ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / b * (2 * π)))) ^ (a i) =
      ∏ i : Fin (b / 2 - 1),
        (starRingEnd ℂ (1 + (r : ℂ) * Complex.exp (Complex.I *
          ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / b * (2 * π))))) ^ (a i))
    (hbound : |Real.bbp 1 (1 / r ^ b) (∑ i : Fin (b / 2 - 1),
        (a i : ℝ) • Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) - (k : ℝ) * π| < π) :
    Real.bbp 1 (1 / r ^ b) (∑ i : Fin (b / 2 - 1),
      (a i : ℝ) • Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) = (k : ℝ) * π :=
  Real.bbp_sum_eq_int_mul_pi_of_prod_eq_conj hb h2 hr0 hr1
    (fun i : Fin (b / 2 - 1) ↦ ((i.1 + 1 : ℕ) : ℤ)) a k hconj hbound

/-- End-to-end algorithmic soundness for null relations (`k = 0`) and target relations: when the
LLL rounding error bound `s / N + |s| * ε < π` holds on `(x_i)` (or extended vector with `-k * π`)
and the exact algebraic conjugate product equality holds, the exact BBP identity holds. -/
theorem bbp_alg_verify_sound_of_lll_bound {b : ℕ} (hb2 : 2 ≤ b) (h2 : Even b)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N : ℤ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (xhat : Fin (b / 2 - 1) → ℚ) (piHat : ℚ)
    (happrox : ∀ i : Fin (b / 2 - 1), |bbpTargetVec b r i - xhat i| ≤ ε)
    (hpiApprox : |π - piHat| ≤ ε) (a : Fin (b / 2 - 1) → ℤ) (k : ℤ)
    (hconj :
      ∏ i : Fin (b / 2 - 1),
        (1 + (r : ℂ) * Complex.exp (Complex.I *
          ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / b * (2 * π)))) ^ (a i) =
      ∏ i : Fin (b / 2 - 1),
        (starRingEnd ℂ (1 + (r : ℂ) * Complex.exp (Complex.I *
          ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / b * (2 * π))))) ^ (a i))
    (hlll :
      let m := bbpTargetExtApproxVec b xhat piHat N
      let aExt : Fin (b / 2) → ℤ := fun i ↦ if hi : i.1 < b / 2 - 1 then a ⟨i.1, hi⟩ else -k
      let s := ‖∑ i : Fin (b / 2), (aExt i : ℝ) • (lllLatticeMatrix m).colVec i‖ ^ 2
      s / (N : ℝ) + |s| * ε < π) :
    Real.bbp 1 (1 / r ^ b) (∑ i : Fin (b / 2 - 1),
      (a i : ℝ) • Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) = (k : ℝ) * π := by
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) hb2
  let xExt := bbpTargetExtVec b r π
  let xhatExt : Fin (b / 2) → ℚ := fun i ↦ if hi : i.1 < b / 2 - 1 then xhat ⟨i.1, hi⟩ else piHat
  let aExt : Fin (b / 2) → ℤ := fun i ↦ if hi : i.1 < b / 2 - 1 then a ⟨i.1, hi⟩ else -k
  have happroxExt : ∀ i : Fin (b / 2), |xExt i - xhatExt i| ≤ ε := fun i ↦ by
    dsimp only [xExt, xhatExt]; rw [bbpTargetExtVec_apply]
    split_ifs with hi
    · exact happrox ⟨i.1, hi⟩
    · exact hpiApprox
  have hboundExt := lll_relation_abs_sum_le hN hε xExt xhatExt happroxExt aExt
  have hsplit_sum : ∑ i : Fin (b / 2), (aExt i : ℝ) * xExt i =
      Real.bbp 1 (1 / r ^ b) (∑ i : Fin (b / 2 - 1),
        (a i : ℝ) • Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) - (k : ℝ) * π := by
    have hpos_half : 0 < b / 2 := Nat.div_pos hb2 (by norm_num)
    have heq_sub : b / 2 - 1 + 1 = b / 2 := Nat.sub_add_cancel hpos_half
    have hcast : ∀ f : Fin (b / 2) → ℝ,
        ∑ i : Fin (b / 2), f i =
          (∑ i : Fin (b / 2 - 1), f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) +
          f ⟨b / 2 - 1, Nat.sub_lt hpos_half (by norm_num)⟩ := by
      intro f
      rw [← Equiv.sum_comp (finCongr heq_sub)]
      rw [Fin.sum_univ_castSucc]
      congr 1
    rw [hcast, bbp_sum_ctb_eq_sum_bbpTargetVec hb hr0 hr1 a]
    have hleft : ∑ i : Fin (b / 2 - 1),
        (aExt ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ : ℝ) *
          xExt ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ =
        ∑ i : Fin (b / 2 - 1), (a i : ℝ) * bbpTargetVec b r i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [aExt, xExt]
      rw [bbpTargetExtVec_apply]
      simp [i.2]
    have hright : (aExt ⟨b / 2 - 1, Nat.sub_lt hpos_half (by norm_num)⟩ : ℝ) *
        xExt ⟨b / 2 - 1, Nat.sub_lt hpos_half (by norm_num)⟩ = -((k : ℝ) * π) := by
      dsimp only [aExt, xExt]
      rw [bbpTargetExtVec_apply]
      simp
    rw [hleft, hright, sub_eq_add_neg]
  have hm_eq : (fun i : Fin (b / 2) ↦ round ((N : ℝ) * xhatExt i)) =
      bbpTargetExtApproxVec b xhat piHat N := by
    ext i; dsimp only [xhatExt]; rw [bbpTargetExtApproxVec_apply]; split_ifs <;> rfl
  rw [hm_eq] at hboundExt
  have hlt : |Real.bbp 1 (1 / r ^ b) (∑ i : Fin (b / 2 - 1),
      (a i : ℝ) • Real.ctb b r ((i.1 + 1 : ℕ) : ℤ)) - (k : ℝ) * π| < π := by
    rw [← hsplit_sum]
    exact hboundExt.trans_lt hlll
  exact bbp_alg_verify_sound_of_bound hb h2 hr0 hr1 a k hconj hlt

/-- Necessity of `< π` localization: `c = ![Complex.I]`, `a = ![4]`, `b = 0` satisfies the exact
conjugate product equality (`1 = 1`) yet `∑ a_i arg (c_i) = 2 * π ≠ 0`. -/
theorem alg_verify_localization_necessary :
    let c : Fin 1 → ℂ := ![Complex.I]
    let a : Fin 1 → ℤ := ![4]
    (∀ i, c i ≠ 0) ∧
    ∏ i : Fin 1, c i ^ (a i) = ∏ i : Fin 1, (starRingEnd ℂ (c i)) ^ (a i) ∧
    ∑ i : Fin 1, (a i : ℝ) * Complex.arg (c i) = 2 * π ∧
    ∑ i : Fin 1, (a i : ℝ) * Complex.arg (c i) ≠ (0 : ℤ) * π := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i; exact Complex.I_ne_zero
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Matrix.cons_val_zero, Complex.conj_I, zpow_ofNat]
    have h1 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have h2 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [neg_sq, Complex.I_sq]
        _ = 1 := by norm_num
    rw [h1, h2]
  · simp [Complex.arg_I]; ring
  · simp [Complex.arg_I]

/-- Branch-cut counterexample for complex arguments: for
`c = ![Complex.exp (Complex.I * (3 * π / 4))]` and `a = ![2]`, `∑ a_i arg (c_i) = 3 * π / 2`,
whereas `∑ arg (c_i ^ a_i) = -(π / 2)` and `arg (∏ c_i ^ a_i) = -(π / 2)`. -/
theorem arg_sum_branch_cut_counterexample :
    ∃ (c : Fin 1 → ℂ) (a : Fin 1 → ℤ),
      (∀ i, c i ≠ 0) ∧
      ∑ i : Fin 1, (a i : ℝ) * Complex.arg (c i) ≠ ∑ i : Fin 1, Complex.arg (c i ^ (a i)) ∧
      ∑ i : Fin 1, (a i : ℝ) * Complex.arg (c i) ≠ Complex.arg (∏ i : Fin 1, c i ^ (a i)) := by
  let c : Fin 1 → ℂ := ![Complex.exp (Complex.I * (3 * π / 4))]
  let a : Fin 1 → ℤ := ![2]
  have hc0 : Complex.arg (c 0) = 3 * π / 4 := by
    dsimp [c]
    rw [show Complex.I * (3 * (π : ℂ) / 4) = ((3 * π / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpow : c 0 ^ (a 0) = Complex.exp ((-(π / 2) : ℝ) * Complex.I) := by
    dsimp [c, a]
    rw [← Complex.exp_int_mul]
    have harg : (2 : ℤ) * (Complex.I * (3 * (π : ℂ) / 4)) =
        ((-(π / 2) : ℝ) : ℂ) * Complex.I + (1 : ℤ) * (2 * (π : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg_pow : Complex.arg (c 0 ^ (a 0)) = -(π / 2) := by
    rw [hpow, Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨c, a, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i; exact Complex.exp_ne_zero _
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc0, harg_pow]
    dsimp [a]; push_cast; linarith [Real.pi_pos]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.prod_singleton, hc0, harg_pow]
    dsimp [a]; push_cast; linarith [Real.pi_pos]

/-- Every complex exponential at a rational multiple of `2 * π * I` is algebraic over `ℚ`, since
its `b`-th power equals `1`. -/
theorem isAlgebraic_exp_rat_mul_two_pi_I {b : ℕ} (hb : 0 < b) (a : ℤ) :
    IsAlgebraic ℚ (Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) := by
  refine IsAlgebraic.of_pow hb ?_
  rw [← Complex.exp_nat_mul]
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have harg : (b : ℂ) * (Complex.I * (((a : ℝ) : ℂ) / (b : ℂ) * (2 * (π : ℂ)))) =
      (a : ℤ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    field_simp [hbC]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

/-- For algebraic `q : ℂ` and algebraic `r : ℝ`, any circle point
`q + r * exp (I * (a / b * 2π))` at a rational multiple of `2π` is algebraic over `ℚ`. -/
theorem isAlgebraic_circle_point {q : ℂ} {r : ℝ} (hq : IsAlgebraic ℚ q)
    (hr : IsAlgebraic ℚ (r : ℂ)) {b : ℕ} (hb : 0 < b) (a : ℤ) :
    IsAlgebraic ℚ (q + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) :=
  hq.add (hr.mul (isAlgebraic_exp_rat_mul_two_pi_I hb a))

/-- A finite product of integer powers of algebraic complex numbers is algebraic over `ℚ`. -/
theorem isAlgebraic_prod_zpow {M : ℕ} {c : Fin M → ℂ} (hc : ∀ i, IsAlgebraic ℚ (c i))
    (a : Fin M → ℤ) :
    IsAlgebraic ℚ (∏ i : Fin M, c i ^ (a i)) := by
  refine Finset.prod_induction _ (fun z ↦ IsAlgebraic ℚ z)
    (fun _ _ hx hy ↦ hx.mul hy) isAlgebraic_one fun i _ ↦ ?_
  cases a i with
  | ofNat n => simpa using (hc i).pow n
  | negSucc n => simpa [zpow_negSucc] using IsAlgebraic.inv_iff.mpr ((hc i).pow (n + 1))

private lemma isAlgebraic_conj {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (starRingEnd ℂ z) := by
  obtain ⟨p, hp, hpe⟩ := hz
  refine ⟨p, hp, ?_⟩
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by
    ext
    simp
  have hmap : Polynomial.aeval (starRingEnd ℂ z) p = starRingEnd ℂ (Polynomial.aeval z p) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]
  rw [hmap, hpe, map_zero]

/-- A finite product of integer powers of complex conjugates of algebraic complex numbers is
algebraic over `ℚ`. -/
theorem isAlgebraic_prod_conj_zpow {M : ℕ} {c : Fin M → ℂ} (hc : ∀ i, IsAlgebraic ℚ (c i))
    (a : Fin M → ℤ) :
    IsAlgebraic ℚ (∏ i : Fin M, (starRingEnd ℂ (c i)) ^ (a i)) :=
  isAlgebraic_prod_zpow (fun i ↦ isAlgebraic_conj (hc i)) a

end AlgVerify

/-! ### Step 6 Gram-Matrix Independence Criterion (L233) -/

section GramMatrix

/-- A finite family of column vectors `V : Matrix (Fin m) (Fin k) ℝ` is `ℝ`-linearly independent
if and only if its Gram matrix `Vᵀ * V` has nonzero determinant. -/
theorem linearIndependent_iff_gram_det_ne_zero {k m : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) :
    LinearIndependent ℝ V.col ↔ (Vᵀ * V).det ≠ 0 := by
  have hinj : Function.Injective V.mulVec ↔ Function.Injective (Vᵀ * V).mulVec := by
    constructor
    · intro hV x y hxy
      have hsub : (Vᵀ * V) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hdot : (V *ᵥ (x - y)) ⬝ᵥ (V *ᵥ (x - y)) = 0 := by
        calc (V *ᵥ (x - y)) ⬝ᵥ (V *ᵥ (x - y))
            = ((V *ᵥ (x - y)) ᵥ* V) ⬝ᵥ (x - y) := Matrix.dotProduct_mulVec _ _ _
          _ = (Vᵀ *ᵥ (V *ᵥ (x - y))) ⬝ᵥ (x - y) := by rw [Matrix.mulVec_transpose]
          _ = ((Vᵀ * V) *ᵥ (x - y)) ⬝ᵥ (x - y) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hsub, zero_dotProduct]
      have hsq : ∑ i : Fin m, (V *ᵥ (x - y)) i ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hzero : V *ᵥ (x - y) = 0 := by
        ext i
        have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((V *ᵥ (x - y)) j))
          |>.mp hsq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      exact sub_eq_zero.mp (hV (by rwa [Matrix.mulVec_zero]))
    · intro hG x y hxy
      apply hG
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  rw [← Matrix.mulVec_injective_iff, hinj, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Linearly dependent nonzero column vectors have singular Gram matrix (`(Vᵀ * V).det = 0`),
while the Gram matrix `Vᵀ * V` itself is nonzero. -/
theorem gram_matrix_ne_zero_of_dependent :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    ¬ LinearIndependent ℝ V.col ∧ (Vᵀ * V).det = 0 ∧ Vᵀ * V ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hli
    have h := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
      ext i; fin_cases i <;> simp [Fin.sum_univ_two]) 0
    norm_num at h
  · have hG : (Matrix.of fun i (_ : Fin 2) ↦ if i = (0 : Fin 2) then (1 : ℝ) else 0)ᵀ *
        (Matrix.of fun i (_ : Fin 2) ↦ if i = (0 : Fin 2) then (1 : ℝ) else 0) =
        Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hG, Matrix.det_fin_two]
    norm_num
  · intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [Matrix.mul_apply] at h00

end GramMatrix

/-! ### Parameter Sensitivity (L447) and Joint Intended-Domain Non-Vacuity -/

section SensitivityAndWitness

/-- Uniform scaling bound for exact integer relations: for any `∑ i, a i * x i = 0` with
`|x i - xhat i| ≤ ε` and `(N : ℝ) * ε ≤ 1 / 2`, the lattice vector squared norm `s` stays bounded
by `C := ∑ i, a_i ^ 2 + (∑ |a_i|) ^ 2`, and the rounding tolerance `s / N + |s| * ε` is at most
`(3 / 2) * C / N` (dropping below `< π` for `N > 3 * C / (2 * π)`). -/
theorem lll_param_sensitivity_exact_bound {n : ℕ} {N : ℤ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (hNε : (N : ℝ) * ε ≤ 1 / 2) (x : Fin n → ℝ) (xhat : Fin n → ℚ)
    (happrox : ∀ i : Fin n, |x i - xhat i| ≤ ε) (a : Fin n → ℤ)
    (hexact : ∑ i : Fin n, (a i : ℝ) * x i = 0) :
    let m : Fin n → ℤ := fun i ↦ round ((N : ℝ) * xhat i)
    let s : ℝ := ‖∑ i : Fin n, (a i : ℝ) • (lllLatticeMatrix m).colVec i‖ ^ 2
    let C : ℝ := ∑ i : Fin n, (a i : ℝ) ^ 2 + (∑ i : Fin n, |(a i : ℝ)|) ^ 2
    s ≤ C ∧ s / (N : ℝ) + |s| * ε ≤ (3 / 2) * C / (N : ℝ) := by
  intro m s C
  have hNpos : (0 : ℝ) < N := Int.cast_pos.mpr hN
  have hs_eq : s = ∑ i : Fin n, (a i : ℝ) ^ 2 + (∑ i : Fin n, (a i : ℝ) * (m i : ℝ)) ^ 2 :=
    norm_sq_comb_colVec_lllLatticeMatrix m a
  have hdiff : ∑ i : Fin n, (a i : ℝ) * (m i : ℝ) =
      ∑ i : Fin n, (a i : ℝ) * ((m i : ℝ) - (N : ℝ) * xhat i) +
      ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (xhat i - x i)) := by
    have h0 : ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * x i) = 0 := by
      calc ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * x i)
          = (N : ℝ) * ∑ i : Fin n, (a i : ℝ) * x i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hexact, mul_zero]
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin n, (a i : ℝ) * (m i : ℝ)
        = ∑ i : Fin n, (a i : ℝ) * (m i : ℝ) - 0 := (sub_zero _).symm
      _ = ∑ i : Fin n, (a i : ℝ) * (m i : ℝ) - ∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * x i) := by
          rw [h0]
      _ = ∑ i : Fin n, ((a i : ℝ) * ((m i : ℝ) - (N : ℝ) * xhat i) +
            (a i : ℝ) * ((N : ℝ) * (xhat i - x i))) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot_le : |∑ i : Fin n, (a i : ℝ) * (m i : ℝ)| ≤ ∑ i : Fin n, |(a i : ℝ)| := by
    rw [hdiff]
    have h1 : |∑ i : Fin n, (a i : ℝ) * ((m i : ℝ) - (N : ℝ) * xhat i)| ≤
        (1 / 2) * ∑ i : Fin n, |(a i : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, mul_comm (1 / 2 : ℝ), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_sub_round ((N : ℝ) * xhat i)) (abs_nonneg _)
    have h2 : |∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (xhat i - x i))| ≤
        (N : ℝ) * ε * ∑ i : Fin n, |(a i : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_pos hNpos, abs_sub_comm]
      calc |(a i : ℝ)| * ((N : ℝ) * |x i - xhat i|)
          ≤ |(a i : ℝ)| * ((N : ℝ) * ε) := by gcongr; exact happrox i
        _ = (N : ℝ) * ε * |(a i : ℝ)| := by ring
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, |(a i : ℝ)| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have h2' : |∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (xhat i - x i))| ≤
        (1 / 2) * ∑ i : Fin n, |(a i : ℝ)| :=
      h2.trans (mul_le_mul_of_nonneg_right hNε hsum_nonneg)
    linarith [abs_add_le
      (∑ i : Fin n, (a i : ℝ) * ((m i : ℝ) - (N : ℝ) * xhat i))
      (∑ i : Fin n, (a i : ℝ) * ((N : ℝ) * (xhat i - x i)))]
  have hs_le : s ≤ C := by
    rw [hs_eq]
    have hsq : (∑ i : Fin n, (a i : ℝ) * (m i : ℝ)) ^ 2 ≤ (∑ i : Fin n, |(a i : ℝ)|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdot_le 2
    exact add_le_add le_rfl hsq
  refine ⟨hs_le, ?_⟩
  have hs_nonneg : 0 ≤ s := sq_nonneg _
  rw [abs_of_nonneg hs_nonneg]
  have hε_le : ε ≤ (1 / 2 : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by linarith)
  calc s / (N : ℝ) + s * ε
      ≤ C / (N : ℝ) + C * ((1 / 2 : ℝ) / (N : ℝ)) :=
        add_le_add (div_le_div_of_nonneg_right hs_le hNpos.le)
          (mul_le_mul hs_le hε_le hε (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (sq_nonneg _)))
    _ = (3 / 2) * C / (N : ℝ) := by ring

/-- Concrete scaling-sensitivity witness: for `x = ![1, 1 / 4]` (`xhat = x`), the true exact
relation `a = ![1, -4]` (`∑ a_i x_i = 0`) is masked at small scaling `N = 1` by the shorter
spurious non-relation `a' = ![0, 1]` (`‖v(a')‖ ^ 2 = 1 < 18 = ‖v(a)‖ ^ 2`), whereas at larger
scaling `N = 100` the true relation has strictly smaller norm (`17 < 626`) with tolerance
`17 / 100 < π`, and any integer vector within the factor-`2` squared-norm bound (`≤ 2 * 17`)
satisfies `∑ z_i x_i = 0`. -/
theorem lll_param_sensitivity_witness :
    let x : Fin 2 → ℝ := ![1, 1 / 4]
    let xhat : Fin 2 → ℚ := ![1, 1 / 4]
    let a : Fin 2 → ℤ := ![1, -4]
    let a' : Fin 2 → ℤ := ![0, 1]
    let m1 : Fin 2 → ℤ := fun i ↦ round ((1 : ℝ) * xhat i)
    let m100 : Fin 2 → ℤ := fun i ↦ round ((100 : ℝ) * xhat i)
    (∑ i : Fin 2, (a i : ℝ) * x i = 0) ∧
    (∑ i : Fin 2, (a' i : ℝ) * x i ≠ 0) ∧
    ‖∑ i : Fin 2, (a' i : ℝ) • (lllLatticeMatrix m1).colVec i‖ ^ 2 <
      ‖∑ i : Fin 2, (a i : ℝ) • (lllLatticeMatrix m1).colVec i‖ ^ 2 ∧
    ‖∑ i : Fin 2, (a i : ℝ) • (lllLatticeMatrix m100).colVec i‖ ^ 2 <
      ‖∑ i : Fin 2, (a' i : ℝ) • (lllLatticeMatrix m100).colVec i‖ ^ 2 ∧
    ‖∑ i : Fin 2, (a i : ℝ) • (lllLatticeMatrix m100).colVec i‖ ^ 2 / (100 : ℝ) < π ∧
    ∀ z : Fin 2 → ℤ,
      ‖∑ i : Fin 2, (z i : ℝ) • (lllLatticeMatrix m100).colVec i‖ ^ 2 ≤
        2 * ‖∑ i : Fin 2, (a i : ℝ) • (lllLatticeMatrix m100).colVec i‖ ^ 2 →
      ∑ i : Fin 2, (z i : ℝ) * x i = 0 := by
  let x : Fin 2 → ℝ := ![1, 1 / 4]
  let xhat : Fin 2 → ℚ := ![1, 1 / 4]
  let a : Fin 2 → ℤ := ![1, -4]
  let a' : Fin 2 → ℤ := ![0, 1]
  let m1 : Fin 2 → ℤ := fun i ↦ round ((1 : ℝ) * xhat i)
  let m100 : Fin 2 → ℤ := fun i ↦ round ((100 : ℝ) * xhat i)
  have hm1_0 : m1 0 = 1 := by dsimp [m1, xhat]; norm_num
  have hm1_1 : m1 1 = 0 := by
    dsimp [m1, xhat]
    rw [one_mul]; norm_num [round_eq, Int.floor_eq_iff]
  have hm100_0 : m100 0 = 100 := by dsimp [m100, xhat]; norm_num
  have hm100_1 : m100 1 = 25 := by
    dsimp [m100, xhat]
    rw [show (100 : ℝ) * ((1 / 4 : ℚ) : ℝ) = 25 by norm_num]
    exact round_intCast 25
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [x, a, Fin.sum_univ_two]
  · norm_num [x, a', Fin.sum_univ_two]
  · rw [norm_sq_comb_colVec_lllLatticeMatrix m1 a', norm_sq_comb_colVec_lllLatticeMatrix m1 a]
    simp [Fin.sum_univ_two, a', a, hm1_0, hm1_1]; norm_num
  · rw [norm_sq_comb_colVec_lllLatticeMatrix m100 a, norm_sq_comb_colVec_lllLatticeMatrix m100 a']
    simp [Fin.sum_univ_two, a, a', hm100_0, hm100_1]; norm_num
  · rw [norm_sq_comb_colVec_lllLatticeMatrix m100 a]
    simp only [Fin.sum_univ_two, a, hm100_0, hm100_1]
    norm_num
    linarith [Real.pi_gt_three]
  · intro z hz
    rw [norm_sq_comb_colVec_lllLatticeMatrix m100 z,
      norm_sq_comb_colVec_lllLatticeMatrix m100 a] at hz
    simp only [Fin.sum_univ_two, a, hm100_0, hm100_1] at hz
    norm_num at hz
    have hdot_le : ((z 0 : ℝ) * 100 + (z 1 : ℝ) * 25) ^ 2 ≤ 34 := by
      have hsq : 0 ≤ (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by positivity
      linarith
    have hlin : (z 0 : ℤ) * 4 + z 1 = 0 := by
      have hint : (25 * ((z 0 : ℤ) * 4 + z 1) : ℤ) ^ 2 ≤ 34 := by
        have : ((25 * ((z 0 : ℤ) * 4 + z 1) : ℤ) : ℝ) ^ 2 =
            ((z 0 : ℝ) * 100 + (z 1 : ℝ) * 25) ^ 2 := by push_cast; ring
        exact_mod_cast this ▸ hdot_le
      nlinarith
    have hlinR : (z 0 : ℝ) * 4 + (z 1 : ℝ) = 0 := by exact_mod_cast hlin
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    linarith

private lemma abs_arctan_one_third_sub_le :
    |Real.arctan (1 / 3 : ℝ) - (322 / 1000 : ℚ)| ≤ 1 / 1000 := by
  have hsqrt9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin_arc : Real.sin (Real.arctan (1 / 3 : ℝ)) = 1 / √10 := by
    rw [Real.sin_arctan]
    have hsq : √(1 + (1 / 3 : ℝ) ^ 2) = √10 / 3 := by
      rw [show (1 + (1 / 3 : ℝ) ^ 2) = 10 / 9 by norm_num, Real.sqrt_div (by norm_num), hsqrt9]
    rw [hsq]; field_simp
  have h1 : Real.sin (321 / 1000 : ℝ) < Real.sin (Real.arctan (1 / 3)) := by
    have hb := Real.sin_bound (x := (321 / 1000 : ℝ)) (by norm_num)
    have hsin_ub : Real.sin (321 / 1000 : ℝ) ≤ 0.3156 := by
      have := (abs_sub_le_iff.mp hb).1; norm_num at this ⊢; linarith
    have hlt_sqrt : (0.3156 : ℝ) < 1 / √10 := by
      rw [lt_div_iff₀ (by positivity)]
      have hsq : √10 < 1 / 0.3156 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      calc (0.3156 : ℝ) * √10 < 0.3156 * (1 / 0.3156) := by gcongr
        _ = 1 := by norm_num
    linarith
  have h2 : Real.sin (Real.arctan (1 / 3 : ℝ)) < Real.sin (323 / 1000 : ℝ) := by
    have hgt := Real.sin_gt_sub_cube (x := (323 / 1000 : ℝ)) (by norm_num)
    have hsqrt_lt : 1 / √10 < 0.3173 := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 1 / 0.3173 < √10 := Real.lt_sqrt_of_sq_lt (by norm_num)
      calc (1 : ℝ) = 0.3173 * (1 / 0.3173) := by norm_num
        _ < 0.3173 * √10 := by gcongr
    linarith
  have harc_mem : Real.arctan (1 / 3 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hm1 : (321 / 1000 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hm2 : (323 / 1000 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hlo : (321 / 1000 : ℝ) < Real.arctan (1 / 3 : ℝ) :=
    Real.strictMonoOn_sin.lt_iff_lt hm1 harc_mem |>.mp h1
  have hhi : Real.arctan (1 / 3 : ℝ) < 323 / 1000 :=
    Real.strictMonoOn_sin.lt_iff_lt harc_mem hm2 |>.mp h2
  rw [abs_le]; norm_num; constructor <;> linarith

private lemma abs_arctan_inv_sqrt_two_sub_le :
    |Real.arctan (1 / √2 : ℝ) - (615 / 1000 : ℚ)| ≤ 1 / 1000 := by
  have hsin_arc : Real.sin (Real.arctan (1 / √2 : ℝ)) = 1 / √3 := by
    rw [Real.sin_arctan]
    have hsq : √(1 + (1 / √2 : ℝ) ^ 2) = √3 / √2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num),
        show (1 + 1 / (2 : ℝ)) = 3 / 2 by norm_num, Real.sqrt_div (by norm_num)]
    rw [hsq]
    have hs2 : √2 ≠ 0 := by positivity
    field_simp [hs2]
  have h1 : Real.sin (614 / 1000 : ℝ) < Real.sin (Real.arctan (1 / √2 : ℝ)) := by
    have hb := Real.sin_bound (x := (614 / 1000 : ℝ)) (by norm_num)
    have hsin_ub : Real.sin (614 / 1000 : ℝ) ≤ 0.5764 := by
      have := (abs_sub_le_iff.mp hb).1; norm_num at this ⊢; linarith
    have hlt_sqrt : (0.5764 : ℝ) < 1 / √3 := by
      rw [lt_div_iff₀ (by positivity)]
      have hlt : √3 < 1 / 0.5764 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      calc (0.5764 : ℝ) * √3 < 0.5764 * (1 / 0.5764) := by gcongr
        _ = 1 := by norm_num
    linarith
  have h2 : Real.sin (Real.arctan (1 / √2 : ℝ)) < Real.sin (616 / 1000 : ℝ) := by
    have hdouble : Real.sin (616 / 1000 : ℝ) =
        2 * Real.sin (308 / 1000 : ℝ) * Real.cos (308 / 1000 : ℝ) := by
      rw [show (616 / 1000 : ℝ) = 2 * (308 / 1000) by norm_num, Real.sin_two_mul]
    have hs_gt : (0.3031 : ℝ) < Real.sin (308 / 1000 : ℝ) := by
      have := Real.sin_gt_sub_cube (x := (308 / 1000 : ℝ)) (by norm_num)
      linarith
    have hc_gt : (0.9525 : ℝ) < Real.cos (308 / 1000 : ℝ) := by
      have := Real.one_sub_sq_div_two_lt_cos (x := (308 / 1000 : ℝ)) (by norm_num)
      linarith
    have hsin_lb : (0.5774 : ℝ) < Real.sin (616 / 1000 : ℝ) := by
      rw [hdouble]
      nlinarith
    have hsqrt_lt : 1 / √3 < 0.5774 := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 1 / 0.5774 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      calc (1 : ℝ) = 0.5774 * (1 / 0.5774) := by norm_num
        _ < 0.5774 * √3 := by gcongr
    linarith
  have harc_mem : Real.arctan (1 / √2 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hm1 : (614 / 1000 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hm2 : (616 / 1000 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hlo : (614 / 1000 : ℝ) < Real.arctan (1 / √2 : ℝ) :=
    Real.strictMonoOn_sin.lt_iff_lt hm1 harc_mem |>.mp h1
  have hhi : Real.arctan (1 / √2 : ℝ) < 616 / 1000 :=
    Real.strictMonoOn_sin.lt_iff_lt harc_mem hm2 |>.mp h2
  rw [one_div] at hlo hhi
  rw [abs_le]; norm_num [one_div]; constructor <;> linarith

private lemma ferguson_bbpTargetVec_eval :
    let r : ℝ := 1 / √2
    let x : Fin 3 → ℝ := bbpTargetVec 8 r
    let xhat : Fin 3 → ℚ := ![322 / 1000, 615 / 1000, 785 / 1000]
    x 0 = Real.arctan (1 / 3) ∧ x 1 = Real.arctan (1 / √2) ∧ x 2 = π / 4 ∧
      (∀ i : Fin 3, |x i - xhat i| ≤ 1 / 1000) := by
  let r : ℝ := 1 / √2
  let x : Fin 3 → ℝ := bbpTargetVec 8 r
  let xhat : Fin 3 → ℚ := ![322 / 1000, 615 / 1000, 785 / 1000]
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_inv : (1 / √2 : ℝ) * (√2 / 2) = 1 / 2 := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / √2 : ℝ) * (√2 / 2) = (√2 * (1 / √2)) / 2 := by ring
      _ = 1 / 2 := by rw [mul_one_div_cancel (by positivity)]
  have hexp1 : Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) =
      ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hexp2 : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hexp3 : Complex.exp (((3 * π / 4 : ℝ) : ℂ) * Complex.I) =
      (-((√2 / 2 : ℝ) : ℂ)) + ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hc0 : (1 : ℂ) + (r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) =
      ((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hexp1]
    have hmul : (r : ℂ) * ((√2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hsqrt2_inv
    calc (1 : ℂ) + (r : ℂ) * (((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I)
        = (1 : ℂ) + (r : ℂ) * ((√2 / 2 : ℝ) : ℂ) +
            ((r : ℂ) * ((√2 / 2 : ℝ) : ℂ)) * Complex.I := by ring
      _ = ((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [hmul]; push_cast; ring
  have hc2 : (1 : ℂ) + (r : ℂ) * Complex.exp (((3 * π / 4 : ℝ) : ℂ) * Complex.I) =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hexp3]
    have hmul : (r : ℂ) * ((√2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hsqrt2_inv
    calc (1 : ℂ) + (r : ℂ) * (-((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I)
        = (1 : ℂ) - (r : ℂ) * ((√2 / 2 : ℝ) : ℂ) +
            ((r : ℂ) * ((√2 / 2 : ℝ) : ℂ)) * Complex.I := by ring
      _ = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [hmul]; push_cast; ring
  have hx0 : x 0 = Real.arctan (1 / 3) := by
    rw [show x 0 = bbpTargetVec 8 r 0 from rfl,
      bbpTargetVec_eq_arg (by norm_num) ⟨4, rfl⟩ hr0 hr1 0]
    rw [show Complex.I * (((((0 : Fin 3).1 + 1 : ℕ) : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
      ((π / 4 : ℝ) : ℂ) * Complex.I by simp; ring, hc0]
    have htan : Real.tan (Complex.arg (((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) =
        1 / 3 := by rw [Complex.tan_arg]; simp; norm_num
    have hlt : |Complex.arg (((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
    conv_rhs => rw [← htan]
    exact (Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2).symm
  have hx1 : x 1 = Real.arctan (1 / √2) := by
    rw [show x 1 = bbpTargetVec 8 r 1 from rfl,
      bbpTargetVec_eq_arg (by norm_num) ⟨4, rfl⟩ hr0 hr1 1]
    rw [show Complex.I * (((((1 : Fin 3).1 + 1 : ℕ) : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
      ((π / 2 : ℝ) : ℂ) * Complex.I by simp; ring, hexp2]
    have htan : Real.tan (Complex.arg (1 + (r : ℂ) * Complex.I)) = 1 / √2 := by
      rw [Complex.tan_arg]
      have hsq : √2 / 2 = (√2)⁻¹ := by
        calc √2 / 2 = √2 / (√2 * √2) := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = (√2)⁻¹ := by field_simp
      simp [r, hsq]
    have hlt : |Complex.arg (1 + (r : ℂ) * Complex.I)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
    conv_rhs => rw [← htan]
    exact (Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2).symm
  have hx2 : x 2 = π / 4 := by
    rw [show x 2 = bbpTargetVec 8 r 2 from rfl,
      bbpTargetVec_eq_arg (by norm_num) ⟨4, rfl⟩ hr0 hr1 2]
    rw [show Complex.I * (((((2 : Fin 3).1 + 1 : ℕ) : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
      ((3 * π / 4 : ℝ) : ℂ) * Complex.I by simp; ring, hc2]
    have harg : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I =
        ((√2 / 2 : ℝ) : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [hexp1]
      have hsq : (√2 / 2 : ℝ) * (√2 / 2) = 1 / 2 := by
        calc (√2 / 2 : ℝ) * (√2 / 2) = (√2 * √2) / 4 := by ring
          _ = 2 / 4 := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = 1 / 2 := by norm_num
      have hsqC : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        exact_mod_cast hsq
      calc ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
          = ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) +
              ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) * Complex.I := by rw [hsqC]
        _ = ((√2 / 2 : ℝ) : ℂ) *
              (((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I) := by ring
    have hexp_arg : Complex.arg (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) = π / 4 := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmul_mem : (((√2 / 2 : ℝ) : ℂ)).arg +
        (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)).arg ∈ Set.Ioc (-π) π := by
      rw [Complex.arg_ofReal_of_nonneg (by positivity), zero_add, hexp_arg]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [harg, Complex.arg_mul (by norm_cast; positivity) (Complex.exp_ne_zero _) hmul_mem,
      Complex.arg_ofReal_of_nonneg (by positivity), zero_add, hexp_arg]
  refine ⟨hx0, hx1, hx2, fun i ↦ ?_⟩
  fin_cases i
  · change |x 0 - xhat 0| ≤ 1 / 1000; rw [hx0]; exact abs_arctan_one_third_sub_le
  · change |x 1 - xhat 1| ≤ 1 / 1000; rw [hx1]; exact abs_arctan_inv_sqrt_two_sub_le
  · change |x 2 - xhat 2| ≤ 1 / 1000; rw [hx2]
    simp only [xhat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Rat.cast_div, Rat.cast_ofNat]
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

private lemma ferguson_bbpTargetVec_conj_eq :
    let r : ℝ := 1 / √2
    let a : Fin 3 → ℤ := ![0, 0, 4]
    ∏ i : Fin 3, (1 + (r : ℂ) * Complex.exp (Complex.I *
        ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / 8 * (2 * π)))) ^ (a i) =
      ∏ i : Fin 3, (starRingEnd ℂ (1 + (r : ℂ) * Complex.exp (Complex.I *
        ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / 8 * (2 * π))))) ^ (a i) := by
  intro r a
  have hsqrt2_inv : (1 / √2 : ℝ) * (√2 / 2) = 1 / 2 := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / √2 : ℝ) * (√2 / 2) = (√2 * (1 / √2)) / 2 := by ring
      _ = 1 / 2 := by rw [mul_one_div_cancel (by positivity)]
  have hexp3 : Complex.exp (((3 * π / 4 : ℝ) : ℂ) * Complex.I) =
      (-((√2 / 2 : ℝ) : ℂ)) + ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hc2 : (1 : ℂ) + (r : ℂ) * Complex.exp (((3 * π / 4 : ℝ) : ℂ) * Complex.I) =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hexp3]
    have hmul : (r : ℂ) * ((√2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hsqrt2_inv
    calc (1 : ℂ) + (r : ℂ) * (-((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I)
        = (1 : ℂ) - (r : ℂ) * ((√2 / 2 : ℝ) : ℂ) +
            ((r : ℂ) * ((√2 / 2 : ℝ) : ℂ)) * Complex.I := by ring
      _ = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [hmul]; push_cast; ring
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have h2' : Complex.I * (((((2 : Fin 3).1 + 1 : ℕ) : ℤ) : ℝ) / 8 * (2 * π)) =
      ((3 * π / 4 : ℝ) : ℂ) * Complex.I := by simp; ring
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zpow_zero, one_mul]
  rw [h2', hc2]
  have hsqP : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) ^ 2 = (1 / 2 : ℂ) * Complex.I := by
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hsqM : ((1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I) ^ 2 = -((1 / 2 : ℂ) * Complex.I) := by
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hpowL : (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ (4 : ℤ) =
      (-(1 / 4 : ℂ)) := by
    calc (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ (4 : ℤ)
        = (((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) ^ 2) ^ 2 := by
            rw [show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]; push_cast; ring
      _ = ((1 / 2 : ℂ) * Complex.I) ^ 2 := by rw [hsqP]
      _ = -(1 / 4 : ℂ) := by linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hpowR : (starRingEnd ℂ (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) ^ (4 : ℤ) =
      (-(1 / 4 : ℂ)) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * -Complex.I) ^ (4 : ℤ)
        = (((1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I) ^ 2) ^ 2 := by
            rw [show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]; push_cast; ring
      _ = (-((1 / 2 : ℂ) * Complex.I)) ^ 2 := by rw [hsqM]
      _ = -(1 / 4 : ℂ) := by linear_combination (1 / 4 : ℂ) * Complex.I_sq
  rw [hpowL, hpowR]

/-- Joint intended-domain non-vacuity for the Ferguson--Bailey--Arno parameters `b = 8`,
`r = 1 / √2`, `n = 3`, `N = 1000`, `ε = 1 / 1000`, `x = bbpTargetVec 8 (1 / √2)`,
`xhat = ![322 / 1000, 615 / 1000, 785 / 1000]`, and `a = ![0, 0, 4]` (together with the extended
`Fin 4` target appending `π` and `a_ext = ![0, 0, 4, -1]`): positivity/base convergence,
rational approximation within `1 / 1000`, column linear independence, `3 / 4`-LLL existence,
rounding error bound with `< π` extended tolerance, algebraic conjugate equality, and
`Real.bbp 1 16 (Real.ctb 8 (1 / √2) 3) = π / 4` all hold simultaneously. -/
theorem algorithm_intended_domain_witness :
    let r : ℝ := 1 / √2
    let x : Fin 3 → ℝ := bbpTargetVec 8 r
    let xhat : Fin 3 → ℚ := ![322 / 1000, 615 / 1000, 785 / 1000]
    let m : Fin 3 → ℤ := bbpTargetApproxVec 8 xhat 1000
    let a : Fin 3 → ℤ := ![0, 0, 4]
    let s : ℝ := ‖∑ i : Fin 3, (a i : ℝ) • (lllLatticeMatrix m).colVec i‖ ^ 2
    let xExt : Fin 4 → ℝ := bbpTargetExtVec 8 r π
    let mExt : Fin 4 → ℤ := bbpTargetExtApproxVec 8 xhat (3142 / 1000) 1000
    let aExt : Fin 4 → ℤ := ![0, 0, 4, -1]
    let sExt : ℝ := ‖∑ i : Fin 4, (aExt i : ℝ) • (lllLatticeMatrix mExt).colVec i‖ ^ 2
    0 < r ∧ r < 1 ∧ 1 / r ^ 8 = 16 ∧
    (∀ i : Fin 3, |x i - xhat i| ≤ 1 / 1000) ∧
    LinearIndependent ℝ (lllLatticeMatrix m).colVec ∧
    (∃ U : GL (Fin 3) ℤ,
      ZLattice.IsLovaszReduced (3 / 4)
        (lllLatticeMatrix m * (U : Matrix (Fin 3) (Fin 3) ℤ)).colVec ∧
      ∀ z : Fin 3 → ℤ, z ≠ 0 →
        ‖(lllLatticeMatrix m * (U : Matrix (Fin 3) (Fin 3) ℤ)).colVec 0‖ ≤
          (2 : ℝ) * ‖∑ j : Fin 3, (z j : ℝ) • (lllLatticeMatrix m).colVec j‖) ∧
    |∑ i : Fin 3, (a i : ℝ) * x i| ≤ s / (1000 : ℝ) + |s| * (1 / 1000) ∧
    sExt / (1000 : ℝ) + |sExt| * (1 / 1000) < π ∧
    ∑ i : Fin 4, (aExt i : ℝ) * xExt i = 0 ∧
    (∏ i : Fin 3, (1 + (r : ℂ) * Complex.exp (Complex.I *
      ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / 8 * (2 * π)))) ^ (a i) =
      ∏ i : Fin 3, (starRingEnd ℂ (1 + (r : ℂ) * Complex.exp (Complex.I *
        ((((i.1 + 1 : ℕ) : ℤ) : ℝ) / 8 * (2 * π))))) ^ (a i)) ∧
    Real.bbp 1 16 (Real.ctb 8 r 3) = π / 4 := by
  let r : ℝ := 1 / √2
  let x : Fin 3 → ℝ := bbpTargetVec 8 r
  let xhat : Fin 3 → ℚ := ![322 / 1000, 615 / 1000, 785 / 1000]
  let m : Fin 3 → ℤ := bbpTargetApproxVec 8 xhat 1000
  let a : Fin 3 → ℤ := ![0, 0, 4]
  let xExt : Fin 4 → ℝ := bbpTargetExtVec 8 r π
  let mExt : Fin 4 → ℤ := bbpTargetExtApproxVec 8 xhat (3142 / 1000) 1000
  let aExt : Fin 4 → ℤ := ![0, 0, 4, -1]
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hbase16 : 1 / r ^ 8 = 16 := by
    dsimp [r]
    rw [div_pow, one_pow, show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨_, _, hx2, happrox3⟩ := ferguson_bbpTargetVec_eval
  refine ⟨hr0, hr1, hbase16, happrox3, linearIndependent_colVec_lllLatticeMatrix m, ?_, ?_, ?_, ?_,
    ferguson_bbpTargetVec_conj_eq, ?_⟩
  · obtain ⟨U, hred, _, _, _, hsvp, _⟩ :=
      exists_lllReduced_relation_three_fourths (by norm_num : 0 < 3) m
    refine ⟨U, hred, fun z hz ↦ ?_⟩
    have h1 := hsvp z hz
    have h2 : (2 : ℝ) ^ (((3 - 1 : ℕ) : ℝ) / 2) = 2 := by norm_num
    rwa [h2] at h1
  · exact lll_relation_abs_sum_le (by norm_num : (0 : ℤ) < 1000) (by norm_num) x xhat happrox3 a
  · have hmExt_eval : mExt = ![322, 615, 785, 3142] := by
      ext i; fin_cases i <;> simp [mExt, bbpTargetExtApproxVec_apply, xhat] <;> norm_num
    have hsExt_val :
        ‖∑ i : Fin 4, (aExt i : ℝ) • (lllLatticeMatrix mExt).colVec i‖ ^ 2 = 21 := by
      rw [norm_sq_comb_colVec_lllLatticeMatrix, hmExt_eval]
      simp [Fin.sum_univ_four, aExt]
      norm_num
    rw [hsExt_val]
    norm_num
    linarith [Real.pi_gt_three]
  · have hxExt2 : xExt 2 = π / 4 := by
      dsimp only [xExt]; rw [bbpTargetExtVec_apply]
      split_ifs with h
      · exact hx2
      · exfalso; norm_num at h
    have hxExt3 : xExt 3 = π := by
      dsimp only [xExt]; rw [bbpTargetExtVec_apply]
      split_ifs with h
      · exfalso; norm_num at h
      · rfl
    rw [Fin.sum_univ_four]
    change (aExt 0 : ℝ) * xExt 0 + (aExt 1 : ℝ) * xExt 1 +
        (aExt 2 : ℝ) * xExt 2 + (aExt 3 : ℝ) * xExt 3 = 0
    have ha0 : aExt 0 = 0 := rfl
    have ha1 : aExt 1 = 0 := rfl
    have ha2 : aExt 2 = 4 := rfl
    have ha3 : aExt 3 = -1 := rfl
    rw [ha0, ha1, ha2, ha3, hxExt2, hxExt3]
    ring
  · calc Real.bbp 1 16 (Real.ctb 8 r 3)
        = Real.bbp 1 (1 / r ^ 8) (Real.ctb 8 r 3) := by rw [hbase16]
      _ = x 2 := rfl
      _ = π / 4 := hx2

end SensitivityAndWitness

end Papers.arxiv_2208_07696
