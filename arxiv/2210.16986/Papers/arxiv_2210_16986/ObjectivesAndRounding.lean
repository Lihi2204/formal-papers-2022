module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Feng Qi, Zhigang Hua, Daohong
   Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, Shuang Yang, "A Practical Distributed ADMM Solver for
   Billion-Scale Generalized Assignment Problems", arXiv:2210.16986,
   https://arxiv.org/abs/2210.16986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2210_16986.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Separable Objectives, Randomized Rounding, and Population Stability Index

Formalizes Sections 3.4, 4.1.1, 4.1.2, and 5.1 of Jun Zhou, Feng Qi, Zhigang Hua, Daohong Jian,
Ziqi Liu, Hua Wu, Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM Solver for
Billion-Scale Generalized Assignment Problems"* (`arXiv:2210.16986`).

## Main results

* `Papers.arxiv_2210_16986.quadObj_convexOn`, `Papers.arxiv_2210_16986.quadOmega1_convexOn`,
  `Papers.arxiv_2210_16986.quadOmega1_not_convex_of_lt_card`: convexity of the quadratic
  non-separable objective (Section 4.1.1, `main.tex:557–568`), convexity of `Ω₁` for coefficient
  `c ≥ |I|`, and counterexample showing that the literal coefficient `N` in `main.tex:566` fails
  convexity when `N < |I|`.
* `Papers.arxiv_2210_16986.logObj_convexOn`, `Papers.arxiv_2210_16986.logOmega1_convexOn`,
  `Papers.arxiv_2210_16986.logOmega1_not_convex_of_lt_card`: convexity of the logarithmic
  non-separable objective (Section 4.1.2, `main.tex:570–585`), convexity of `Ω₁` on the
  nonnegative orthant for `c ≥ |I|` and `ω_{j,i} ≥ 0, α_j > 0`, and counterexample showing that
  the literal coefficient `N` in `main.tex:583` fails convexity on `[0, 1]^{I × J}` when `N < |I|`.
* `Papers.arxiv_2210_16986.rowRoundingPMF`,
  `Papers.arxiv_2210_16986.rowRoundingPMF_expected_entry`,
  `Papers.arxiv_2210_16986.rounding_preserves_linear_constraints_in_expectation`: simplex
  randomized rounding (Section 3.4, `main.tex:507–508`) constructs a valid `PMF (Option J)`
  yielding surely feasible binary assignments that are unbiased and preserve all linear
  feature-owner constraints in expectation.
* `Papers.arxiv_2210_16986.psiTerm_eq_symm_klFun`, `Papers.arxiv_2210_16986.psiTerm_nonneg`,
  `Papers.arxiv_2210_16986.psiTerm_eq_zero_iff`, `Papers.arxiv_2210_16986.psiTerm_convexOn`,
  `Papers.arxiv_2210_16986.marketingPSI_nonneg`,
  `Papers.arxiv_2210_16986.marketingPSI_convexOn`: Population Stability Index (PSI) in
  financial product marketing (Section 5.1, `main.tex:765–794`) equals symmetrized KL divergence
  via `InformationTheory.klFun`, is nonnegative (vanishing iff `p = q`), and is convex.
-/

public section

namespace Papers.arxiv_2210_16986

open scoped Matrix NNReal ENNReal

/-! ### Section 4.1.1: Quadratic Non-Separable Objective and `Ω₁` Convexity -/

/-- Non-separable quadratic objective (Section 4.1.1, Eq. `ObjectiveQP`, `main.tex:557`):
`f(X) = (1 / 2) ∑_j (ω_jᵀ x_j + α_j)^2`. -/
noncomputable def quadObj {I J : Type*} [Fintype I] [Fintype J]
    (ω : J → I → ℝ) (α : J → ℝ) (X : Matrix I J ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : J, (∑ i : I, ω j i * X i j + α j) ^ 2

/-- Separable quadratic surrogate `g(X) = ∑_j (c / 2) ω_jᵀ diag(x_j ∘ x_j) ω_j`
(`main.tex:566`, parameterized by `c`; the paper's proof requires `c ≥ |I|`). -/
noncomputable def quadSurrogate {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (ω : J → I → ℝ) (X : Matrix I J ℝ) : ℝ :=
  ∑ j : J, (c / 2) * ∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2

/-- Bregman component `Ω₁(X) = g(X) - f(X)` for the quadratic objective (`main.tex:565–566`). -/
noncomputable def quadOmega1 {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (ω : J → I → ℝ) (α : J → ℝ) (X : Matrix I J ℝ) : ℝ :=
  quadSurrogate c ω X - quadObj ω α X

/-- `quadSurrogate` is fully separable over `(i, j)` with quadratic coefficients
`a_{ij} = (c / 2) ω_{j,i}^2`, matching Section 3.3 (`main.tex:442`). -/
theorem quadSurrogate_separable {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (ω : J → I → ℝ) (X : Matrix I J ℝ) :
    quadSurrogate c ω X = ∑ i : I, ∑ j : J, ((c / 2) * (ω j i) ^ 2) * (X i j) ^ 2 := by
  unfold quadSurrogate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma col_weighted_sum_combo {I J : Type*} [Fintype I]
    (ω : J → I → ℝ) (α : J → ℝ) (X Y : Matrix I J ℝ)
    {a b : ℝ} (hab : a + b = 1) (j : J) :
    ∑ i : I, ω j i * (a • X + b • Y) i j + α j =
      a * (∑ i : I, ω j i * X i j + α j) + b * (∑ i : I, ω j i * Y i j + α j) := by
  have hb' : b = 1 - a := by linarith
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have ha_pull : ∑ i : I, ω j i * (a * X i j) = a * ∑ i : I, ω j i * X i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hb_pull : ∑ i : I, ω j i * (b * Y i j) = b * ∑ i : I, ω j i * Y i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [ha_pull, hb_pull, hb']
  ring

/-- The quadratic objective `quadObj ω α` is convex on `Matrix I J ℝ`. -/
theorem quadObj_convexOn {I J : Type*} [Fintype I] [Fintype J]
    (ω : J → I → ℝ) (α : J → ℝ) :
    ConvexOn ℝ Set.univ (quadObj ω α) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  unfold quadObj
  simp only [smul_eq_mul]
  have hcol : ∀ j : J,
      (∑ i : I, ω j i * (a • X + b • Y) i j + α j) ^ 2 ≤
        a * (∑ i : I, ω j i * X i j + α j) ^ 2 + b * (∑ i : I, ω j i * Y i j + α j) ^ 2 := by
    intro j
    rw [col_weighted_sum_combo ω α X Y hab j]
    set sx := ∑ i : I, ω j i * X i j + α j
    set sy := ∑ i : I, ω j i * Y i j + α j
    have hid : a * sx ^ 2 + b * sy ^ 2 - (a * sx + b * sy) ^ 2 = a * b * (sx - sy) ^ 2 := by
      rw [hb']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (sx - sy)]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- Repaired convexity theorem for quadratic `Ω₁` (Section 4.1.1, `main.tex:562–568`): whenever
`c ≥ |I|` (in particular `c = |I|`, replacing the slip `N` in `main.tex:566`), `quadOmega1 c ω α`
is convex on all of `Matrix I J ℝ`. -/
theorem quadOmega1_convexOn {I J : Type*} [Fintype I] [Fintype J]
    {c : ℝ} (hc : (Fintype.card I : ℝ) ≤ c) (ω : J → I → ℝ) (α : J → ℝ) :
    ConvexOn ℝ Set.univ (quadOmega1 c ω α) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  unfold quadOmega1 quadSurrogate quadObj
  simp only [smul_eq_mul]
  have hcol : ∀ j : J,
      a * ((c / 2) * ∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2 -
            (1 / 2 : ℝ) * (∑ i : I, ω j i * X i j + α j) ^ 2) +
        b * ((c / 2) * ∑ i : I, (ω j i) ^ 2 * (Y i j) ^ 2 -
            (1 / 2 : ℝ) * (∑ i : I, ω j i * Y i j + α j) ^ 2) -
      ((c / 2) * ∑ i : I, (ω j i) ^ 2 * ((a • X + b • Y) i j) ^ 2 -
            (1 / 2 : ℝ) * (∑ i : I, ω j i * (a • X + b • Y) i j + α j) ^ 2) ≥ 0 := by
    intro j
    have hlin := col_weighted_sum_combo ω α X Y hab j
    have hq1 :
        a * (∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2) + b * (∑ i : I, (ω j i) ^ 2 * (Y i j) ^ 2) -
          ∑ i : I, (ω j i) ^ 2 * ((a • X + b • Y) i j) ^ 2 =
        a * b * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hb']; ring
    have hq2 :
        a * (∑ i : I, ω j i * X i j + α j) ^ 2 + b * (∑ i : I, ω j i * Y i j + α j) ^ 2 -
          (∑ i : I, ω j i * (a • X + b • Y) i j + α j) ^ 2 =
        a * b * (∑ i : I, ω j i * (X i j - Y i j)) ^ 2 := by
      rw [hlin]
      have hsub :
          (∑ i : I, ω j i * X i j + α j) - (∑ i : I, ω j i * Y i j + α j) =
            ∑ i : I, ω j i * (X i j - Y i j) := by
        have : ∑ i : I, ω j i * (X i j - Y i j) =
            ∑ i : I, ω j i * X i j - ∑ i : I, ω j i * Y i j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      set sx := ∑ i : I, ω j i * X i j + α j
      set sy := ∑ i : I, ω j i * Y i j + α j
      rw [← hsub, hb']
      ring
    have hcs :
        (∑ i : I, ω j i * (X i j - Y i j)) ^ 2 ≤
          (Fintype.card I : ℝ) * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 := by
      simpa only [Finset.card_univ] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I))
          (f := fun i ↦ ω j i * (X i j - Y i j))
    have hcs_c :
        (∑ i : I, ω j i * (X i j - Y i j)) ^ 2 ≤
          c * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hdiff_eq :
        a * ((c / 2) * ∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2 -
              (1 / 2 : ℝ) * (∑ i : I, ω j i * X i j + α j) ^ 2) +
          b * ((c / 2) * ∑ i : I, (ω j i) ^ 2 * (Y i j) ^ 2 -
              (1 / 2 : ℝ) * (∑ i : I, ω j i * Y i j + α j) ^ 2) -
        ((c / 2) * ∑ i : I, (ω j i) ^ 2 * ((a • X + b • Y) i j) ^ 2 -
              (1 / 2 : ℝ) * (∑ i : I, ω j i * (a • X + b • Y) i j + α j) ^ 2) =
        (a * b / 2) *
          (c * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 -
            (∑ i : I, ω j i * (X i j - Y i j)) ^ 2) := by
      linear_combination (c / 2) * hq1 - (1 / 2 : ℝ) * hq2
    rw [hdiff_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg ha hb) (by norm_num)) (sub_nonneg.mpr hcs_c)
  have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hcol j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  linarith

/-- Formalization Note 3 counterexample (Section 4.1.1, `main.tex:566`): using the literal
coefficient `N` (number of equality constraints) instead of `I` (number of items) makes `Ω₁`
non-convex whenever `N < I`. Here `I = Fin 3`, `J = Fin 2`, `N = 2 < 3`, `ω_{j,i} = 1`, `α_j = 0`,
and `quadOmega1 2 ω α` is not convex even on `[0, 1]^{3 × 2}`. -/
theorem quadOmega1_not_convex_of_lt_card :
    ∃ (ω : Fin 2 → Fin 3 → ℝ) (α : Fin 2 → ℝ),
      (∀ j i, 0 ≤ ω j i) ∧
      ¬ ConvexOn ℝ (unitBox (Fin 3) (Fin 2)) (quadOmega1 2 ω α) := by
  let ω : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  let α : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨ω, α, fun _ _ ↦ by norm_num [ω], fun hconv ↦ ?_⟩
  let X0 : Matrix (Fin 3) (Fin 2) ℝ := 0
  let X1 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hX0 : X0 ∈ unitBox (Fin 3) (Fin 2) :=
    mem_unitBox_iff.mpr fun _ _ ↦ ⟨by simp [X0], by simp [X0]⟩
  have hX1 : X1 ∈ unitBox (Fin 3) (Fin 2) :=
    mem_unitBox_iff.mpr fun _ _ ↦ ⟨by norm_num [X1], by norm_num [X1]⟩
  have hmid := hconv.2 hX0 hX1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [quadOmega1, quadSurrogate, quadObj, ω, α, X0, X1, smul_eq_mul,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Matrix.of_apply] at hmid
  norm_num at hmid

/-! ### Section 4.1.2: Logarithmic Non-Separable Objective and `Ω₁` Convexity -/

/-- Non-separable logarithmic objective (Section 4.1.2, Eq. `ObjectiveLog`, `main.tex:572`):
`f(X) = -∑_j ln(ω_jᵀ x_j + α_j)`. -/
noncomputable def logObj {I J : Type*} [Fintype I] [Fintype J]
    (ω : J → I → ℝ) (α : J → ℝ) (X : Matrix I J ℝ) : ℝ :=
  -∑ j : J, Real.log (∑ i : I, ω j i * X i j + α j)

/-- Separable quadratic surrogate `g(X) = ∑_j (c / (2 α_j^2)) ω_jᵀ diag(x_j ∘ x_j) ω_j`
(`main.tex:583`, parameterized by `c`; the paper's proof requires `c ≥ |I|`). -/
noncomputable def logSurrogate {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (ω : J → I → ℝ) (α : J → ℝ) (X : Matrix I J ℝ) : ℝ :=
  ∑ j : J, (c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2

/-- Bregman component `Ω₁(X) = g(X) - f(X)` for the logarithmic objective (`main.tex:582–583`). -/
noncomputable def logOmega1 {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (ω : J → I → ℝ) (α : J → ℝ) (X : Matrix I J ℝ) : ℝ :=
  logSurrogate c ω α X - logObj ω α X

/-- The logarithmic objective `logObj ω α` is convex on `nonnegMatrices I J` whenever
`ω_{j,i} ≥ 0` and `α_j > 0` (`main.tex:572`). -/
theorem logObj_convexOn {I J : Type*} [Fintype I] [Fintype J]
    {ω : J → I → ℝ} {α : J → ℝ} (hω : ∀ j i, 0 ≤ ω j i) (hα : ∀ j, 0 < α j) :
    ConvexOn ℝ (nonnegMatrices I J) (logObj ω α) := by
  refine ⟨convex_nonnegMatrices I J, fun X hX Y hY a b ha hb hab ↦ ?_⟩
  unfold logObj
  simp only [smul_eq_mul]
  have hcol : ∀ j : J,
      a * Real.log (∑ i : I, ω j i * X i j + α j) +
        b * Real.log (∑ i : I, ω j i * Y i j + α j) ≤
      Real.log (∑ i : I, ω j i * (a • X + b • Y) i j + α j) := by
    intro j
    have hxpos : 0 < ∑ i : I, ω j i * X i j + α j :=
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω j i) (mem_nonnegMatrices_iff.mp hX i j))
        (hα j)
    have hypos : 0 < ∑ i : I, ω j i * Y i j + α j :=
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω j i) (mem_nonnegMatrices_iff.mp hY i j))
        (hα j)
    rw [col_weighted_sum_combo ω α X Y hab j]
    simpa only [smul_eq_mul] using
      (strictConcaveOn_log_Ioi.concaveOn.2 hxpos hypos ha hb hab)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- One-dimensional convexity lemma: for `α > 0`, `t ↦ t^2 / (2 α^2) + log t` is convex on
`[α, ∞)`. -/
private lemma convexOn_quad_add_log {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ici α) (fun t : ℝ ↦ t ^ 2 / (2 * α ^ 2) + Real.log t) := by
  have hderiv : ∀ t ∈ Set.Ioi α,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * α ^ 2) + Real.log x) (t / α ^ 2 + t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hα ht)
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * α ^ 2)) (2 * t / (2 * α ^ 2)) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 * α ^ 2)
    have h1' : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * α ^ 2)) (t / α ^ 2) t := by
      convert h1 using 1
      have hαne : α ≠ 0 := ne_of_gt hα
      field_simp [hαne]
    exact h1'.add (Real.hasDerivAt_log ht0)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 / (2 * α ^ 2) + Real.log x) (Set.Ici α) := by
    refine ContinuousOn.add ((continuous_pow 2).div_const _).continuousOn ?_
    exact Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le hα hx)
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ 2 / (2 * α ^ 2) + Real.log x)
      (interior (Set.Ici α)) := by
    rw [interior_Ici]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv fun x : ℝ ↦ x ^ 2 / (2 * α ^ 2) + Real.log x)
      (interior (Set.Ici α)) := by
    rw [interior_Ici]
    intro s hs t ht hst
    rw [(hderiv s hs).deriv, (hderiv t ht).deriv]
    have hspos : 0 < s := lt_trans hα hs
    have htpos : 0 < t := lt_trans hα ht
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    have hprod : α ^ 2 ≤ s * t := by nlinarith [hs.out, ht.out]
    have hinv : (s * t)⁻¹ ≤ (α ^ 2)⁻¹ := inv_anti₀ hα2 hprod
    have hdiff_eq :
        (t / α ^ 2 + t⁻¹) - (s / α ^ 2 + s⁻¹) = (t - s) * ((α ^ 2)⁻¹ - (s * t)⁻¹) := by
      have hsne : s ≠ 0 := ne_of_gt hspos
      have htne : t ≠ 0 := ne_of_gt htpos
      have hαne : α ≠ 0 := ne_of_gt hα
      field_simp [hsne, htne, hαne]
      ring
    have hnonneg : 0 ≤ (t - s) * ((α ^ 2)⁻¹ - (s * t)⁻¹) :=
      mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hinv)
    linarith
  exact hmono.convexOn_of_deriv (convex_Ici α) hcont hdiff

/-- Repaired convexity theorem for logarithmic `Ω₁` (Section 4.1.2, `main.tex:579–585`): whenever
`ω_{j,i} ≥ 0`, `α_j > 0`, and `c ≥ |I|` (in particular `c = |I|`, replacing the slip `N` in
`main.tex:583`), `logOmega1 c ω α` is convex on `nonnegMatrices I J` (and hence on
`unitBox I J`). -/
theorem logOmega1_convexOn {I J : Type*} [Fintype I] [Fintype J]
    {c : ℝ} (hc : (Fintype.card I : ℝ) ≤ c)
    {ω : J → I → ℝ} {α : J → ℝ} (hω : ∀ j i, 0 ≤ ω j i) (hα : ∀ j, 0 < α j) :
    ConvexOn ℝ (nonnegMatrices I J) (logOmega1 c ω α) := by
  refine ⟨convex_nonnegMatrices I J, fun X hX Y hY a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  unfold logOmega1 logSurrogate logObj
  simp only [sub_neg_eq_add, smul_eq_mul]
  have hcol : ∀ j : J,
      (c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * ((a • X + b • Y) i j) ^ 2 +
        Real.log (∑ i : I, ω j i * (a • X + b • Y) i j + α j) ≤
      a * ((c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2 +
            Real.log (∑ i : I, ω j i * X i j + α j)) +
        b * ((c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * (Y i j) ^ 2 +
            Real.log (∑ i : I, ω j i * Y i j + α j)) := by
    intro j
    set Sx := ∑ i : I, ω j i * X i j + α j
    set Sy := ∑ i : I, ω j i * Y i j + α j
    have hSx : α j ≤ Sx :=
      le_add_of_nonneg_left
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω j i) (mem_nonnegMatrices_iff.mp hX i j))
    have hSy : α j ≤ Sy :=
      le_add_of_nonneg_left
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω j i) (mem_nonnegMatrices_iff.mp hY i j))
    have hlin : ∑ i : I, ω j i * (a • X + b • Y) i j + α j = a * Sx + b * Sy :=
      col_weighted_sum_combo ω α X Y hab j
    -- Apply 1D convexity of `t ↦ t^2 / (2 α_j^2) + log t` on `[α_j, ∞)`.
    have h1d := (convexOn_quad_add_log (hα j)).2 hSx hSy ha hb hab
    simp only [smul_eq_mul] at h1d
    have h1d_diff :
        Real.log (a * Sx + b * Sy) - (a * Real.log Sx + b * Real.log Sy) ≤
          (a * b / (2 * (α j) ^ 2)) * (Sx - Sy) ^ 2 := by
      have hid :
          a * (Sx ^ 2 / (2 * (α j) ^ 2)) + b * (Sy ^ 2 / (2 * (α j) ^ 2)) -
            (a * Sx + b * Sy) ^ 2 / (2 * (α j) ^ 2) =
          (a * b / (2 * (α j) ^ 2)) * (Sx - Sy) ^ 2 := by
        have hαne : α j ≠ 0 := ne_of_gt (hα j)
        rw [hb']; field_simp [hαne]; ring
      linarith
    have hq_diff :
        a * ((c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2) +
          b * ((c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * (Y i j) ^ 2) -
        (c / (2 * (α j) ^ 2)) * ∑ i : I, (ω j i) ^ 2 * ((a • X + b • Y) i j) ^ 2 =
        (a * b / (2 * (α j) ^ 2)) * (c * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2) := by
      have hinner :
          a * (∑ i : I, (ω j i) ^ 2 * (X i j) ^ 2) +
            b * (∑ i : I, (ω j i) ^ 2 * (Y i j) ^ 2) -
            ∑ i : I, (ω j i) ^ 2 * ((a • X + b • Y) i j) ^ 2 =
          a * b * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hb']; ring
      linear_combination (c / (2 * (α j) ^ 2)) * hinner
    have hsub_eq : Sx - Sy = ∑ i : I, ω j i * (X i j - Y i j) := by
      simp only [Sx, Sy]
      have : ∑ i : I, ω j i * (X i j - Y i j) =
          ∑ i : I, ω j i * X i j - ∑ i : I, ω j i * Y i j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hcs :
        (Sx - Sy) ^ 2 ≤ c * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 := by
      rw [hsub_eq]
      have h1 : (∑ i : I, ω j i * (X i j - Y i j)) ^ 2 ≤
          (Fintype.card I : ℝ) * ∑ i : I, (ω j i * (X i j - Y i j)) ^ 2 := by
        simpa only [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I))
            (f := fun i ↦ ω j i * (X i j - Y i j))
      exact h1.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hfactor : 0 ≤ a * b / (2 * (α j) ^ 2) := by positivity [ha, hb, hα j]
    have hle := mul_le_mul_of_nonneg_left hcs hfactor
    rw [hlin]
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- Corollary: repaired logarithmic `Ω₁` is convex on the unit box `[0, 1]^{I × J}`. -/
theorem logOmega1_convexOn_unitBox {I J : Type*} [Fintype I] [Fintype J]
    {c : ℝ} (hc : (Fintype.card I : ℝ) ≤ c)
    {ω : J → I → ℝ} {α : J → ℝ} (hω : ∀ j i, 0 ≤ ω j i) (hα : ∀ j, 0 < α j) :
    ConvexOn ℝ (unitBox I J) (logOmega1 c ω α) :=
  (logOmega1_convexOn hc hω hα).subset
    (fun _ hX ↦ mem_nonnegMatrices_iff.mpr fun i j ↦ (mem_unitBox_iff.mp hX i j).1)
    (convex_unitBox I J)

/-- Formalization Note 4 counterexample (Section 4.1.2, `main.tex:583`): using the literal
coefficient `N` (number of equality constraints) instead of `I` (number of items) makes
logarithmic `Ω₁` non-convex on `[0, 1]^{I × J}` whenever `N < I`. Here `I = Fin 3`, `J = Fin 2`,
`N = 2 < 3`, `ω_{j,i} = 1`, `α_j = 1`, and Jensen's inequality fails on the midpoint of `0` and
`(1/10) • 1 ∈ [0, 1]^{3 × 2}`. -/
theorem logOmega1_not_convex_of_lt_card :
    ∃ (ω : Fin 2 → Fin 3 → ℝ) (α : Fin 2 → ℝ),
      (∀ j i, 0 ≤ ω j i) ∧ (∀ j, 0 < α j) ∧
      ¬ ConvexOn ℝ (unitBox (Fin 3) (Fin 2)) (logOmega1 2 ω α) := by
  let ω : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  let α : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨ω, α, fun _ _ ↦ by norm_num [ω], fun _ ↦ by norm_num [α], fun hconv ↦ ?_⟩
  let X0 : Matrix (Fin 3) (Fin 2) ℝ := 0
  let X1 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  have hX0 : X0 ∈ unitBox (Fin 3) (Fin 2) :=
    mem_unitBox_iff.mpr fun _ _ ↦ ⟨by simp [X0], by simp [X0]⟩
  have hX1 : X1 ∈ unitBox (Fin 3) (Fin 2) :=
    mem_unitBox_iff.mpr fun _ _ ↦ ⟨by norm_num [X1], by norm_num [X1]⟩
  have hmid := hconv.2 hX0 hX1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [logOmega1, logSurrogate, logObj, ω, α, X0, X1, sub_neg_eq_add, smul_eq_mul,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Matrix.of_apply] at hmid
  -- Simplify numeric sums inside `Real.log`: `log 1 = 0`, `log (23/20)`, `log (13/10)`.
  have harg1 : (1 : ℝ) * ((1 / 2) * 0 + (1 / 2) * (1 / 10)) +
      1 * ((1 / 2) * 0 + (1 / 2) * (1 / 10)) +
      1 * ((1 / 2) * 0 + (1 / 2) * (1 / 10)) + 1 = 23 / 20 := by norm_num
  have harg2 : (1 : ℝ) * 0 + 1 * 0 + 1 * 0 + 1 = 1 := by norm_num
  have harg3 : (1 : ℝ) * (1 / 10) + 1 * (1 / 10) + 1 * (1 / 10) + 1 = 13 / 10 := by norm_num
  rw [harg1, harg2, harg3, Real.log_one] at hmid
  -- `2 * log (23/20) - log (13/10) = log ((23/20)^2 / (13/10)) = log (529/520)`.
  have hlog_ratio :
      2 * Real.log (23 / 20 : ℝ) - Real.log (13 / 10 : ℝ) = Real.log (529 / 520 : ℝ) := by
    symm
    have h1 : (529 / 520 : ℝ) = (23 / 20 : ℝ) ^ 2 / (13 / 10 : ℝ) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  -- Lower bound `log (529/520) ≥ 1 - 520/529 = 9/529 > 3/200 = 0.015`.
  have hlog_lb : (9 / 529 : ℝ) ≤ Real.log (529 / 520 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 529 / 520)
    linarith [show 1 - (529 / 520 : ℝ)⁻¹ = 9 / 529 by norm_num]
  linarith

/-! ### Section 3.4: Post-Processing Randomized Rounding on the Sub-Simplex -/

/-- Probability mass function on `Option J` for post-processing a fractional row `x ∈ subSimplex J`
(Section 3.4, `main.tex:507–508`): assigns item to owner `j` with probability `x_j`, and leaves
the item unassigned (`none`) with probability `1 - ∑ j, x_j`. -/
noncomputable def rowRoundingPMF {J : Type*} [Fintype J]
    {x : J → ℝ} (hx : x ∈ subSimplex J) : PMF (Option J) :=
  PMF.ofFintype
    (fun o : Option J ↦ match o with
      | some j => ENNReal.ofReal (x j)
      | none => ENNReal.ofReal (1 - ∑ j : J, x j))
    (by
      have hx' := mem_subSimplex_iff.mp hx
      rw [Fintype.sum_option]
      have hsum_ofReal :
          ∑ j : J, ENNReal.ofReal (x j) = ENNReal.ofReal (∑ j : J, x j) :=
        (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hx'.1 j)).symm
      rw [hsum_ofReal, ← ENNReal.ofReal_add (sub_nonneg.mpr hx'.2)
        (Finset.sum_nonneg fun j _ ↦ hx'.1 j)]
      simp)

/-- Binary indicator vector induced by a sampled assignment `o : Option J`. -/
def optionToBinaryVec {J : Type*} [DecidableEq J] (o : Option J) (j : J) : ℝ :=
  if o = some j then 1 else 0

/-- Every rounded sample `o : Option J` is binary (`∈ {0, 1}`) and satisfies `∑ j, z_j ≤ 1`. -/
theorem optionToBinaryVec_feasible {J : Type*} [Fintype J] [DecidableEq J] (o : Option J) :
    (∀ j, AssignmentMode.binary.Satisfies (optionToBinaryVec o j)) ∧
      optionToBinaryVec o ∈ subSimplex J := by
  refine ⟨fun j ↦ ?_, mem_subSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · unfold optionToBinaryVec
    split_ifs <;> simp [AssignmentMode.satisfies_binary_iff]
  · unfold optionToBinaryVec
    split_ifs <;> norm_num
  · cases o with
    | none =>
        simp [optionToBinaryVec]
    | some j₀ =>
        unfold optionToBinaryVec
        simp

/-- Exact unbiasedness of simplex randomized rounding (Section 3.4, `main.tex:508`): the expected
indicator of assigning the item to owner `j` equals the fractional entry `x_j`. -/
theorem rowRoundingPMF_expected_entry {J : Type*} [Fintype J] [DecidableEq J]
    {x : J → ℝ} (hx : x ∈ subSimplex J) (j : J) :
    ∑ o : Option J, (rowRoundingPMF hx o).toReal * optionToBinaryVec o j = x j := by
  have hx' := mem_subSimplex_iff.mp hx
  rw [Fintype.sum_option]
  simp only [optionToBinaryVec, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one, rowRoundingPMF, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (hx'.1 j)
  · intro k _ hkj
    have hne : (some k : Option J) ≠ some j := by simp [hkj]
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Randomized rounding preserves every linear feature-owner functional `(Xᵀ w)_j` in expectation,
so expected constraint values satisfy both inequalities `Xᵀ u_m ≤ b_m` and equalities
`Xᵀ v_n = c_n`. -/
theorem rounding_preserves_linear_constraints_in_expectation {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    {X : Matrix I J ℝ} (hX : ∀ i, X i ∈ subSimplex J) (w : I → ℝ) (j : J) :
    ∑ i : I, w i * (∑ o : Option J, (rowRoundingPMF (hX i) o).toReal * optionToBinaryVec o j) =
      (Xᵀ *ᵥ w) j := by
  simp only [rowRoundingPMF_expected_entry, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ### Section 5.1: Financial Product Marketing and Population Stability Index (PSI) -/

/-- Single term `(p - q) ln(p / q)` of the Population Stability Index (PSI)
(Section 5.1, `main.tex:778`). -/
noncomputable def psiTerm (p q : ℝ) : ℝ :=
  (p - q) * Real.log (p / q)

/-- Explicit formula for `psiTerm`. -/
theorem psiTerm_eq (p q : ℝ) : psiTerm p q = (p - q) * Real.log (p / q) := by
  rfl

/-- Exact identity expressing `psiTerm p q` as the symmetrized Kullback–Leibler divergence using
Mathlib's `InformationTheory.klFun`: `psiTerm p q = q * klFun (p / q) + p * klFun (q / p)`. -/
theorem psiTerm_eq_symm_klFun {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    psiTerm p q = q * InformationTheory.klFun (p / q) + p * InformationTheory.klFun (q / p) := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  unfold psiTerm
  rw [InformationTheory.klFun_apply, InformationTheory.klFun_apply,
    Real.log_div hpne hqne, Real.log_div hqne hpne]
  field_simp [hpne, hqne]
  ring

/-- Nonnegativity of `psiTerm p q` for `p > 0, q > 0`, directly via
`InformationTheory.klFun_nonneg`. -/
theorem psiTerm_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 ≤ psiTerm p q := by
  rw [psiTerm_eq_symm_klFun hp hq]
  have h1 := InformationTheory.klFun_nonneg (div_nonneg (le_of_lt hp) (le_of_lt hq))
  have h2 := InformationTheory.klFun_nonneg (div_nonneg (le_of_lt hq) (le_of_lt hp))
  exact add_nonneg (mul_nonneg (le_of_lt hq) h1) (mul_nonneg (le_of_lt hp) h2)

/-- `psiTerm p q = 0` iff `p = q` for `p > 0, q > 0`, via `InformationTheory.klFun_eq_zero_iff`. -/
theorem psiTerm_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    psiTerm p q = 0 ↔ p = q := by
  rw [psiTerm_eq_symm_klFun hp hq]
  have h1 : 0 ≤ q * InformationTheory.klFun (p / q) :=
    mul_nonneg (le_of_lt hq)
      (InformationTheory.klFun_nonneg (div_nonneg (le_of_lt hp) (le_of_lt hq)))
  have h2 : 0 ≤ p * InformationTheory.klFun (q / p) :=
    mul_nonneg (le_of_lt hp)
      (InformationTheory.klFun_nonneg (div_nonneg (le_of_lt hq) (le_of_lt hp)))
  rw [add_eq_zero_iff_of_nonneg h1 h2]
  constructor
  · rintro ⟨hqkl, _⟩
    have hkl0 : InformationTheory.klFun (p / q) = 0 :=
      (mul_eq_zero.mp hqkl).resolve_left (ne_of_gt hq)
    have hdiv1 : p / q = 1 :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg (le_of_lt hp) (le_of_lt hq))).mp hkl0
    exact (div_eq_one_iff_eq (ne_of_gt hq)).mp hdiv1
  · rintro rfl
    simp [div_self (ne_of_gt hp), InformationTheory.klFun_one]

/-- For fixed `q > 0`, the PSI term `p ↦ (p - q) ln(p / q)` is convex on `(0, ∞)`. -/
theorem psiTerm_convexOn {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ (Set.Ioi 0) (fun p ↦ psiTerm p q) := by
  have hdecomp : Set.EqOn
      (fun p ↦ ((p * Real.log p + (-Real.log q) * p) + q * (-Real.log p)) + q * Real.log q)
      (fun p ↦ psiTerm p q)
      (Set.Ioi 0) := by
    intro p hp
    dsimp only
    unfold psiTerm
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
    ring
  have h1 : ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ ↦ p * Real.log p) :=
    Real.strictConvexOn_mul_log.convexOn.subset (fun _ hx ↦ le_of_lt hx) (convex_Ioi 0)
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ ↦ (-Real.log q) * p) :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h3 : ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ ↦ q * (-Real.log p)) := by
    have hneg : ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ ↦ -Real.log p) :=
      strictConcaveOn_log_Ioi.concaveOn.neg
    simpa only [Pi.smul_apply, smul_eq_mul] using hneg.smul (le_of_lt hq)
  have h4 : ConvexOn ℝ (Set.Ioi 0) (fun _ : ℝ ↦ q * Real.log q) :=
    convexOn_const (q * Real.log q) (convex_Ioi 0)
  exact (((h1.add h2).add h3).add h4).congr hdecomp

/-- Group demographic share `p_{j,k}(X) = (∑_{i ∈ I_k} c_{ij} x_{ij}) / b_j` in the Section 5.1
financial product marketing problem (`main.tex:785`). -/
noncomputable def marketingGroupShare {I J K : Type*} [Fintype I] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) (X : Matrix I J ℝ) (j : J) (k : K) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i ↦ group i = k), c i j * X i j) / b j

/-- Formula for `marketingGroupShare`. -/
theorem marketingGroupShare_eq {I J K : Type*} [Fintype I] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) (X : Matrix I J ℝ) (j : J) (k : K) :
    marketingGroupShare group c b X j k =
      (∑ i ∈ Finset.univ.filter (fun i ↦ group i = k), c i j * X i j) / b j := by
  rfl

/-- Total Population Stability Index (PSI) objective in Section 5.1 (`main.tex:785`):
`∑_j ∑_k (p_{j,k}(X) - q_{j,k}) ln(p_{j,k}(X) / q_{j,k})`. -/
noncomputable def marketingPSI {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) (q : J → K → ℝ) (X : Matrix I J ℝ) : ℝ :=
  ∑ j : J, ∑ k : K, psiTerm (marketingGroupShare group c b X j k) (q j k)

/-- Under the inventory supply equality `∑_i c_{ij} x_{ij} = b_j` (with `b_j ≠ 0`), the group
shares `p_{j,k}(X)` across the disjoint partition `{I_k}` sum to `1` (`main.tex:786`). -/
theorem marketingGroupShare_sum_eq_one {I J K : Type*}
    [Fintype I] [Fintype K] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) (X : Matrix I J ℝ) {j : J}
    (hb : b j ≠ 0) (hsup : ∑ i : I, c i j * X i j = b j) :
    ∑ k : K, marketingGroupShare group c b X j k = 1 := by
  unfold marketingGroupShare
  rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hsup,
    div_self hb]

/-- Nonnegativity of `marketingPSI`: whenever every group share `p_{j,k}(X)` and desired target
`q_{j,k}` is strictly positive, `0 ≤ marketingPSI group c b q X`. -/
theorem marketingPSI_nonneg {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) (q : J → K → ℝ) (X : Matrix I J ℝ)
    (hp : ∀ j k, 0 < marketingGroupShare group c b X j k) (hq : ∀ j k, 0 < q j k) :
    0 ≤ marketingPSI group c b q X :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ psiTerm_nonneg (hp j k) (hq j k)

/-- `marketingPSI` vanishes iff every group share matches the owner's target distribution
`p_{j,k}(X) = q_{j,k}`. -/
theorem marketingPSI_eq_zero_iff {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) (q : J → K → ℝ) (X : Matrix I J ℝ)
    (hp : ∀ j k, 0 < marketingGroupShare group c b X j k) (hq : ∀ j k, 0 < q j k) :
    marketingPSI group c b q X = 0 ↔
      ∀ j k, marketingGroupShare group c b X j k = q j k := by
  unfold marketingPSI
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ psiTerm_nonneg (hp j k) (hq j k))]
  constructor
  · intro h j k
    have hj := h j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦
      psiTerm_nonneg (hp j k') (hq j k'))).mp hj k (Finset.mem_univ k)
    exact (psiTerm_eq_zero_iff (hp j k) (hq j k)).mp hk
  · intro hall j _
    exact Finset.sum_eq_zero fun k _ ↦ (psiTerm_eq_zero_iff (hp j k) (hq j k)).mpr (hall j k)

/-- Convexity of the Section 5.1 financial marketing PSI objective on the positive-share cone
`{X | ∀ j k, 0 < p_{j,k}(X)}` whenever all target probabilities `q_{j,k} > 0`. -/
theorem marketingPSI_convexOn {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (group : I → K) (c : Matrix I J ℝ) (b : J → ℝ) {q : J → K → ℝ} (hq : ∀ j k, 0 < q j k) :
    ConvexOn ℝ {X | ∀ j k, 0 < marketingGroupShare group c b X j k}
      (marketingPSI group c b q) := by
  have hlin : ∀ (X Y : Matrix I J ℝ) (a d : ℝ) (j : J) (k : K),
      marketingGroupShare group c b (a • X + d • Y) j k =
        a * marketingGroupShare group c b X j k + d * marketingGroupShare group c b Y j k := by
    intro X Y a d j k
    unfold marketingGroupShare
    have hnum :
        ∑ i ∈ Finset.univ.filter (fun i ↦ group i = k), c i j * (a • X + d • Y) i j =
          a * (∑ i ∈ Finset.univ.filter (fun i ↦ group i = k), c i j * X i j) +
            d * (∑ i ∈ Finset.univ.filter (fun i ↦ group i = k), c i j * Y i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
  have hconvSet : Convex ℝ {X | ∀ j k, 0 < marketingGroupShare group c b X j k} := by
    intro X hX Y hY a d ha hd hab j k
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hd1 : d = 1 := by linarith
      rw [hd1, zero_mul, one_mul, zero_add]
      exact hY j k
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos (hX j k))
        (mul_nonneg hd (le_of_lt (hY j k)))
  refine ⟨hconvSet, fun X hX Y hY a d ha hd hab ↦ ?_⟩
  unfold marketingPSI
  simp only [smul_eq_mul]
  have hterm : ∀ j k,
      psiTerm (marketingGroupShare group c b (a • X + d • Y) j k) (q j k) ≤
        a * psiTerm (marketingGroupShare group c b X j k) (q j k) +
          d * psiTerm (marketingGroupShare group c b Y j k) (q j k) := by
    intro j k
    rw [hlin]
    simpa only [smul_eq_mul] using
      (psiTerm_convexOn (hq j k)).2 (hX j k) (hY j k) ha hd hab
  calc ∑ j : J, ∑ k : K, psiTerm (marketingGroupShare group c b (a • X + d • Y) j k) (q j k)
      ≤ ∑ j : J, ∑ k : K,
          (a * psiTerm (marketingGroupShare group c b X j k) (q j k) +
            d * psiTerm (marketingGroupShare group c b Y j k) (q j k)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
    _ = a * (∑ j : J, ∑ k : K, psiTerm (marketingGroupShare group c b X j k) (q j k)) +
          d * (∑ j : J, ∑ k : K, psiTerm (marketingGroupShare group c b Y j k) (q j k)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

end Papers.arxiv_2210_16986
