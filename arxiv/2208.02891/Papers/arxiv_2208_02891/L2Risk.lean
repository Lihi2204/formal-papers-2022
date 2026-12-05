module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Integration

import Papers.arxiv_2208_02891.AnovaSpace
import Papers.arxiv_2208_02891.JacobiEstimates
import Papers.arxiv_2208_02891.Stability
import PaperLib.Probability.Concentration.MatrixChernoff
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# $L^2$-Risk Bound for the Truncated Jacobi–ANOVA Estimator (`arXiv:2208.02891`)

This module formalizes Section 5 of `arXiv:2208.02891` under standard Lean axioms:

1. Pointwise improvement of coefficient-wise truncation `abs_sub_trunc_le_abs_sub` and Borel
   measurability of matrix inversion `measurable_matrix_inv`.
2. Measurability and integrability of the truncated least-squares Jacobi–ANOVA estimator's squared
   error `integrable_weightedL2NormSq_sub_truncEstimator`.
3. Non-asymptotic $L^2$-risk upper bound `expected_weightedL2NormSq_sub_truncEstimator_le` for the
   truncated estimator `truncEstimator` (`\label{th:l2risk}`, Theorem 2).

## Main declarations

* `Papers.arxiv_2208_02891.abs_sub_trunc_le_abs_sub`: truncation contracts pointwise error for
  bounded regression targets `|a| ≤ K`.
* `Papers.arxiv_2208_02891.measurable_matrix_inv`: Borel measurability of matrix inversion.
* `Papers.arxiv_2208_02891.integrable_weightedL2NormSq_sub_truncEstimator`: integrability of
  the truncated estimator's squared weighted $L^2$ error.
* `Papers.arxiv_2208_02891.expected_weightedL2NormSq_sub_truncEstimator_le`: Theorem 2.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 876–1058):
  `\label{th:l2risk}`.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

/-! ### Truncated Estimator and $L^2$-Risk Bound (Theorem 2) -/

/-- Pointwise truncation improves approximation of any `a` with `|a| ≤ K`:
`|a - truncSign b * min K |b|| ≤ |a - b|`. -/
theorem abs_sub_trunc_le_abs_sub {K a b : ℝ} (ha : |a| ≤ K) :
    |a - truncSign b * min K (|b|)| ≤ |a - b| := by
  have hK : 0 ≤ K := (abs_nonneg a).trans ha
  have ha_le : a ≤ K := (abs_le.mp ha).2
  have hneg_le_a : -K ≤ a := (abs_le.mp ha).1
  rw [truncSign_def]
  by_cases hb : 0 ≤ b
  · simp only [hb, ite_true, one_mul, abs_of_nonneg hb]
    rcases le_or_gt b K with hbK | hKb
    · rw [min_eq_right hbK]
    · rw [min_eq_left hKb.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · have hb_lt : b < 0 := lt_of_not_ge hb
    simp only [hb, ite_false, neg_one_mul, abs_of_neg hb_lt]
    rcases le_or_gt (-b) K with hbK | hKb
    · rw [min_eq_right hbK, neg_neg]
    · rw [min_eq_left hKb.le, sub_neg_eq_add, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- Borel measurability of matrix inversion `M ↦ M⁻¹` on `Matrix ι ι ℝ`. -/
theorem measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun M : Matrix ι ι ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix ι ι ℝ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix ι ι ℝ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  rw [show (fun M : Matrix ι ι ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact hdet.inv.smul hadj

private lemma continuous_designMatrix (d N m n : ℕ) (α : ℝ) :
    Continuous (designMatrix d N m n α) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [designMatrix_apply, anovaProdPoly_def]
  fun_prop

private lemma continuous_gramMatrix (d N m n : ℕ) (α : ℝ) :
    Continuous (gramMatrix d N m n α) := by
  rw [show gramMatrix d N m n α = fun X ↦
      (designMatrix d N m n α X)ᵀ * designMatrix d N m n α X from
    funext fun X ↦ gramMatrix_def d N m n α X]
  exact (continuous_designMatrix d N m n α).matrix_transpose.matrix_mul
    (continuous_designMatrix d N m n α)

private lemma measurable_lsCoeffs {Ω : Type*} [MeasurableSpace Ω] (d N m n : ℕ) (α : ℝ)
    {X : Fin n → Ω → Fin d → ℝ} {Y : Fin n → Ω → ℝ}
    (hX_meas : ∀ p, Measurable (X p)) (hY_meas : ∀ p, Measurable (Y p)) :
    Measurable (fun ω ↦ lsCoeffs d N m n α (fun p ↦ X p ω) (fun p ↦ Y p ω)) := by
  have hX' : Measurable (fun ω p ↦ X p ω) := measurable_pi_iff.mpr hX_meas
  have hG_inv : Measurable (fun ω ↦ (gramMatrix d N m n α fun p ↦ X p ω)⁻¹) :=
    (measurable_matrix_inv (ι := Fin (KNmdFinset d N m).card)).comp
      ((continuous_gramMatrix d N m n α).measurable.comp hX')
  have hF : Measurable (fun ω ↦ designMatrix d N m n α fun p ↦ X p ω) :=
    (continuous_designMatrix d N m n α).measurable.comp hX'
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp only [lsCoeffs_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  refine ((Matrix.measurable_apply (i := j) (j := k)).comp hG_inv).mul ?_
  refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
  exact ((Matrix.measurable_apply (i := p) (j := k)).comp hF).mul
    (measurable_const.mul (hY_meas p))

private lemma measurable_truncEstimator_uncurry {Ω : Type*} [MeasurableSpace Ω]
    (K_f : ℝ) (d N m n : ℕ) (α : ℝ) {X : Fin n → Ω → Fin d → ℝ} {Y : Fin n → Ω → ℝ}
    (hX_meas : ∀ p, Measurable (X p)) (hY_meas : ∀ p, Measurable (Y p)) :
    Measurable (fun q : Ω × (Fin d → ℝ) ↦
      truncEstimator K_f d N m n α (fun p ↦ X p q.1) (fun p ↦ Y p q.1) q.2) := by
  have hc := measurable_lsCoeffs d N m n α hX_meas hY_meas
  have hls : Measurable (fun q : Ω × (Fin d → ℝ) ↦
      lsEstimator d N m n α (fun p ↦ X p q.1) (fun p ↦ Y p q.1) q.2) := by
    simp_rw [lsEstimator_def]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hpoly : Continuous fun x : Fin d → ℝ ↦
        anovaProdPoly d α (basisEnum d N m j).1 x := by
      simp_rw [anovaProdPoly_def]; fun_prop
    exact ((measurable_pi_apply j).comp (hc.comp measurable_fst)).mul
      (hpoly.measurable.comp measurable_snd)
  have hsign : Measurable truncSign := by
    rw [show truncSign = fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1 from
      funext truncSign_def]
    exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
  have htrunc : Measurable (fun t : ℝ ↦ truncSign t * min K_f (|t|)) :=
    hsign.mul (by fun_prop : Continuous fun t : ℝ ↦ min K_f (|t|)).measurable
  rw [show (fun q : Ω × (Fin d → ℝ) ↦
      truncEstimator K_f d N m n α (fun p ↦ X p q.1) (fun p ↦ Y p q.1) q.2) =
      fun q ↦ truncSign (lsEstimator d N m n α (fun p ↦ X p q.1) (fun p ↦ Y p q.1) q.2) *
        min K_f (|lsEstimator d N m n α (fun p ↦ X p q.1) (fun p ↦ Y p q.1) q.2|) from
    funext fun q ↦ truncEstimator_def K_f d N m n α (fun p ↦ X p q.1) (fun p ↦ Y p q.1) q.2]
  exact htrunc.comp hls

private lemma integral_one_prodJacobiMeasure {d : ℕ} {α : ℝ} (hα : -1 < α) :
    ∫ _x : Fin d → ℝ, (1 : ℝ) ∂(prodJacobiMeasure d α) = (hAlpha α 0) ^ d := by
  let _ : IsProbabilityMeasure (prodJacobiProbMeasure d α) :=
    isProbabilityMeasure_prodJacobiProbMeasure d hα
  have h1 : ∫ _x : Fin d → ℝ, (1 : ℝ) ∂(prodJacobiProbMeasure d α) = 1 := by simp
  rw [integral_prodJacobiProbMeasure d hα] at h1
  have hh : 0 < (hAlpha α 0) ^ d := pow_pos (hAlpha_pos hα 0) d
  exact ((inv_mul_eq_one₀ hh.ne').mp h1).symm

private lemma abs_truncEstimator_le {K_f : ℝ} (hK : 0 ≤ K_f) (d N m n : ℕ) (α : ℝ)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) (x : Fin d → ℝ) :
    |truncEstimator K_f d N m n α X Y x| ≤ K_f := by
  rw [truncEstimator_def, abs_mul, truncSign_def]
  have hs : |(if 0 ≤ lsEstimator d N m n α X Y x then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> norm_num
  rw [hs, one_mul, abs_of_nonneg (le_min hK (abs_nonneg _))]
  exact min_le_left _ _

private lemma measurable_truncEstimator_space (K_f : ℝ) (d N m n : ℕ) (α : ℝ)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    Measurable (truncEstimator K_f d N m n α X Y) := by
  have hls : Continuous (lsEstimator d N m n α X Y) := by
    rw [show lsEstimator d N m n α X Y = fun x ↦ ∑ j : Fin (KNmdFinset d N m).card,
        lsCoeffs d N m n α X Y j * anovaProdPoly d α (basisEnum d N m j).1 x from
      funext fun x ↦ lsEstimator_def d N m n α X Y x]
    simp_rw [anovaProdPoly_def]
    fun_prop
  have hsign : Measurable truncSign := by
    rw [show truncSign = fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1 from
      funext truncSign_def]
    exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
  have htrunc : Measurable (fun t : ℝ ↦ truncSign t * min K_f (|t|)) :=
    hsign.mul (by fun_prop : Continuous fun t : ℝ ↦ min K_f (|t|)).measurable
  rw [show truncEstimator K_f d N m n α X Y = fun x ↦
      truncSign (lsEstimator d N m n α X Y x) * min K_f (|lsEstimator d N m n α X Y x|) from
    funext fun x ↦ truncEstimator_def K_f d N m n α X Y x]
  exact htrunc.comp hls.measurable

private lemma weightedL2NormSq_sub_truncEstimator_le {d N m n : ℕ} {α K_f : ℝ} (hα : -1 < α)
    (hK : 0 ≤ K_f) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |f x| ≤ K_f)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    0 ≤ weightedL2NormSq d α (fun x ↦ f x - truncEstimator K_f d N m n α X Y x) ∧
      weightedL2NormSq d α (fun x ↦ f x - truncEstimator K_f d N m n α X Y x) ≤
        4 * K_f ^ 2 * (hAlpha α 0) ^ d := by
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  rw [weightedL2NormSq_def]
  refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
  have hmeas : Measurable fun x : Fin d → ℝ ↦
      (f x - truncEstimator K_f d N m n α X Y x) ^ 2 :=
    (hf_meas.sub (measurable_truncEstimator_space K_f d N m n α X Y)).pow_const 2
  have hle_ae : ∀ᵐ x ∂(prodJacobiMeasure d α),
      (f x - truncEstimator K_f d N m n α X Y x) ^ 2 ≤ 4 * K_f ^ 2 := by
    filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα] with x hx
    have hfx := hf_bdd x hx
    have htx := abs_truncEstimator_le hK d N m n α X Y x
    have habs : |f x - truncEstimator K_f d N m n α X Y x| ≤ 2 * K_f := by
      calc
        |f x - truncEstimator K_f d N m n α X Y x|
            ≤ |f x| + |truncEstimator K_f d N m n α X Y x| := abs_sub _ _
        _ ≤ K_f + K_f := add_le_add hfx htx
        _ = 2 * K_f := by ring
    have hsq : |f x - truncEstimator K_f d N m n α X Y x| ^ 2 ≤ (2 * K_f) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith
  have hint : Integrable (fun x : Fin d → ℝ ↦
      (f x - truncEstimator K_f d N m n α X Y x) ^ 2) (prodJacobiMeasure d α) := by
    refine (integrable_const (4 * K_f ^ 2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hle_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  calc
    ∫ x, (f x - truncEstimator K_f d N m n α X Y x) ^ 2 ∂(prodJacobiMeasure d α)
        ≤ ∫ _x, (4 * K_f ^ 2 : ℝ) ∂(prodJacobiMeasure d α) :=
          integral_mono_ae hint (integrable_const _) hle_ae
    _ = 4 * K_f ^ 2 * ∫ _x, (1 : ℝ) ∂(prodJacobiMeasure d α) := by
          rw [← integral_const_mul]; simp
    _ = 4 * K_f ^ 2 * (hAlpha α 0) ^ d := by rw [integral_one_prodJacobiMeasure hα]

/-- Measurability and integrability of the truncated estimator's squared $L^2$-error. -/
theorem integrable_weightedL2NormSq_sub_truncEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d N m n : ℕ} {α K_f : ℝ} (hα : -1 < α)
    (hK : 0 ≤ K_f) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |f x| ≤ K_f)
    {X : Fin n → Ω → Fin d → ℝ} (hX_meas : ∀ p, Measurable (X p))
    {ε : Fin n → Ω → ℝ} (hε_meas : ∀ p, Measurable (ε p)) :
    Integrable (fun ω ↦ weightedL2NormSq d α (fun x ↦
      f x - truncEstimator K_f d N m n α (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x)) P := by
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  have hY_meas : ∀ p, Measurable fun ω ↦ f (X p ω) + ε p ω :=
    fun p ↦ (hf_meas.comp (hX_meas p)).add (hε_meas p)
  have hjoint : Measurable (fun q : Ω × (Fin d → ℝ) ↦
      (f q.2 - truncEstimator K_f d N m n α (fun p ↦ X p q.1)
        (fun p ↦ f (X p q.1) + ε p q.1) q.2) ^ 2) :=
    ((hf_meas.comp measurable_snd).sub
      (measurable_truncEstimator_uncurry K_f d N m n α hX_meas hY_meas)).pow_const 2
  have hsm : StronglyMeasurable (fun ω ↦ weightedL2NormSq d α (fun x ↦
      f x - truncEstimator K_f d N m n α (fun p ↦ X p ω)
        (fun p ↦ f (X p ω) + ε p ω) x)) := by
    simp_rw [weightedL2NormSq_def]
    exact hjoint.stronglyMeasurable.integral_prod_right'
  refine (integrable_const (4 * K_f ^ 2 * (hAlpha α 0) ^ d)).mono'
    hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hbd := weightedL2NormSq_sub_truncEstimator_le (N := N) (m := m) hα hK hf_meas hf_bdd
    (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω)
  rw [Real.norm_of_nonneg hbd.1]
  exact hbd.2

private lemma memLp_two_of_bdd_prodJacobiMeasure {d : ℕ} {α K_f : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |f x| ≤ K_f) :
    MemLp f 2 (prodJacobiMeasure d α) := by
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  refine MemLp.of_bound hf_meas.aestronglyMeasurable K_f ?_
  filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα] with x hx
  simpa only [Real.norm_eq_abs] using hf_bdd x hx

private lemma memLp_two_linComb {d : ℕ} {α : ℝ} (hα : -1 < α) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (k : ι → Fin d → ℕ) :
    MemLp (fun x ↦ ∑ i ∈ s, c i * anovaProdPoly d α (k i) x) 2 (prodJacobiMeasure d α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((memLp_two_anovaProdPoly hα (k a)).const_mul (c a)).add ih

private lemma weightedL2Inner_projErr_anovaProdPoly {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (prodJacobiMeasure d α))
    {k₀ : Fin d → ℕ} (hk₀ : k₀ ∈ KNmdFinset d N m) :
    weightedL2Inner d α (fun x ↦ f x - jacobiProjReal N m α f x) (anovaProdPoly d α k₀) = 0 := by
  rw [weightedL2Inner_def]
  have hproj : ∀ x, (f x - jacobiProjReal N m α f x) * anovaProdPoly d α k₀ x =
      f x * anovaProdPoly d α k₀ x -
        ∑ k ∈ KNmdFinset d N m, jacobiCoeffReal α f k *
          (anovaProdPoly d α k x * anovaProdPoly d α k₀ x) := by
    intro x
    rw [jacobiProjReal_def, sub_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hproj]
  have hf_int : Integrable (fun x ↦ f x * anovaProdPoly d α k₀ x) (prodJacobiMeasure d α) :=
    hf.integrable_mul (memLp_two_anovaProdPoly hα k₀)
  have hsum_int : ∀ k ∈ KNmdFinset d N m,
      Integrable (fun x ↦ jacobiCoeffReal α f k *
        (anovaProdPoly d α k x * anovaProdPoly d α k₀ x)) (prodJacobiMeasure d α) :=
    fun k _ ↦ ((memLp_two_anovaProdPoly hα k).integrable_mul
      (memLp_two_anovaProdPoly hα k₀)).const_mul _
  rw [integral_sub hf_int (integrable_finsetSum _ hsum_int), integral_finsetSum _ hsum_int]
  have hterm : ∀ k ∈ KNmdFinset d N m,
      ∫ x, jacobiCoeffReal α f k * (anovaProdPoly d α k x * anovaProdPoly d α k₀ x)
          ∂(prodJacobiMeasure d α) =
        if k = k₀ then jacobiCoeffReal α f k else 0 := by
    intro k _
    rw [integral_const_mul, ← weightedL2Inner_def, weightedL2Inner_anovaProdPoly hα]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
  rw [← weightedL2Inner_def, ← jacobiCoeffReal_def, sub_self]

private lemma jacobiProjReal_eq_sum_basisEnum (d N m : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    jacobiProjReal N m α f x =
      ∑ j : Fin (KNmdFinset d N m).card,
        jacobiCoeffReal α f (basisEnum d N m j).1 *
          anovaProdPoly d α (basisEnum d N m j).1 x := by
  rw [jacobiProjReal_def]
  symm
  calc
    ∑ j : Fin (KNmdFinset d N m).card,
        jacobiCoeffReal α f (basisEnum d N m j).1 *
          anovaProdPoly d α (basisEnum d N m j).1 x
      = ∑ k : KNmdFinset d N m,
          jacobiCoeffReal α f k.1 * anovaProdPoly d α k.1 x :=
        Equiv.sum_comp (basisEnum d N m)
          (fun k : KNmdFinset d N m ↦ jacobiCoeffReal α f k.1 * anovaProdPoly d α k.1 x)
    _ = ∑ k ∈ KNmdFinset d N m, jacobiCoeffReal α f k * anovaProdPoly d α k x :=
        Finset.sum_coe_sort (KNmdFinset d N m)
          (fun k ↦ jacobiCoeffReal α f k * anovaProdPoly d α k x)

private lemma weightedL2NormSq_sub_sum_eq {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (prodJacobiMeasure d α))
    (a : Fin (KNmdFinset d N m).card → ℝ) :
    weightedL2NormSq d α
        (fun x ↦ f x - ∑ j, a j * anovaProdPoly d α (basisEnum d N m j).1 x) =
      weightedL2NormSq d α (fun x ↦ f x - jacobiProjReal N m α f x) +
        ∑ j : Fin (KNmdFinset d N m).card,
          (jacobiCoeffReal α f (basisEnum d N m j).1 - a j) ^ 2 := by
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f x - jacobiProjReal N m α f x
  let dVec : Fin (KNmdFinset d N m).card → ℝ :=
    fun j ↦ jacobiCoeffReal α f (basisEnum d N m j).1 - a j
  let r : (Fin d → ℝ) → ℝ :=
    fun x ↦ ∑ j : Fin (KNmdFinset d N m).card, dVec j * anovaProdPoly d α (basisEnum d N m j).1 x
  have hproj_lp : MemLp (jacobiProjReal N m α f) 2 (prodJacobiMeasure d α) := by
    rw [show jacobiProjReal N m α f = fun x ↦ ∑ j : Fin (KNmdFinset d N m).card,
        jacobiCoeffReal α f (basisEnum d N m j).1 *
          anovaProdPoly d α (basisEnum d N m j).1 x from
      funext (jacobiProjReal_eq_sum_basisEnum d N m α f)]
    exact memLp_two_linComb hα Finset.univ _ _
  have hg_lp : MemLp g 2 (prodJacobiMeasure d α) := hf.sub hproj_lp
  have hr_lp : MemLp r 2 (prodJacobiMeasure d α) := memLp_two_linComb hα Finset.univ dVec _
  have hsplit : ∀ x, f x - ∑ j, a j * anovaProdPoly d α (basisEnum d N m j).1 x = g x + r x := by
    intro x
    have hsum_r : jacobiProjReal N m α f x - ∑ j, a j * anovaProdPoly d α (basisEnum d N m j).1 x =
        r x := by
      rw [jacobiProjReal_eq_sum_basisEnum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [dVec]; ring
    dsimp [g]; linarith
  have hexp : ∀ x, (g x + r x) ^ 2 = g x ^ 2 + 2 * (g x * r x) + r x ^ 2 := fun x ↦ by ring
  have hg2_int : Integrable (fun x ↦ g x ^ 2) (prodJacobiMeasure d α) := by
    rw [show (fun x ↦ g x ^ 2) = fun x ↦ g x * g x from funext fun x ↦ sq _]
    exact hg_lp.integrable_mul hg_lp
  have hgr_int : Integrable (fun x ↦ 2 * (g x * r x)) (prodJacobiMeasure d α) :=
    (hg_lp.integrable_mul hr_lp).const_mul 2
  have hr2_int : Integrable (fun x ↦ r x ^ 2) (prodJacobiMeasure d α) := by
    rw [show (fun x ↦ r x ^ 2) = fun x ↦ r x * r x from funext fun x ↦ sq _]
    exact hr_lp.integrable_mul hr_lp
  have hcross : ∫ x, g x * r x ∂(prodJacobiMeasure d α) = 0 := by
    have hmul : ∀ x, g x * r x =
        ∑ j, dVec j * (g x * anovaProdPoly d α (basisEnum d N m j).1 x) := by
      intro x; simp only [r, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (KNmdFinset d N m).card)),
        Integrable (fun x ↦ dVec j * (g x * anovaProdPoly d α (basisEnum d N m j).1 x))
          (prodJacobiMeasure d α) :=
      fun j _ ↦ (hg_lp.integrable_mul (memLp_two_anovaProdPoly hα _)).const_mul _
    simp_rw [hmul]
    rw [integral_finsetSum Finset.univ hint_j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, ← weightedL2Inner_def,
      weightedL2Inner_projErr_anovaProdPoly hα hf (basisEnum d N m j).2, mul_zero]
  have hr_norm : weightedL2NormSq d α r = ∑ j, dVec j ^ 2 := by
    rw [weightedL2NormSq_def]
    have hmul : ∀ x, r x ^ 2 = ∑ i, ∑ j, dVec i * dVec j *
        (anovaProdPoly d α (basisEnum d N m i).1 x *
          anovaProdPoly d α (basisEnum d N m j).1 x) := by
      intro x
      simp only [sq, r, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij : ∀ i j, Integrable (fun x ↦ dVec i * dVec j *
        (anovaProdPoly d α (basisEnum d N m i).1 x *
          anovaProdPoly d α (basisEnum d N m j).1 x)) (prodJacobiMeasure d α) :=
      fun i j ↦ ((memLp_two_anovaProdPoly hα _).integrable_mul
        (memLp_two_anovaProdPoly hα _)).const_mul _
    simp_rw [hmul]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    have hterm : ∀ j, ∫ x, dVec i * dVec j *
        (anovaProdPoly d α (basisEnum d N m i).1 x *
          anovaProdPoly d α (basisEnum d N m j).1 x) ∂(prodJacobiMeasure d α) =
        if j = i then dVec i ^ 2 else 0 := by
      intro j
      rw [integral_const_mul, ← weightedL2Inner_def, weightedL2Inner_anovaProdPoly hα]
      have heq_ij : (basisEnum d N m i).1 = (basisEnum d N m j).1 ↔ j = i := by
        rw [Subtype.coe_inj, (basisEnum d N m).apply_eq_iff_eq, eq_comm]
      simp only [heq_ij]
      split_ifs with hji
      · subst hji; ring
      · simp
    simp_rw [hterm]
    simp
  rw [weightedL2NormSq_def]
  simp_rw [hsplit, hexp]
  rw [integral_add (f := fun x ↦ g x ^ 2 + 2 * (g x * r x)) (g := fun x ↦ r x ^ 2)
      (hg2_int.add hgr_int) hr2_int,
    integral_add (f := fun x ↦ g x ^ 2) (g := fun x ↦ 2 * (g x * r x)) hg2_int hgr_int,
    integral_const_mul, hcross, mul_zero, add_zero, ← weightedL2NormSq_def,
    ← weightedL2NormSq_def, hr_norm]

private lemma lsCoeffs_sub_proj_eq {d N m n : ℕ} {α : ℝ}
    (f : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ)
    (hG : IsUnit (gramMatrix d N m n α X)) :
    let C : Fin (KNmdFinset d N m).card → ℝ := fun j ↦ jacobiCoeffReal α f (basisEnum d N m j).1
    let g : (Fin d → ℝ) → ℝ := fun x ↦ f x - jacobiProjReal N m α f x
    lsCoeffs d N m n α X (fun p ↦ f (X p) + ε p) - C =
      (gramMatrix d N m n α X)⁻¹ *ᵥ
        ((designMatrix d N m n α X)ᵀ *ᵥ
          fun p : Fin n ↦ ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) * (g (X p) + ε p)) := by
  intro C g
  set s : ℝ := (Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n
  have hFC : designMatrix d N m n α X *ᵥ C = fun p ↦ s * jacobiProjReal N m α f (X p) := by
    ext p
    rw [Matrix.mulVec, dotProduct, jacobiProjReal_eq_sum_basisEnum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [designMatrix_apply]
    dsimp [C, s]
    ring
  have hGC : C = (gramMatrix d N m n α X)⁻¹ *ᵥ
      ((designMatrix d N m n α X)ᵀ *ᵥ fun p ↦ s * jacobiProjReal N m α f (X p)) := by
    have hdet : IsUnit (gramMatrix d N m n α X).det :=
      (gramMatrix d N m n α X).isUnit_iff_isUnit_det.mp hG
    calc
      C = (1 : Matrix _ _ ℝ) *ᵥ C := (Matrix.one_mulVec C).symm
      _ = ((gramMatrix d N m n α X)⁻¹ * gramMatrix d N m n α X) *ᵥ C := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (gramMatrix d N m n α X)⁻¹ *ᵥ (gramMatrix d N m n α X *ᵥ C) := by
            rw [Matrix.mulVec_mulVec]
      _ = (gramMatrix d N m n α X)⁻¹ *ᵥ
            ((designMatrix d N m n α X)ᵀ *ᵥ (designMatrix d N m n α X *ᵥ C)) := by
            congr 1; rw [gramMatrix_def, Matrix.mulVec_mulVec]
      _ = (gramMatrix d N m n α X)⁻¹ *ᵥ
            ((designMatrix d N m n α X)ᵀ *ᵥ fun p ↦ s * jacobiProjReal N m α f (X p)) := by
            rw [hFC]
  rw [lsCoeffs_def]
  conv_lhs => rhs; rw [hGC]
  rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  congr 2
  ext p
  dsimp [g, s]
  ring

private lemma sum_sq_mulVec_le_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    ∑ j : ι, (A *ᵥ u) j ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : ι, u j ^ 2 := by
  let uLp : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm u
  have hnorm := A.l2_opNorm_mulVec uLp
  have hsq : ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ u)‖ ^ 2 ≤ (‖A‖ * ‖uLp‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [uLp, PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs] using hsq

private lemma designMatrix_transpose_mulVec_eq {d N m n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (X : Fin n → Fin d → ℝ) (v : Fin n → ℝ) (j : Fin (KNmdFinset d N m).card) :
    ((designMatrix d N m n α X)ᵀ *ᵥ
        fun p : Fin n ↦ ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) * v p) j =
      ((hAlpha α 0) ^ d / (n : ℝ)) *
        ∑ p : Fin n, anovaProdPoly d α (basisEnum d N m j).1 (X p) * v p := by
  have hh_pos : 0 < hAlpha α 0 := hAlpha_pos hα 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_h : (Real.sqrt (hAlpha α 0)) ^ d * (Real.sqrt (hAlpha α 0)) ^ d = (hAlpha α 0) ^ d := by
    rw [← mul_pow, Real.mul_self_sqrt hh_pos.le]
  have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.transpose_apply, designMatrix_apply]
  calc
    ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n *
        anovaProdPoly d α (basisEnum d N m j).1 (X p)) *
        ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n * v p)
      = ((Real.sqrt (hAlpha α 0)) ^ d * (Real.sqrt (hAlpha α 0)) ^ d) /
          (Real.sqrt n * Real.sqrt n) *
          (anovaProdPoly d α (basisEnum d N m j).1 (X p) * v p) := by ring
    _ = ((hAlpha α 0) ^ d / (n : ℝ)) *
          (anovaProdPoly d α (basisEnum d N m j).1 (X p) * v p) := by rw [hsq_h, hsq_n]

private lemma integral_sum_sq_error_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N m n : ℕ} {α K_f σ : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (hN : 1 ≤ N) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |f x| ≤ K_f)
    {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ}
    (hX_ind : ProbabilityTheory.iIndepFun X P) (hε_ind : ProbabilityTheory.iIndepFun ε P)
    (hXε_ind : ProbabilityTheory.IndepFun (fun ω p ↦ X p ω) (fun ω p ↦ ε p ω) P)
    (hX_meas : ∀ p, Measurable (X p)) (hX_law : ∀ p, P.map (X p) = prodJacobiProbMeasure d α)
    (hε_meas : ∀ p, Measurable (ε p)) (hε_sq_int : ∀ p, Integrable (fun ω ↦ ε p ω ^ 2) P)
    (hε_mean : ∀ p, ∫ ω, ε p ω ∂P = 0) (hε_var : ∀ p, ∫ ω, ε p ω ^ 2 ∂P = σ ^ 2) :
    let g : (Fin d → ℝ) → ℝ := fun x ↦ f x - jacobiProjReal N m α f x
    let Ψ : Fin (KNmdFinset d N m).card → (Fin d → ℝ) → ℝ :=
      fun j x ↦ anovaProdPoly d α (basisEnum d N m j).1 x
    Integrable (fun ω ↦ ∑ j : Fin (KNmdFinset d N m).card,
        (∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2) P ∧
      ∫ ω, ∑ j : Fin (KNmdFinset d N m).card,
          (∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2 ∂P =
        ∑ j : Fin (KNmdFinset d N m).card, ∑ p : Fin n,
          (∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P + σ ^ 2 * ∫ ω, Ψ j (X p ω) ^ 2 ∂P) := by
  intro g Ψ
  have hα' : -1 < α := by linarith
  have hf_lp : MemLp f 2 (prodJacobiMeasure d α) :=
    memLp_two_of_bdd_prodJacobiMeasure hα' hf_meas hf_bdd
  have hΨ_cont : ∀ j, Continuous (Ψ j) := fun j ↦ by
    simp only [Ψ, anovaProdPoly_def]; fun_prop
  have hΨ_meas : ∀ j, Measurable (Ψ j) := fun j ↦ (hΨ_cont j).measurable
  have hg_meas : Measurable g := by
    have hproj_cont : Continuous (jacobiProjReal N m α f) := by
      rw [show jacobiProjReal N m α f = fun x ↦ ∑ k ∈ KNmdFinset d N m,
          jacobiCoeffReal α f k * anovaProdPoly d α k x from
        funext (jacobiProjReal_def N m α f)]
      simp_rw [anovaProdPoly_def]; fun_prop
    exact hf_meas.sub hproj_cont.measurable
  set CΨ : ℝ := (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m
  have hΨ_bdd : ∀ j x, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |Ψ j x| ≤ CΨ := fun j _ hx ↦
    abs_anovaProdPoly_le_of_mem_KNmdFinset hα (Or.inl hN) (basisEnum d N m j).2 hx
  set Cg : ℝ := |K_f| + ∑ k ∈ KNmdFinset d N m, |jacobiCoeffReal α f k| * CΨ
  have hg_bdd : ∀ x, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |g x| ≤ Cg := by
    intro x hx
    have hfx : |f x| ≤ |K_f| := (hf_bdd x hx).trans (le_abs_self K_f)
    have hpx : |jacobiProjReal N m α f x| ≤
        ∑ k ∈ KNmdFinset d N m, |jacobiCoeffReal α f k| * CΨ := by
      rw [jacobiProjReal_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_anovaProdPoly_le_of_mem_KNmdFinset hα (Or.inl hN) hk hx) (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add hfx hpx)
  have hX_Icc : ∀ p : Fin n, ∀ᵐ ω ∂P, ∀ i : Fin d, X p ω i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun p ↦ ae_mem_Icc_comp hα' (hX_meas p) (hX_law p)
  have hε_lp : ∀ p : Fin n, MemLp (ε p) 2 P := fun p ↦
    (memLp_two_iff_integrable_sq (hε_meas p).aestronglyMeasurable).mpr (hε_sq_int p)
  have hΨ_ae_bdd : ∀ j p, ∀ᵐ ω ∂P, ‖Ψ j (X p ω)‖ ≤ CΨ := fun j p ↦ by
    filter_upwards [hX_Icc p] with ω hω
    simpa only [Real.norm_eq_abs] using hΨ_bdd j (X p ω) hω
  have hg_ae_bdd : ∀ p, ∀ᵐ ω ∂P, ‖g (X p ω)‖ ≤ Cg := fun p ↦ by
    filter_upwards [hX_Icc p] with ω hω
    simpa only [Real.norm_eq_abs] using hg_bdd (X p ω) hω
  have hΨg_lp : ∀ j p, MemLp (fun ω ↦ Ψ j (X p ω) * g (X p ω)) 2 P := fun j p ↦ by
    refine MemLp.of_bound (((hΨ_meas j).comp (hX_meas p)).mul
      (hg_meas.comp (hX_meas p))).aestronglyMeasurable (CΨ * Cg) ?_
    filter_upwards [hΨ_ae_bdd j p, hg_ae_bdd p] with ω h1 h2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hΨε_lp : ∀ j p, MemLp (fun ω ↦ Ψ j (X p ω) * ε p ω) 2 P := fun j p ↦ by
    refine (hε_lp p).of_le_mul (((hΨ_meas j).comp (hX_meas p)).mul (hε_meas p)).aestronglyMeasurable
      (c := CΨ) ?_
    filter_upwards [hΨ_ae_bdd j p] with ω h1
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hA_lp : ∀ j p, MemLp (fun ω ↦ Ψ j (X p ω) * (g (X p ω) + ε p ω)) 2 P := fun j p ↦ by
    have heq : (fun ω ↦ Ψ j (X p ω) * (g (X p ω) + ε p ω)) =
        fun ω ↦ Ψ j (X p ω) * g (X p ω) + Ψ j (X p ω) * ε p ω := funext fun ω ↦ by ring
    rw [heq]; exact (hΨg_lp j p).add (hΨε_lp j p)
  have hAA_int : ∀ j p q, Integrable (fun ω ↦
      (Ψ j (X p ω) * (g (X p ω) + ε p ω)) * (Ψ j (X q ω) * (g (X q ω) + ε q ω))) P :=
    fun j p q ↦ (hA_lp j p).integrable_mul (hA_lp j q)
  have hZ_int : ∀ j, Integrable (fun ω ↦
      (∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2) P := by
    intro j
    have heq : (fun ω ↦ (∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2) =
        fun ω ↦ ∑ p : Fin n, ∑ q : Fin n,
          (Ψ j (X p ω) * (g (X p ω) + ε p ω)) * (Ψ j (X q ω) * (g (X q ω) + ε q ω)) := by
      funext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hAA_int j p q
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ hZ_int j, ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ ↦ hZ_int j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq_eq : (fun ω ↦ (∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2) =
      fun ω ↦ ∑ p : Fin n, ∑ q : Fin n,
        (Ψ j (X p ω) * (g (X p ω) + ε p ω)) * (Ψ j (X q ω) * (g (X q ω) + ε q ω)) := by
    funext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
  rw [hsq_eq, integral_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hAA_int j p q]
  have hX_pi_meas : Measurable (fun ω p ↦ X p ω) := measurable_pi_iff.mpr hX_meas
  have hε_pi_meas : Measurable (fun ω p ↦ ε p ω) := measurable_pi_iff.mpr hε_meas
  have hterm_pq : ∀ p q : Fin n,
      ∫ ω, (Ψ j (X p ω) * (g (X p ω) + ε p ω)) *
          (Ψ j (X q ω) * (g (X q ω) + ε q ω)) ∂P =
        if q = p then
          ∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P + σ ^ 2 * ∫ ω, Ψ j (X p ω) ^ 2 ∂P
        else 0 := by
    intro p q
    let T1 : Ω → ℝ := fun ω ↦ (Ψ j (X p ω) * g (X p ω)) * (Ψ j (X q ω) * g (X q ω))
    let T2 : Ω → ℝ := fun ω ↦ (Ψ j (X p ω) * g (X p ω) * Ψ j (X q ω)) * ε q ω
    let T3 : Ω → ℝ := fun ω ↦ (Ψ j (X q ω) * g (X q ω) * Ψ j (X p ω)) * ε p ω
    let T4 : Ω → ℝ := fun ω ↦ (Ψ j (X p ω) * Ψ j (X q ω)) * (ε p ω * ε q ω)
    have hT1_int : Integrable T1 P := (hΨg_lp j p).integrable_mul (hΨg_lp j q)
    have hΨgΨ_lp : ∀ a b, MemLp (fun ω ↦ Ψ j (X a ω) * g (X a ω) * Ψ j (X b ω)) 2 P :=
      fun a b ↦ by
        refine (hΨg_lp j a).of_le_mul
          ((((hΨ_meas j).comp (hX_meas a)).mul (hg_meas.comp (hX_meas a))).mul
            ((hΨ_meas j).comp (hX_meas b))).aestronglyMeasurable (c := CΨ) ?_
        filter_upwards [hΨ_ae_bdd j b] with ω h1
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm |Ψ j (X a ω) * g (X a ω)|]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hT2_int : Integrable T2 P := (hΨgΨ_lp p q).integrable_mul (hε_lp q)
    have hT3_int : Integrable T3 P := (hΨgΨ_lp q p).integrable_mul (hε_lp p)
    have hΨΨε_lp : MemLp (fun ω ↦ (Ψ j (X p ω) * Ψ j (X q ω)) * ε p ω) 2 P := by
      refine (hε_lp p).of_le_mul
        ((((hΨ_meas j).comp (hX_meas p)).mul ((hΨ_meas j).comp (hX_meas q))).mul
          (hε_meas p)).aestronglyMeasurable (c := CΨ * CΨ) ?_
      filter_upwards [hΨ_ae_bdd j p, hΨ_ae_bdd j q] with ω hp hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hp hq (abs_nonneg _)
        ((abs_nonneg _).trans hp)) (abs_nonneg _)
    have hT4_int : Integrable T4 P := by
      have hT4_eq_fun : T4 = fun ω ↦ ((Ψ j (X p ω) * Ψ j (X q ω)) * ε p ω) * ε q ω :=
        funext fun ω ↦ by dsimp [T4]; ring
      rw [hT4_eq_fun]
      exact hΨΨε_lp.integrable_mul (hε_lp q)
    have hdecomp : (fun ω ↦
        (Ψ j (X p ω) * (g (X p ω) + ε p ω)) * (Ψ j (X q ω) * (g (X q ω) + ε q ω))) =
        fun ω ↦ T1 ω + T2 ω + T3 ω + T4 ω := funext fun ω ↦ by dsimp [T1, T2, T3, T4]; ring
    rw [hdecomp,
      integral_add (f := fun ω ↦ T1 ω + T2 ω + T3 ω) (g := T4)
        ((hT1_int.add hT2_int).add hT3_int) hT4_int,
      integral_add (f := fun ω ↦ T1 ω + T2 ω) (g := T3) (hT1_int.add hT2_int) hT3_int,
      integral_add (f := T1) (g := T2) hT1_int hT2_int]
    have hT2_zero : ∫ ω, T2 ω ∂P = 0 := by
      let φ : (Fin n → Fin d → ℝ) → ℝ := fun xs ↦ Ψ j (xs p) * g (xs p) * Ψ j (xs q)
      let ψ : (Fin n → ℝ) → ℝ := fun ys ↦ ys q
      have hφ_meas : Measurable φ :=
        (((hΨ_meas j).comp (measurable_pi_apply p)).mul
          (hg_meas.comp (measurable_pi_apply p))).mul
          ((hΨ_meas j).comp (measurable_pi_apply q))
      have hind := hXε_ind.comp hφ_meas (measurable_pi_apply q)
      have hm1 : AEStronglyMeasurable (φ ∘ fun ω r ↦ X r ω) P :=
        (hφ_meas.comp hX_pi_meas).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (ψ ∘ fun ω r ↦ ε r ω) P :=
        (hε_meas q).aestronglyMeasurable
      have he := hind.integral_fun_mul_eq_mul_integral hm1 hm2
      change ∫ ω, T2 ω ∂P = (∫ ω, φ (fun r ↦ X r ω) ∂P) * ∫ ω, ε q ω ∂P at he
      rw [he, hε_mean q, mul_zero]
    have hT3_zero : ∫ ω, T3 ω ∂P = 0 := by
      let φ : (Fin n → Fin d → ℝ) → ℝ := fun xs ↦ Ψ j (xs q) * g (xs q) * Ψ j (xs p)
      let ψ : (Fin n → ℝ) → ℝ := fun ys ↦ ys p
      have hφ_meas : Measurable φ :=
        (((hΨ_meas j).comp (measurable_pi_apply q)).mul
          (hg_meas.comp (measurable_pi_apply q))).mul
          ((hΨ_meas j).comp (measurable_pi_apply p))
      have hind := hXε_ind.comp hφ_meas (measurable_pi_apply p)
      have hm1 : AEStronglyMeasurable (φ ∘ fun ω r ↦ X r ω) P :=
        (hφ_meas.comp hX_pi_meas).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (ψ ∘ fun ω r ↦ ε r ω) P :=
        (hε_meas p).aestronglyMeasurable
      have he := hind.integral_fun_mul_eq_mul_integral hm1 hm2
      change ∫ ω, T3 ω ∂P = (∫ ω, φ (fun r ↦ X r ω) ∂P) * ∫ ω, ε p ω ∂P at he
      rw [he, hε_mean p, mul_zero]
    have hT4_eq : ∫ ω, T4 ω ∂P =
        (∫ ω, Ψ j (X p ω) * Ψ j (X q ω) ∂P) * ∫ ω, ε p ω * ε q ω ∂P := by
      let φ : (Fin n → Fin d → ℝ) → ℝ := fun xs ↦ Ψ j (xs p) * Ψ j (xs q)
      let ψ : (Fin n → ℝ) → ℝ := fun ys ↦ ys p * ys q
      have hφ_meas : Measurable φ :=
        ((hΨ_meas j).comp (measurable_pi_apply p)).mul ((hΨ_meas j).comp (measurable_pi_apply q))
      have hψ_meas : Measurable ψ := (measurable_pi_apply p).mul (measurable_pi_apply q)
      have hind := hXε_ind.comp hφ_meas hψ_meas
      exact hind.integral_fun_mul_eq_mul_integral
        (hφ_meas.comp hX_pi_meas).aestronglyMeasurable
        (hψ_meas.comp hε_pi_meas).aestronglyMeasurable
    by_cases hqp : q = p
    · subst hqp
      have hT1_pp : T1 = fun ω ↦ Ψ j (X q ω) ^ 2 * g (X q ω) ^ 2 := by
        funext ω; dsimp [T1]; ring
      have hT4_pp : ∫ ω, T4 ω ∂P = σ ^ 2 * ∫ ω, Ψ j (X q ω) ^ 2 ∂P := by
        rw [hT4_eq]
        simp_rw [← sq]
        rw [hε_var q, mul_comm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hT2_zero, add_zero, add_zero, hT1_pp, hT4_pp]
    · have hΨg_mean : ∀ r, ∫ ω, Ψ j (X r ω) * g (X r ω) ∂P = 0 := by
        intro r
        have hm : Measurable fun x ↦ Ψ j x * g x := (hΨ_meas j).mul hg_meas
        rw [← integral_map (hX_meas r).aemeasurable hm.aestronglyMeasurable, hX_law r,
          integral_prodJacobiProbMeasure d hα']
        have hcomm : (fun x ↦ Ψ j x * g x) = fun x ↦ g x * Ψ j x := funext fun x ↦ mul_comm _ _
        rw [hcomm, ← weightedL2Inner_def,
          weightedL2Inner_projErr_anovaProdPoly hα' hf_lp (basisEnum d N m j).2, mul_zero]
      have hT1_zero : ∫ ω, T1 ω ∂P = 0 := by
        have hind := (hX_ind.indepFun (Ne.symm hqp)).comp
          ((hΨ_meas j).mul hg_meas) ((hΨ_meas j).mul hg_meas)
        have he := hind.integral_fun_mul_eq_mul_integral
          (((hΨ_meas j).mul hg_meas).comp (hX_meas p)).aestronglyMeasurable
          (((hΨ_meas j).mul hg_meas).comp (hX_meas q)).aestronglyMeasurable
        change ∫ ω, T1 ω ∂P =
            (∫ ω, Ψ j (X p ω) * g (X p ω) ∂P) * (∫ ω, Ψ j (X q ω) * g (X q ω) ∂P) at he
        rw [he, hΨg_mean p, hΨg_mean q, mul_zero]
      have hε_prod_zero : ∫ ω, ε p ω * ε q ω ∂P = 0 := by
        have he := (hε_ind.indepFun (Ne.symm hqp)).integral_fun_mul_eq_mul_integral
          (hε_meas p).aestronglyMeasurable (hε_meas q).aestronglyMeasurable
        change ∫ ω, ε p ω * ε q ω ∂P = (∫ ω, ε p ω ∂P) * ∫ ω, ε q ω ∂P at he
        rw [he, hε_mean p, zero_mul]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp, hT1_zero, hT2_zero, hT3_zero, hT4_eq,
        hε_prod_zero, mul_zero, add_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun q _ ↦ hAA_int j p q]
  simp_rw [hterm_pq p]
  simp

/-- Theorem 2: $L^2$-risk upper bound for the truncated least-squares
Jacobi–ANOVA estimator `truncEstimator`. -/
theorem expected_weightedL2NormSq_sub_truncEstimator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d N m n : ℕ}
    (hm : 1 ≤ m) (hmd : m ≤ d) (hmN : m ≤ N) (hn : 0 < n)
    {α δ K_f σ : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 ≤ K_f)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → |f x| ≤ K_f)
    {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ}
    (hX_ind : ProbabilityTheory.iIndepFun X P)
    (hε_ind : ProbabilityTheory.iIndepFun ε P)
    (hXε_ind : ProbabilityTheory.IndepFun (fun ω p ↦ X p ω) (fun ω p ↦ ε p ω) P)
    (hX_meas : ∀ p, Measurable (X p))
    (hX_law : ∀ p, P.map (X p) = prodJacobiProbMeasure d α)
    (hε_meas : ∀ p, Measurable (ε p))
    (hε_sq_int : ∀ p, Integrable (fun ω ↦ ε p ω ^ 2) P)
    (hε_mean : ∀ p, ∫ ω, ε p ω ∂P = 0)
    (hε_var : ∀ p, ∫ ω, ε p ω ^ 2 ∂P = σ ^ 2) :
    ∫ ω, weightedL2NormSq d α
        (fun x ↦ f x - truncEstimator K_f d N m n α
          (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x) ∂P ≤
      4 * K_f ^ 2 * (hAlpha α 0) ^ d * (MDim N m d : ℝ) *
        Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) +
      (MDim N m d : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
        ((DConst N α) ^ (2 * m) *
          weightedL2NormSq d α (fun x ↦ f x - jacobiProjReal N m α f x) +
          σ ^ 2 * (hAlpha α 0) ^ d) +
      weightedL2NormSq d α (fun x ↦ f x - jacobiProjReal N m α f x) := by
  have hα' : -1 < α := by linarith
  have hN1 : 1 ≤ N := hm.trans hmN
  have hh_pos : 0 < hAlpha α 0 := hAlpha_pos hα' 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hD_pos : 0 < DConst N α := lt_of_lt_of_le zero_lt_one (one_le_DConst hα (Or.inl hN1))
  have hcard : (KNmdFinset d N m).card = MDim N m d :=
    card_KNmdFinset d N m (le_min hmd hmN)
  have : Nonempty (Fin (KNmdFinset d N m).card) := nonempty_basisIndex d N m
  have hM_pos : (0 : ℝ) < MDim N m d := by
    rw [← hcard, ← Fintype.card_fin (KNmdFinset d N m).card]
    exact Nat.cast_pos.mpr Fintype.card_pos
  set G : Ω → Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ :=
    fun ω ↦ gramMatrix d N m n α fun p ↦ X p ω
  have hG_psd : ∀ ω, (G ω).PosSemidef := fun ω ↦ by
    have hF : (designMatrix d N m n α fun p ↦ X p ω)ᴴ *
        (designMatrix d N m n α fun p ↦ X p ω) = G ω := by
      simp [G, gramMatrix_def]
    rw [← hF]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hG_meas : Measurable G :=
    (continuous_gramMatrix d N m n α).measurable.comp (measurable_pi_iff.mpr hX_meas)
  have hlam_meas : Measurable (fun ω ↦ (G ω).lambdaMin) := by
    have hsub : Measurable (fun ω ↦ (⟨-(G ω), (hG_psd ω).isHermitian.neg⟩ :
        {B : Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ //
          B.IsHermitian})) :=
      hG_meas.neg.subtype_mk
    have hlam_eq : (fun ω ↦ (G ω).lambdaMin) = fun ω ↦
        -((⟨-(G ω), (hG_psd ω).isHermitian.neg⟩ :
          {B : Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ //
            B.IsHermitian}).2.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
      funext ω
      rw [Matrix.lambdaMin_def, (hG_psd ω).isHermitian.neg.lambdaMax_eq_eigenvalues₀]
    rw [hlam_eq]
    exact ((measurable_pi_apply ⟨0, Fintype.card_pos⟩).comp
      (Matrix.measurable_eigenvalues₀.comp hsub)).neg
  set Ω_neg : Set Ω := {ω | (G ω).lambdaMin < 1 - δ}
  have hΩ_meas : MeasurableSet Ω_neg := hlam_meas measurableSet_Iio
  set err : Ω → ℝ := fun ω ↦ weightedL2NormSq d α (fun x ↦
    f x - truncEstimator K_f d N m n α (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x)
  have herr_int : Integrable err P :=
    integrable_weightedL2NormSq_sub_truncEstimator hα' hK hf_meas hf_bdd hX_meas hε_meas
  have hsplit : ∫ ω, err ω ∂P = (∫ ω in Ω_neg, err ω ∂P) + ∫ ω in Ω_negᶜ, err ω ∂P :=
    (integral_add_compl hΩ_meas herr_int).symm
  -- 1. Lower-tail region `Ω_neg`
  have hprob_neg : P.real Ω_neg ≤ (MDim N m d : ℝ) *
      Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) := by
    refine (measureReal_mono (s₁ := Ω_neg) (s₂ := {ω | (G ω).lambdaMin ≤ 1 - δ})
      (fun ω (hω : (G ω).lambdaMin < 1 - δ) ↦ hω.le) (measure_ne_top P _)).trans ?_
    set R : ℝ := (DConst N α) ^ (2 * m) * (MDim N m d : ℝ) / (n : ℝ)
    have hR : 0 < R := by positivity
    let H : Fin n → Ω →
        Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ :=
      fun p ω ↦ gramSummand d N m n α (X p ω)
    have hH_ind : iIndepFun H P :=
      hX_ind.comp (fun _ ↦ gramSummand d N m n α) (fun _ ↦ measurable_gramSummand d N m n α)
    have hH_meas : ∀ p, AEMeasurable (H p) P :=
      fun p ↦ ((measurable_gramSummand d N m n α).comp (hX_meas p)).aemeasurable
    have hH_psd : ∀ p ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, (H p ω).PosSemidef :=
      fun p _ ↦ Filter.Eventually.of_forall fun ω ↦ posSemidef_gramSummand d N m n hα' (X p ω)
    have hH_bdd : ∀ p ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, ‖H p ω‖ ≤ R := by
      intro p _
      filter_upwards [ae_mem_Icc_comp hα' (hX_meas p) (hX_law p)] with ω hω
      exact opNorm_gramSummand_le hn (Or.inl hN1) hα hω
    have hsum_mean : ∑ p ∈ (Finset.univ : Finset (Fin n)), ∫ ω, H p ω ∂P = 1 := by
      have hint : ∀ p : Fin n, Integrable (H p) P :=
        fun p ↦ integrable_gramSummand_comp hα' (hX_meas p) (hX_law p)
      rw [← integral_finsetSum Finset.univ fun p _ ↦ hint p]
      have heq : (fun ω ↦ ∑ p : Fin n, H p ω) = G := by
        funext ω; exact (gramMatrix_eq_sum_gramSummand d N m hn hα' _).symm
      rw [heq]
      exact integral_gramMatrix_eq_one (le_min hmd hmN) hn hα' hX_meas hX_law
    have hμ_min : (1 : ℝ) ≤ (∑ p ∈ (Finset.univ : Finset (Fin n)), ∫ ω, H p ω ∂P).lambdaMin := by
      rw [hsum_mean, Matrix.lambdaMin_one]
    have hlo := Matrix.matrix_chernoff_lambdaMin_le hH_ind hH_meas hH_psd hR hH_bdd hμ_min
      hδ0.le hδ1
    simp only [Fintype.card_fin, hcard, mul_one] at hlo
    have hG_sum : ∀ ω, ∑ p : Fin n, H p ω = G ω :=
      fun ω ↦ (gramMatrix_eq_sum_gramSummand d N m hn hα' _).symm
    simp_rw [hG_sum] at hlo
    have hexp_eq : -(1 / R) * (δ ^ 2 / 2) =
        -(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ)) := by
      dsimp [R]; field_simp [hD_pos.ne', hM_pos.ne', hn_pos.ne']
    have hrate : δ ^ 2 / 2 ≤ Matrix.chernoffLowerRate δ := by
      rw [Matrix.chernoffLowerRate_eq_bennettRate_neg]
      exact ProbabilityTheory.sq_div_two_le_bennettRate_neg hδ0.le hδ1
    refine hlo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le)
    rw [← hexp_eq, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hrate (by positivity)
  have hneg_int_le : ∫ ω in Ω_neg, err ω ∂P ≤
      4 * K_f ^ 2 * (hAlpha α 0) ^ d * (MDim N m d : ℝ) *
        Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) := by
    have hbd_int : ∫ ω in Ω_neg, err ω ∂P ≤
        ∫ _ω in Ω_neg, (4 * K_f ^ 2 * (hAlpha α 0) ^ d : ℝ) ∂P := by
      refine setIntegral_mono herr_int.integrableOn integrableOn_const fun ω ↦ ?_
      exact (weightedL2NormSq_sub_truncEstimator_le hα' hK hf_meas hf_bdd
        (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω)).2
    rw [setIntegral_const, smul_eq_mul] at hbd_int
    calc
      ∫ ω in Ω_neg, err ω ∂P ≤ P.real Ω_neg * (4 * K_f ^ 2 * (hAlpha α 0) ^ d) := hbd_int
      _ ≤ ((MDim N m d : ℝ) *
          Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ)))) *
          (4 * K_f ^ 2 * (hAlpha α 0) ^ d) :=
        mul_le_mul_of_nonneg_right hprob_neg (by positivity)
      _ = 4 * K_f ^ 2 * (hAlpha α 0) ^ d * (MDim N m d : ℝ) *
          Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) := by
        ring
  -- 2. Well-conditioned region `Ω_negᶜ`
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f x - jacobiProjReal N m α f x
  let Ψ : Fin (KNmdFinset d N m).card → (Fin d → ℝ) → ℝ :=
    fun j x ↦ anovaProdPoly d α (basisEnum d N m j).1 x
  have hΨ_cont : ∀ j, Continuous (Ψ j) := fun j ↦ by
    simp only [Ψ, anovaProdPoly_def]; fun_prop
  have hf_lp : MemLp f 2 (prodJacobiMeasure d α) :=
    memLp_two_of_bdd_prodJacobiMeasure hα' hf_meas hf_bdd
  let cFac : ℝ := (hAlpha α 0) ^ (2 * d) / ((n : ℝ) ^ 2 * (1 - δ) ^ 2)
  let Z : Ω → ℝ := fun ω ↦ cFac * ∑ j : Fin (KNmdFinset d N m).card,
    (∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2
  have hsum_err := integral_sum_sq_error_eq (m := m) hα hN1 hf_meas hf_bdd hX_ind hε_ind
    hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var
  have hZ_int : Integrable Z P := hsum_err.1.const_mul cFac
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hω_pos_pt : ∀ ω ∈ Ω_negᶜ, err ω ≤ weightedL2NormSq d α g + Z ω := by
    intro ω hω
    have hmin_ge : 1 - δ ≤ (G ω).lambdaMin := not_lt.mp hω
    obtain ⟨hG_unit, _, hGinv_norm⟩ := isUnit_and_norms_of_le_lambdaMin (hG_psd ω) h1d_pos hmin_ge
    let lsEst := lsEstimator d N m n α (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω)
    let lsC := lsCoeffs d N m n α (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω)
    have hls_lp : MemLp lsEst 2 (prodJacobiMeasure d α) := by
      rw [show lsEst = fun x ↦ ∑ j : Fin (KNmdFinset d N m).card, lsC j * Ψ j x from
        funext (lsEstimator_def d N m n α _ _)]
      exact memLp_two_linComb hα' Finset.univ lsC _
    let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα'
    have htrunc_le_ls : err ω ≤ weightedL2NormSq d α (fun x ↦ f x - lsEst x) := by
      dsimp only [err]
      rw [weightedL2NormSq_def, weightedL2NormSq_def]
      have hsub_meas : Measurable fun x ↦ (f x - truncEstimator K_f d N m n α
          (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x) ^ 2 :=
        (hf_meas.sub (measurable_truncEstimator_space K_f d N m n α _ _)).pow_const 2
      have htrunc_int : Integrable (fun x ↦ (f x - truncEstimator K_f d N m n α
          (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x) ^ 2) (prodJacobiMeasure d α) := by
        refine (integrable_const (4 * K_f ^ 2)).mono' hsub_meas.aestronglyMeasurable ?_
        filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα'] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |f x - truncEstimator K_f d N m n α
            (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x| ≤ 2 * K_f :=
          (abs_sub _ _).trans (by
            linarith [hf_bdd x hx, abs_truncEstimator_le hK d N m n α
              (fun p ↦ X p ω) (fun p ↦ f (X p ω) + ε p ω) x])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith
      have hls_sq_int : Integrable (fun x ↦ (f x - lsEst x) ^ 2) (prodJacobiMeasure d α) := by
        rw [show (fun x ↦ (f x - lsEst x) ^ 2) = fun x ↦ (f x - lsEst x) * (f x - lsEst x) from
          funext fun x ↦ sq _]
        exact (hf_lp.sub hls_lp).integrable_mul (hf_lp.sub hls_lp)
      refine integral_mono_ae htrunc_int hls_sq_int ?_
      filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα'] with x hx
      have h1 := abs_sub_trunc_le_abs_sub (b := lsEst x) (hf_bdd x hx)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs, truncEstimator_def, lsEst] using hsq
    have hparseval : weightedL2NormSq d α (fun x ↦ f x - lsEst x) =
        weightedL2NormSq d α g +
          ∑ j : Fin (KNmdFinset d N m).card,
            (jacobiCoeffReal α f (basisEnum d N m j).1 - lsC j) ^ 2 := by
      have hls_eq : (fun x ↦ f x - lsEst x) = fun x ↦ f x - ∑ j, lsC j * Ψ j x :=
        funext fun x ↦ by simp only [lsEst, lsEstimator_def, lsC, Ψ]
      rw [hls_eq]
      exact weightedL2NormSq_sub_sum_eq hα' hf_lp lsC
    have hdiff_eq := lsCoeffs_sub_proj_eq f (fun p ↦ X p ω) (fun p ↦ ε p ω) hG_unit
    let v : Fin (KNmdFinset d N m).card → ℝ :=
      (designMatrix d N m n α fun p ↦ X p ω)ᵀ *ᵥ
        fun p ↦ ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) * (g (X p ω) + ε p ω)
    have hnorm_diff : ∑ j, (jacobiCoeffReal α f (basisEnum d N m j).1 - lsC j) ^ 2 =
        ∑ j, ((G ω)⁻¹ *ᵥ v) j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : jacobiCoeffReal α f (basisEnum d N m j).1 - lsC j = -(((G ω)⁻¹ *ᵥ v) j) := by
        have hcon := congrFun hdiff_eq j
        dsimp [lsC, G, v, g] at hcon ⊢
        linarith
      rw [hj, neg_sq]
    have hop : ∑ j, ((G ω)⁻¹ *ᵥ v) j ^ 2 ≤ (1 - δ)⁻¹ ^ 2 * ∑ j, v j ^ 2 := by
      refine (sum_sq_mulVec_le_opNorm_sq (G ω)⁻¹ v).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hGinv_norm 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hv_sq : (1 - δ)⁻¹ ^ 2 * ∑ j, v j ^ 2 = Z ω := by
      have hv_j : ∀ j, v j = ((hAlpha α 0) ^ d / (n : ℝ)) *
          ∑ p : Fin n, Ψ j (X p ω) * (g (X p ω) + ε p ω) := fun j ↦
        designMatrix_transpose_mulVec_eq hn hα' (fun p ↦ X p ω) (fun p ↦ g (X p ω) + ε p ω) j
      simp_rw [hv_j, mul_pow, ← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1
      dsimp [cFac]
      rw [inv_pow, div_pow, ← pow_mul, mul_comm d 2]
      field_simp [h1d_pos.ne', hn_pos.ne']
    linarith
  have hpos_int_le : ∫ ω in Ω_negᶜ, err ω ∂P ≤ weightedL2NormSq d α g + ∫ ω, Z ω ∂P := by
    have h1 : ∫ ω in Ω_negᶜ, err ω ∂P ≤ ∫ ω in Ω_negᶜ, (weightedL2NormSq d α g + Z ω) ∂P :=
      setIntegral_mono_on herr_int.integrableOn
        ((integrable_const _).add hZ_int).integrableOn hΩ_meas.compl hω_pos_pt
    have h2 : ∫ ω in Ω_negᶜ, (weightedL2NormSq d α g + Z ω) ∂P =
        (∫ _ω in Ω_negᶜ, weightedL2NormSq d α g ∂P) + ∫ ω in Ω_negᶜ, Z ω ∂P :=
      integral_add integrableOn_const hZ_int.integrableOn
    have h3 : ∫ _ω in Ω_negᶜ, weightedL2NormSq d α g ∂P ≤ weightedL2NormSq d α g := by
      rw [setIntegral_const, smul_eq_mul]
      have hpr : P.real Ω_negᶜ ≤ 1 := by
        calc
          P.real Ω_negᶜ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      have hg_nn : 0 ≤ weightedL2NormSq d α g := by
        rw [weightedL2NormSq_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have h4 : ∫ ω in Ω_negᶜ, Z ω ∂P ≤ ∫ ω, Z ω ∂P :=
      setIntegral_le_integral hZ_int (Filter.Eventually.of_forall hZ_nn)
    linarith
  -- 3. Bound `∫ ω, Z ω ∂P` using Lemma 4 and `hsum_err`
  have hZ_exp_le : ∫ ω, Z ω ∂P ≤ (MDim N m d : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
      ((DConst N α) ^ (2 * m) * weightedL2NormSq d α g + σ ^ 2 * (hAlpha α 0) ^ d) := by
    have hEZ : ∫ ω, Z ω ∂P = cFac * ∑ j : Fin (KNmdFinset d N m).card, ∑ p : Fin n,
        (∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P + σ ^ 2 * ∫ ω, Ψ j (X p ω) ^ 2 ∂P) := by
      rw [show Z = fun ω ↦ cFac * ∑ j, (∑ p, Ψ j (X p ω) * (g (X p ω) + ε p ω)) ^ 2 from rfl,
        integral_const_mul, hsum_err.2]
    have hg_cont_meas : Measurable (fun x : Fin d → ℝ ↦ g x ^ 2) := by
      have hproj_cont : Continuous (jacobiProjReal N m α f) := by
        rw [show jacobiProjReal N m α f = fun x ↦ ∑ k ∈ KNmdFinset d N m,
            jacobiCoeffReal α f k * anovaProdPoly d α k x from
          funext (jacobiProjReal_def N m α f)]
        simp_rw [anovaProdPoly_def]; fun_prop
      exact (hf_meas.sub hproj_cont.measurable).pow_const 2
    have hΨ_norm : ∀ j p, ∫ ω, Ψ j (X p ω) ^ 2 ∂P = ((hAlpha α 0) ^ d)⁻¹ := by
      intro j p
      have hm : Measurable (fun x : Fin d → ℝ ↦ Ψ j x ^ 2) :=
        ((hΨ_cont j).pow 2).measurable
      rw [← integral_map (hX_meas p).aemeasurable hm.aestronglyMeasurable, hX_law p,
        integral_prodJacobiProbMeasure d hα']
      simp_rw [sq, ← weightedL2Inner_def]
      rw [weightedL2Inner_anovaProdPoly hα', ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    have hg_norm : ∀ p, ∫ ω, g (X p ω) ^ 2 ∂P =
        ((hAlpha α 0) ^ d)⁻¹ * weightedL2NormSq d α g := by
      intro p
      rw [← integral_map (hX_meas p).aemeasurable hg_cont_meas.aestronglyMeasurable, hX_law p,
        integral_prodJacobiProbMeasure d hα', weightedL2NormSq_def]
    have hΨg_bound : ∀ j p, ∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P ≤
        ((hAlpha α 0) ^ d)⁻¹ * ((hAlpha α 0) ^ d)⁻¹ *
          (DConst N α) ^ (2 * m) * weightedL2NormSq d α g := by
      intro j p
      set CΨ : ℝ := (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m
      have hCΨ_sq : CΨ ^ 2 = ((hAlpha α 0) ^ d)⁻¹ * (DConst N α) ^ (2 * m) := by
        dsimp [CΨ]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, pow_mul, inv_pow,
          Real.sq_sqrt hh_pos.le, ← inv_pow, mul_comm m 2]
      have hle_ae : ∀ᵐ ω ∂P, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ≤
          (((hAlpha α 0) ^ d)⁻¹ * (DConst N α) ^ (2 * m)) * g (X p ω) ^ 2 := by
        filter_upwards [ae_mem_Icc_comp hα' (hX_meas p) (hX_law p)] with ω hω
        have habs := abs_anovaProdPoly_le_of_mem_KNmdFinset hα (Or.inl hN1)
          (basisEnum d N m j).2 hω
        have hsq : Ψ j (X p ω) ^ 2 ≤ ((hAlpha α 0) ^ d)⁻¹ * (DConst N α) ^ (2 * m) := by
          have h1 : |Ψ j (X p ω)| ^ 2 ≤ CΨ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs, hCΨ_sq] at h1
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hX_Icc := ae_mem_Icc_comp hα' (hX_meas p) (hX_law p)
      let Cg : ℝ := |K_f| + ∑ k ∈ KNmdFinset d N m, |jacobiCoeffReal α f k| * CΨ
      have hg_bdd_ae : ∀ᵐ ω ∂P, ‖g (X p ω) ^ 2‖ ≤ Cg ^ 2 := by
        filter_upwards [hX_Icc] with ω hω
        have hfx : |f (X p ω)| ≤ |K_f| := (hf_bdd _ hω).trans (le_abs_self K_f)
        have hpx : |jacobiProjReal N m α f (X p ω)| ≤
            ∑ k ∈ KNmdFinset d N m, |jacobiCoeffReal α f k| * CΨ := by
          rw [jacobiProjReal_def]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_anovaProdPoly_le_of_mem_KNmdFinset hα (Or.inl hN1) hk hω) (abs_nonneg _)
        have hga : |g (X p ω)| ≤ Cg := (abs_sub _ _).trans (add_le_add hfx hpx)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hga 2
        rwa [sq_abs] at hsq
      have hg2_int : Integrable (fun ω ↦ g (X p ω) ^ 2) P :=
        (integrable_const (Cg ^ 2)).mono'
          (hg_cont_meas.comp (hX_meas p)).aestronglyMeasurable hg_bdd_ae
      have hΨg2_int : Integrable (fun ω ↦ Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2) P := by
        refine (integrable_const (CΨ ^ 2 * Cg ^ 2)).mono'
          (((((hΨ_cont j).pow 2).measurable.comp (hX_meas p)).mul
            (hg_cont_meas.comp (hX_meas p))).aestronglyMeasurable) ?_
        filter_upwards [hX_Icc, hg_bdd_ae] with ω hω hgb
        have habs := abs_anovaProdPoly_le_of_mem_KNmdFinset hα (Or.inl hN1)
          (basisEnum d N m j).2 hω
        have hΨ2 : Ψ j (X p ω) ^ 2 ≤ CΨ ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        rw [Real.norm_of_nonneg (sq_nonneg _)] at hgb
        exact mul_le_mul hΨ2 hgb (sq_nonneg _) (sq_nonneg _)
      calc
        ∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P
            ≤ ∫ ω, (((hAlpha α 0) ^ d)⁻¹ * (DConst N α) ^ (2 * m)) * g (X p ω) ^ 2 ∂P :=
              integral_mono_ae hΨg2_int (hg2_int.const_mul _) hle_ae
        _ = (((hAlpha α 0) ^ d)⁻¹ * (DConst N α) ^ (2 * m)) * ∫ ω, g (X p ω) ^ 2 ∂P :=
              integral_const_mul _ _
        _ = ((hAlpha α 0) ^ d)⁻¹ * ((hAlpha α 0) ^ d)⁻¹ *
              (DConst N α) ^ (2 * m) * weightedL2NormSq d α g := by
              rw [hg_norm p]; ring
    have hterm_le : ∀ j p,
        ∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P + σ ^ 2 * ∫ ω, Ψ j (X p ω) ^ 2 ∂P ≤
          ((hAlpha α 0) ^ d)⁻¹ * ((hAlpha α 0) ^ d)⁻¹ *
            (DConst N α) ^ (2 * m) * weightedL2NormSq d α g +
          σ ^ 2 * ((hAlpha α 0) ^ d)⁻¹ := fun j p ↦ by
      rw [hΨ_norm j p]
      exact add_le_add (hΨg_bound j p) le_rfl
    have hsum_le :
        ∑ j : Fin (KNmdFinset d N m).card, ∑ p : Fin n,
          (∫ ω, Ψ j (X p ω) ^ 2 * g (X p ω) ^ 2 ∂P + σ ^ 2 * ∫ ω, Ψ j (X p ω) ^ 2 ∂P) ≤
        (MDim N m d : ℝ) * (n : ℝ) *
          (((hAlpha α 0) ^ d)⁻¹ * ((hAlpha α 0) ^ d)⁻¹ *
            (DConst N α) ^ (2 * m) * weightedL2NormSq d α g +
          σ ^ 2 * ((hAlpha α 0) ^ d)⁻¹) := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hterm_le j p
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
      ring
    rw [hEZ]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    have hh2d : (hAlpha α 0) ^ (2 * d) = (hAlpha α 0) ^ d * (hAlpha α 0) ^ d := by
      rw [two_mul, pow_add]
    have hne_h : (hAlpha α 0) ^ d ≠ 0 := (pow_pos hh_pos d).ne'
    dsimp [cFac]
    rw [hh2d]
    field_simp [hne_h, hn_pos.ne', h1d_pos.ne']
  linarith

end

end Papers.arxiv_2208_02891
