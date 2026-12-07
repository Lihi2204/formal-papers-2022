module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.CaseIVVSmoothErfc
public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinderExt

import Papers.arxiv_2212_11949.IntegralReduction
import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# General Parabolic-Cylinder Smooth Representations for Subcases IV.1 and V.1

Constructs globally smooth (`C^∞(ℝ)`) integral representations for all `α > 0` in Subcases IV.1
(`r > 0`) and V.1 (`s > 0`, including the canonical `β₀ = 0`, `α₁ = 1 / s`, `γ = -1` slice
`α = 1 / (16 * s ^ 3)` for every `s > 0`) of Douak–Maroni (`arXiv:2212.11949`) under standard Lean
axioms, using Weber's negative-order parabolic cylinder function `Real.parabolicCylinderD (-2 * α)`
(`D_{-2α}(√(2r) x)`). At `α = 1 / 2`, these coincide pointwise on `ℝ` with the `erfc` weights of
`CaseIVVSmoothErfc.lean`.

## Main declarations

* Smooth parabolic-cylinder weights and normalization:
  `Papers.arxiv_2212_11949.caseIV1PCNorm`,
  `Papers.arxiv_2212_11949.caseIV1PCW0`,
  `Papers.arxiv_2212_11949.caseIV1PCW1`,
  `Papers.arxiv_2212_11949.caseV1PCW1`,
  `Papers.arxiv_2212_11949.contDiff_caseIV1PCW0`,
  `Papers.arxiv_2212_11949.integral_caseIV1PCW0`.
* Specialization to `CaseIVVSmoothErfc` at `α = 1 / 2`:
  `Papers.arxiv_2212_11949.caseIV1PCW0_one_half`,
  `Papers.arxiv_2212_11949.caseIV1PCW1_one_half`,
  `Papers.arxiv_2212_11949.caseV1PCW1_one_half`.
* Differential equation, dual-sequence matching, and 2-orthogonality for all `α > 0`:
  `Papers.arxiv_2212_11949.caseIV1PCW0_ode`,
  `Papers.arxiv_2212_11949.caseIV1PC_eq_dualSeq`,
  `Papers.arxiv_2212_11949.caseIV1PC_isDOrthogonal`,
  `Papers.arxiv_2212_11949.caseIV1PC_isDOrthogonal_of_params`,
  `Papers.arxiv_2212_11949.caseV1PC_eq_dualSeq`,
  `Papers.arxiv_2212_11949.caseV1PC_isDOrthogonal`, and
  `Papers.arxiv_2212_11949.caseV1PC_canonical_isDOrthogonal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Real Set
open scoped ContDiff Topology

/-! ### 1. Shared Analytic Helpers -/

section PCHelpers

private lemma integrable_of_Iio_of_Ioi' {f : ℝ → ℝ} (hl : IntegrableOn f (Iio 0))
    (hr : IntegrableOn f (Ioi 0)) : Integrable f :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨by rwa [integrableOn_Iic_iff_integrableOn_Iio], hr⟩)

private lemma integrableOn_Iio_of_neg' {f : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) : IntegrableOn f (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using h

private lemma tendsto_atBot_of_symm' {f g : ℝ → ℝ} (c : ℝ) (hg : Tendsto g atTop (𝓝 0))
    (heq : ∀ x < 0, c * g (-x) = f x) : Tendsto f atBot (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ c * g (-x)) atBot (𝓝 0) := by
    have ht := (hg.comp tendsto_neg_atBot_atTop).const_mul c
    rw [mul_zero] at ht
    exact ht.congr fun _ ↦ rfl
  exact h0.congr' (Eventually.mono (eventually_lt_atBot 0) heq)

private lemma pow_mul_exp_neg_sq_props' {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atBot (𝓝 0) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
      (fun _ _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi
  have hint : Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) :=
    integrable_of_Iio_of_Ioi' (integrableOn_Iio_of_neg'
      (IntegrableOn.congr_fun (hIoi.const_mul ((-1 : ℝ) ^ n))
        (fun _ _ ↦ by rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul])
        measurableSet_Ioi)) hIoi
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h0 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (n : ℝ)).tendsto_zero_of_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
    exact h0.congr' (Eventually.mono (eventually_gt_atTop 0) fun _ _ ↦ by
      change _ ^ (n : ℝ) * _ = _ ^ n * _; rw [rpow_natCast, neg_mul])
  exact ⟨hint, htop, tendsto_atBot_of_symm' ((-1 : ℝ) ^ n) htop fun _ _ ↦ by
    rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]⟩

private lemma pow_mul_exp_neg_quad_props' {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2 + b * x)) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2 + b * x)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2 + b * x)) atBot (𝓝 0) := by
  let c : ℝ := b / (2 * a)
  let K : ℝ := exp (b ^ 2 / (4 * a))
  have hpow (x : ℝ) : (x + c) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * x ^ k := by
    rw [add_pow]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq (x : ℝ) : -a * (x + c) ^ 2 + b * (x + c) = -a * x ^ 2 + b ^ 2 / (4 * a) := by
    dsimp [c]; field_simp [ha.ne']; ring
  have hshift (x : ℝ) : x ^ n * exp (-a * x ^ 2 + b * x) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * K *
        ((x - c) ^ k * exp (-a * (x - c) ^ 2)) := by
    have h1 := hpow (x - c); have h2 := hsq (x - c); rw [sub_add_cancel] at h1 h2
    rw [h1, h2, exp_add, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by dsimp [K]; ring
  have hint_s : Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * c ^ (n - k) * K * ((x - c) ^ k * exp (-a * (x - c) ^ 2))) :=
    integrable_finsetSum _ fun k _ ↦
      ((pow_mul_exp_neg_sq_props' ha k).1.comp_sub_right c).const_mul _
  have hlim_s : ∀ {l : Filter ℝ},
      (∀ k : ℕ, Tendsto (fun x : ℝ ↦ x ^ k * exp (-a * x ^ 2)) l (𝓝 0)) →
      Tendsto (fun x : ℝ ↦ x - c) l l →
      Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * K *
        ((x - c) ^ k * exp (-a * (x - c) ^ 2))) l (𝓝 0) := fun hk hl ↦ by
    simpa using tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦
      ((hk k).comp hl).const_mul ((n.choose k : ℝ) * c ^ (n - k) * K)
  exact ⟨hint_s.congr (Eventually.of_forall fun x ↦ (hshift x).symm),
    (hlim_s (fun k ↦ (pow_mul_exp_neg_sq_props' ha k).2.1)
      (tendsto_atTop_add_const_right atTop (-c) tendsto_id)).congr (fun x ↦ (hshift x).symm),
    (hlim_s (fun k ↦ (pow_mul_exp_neg_sq_props' ha k).2.2)
      (tendsto_atBot_add_const_right atBot (-c) tendsto_id)).congr (fun x ↦ (hshift x).symm)⟩

private lemma integrableOn_pow_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * exp (-a * t)) (Ioi 0) :=
  (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n ha).congr_fun
    (fun _ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi

private lemma tendsto_pow_mul_exp_neg_atTop' {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * exp (-a * t)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop ha)
  have h2 := h.const_mul (a ^ n)⁻¹
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.mono (eventually_gt_atTop 0) fun t _ ↦ ?_)
  simp only [Function.comp_apply, id_eq, mul_pow]
  field_simp [ha.ne']

private lemma hasDerivAt_pcQuadExp (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (-r * t ^ 2 / 2 + t / (2 * r)))
      ((-r * x + 1 / (2 * r)) * exp (-r * x ^ 2 / 2 + x / (2 * r))) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ -r * t ^ 2 / 2 + t / (2 * r)) (-r * x + 1 / (2 * r)) x := by
    have h1 := ((hasDerivAt_pow 2 x).const_mul (-r)).div_const (2 : ℝ)
    have h2 := (hasDerivAt_id x).div_const (2 * r)
    exact (h1.add h2).congr_deriv (by ring)
  simpa only [mul_comm] using hd.exp

end PCHelpers

/-! ### 2. Smooth Parabolic-Cylinder Weights, Derivatives, Normalization, and Orthogonality -/

section SmoothParabolicCylinder

/-- Normalization constant `(2 * r) ^ (3 * α) * √(π / r) * exp (1 / (16 * r ^ 3))` for the
general smooth parabolic-cylinder weight (`r > 0`, `α > 0`). -/
@[expose] def caseIV1PCNorm (r α : ℝ) : ℝ :=
  (2 * r) ^ (3 * α) * √(π / r) * exp (1 / (16 * r ^ 3))

/-- Definitional unfolding of `caseIV1PCNorm`. -/
theorem caseIV1PCNorm_def (r α : ℝ) :
    caseIV1PCNorm r α = (2 * r) ^ (3 * α) * √(π / r) * exp (1 / (16 * r ^ 3)) := rfl

/-- Strict positivity of `caseIV1PCNorm r α` for `0 < r`. -/
theorem caseIV1PCNorm_pos {r : ℝ} (hr : 0 < r) (α : ℝ) : 0 < caseIV1PCNorm r α := by
  rw [caseIV1PCNorm_def]
  positivity

/-- At `α = 1 / 2`, `caseIV1PCNorm r (1 / 2) = √(π / 2) * caseIV1SmoothNorm r`. -/
theorem caseIV1PCNorm_one_half {r : ℝ} (hr : 0 < r) :
    caseIV1PCNorm r (1 / 2) = √(π / 2) * caseIV1SmoothNorm r := by
  rw [caseIV1PCNorm_def, caseIV1SmoothNorm_def,
    show (3 * (1 / 2 : ℝ)) = 1 + 1 / 2 by norm_num, rpow_add (by positivity), rpow_one,
    ← Real.sqrt_eq_rpow]
  have hsqrt : √(2 * r) * √(π / r) = √(π / 2) * 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 * r) * (π / r) = (π / 2) * (2 ^ 2) by field_simp [hr.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  calc
    2 * r * √(2 * r) * √(π / r) * exp (1 / (16 * r ^ 3))
      = 2 * r * (√(2 * r) * √(π / r)) * exp (1 / (16 * r ^ 3)) := by ring
    _ = 2 * r * (√(π / 2) * 2) * exp (1 / (16 * r ^ 3)) := by rw [hsqrt]
    _ = √(π / 2) * (4 * r * exp (1 / (16 * r ^ 3))) := by ring

private def pcKernel (r α x : ℝ) : ℝ :=
  exp (-r * x ^ 2 / 2 + x / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x)

/-- Primary smooth (`C^∞(ℝ)`) parabolic-cylinder weight `w₀(x)` for Subcases IV.1 and V.1
(`r > 0`, `α > 0`). -/
@[expose] def caseIV1PCW0 (r α x : ℝ) : ℝ :=
  (caseIV1PCNorm r α)⁻¹ *
    (exp (-r * x ^ 2 / 2 + x / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x))

/-- Definitional unfolding of `caseIV1PCW0`. -/
theorem caseIV1PCW0_def (r α x : ℝ) :
    caseIV1PCW0 r α x = (caseIV1PCNorm r α)⁻¹ *
      (exp (-r * x ^ 2 / 2 + x / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x)) := rfl

/-- Pointwise evaluation of `caseIV1PCW0`. -/
@[simp]
theorem caseIV1PCW0_apply (r α x : ℝ) :
    caseIV1PCW0 r α x = (caseIV1PCNorm r α)⁻¹ *
      (exp (-r * x ^ 2 / 2 + x / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x)) := rfl

private lemma caseIV1PCW0_eq_pcKernel (r α x : ℝ) :
    caseIV1PCW0 r α x = (caseIV1PCNorm r α)⁻¹ * pcKernel r α x := rfl

/-- Strict positivity of `caseIV1PCW0 r α x` on `ℝ` for `0 < r` and `0 < α`. -/
theorem caseIV1PCW0_pos {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (x : ℝ) :
    0 < caseIV1PCW0 r α x := by
  rw [caseIV1PCW0_apply]
  exact mul_pos (inv_pos.mpr (caseIV1PCNorm_pos hr α))
    (mul_pos (exp_pos _) (Real.parabolicCylinderD_pos (by linarith) _))

/-- Companion smooth (`C^∞(ℝ)`) parabolic-cylinder weight `w₁(x)` for Subcase IV.1
(`r > 0`, `α > 0`). -/
@[expose] def caseIV1PCW1 (r α x : ℝ) : ℝ :=
  (caseIV1PCNorm r α)⁻¹ * (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
    ((1 / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
      (√(2 * r) / (8 * r ^ 3)) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)))

/-- Definitional unfolding of `caseIV1PCW1`. -/
theorem caseIV1PCW1_def (r α x : ℝ) :
    caseIV1PCW1 r α x = (caseIV1PCNorm r α)⁻¹ * (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
      ((1 / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
        (√(2 * r) / (8 * r ^ 3)) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x))) := rfl

/-- Pointwise evaluation of `caseIV1PCW1`. -/
@[simp]
theorem caseIV1PCW1_apply (r α x : ℝ) :
    caseIV1PCW1 r α x = (caseIV1PCNorm r α)⁻¹ * (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
      ((1 / (2 * r)) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
        (√(2 * r) / (8 * r ^ 3)) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x))) := rfl

/-- Companion weight `w₁(x) = -deriv (caseIV1PCW0 s α) x` for Subcase V.1 (`s > 0`, `α > 0`). -/
@[expose] def caseV1PCW1 (s α x : ℝ) : ℝ := -deriv (caseIV1PCW0 s α) x

/-- Definitional unfolding of `caseV1PCW1`. -/
theorem caseV1PCW1_def (s α x : ℝ) : caseV1PCW1 s α x = -deriv (caseIV1PCW0 s α) x := rfl

/-- Pointwise evaluation of `caseV1PCW1`. -/
@[simp]
theorem caseV1PCW1_apply (s α x : ℝ) : caseV1PCW1 s α x = -deriv (caseIV1PCW0 s α) x := rfl

private lemma parabolicCylinderD_neg_one_eq_erfc (z : ℝ) :
    Real.parabolicCylinderD (-1) z =
      √(π / 2) * exp (z ^ 2 / 4) * TauCeti.Real.erfc (z / √2) := by
  have hInt : (∫ t : ℝ in Ioi (0 : ℝ), t ^ (-(-1 : ℝ) - 1) * exp (-z * t - t ^ 2 / 2)) =
      ∫ t : ℝ in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * exp (-t ^ 2 / 2 - z * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -(-1 : ℝ) - 1 = (1 : ℝ) - 1 by norm_num,
      show -z * t - t ^ 2 / 2 = -t ^ 2 / 2 - z * t by ring]
  have hEq : Real.parabolicCylinderD (-1) z = Real.parabolicCylinderDNeg 1 z := by
    rw [Real.parabolicCylinderD_def, Real.parabolicCylinderDNeg_def, hInt]
    simp only [neg_neg, Real.Gamma_one, inv_one, div_one, one_mul, neg_div]
  rw [hEq, Real.parabolicCylinderDNeg_one_eq_erfc]

private lemma parabolicCylinderD_neg_two_eq_erfc (z : ℝ) :
    Real.parabolicCylinderD (-2) z =
      exp (-z ^ 2 / 4) - z * (√(π / 2) * exp (z ^ 2 / 4) * TauCeti.Real.erfc (z / √2)) := by
  have hd : HasDerivAt (Real.parabolicCylinderD (-1))
      (-(z / 2) * Real.parabolicCylinderD (-1) z + (-1) * Real.parabolicCylinderD (-1 - 1) z) z :=
    Real.hasDerivAt_parabolicCylinderD (by norm_num) z
  have hd_erfc : HasDerivAt
      (fun u : ℝ ↦ √(π / 2) * exp (u ^ 2 / 4) * TauCeti.Real.erfc (u / √2))
      (z / 2 * (√(π / 2) * exp (z ^ 2 / 4) * TauCeti.Real.erfc (z / √2)) - exp (-z ^ 2 / 4)) z := by
    have h1 : HasDerivAt (fun u : ℝ ↦ √(π / 2) * exp (u ^ 2 / 4))
        (√(π / 2) * (z / 2 * exp (z ^ 2 / 4))) z := by
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 4) (z / 2) z := by
        simpa using ((hasDerivAt_pow 2 z).div_const 4).congr_deriv (by ring)
      simpa [mul_comm] using (hpow.exp).const_mul (√(π / 2))
    have h2 : HasDerivAt (fun u : ℝ ↦ TauCeti.Real.erfc (u / √2))
        (-(2 / √π * exp (-(z / √2) ^ 2)) * (√2)⁻¹) z := by
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / √2) (√2)⁻¹ z := by
        simpa using (hasDerivAt_id z).div_const (√2)
      exact (TauCeti.Real.hasDerivAt_erfc (z / √2)).comp z hdiv
    refine (h1.mul h2).congr_deriv ?_
    have hexp : exp (z ^ 2 / 4) * exp (-(z / √2) ^ 2) = exp (-z ^ 2 / 4) := by
      rw [← exp_add, div_pow, sq_sqrt (by norm_num)]; congr 1; ring
    have hcoef : √(π / 2) * (2 / √π * (√2)⁻¹) = 1 := by
      rw [Real.sqrt_div pi_pos.le]
      field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [Real.sq_sqrt (by norm_num)]
    calc
      √(π / 2) * (z / 2 * exp (z ^ 2 / 4)) * TauCeti.Real.erfc (z / √2) +
          √(π / 2) * exp (z ^ 2 / 4) * (-(2 / √π * exp (-(z / √2) ^ 2)) * (√2)⁻¹)
        = z / 2 * (√(π / 2) * exp (z ^ 2 / 4) * TauCeti.Real.erfc (z / √2)) -
            (√(π / 2) * (2 / √π * (√2)⁻¹)) * (exp (z ^ 2 / 4) * exp (-(z / √2) ^ 2)) := by ring
      _ = z / 2 * (√(π / 2) * exp (z ^ 2 / 4) * TauCeti.Real.erfc (z / √2)) -
            exp (-z ^ 2 / 4) := by rw [hcoef, hexp, one_mul]
  have heq_fun : Real.parabolicCylinderD (-1) =
      fun u : ℝ ↦ √(π / 2) * exp (u ^ 2 / 4) * TauCeti.Real.erfc (u / √2) :=
    funext parabolicCylinderD_neg_one_eq_erfc
  rw [heq_fun] at hd
  have hderiv_eq := hd.unique hd_erfc
  rw [show (-1 - 1 : ℝ) = -2 by norm_num] at hderiv_eq
  linarith

/-- At `α = 1 / 2`, `caseIV1PCW0 r (1 / 2)` coincides with `caseIV1SmoothW0 r`. -/
theorem caseIV1PCW0_one_half {r : ℝ} (hr : 0 < r) (x : ℝ) :
    caseIV1PCW0 r (1 / 2) x = caseIV1SmoothW0 r x := by
  rw [caseIV1PCW0_apply, caseIV1PCNorm_one_half hr, caseIV1SmoothW0_apply,
    show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, parabolicCylinderD_neg_one_eq_erfc]
  have harg : √(2 * r) * x / √2 = √r * x := by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hexp : exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp ((√(2 * r) * x) ^ 2 / 4) =
      exp (x / (2 * r)) := by
    rw [← exp_add, mul_pow, sq_sqrt (by positivity)]
    congr 1; ring
  rw [harg, mul_inv]
  calc
    (√(π / 2))⁻¹ * (caseIV1SmoothNorm r)⁻¹ *
        (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          (√(π / 2) * exp ((√(2 * r) * x) ^ 2 / 4) * TauCeti.Real.erfc (√r * x)))
      = (√(π / 2))⁻¹ * √(π / 2) * (caseIV1SmoothNorm r)⁻¹ *
          ((exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp ((√(2 * r) * x) ^ 2 / 4)) *
            TauCeti.Real.erfc (√r * x)) := by ring
    _ = (caseIV1SmoothNorm r)⁻¹ * (exp (x / (2 * r)) * TauCeti.Real.erfc (√r * x)) := by
        rw [inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne', one_mul, hexp]

/-- At `α = 1 / 2`, `caseIV1PCW1 r (1 / 2)` coincides with `caseIV1SmoothW1 r`. -/
theorem caseIV1PCW1_one_half {r : ℝ} (hr : 0 < r) (x : ℝ) :
    caseIV1PCW1 r (1 / 2) x = caseIV1SmoothW1 r x := by
  rw [caseIV1PCW1_apply, caseIV1PCNorm_one_half hr, caseIV1SmoothW1_apply,
    show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, show (-1 - 1 : ℝ) = -2 by norm_num,
    parabolicCylinderD_neg_one_eq_erfc, parabolicCylinderD_neg_two_eq_erfc]
  have harg : √(2 * r) * x / √2 = √r * x := by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hexp1 : exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp ((√(2 * r) * x) ^ 2 / 4) =
      exp (x / (2 * r)) := by
    rw [← exp_add, mul_pow, sq_sqrt (by positivity)]; congr 1; ring
  have hexp2 : exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp (-(√(2 * r) * x) ^ 2 / 4) =
      exp (-r * x ^ 2 + x / (2 * r)) := by
    rw [← exp_add, mul_pow, sq_sqrt (by positivity)]; congr 1; ring
  have hsq2r : √(2 * r) * √(2 * r) = 2 * r := Real.mul_self_sqrt (by positivity)
  have hcoef : √(2 * r) / √(π / 2) = 2 * √r / √π := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div pi_pos.le]
    field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (sqrt_pos.mpr pi_pos).ne']
    rw [Real.sq_sqrt (by norm_num)]
  rw [harg, mul_inv]
  have hpi : (√(π / 2))⁻¹ * √(π / 2) = 1 :=
    inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne'
  calc
    (√(π / 2))⁻¹ * (caseIV1SmoothNorm r)⁻¹ *
        (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          (1 / (2 * r) * (√(π / 2) * exp ((√(2 * r) * x) ^ 2 / 4) * TauCeti.Real.erfc (√r * x)) -
            √(2 * r) / (8 * r ^ 3) * (exp (-(√(2 * r) * x) ^ 2 / 4) -
              √(2 * r) * x * (√(π / 2) * exp ((√(2 * r) * x) ^ 2 / 4) *
                TauCeti.Real.erfc (√r * x)))))
      = (8 * r ^ 3 * caseIV1SmoothNorm r)⁻¹ *
          ((4 * r ^ 2 * ((√(π / 2))⁻¹ * √(π / 2)) +
              2 * (√(2 * r) * √(2 * r)) / (2 * 1) * x * ((√(π / 2))⁻¹ * √(π / 2))) *
              (exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp ((√(2 * r) * x) ^ 2 / 4)) *
              TauCeti.Real.erfc (√r * x) -
            (√(2 * r) / √(π / 2)) *
              (exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp (-(√(2 * r) * x) ^ 2 / 4))) := by
        rw [inv_eq_one_div (√(π / 2))]
        field_simp [hr.ne', (sqrt_pos.mpr (by positivity : (0 : ℝ) < π / 2)).ne']
        ring
    _ = (8 * r ^ 3 * caseIV1SmoothNorm r)⁻¹ *
          ((2 * r * x + 4 * r ^ 2) * exp (x / (2 * r)) * TauCeti.Real.erfc (√r * x) -
            (2 * √r / √π) * exp (-r * x ^ 2 + x / (2 * r))) := by
        rw [hpi, hsq2r, hexp1, hexp2, hcoef]; ring_nf

/-- At `α = 1 / 2`, `caseV1PCW1 s (1 / 2)` coincides with `caseV1SmoothW1 s`. -/
theorem caseV1PCW1_one_half {s : ℝ} (hs : 0 < s) (x : ℝ) :
    caseV1PCW1 s (1 / 2) x = caseV1SmoothW1 s x := by
  rw [caseV1PCW1_apply, caseV1SmoothW1_apply,
    show caseIV1PCW0 s (1 / 2) = caseIV1SmoothW0 s from funext (caseIV1PCW0_one_half hs)]

/-- Global `C^∞(ℝ)` smoothness of `caseIV1PCW0 r α` for `α > 0`. -/
theorem contDiff_caseIV1PCW0 (r : ℝ) {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ∞ (caseIV1PCW0 r α) := by
  have hexp : ContDiff ℝ ∞ (fun x : ℝ ↦ exp (-r * x ^ 2 / 2 + x / (2 * r))) :=
    (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).add
      (contDiff_id.div_const (2 * r))).exp
  have hD : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.parabolicCylinderD (-2 * α) (√(2 * r) * x)) :=
    (Real.contDiff_parabolicCylinderD (by linarith)).comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (hexp.mul hD)

/-- Global `C^∞(ℝ)` smoothness of `caseIV1PCW1 r α` for `α > 0`. -/
theorem contDiff_caseIV1PCW1 (r : ℝ) {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ∞ (caseIV1PCW1 r α) := by
  have hexp : ContDiff ℝ ∞ (fun x : ℝ ↦ exp (-r * x ^ 2 / 2 + x / (2 * r))) :=
    (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).add
      (contDiff_id.div_const (2 * r))).exp
  have hD1 : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.parabolicCylinderD (-2 * α) (√(2 * r) * x)) :=
    (Real.contDiff_parabolicCylinderD (by linarith)).comp (contDiff_const.mul contDiff_id)
  have hD2 : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)) :=
    (Real.contDiff_parabolicCylinderD (by linarith)).comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (hexp.mul ((contDiff_const.mul hD1).sub (contDiff_const.mul hD2)))

/-- Global `C^∞(ℝ)` smoothness of `caseV1PCW1 s α` for `α > 0`. -/
theorem contDiff_caseV1PCW1 (s : ℝ) {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ∞ (caseV1PCW1 s α) :=
  ((contDiff_infty_iff_deriv.mp (contDiff_caseIV1PCW0 s hα)).2).neg

private lemma hasDerivAt_pcKernel {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (pcKernel r α)
      (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
        ((1 / (2 * r) - 2 * r * x) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
          2 * α * √(2 * r) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x))) x := by
  have hD : HasDerivAt (fun t : ℝ ↦ Real.parabolicCylinderD (-2 * α) (√(2 * r) * t))
      ((-(√(2 * r) * x / 2) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) +
        (-2 * α) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)) * √(2 * r)) x :=
    (Real.hasDerivAt_parabolicCylinderD (by linarith) (√(2 * r) * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (√(2 * r)))
  refine ((hasDerivAt_pcQuadExp r x).mul hD).congr_deriv ?_
  have hsq : √(2 * r) * √(2 * r) = 2 * r := Real.mul_self_sqrt (by positivity)
  calc
    (-r * x + 1 / (2 * r)) * exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) +
        exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          ((-(√(2 * r) * x / 2) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) +
            (-2 * α) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)) * √(2 * r))
      = exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          ((1 / (2 * r) - r * x - (√(2 * r) * √(2 * r)) * x / 2) *
            Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
            2 * α * √(2 * r) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)) := by ring
    _ = exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          ((1 / (2 * r) - 2 * r * x) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
            2 * α * √(2 * r) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)) := by
        rw [hsq]; ring

/-- First derivative identity for `caseIV1PCW0 r α` on `ℝ` (`0 < r`, `0 < α`). -/
theorem hasDerivAt_caseIV1PCW0 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (caseIV1PCW0 r α)
      ((caseIV1PCNorm r α)⁻¹ * (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
        ((1 / (2 * r) - 2 * r * x) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
          2 * α * √(2 * r) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x)))) x :=
  (hasDerivAt_pcKernel hr hα x).const_mul (caseIV1PCNorm r α)⁻¹

/-- Explicit derivative formula for `caseIV1PCW0 r α` on `ℝ` (`0 < r`, `0 < α`). -/
theorem deriv_caseIV1PCW0 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (x : ℝ) :
    deriv (caseIV1PCW0 r α) x = (caseIV1PCNorm r α)⁻¹ * (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
      ((1 / (2 * r) - 2 * r * x) * Real.parabolicCylinderD (-2 * α) (√(2 * r) * x) -
        2 * α * √(2 * r) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * r) * x))) :=
  (hasDerivAt_caseIV1PCW0 hr hα x).deriv

/-- Explicit formula for `caseV1PCW1 s α` on `ℝ` (`0 < s`, `0 < α`). -/
theorem caseV1PCW1_eq {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (x : ℝ) :
    caseV1PCW1 s α x = (caseIV1PCNorm s α)⁻¹ * (exp (-s * x ^ 2 / 2 + x / (2 * s)) *
      ((2 * s * x - 1 / (2 * s)) * Real.parabolicCylinderD (-2 * α) (√(2 * s) * x) +
        2 * α * √(2 * s) * Real.parabolicCylinderD (-2 * α - 1) (√(2 * s) * x))) := by
  rw [caseV1PCW1_apply, deriv_caseIV1PCW0 hs hα]; ring

/-- Second-order linear differential equation for `caseIV1PCW0 r α` on `ℝ` (`0 < r`, `0 < α`):
`w₀'' + (2 r x - 1 / r) w₀' + (-x + 1 / (4 r²) - 4 r α + 2 r) w₀ = 0`. -/
theorem caseIV1PCW0_ode {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (x : ℝ) :
    deriv (deriv (caseIV1PCW0 r α)) x + (2 * r * x - 1 / r) * deriv (caseIV1PCW0 r α) x +
      (-x + 1 / (4 * r ^ 2) - 4 * r * α + 2 * r) * caseIV1PCW0 r α x = 0 := by
  let g : ℝ → ℝ := fun t ↦ exp (-r * t ^ 2 / 2 + t / (2 * r))
  let D : ℝ → ℝ := Real.parabolicCylinderD (-2 * α)
  let h : ℝ → ℝ := fun t ↦ D (√(2 * r) * t)
  have hD_diff : Differentiable ℝ D := Real.differentiable_parabolicCylinderD (by linarith)
  have hD'_diff : Differentiable ℝ (deriv D) :=
    (contDiff_infty_iff_deriv.mp
      (Real.contDiff_parabolicCylinderD (by linarith))).2.differentiable (by simp)
  have h1 : ∀ t : ℝ, HasDerivAt (caseIV1PCW0 r α)
      ((caseIV1PCNorm r α)⁻¹ * (((-r * t + 1 / (2 * r)) * g t) * h t +
        g t * (√(2 * r) * deriv D (√(2 * r) * t)))) t := fun t ↦ by
    have hh : HasDerivAt h (deriv D (√(2 * r) * t) * √(2 * r)) t :=
      (hD_diff (√(2 * r) * t)).hasDerivAt.comp t
        (((hasDerivAt_id' t).const_mul (√(2 * r))).congr_deriv (mul_one _))
    exact (((hasDerivAt_pcQuadExp r t).mul hh).congr_deriv (by ring)).const_mul _
  have hfun : deriv (caseIV1PCW0 r α) = fun t : ℝ ↦ (caseIV1PCNorm r α)⁻¹ *
      (((-r * t + 1 / (2 * r)) * g t) * h t + g t * (√(2 * r) * deriv D (√(2 * r) * t))) :=
    funext fun t ↦ (h1 t).deriv
  have hg' : HasDerivAt (fun t : ℝ ↦ (-r * t + 1 / (2 * r)) * g t)
      ((-r + (-r * x + 1 / (2 * r)) ^ 2) * g x) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ -r * t + 1 / (2 * r)) (-r) x := by
      simpa using ((hasDerivAt_id x).const_mul (-r)).add_const (1 / (2 * r))
    refine (hl.mul (hasDerivAt_pcQuadExp r x)).congr_deriv ?_; ring
  have hhx : HasDerivAt h (√(2 * r) * deriv D (√(2 * r) * x)) x :=
    ((hD_diff (√(2 * r) * x)).hasDerivAt.comp x
      (((hasDerivAt_id' x).const_mul (√(2 * r))).congr_deriv (mul_one _))).congr_deriv (by ring)
  have hh' : HasDerivAt (fun t : ℝ ↦ √(2 * r) * deriv D (√(2 * r) * t))
      (√(2 * r) * (deriv (deriv D) (√(2 * r) * x) * √(2 * r))) x :=
    ((hD'_diff (√(2 * r) * x)).hasDerivAt.comp x
      (((hasDerivAt_id' x).const_mul (√(2 * r))).congr_deriv (mul_one _))).const_mul (√(2 * r))
  have h2 : HasDerivAt (deriv (caseIV1PCW0 r α))
      ((caseIV1PCNorm r α)⁻¹ *
        (((-r + (-r * x + 1 / (2 * r)) ^ 2) * g x * h x +
          ((-r * x + 1 / (2 * r)) * g x) * (√(2 * r) * deriv D (√(2 * r) * x))) +
         (((-r * x + 1 / (2 * r)) * g x) * (√(2 * r) * deriv D (√(2 * r) * x)) +
          g x * (√(2 * r) * (deriv (deriv D) (√(2 * r) * x) * √(2 * r)))))) x := by
    rw [hfun]
    exact ((hg'.mul hhx).add ((hasDerivAt_pcQuadExp r x).mul hh')).const_mul _
  have hode := Real.parabolicCylinderD_ode (p := -2 * α) (by linarith) (√(2 * r) * x)
  have hD2 : deriv (deriv D) (√(2 * r) * x) =
      ((√(2 * r) * x) ^ 2 / 4 + 2 * α - 1 / 2) * h x := by
    dsimp only [D, h]; linear_combination hode
  have hsq : √(2 * r) * √(2 * r) = 2 * r := Real.mul_self_sqrt (by positivity)
  rw [h2.deriv, (h1 x).deriv, caseIV1PCW0_apply, hD2]
  change (caseIV1PCNorm r α)⁻¹ *
      (((-r + (-r * x + 1 / (2 * r)) ^ 2) * g x * h x +
        (-r * x + 1 / (2 * r)) * g x * (√(2 * r) * deriv D (√(2 * r) * x))) +
       ((-r * x + 1 / (2 * r)) * g x * (√(2 * r) * deriv D (√(2 * r) * x)) +
        g x * (√(2 * r) * (((√(2 * r) * x) ^ 2 / 4 + 2 * α - 1 / 2) * h x * √(2 * r))))) +
      (2 * r * x - 1 / r) * ((caseIV1PCNorm r α)⁻¹ *
        ((-r * x + 1 / (2 * r)) * g x * h x + g x * (√(2 * r) * deriv D (√(2 * r) * x)))) +
      (-x + 1 / (4 * r ^ 2) - 4 * r * α + 2 * r) * ((caseIV1PCNorm r α)⁻¹ * (g x * h x)) = 0
  have hterm : √(2 * r) * (((√(2 * r) * x) ^ 2 / 4 + 2 * α - 1 / 2) * h x * √(2 * r)) =
      (r ^ 2 * x ^ 2 + 4 * r * α - r) * h x := by
    calc
      √(2 * r) * (((√(2 * r) * x) ^ 2 / 4 + 2 * α - 1 / 2) * h x * √(2 * r))
        = (√(2 * r) * √(2 * r)) * ((√(2 * r) * √(2 * r)) * x ^ 2 / 4 + 2 * α - 1 / 2) * h x := by
          ring
      _ = (2 * r) * ((2 * r) * x ^ 2 / 4 + 2 * α - 1 / 2) * h x := by rw [hsq]
      _ = (r ^ 2 * x ^ 2 + 4 * r * α - r) * h x := by ring
  rw [hterm]
  field_simp [hr.ne']
  ring

private lemma caseIV1PC_relation {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (x : ℝ) :
    (16 * r ^ 3 * α) * caseIV1PCW1 r α x =
      deriv (caseIV1PCW0 r α) x + 2 * r * (x - (1 / (4 * r ^ 2) - 4 * r * α)) *
        caseIV1PCW0 r α x := by
  rw [caseIV1PCW1_apply, deriv_caseIV1PCW0 hr hα, caseIV1PCW0_apply]
  field_simp [hr.ne']
  ring

private lemma pcKernel_eq_integral {r α : ℝ} (hr : 0 < r) (x : ℝ) :
    pcKernel r α x = (Real.Gamma (2 * α))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) *
        exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2) := by
  rw [pcKernel, Real.parabolicCylinderD_def, show -(-2 * α) = 2 * α by ring]
  have hpull : exp (-r * x ^ 2 / 2 + x / (2 * r)) *
      ((Real.Gamma (2 * α))⁻¹ * exp (-((√(2 * r) * x) ^ 2 / 4)) *
        ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-(√(2 * r) * x) * t - t ^ 2 / 2)) =
      (Real.Gamma (2 * α))⁻¹ *
        ∫ t in Ioi (0 : ℝ), (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          exp (-((√(2 * r) * x) ^ 2 / 4))) *
          (t ^ (2 * α - 1) * exp (-(√(2 * r) * x) * t - t ^ 2 / 2)) := by
    rw [integral_const_mul]; ring
  rw [hpull]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hsq : √(2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  have hexp : (-r * x ^ 2 / 2 + x / (2 * r)) + (-((√(2 * r) * x) ^ 2 / 4)) +
      (-(√(2 * r) * x) * t - t ^ 2 / 2) =
      x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2 := by
    simp only [add_sq, mul_pow, hsq]; ring
  calc
    exp (-r * x ^ 2 / 2 + x / (2 * r)) * exp (-((√(2 * r) * x) ^ 2 / 4)) *
        (t ^ (2 * α - 1) * exp (-(√(2 * r) * x) * t - t ^ 2 / 2))
      = t ^ (2 * α - 1) * (exp (-r * x ^ 2 / 2 + x / (2 * r)) *
          exp (-((√(2 * r) * x) ^ 2 / 4)) * exp (-(√(2 * r) * x) * t - t ^ 2 / 2)) := by ring
    _ = t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2) := by
        rw [← exp_add, ← exp_add, hexp]

private lemma pcKernel_bound_nonneg {r α x : ℝ} (hr : 0 < r) (hα : 0 < α) (hx : 0 ≤ x) :
    pcKernel r α x ≤ Real.parabolicCylinderD (-2 * α) 0 * exp (-r * x ^ 2 + x / (2 * r)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1) * exp (-t ^ 2 / 2)) (Ioi 0) := by
    simpa using Real.integrableOn_parabolicCylinderDNeg (by linarith : 0 < 2 * α) 0
  have hmono :
      (∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)) ≤
        exp (-r * x ^ 2 + x / (2 * r)) *
          ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-t ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hint.const_mul _) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    · refine ((hint.const_mul (exp (-r * x ^ 2 + x / (2 * r)))).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2 ≤
          (-r * x ^ 2 + x / (2 * r)) + (-t ^ 2 / 2) := by
        have hsq : √(2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
        have hcross : 0 ≤ 2 * t * (√(2 * r) * x) := by positivity
        nlinarith [mul_pow (√(2 * r)) x, hsq]
      calc
        t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)
          ≤ t ^ (2 * α - 1) * exp ((-r * x ^ 2 + x / (2 * r)) + (-t ^ 2 / 2)) := by
            gcongr
        _ = exp (-r * x ^ 2 + x / (2 * r)) * (t ^ (2 * α - 1) * exp (-t ^ 2 / 2)) := by
            rw [exp_add]; ring
    · have hexp : x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2 ≤
          (-r * x ^ 2 + x / (2 * r)) + (-t ^ 2 / 2) := by
        have hsq : √(2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
        have hcross : 0 ≤ 2 * t * (√(2 * r) * x) := by positivity
        nlinarith [mul_pow (√(2 * r)) x, hsq]
      calc
        t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)
          ≤ t ^ (2 * α - 1) * exp ((-r * x ^ 2 + x / (2 * r)) + (-t ^ 2 / 2)) := by
            gcongr
        _ = exp (-r * x ^ 2 + x / (2 * r)) * (t ^ (2 * α - 1) * exp (-t ^ 2 / 2)) := by
            rw [exp_add]; ring
  rw [pcKernel_eq_integral hr x]
  have hD0 : Real.parabolicCylinderD (-2 * α) 0 =
      (Real.Gamma (2 * α))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-t ^ 2 / 2) := by
    rw [Real.parabolicCylinderD_def]
    simp only [show -(-2 * α) = 2 * α by ring, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, neg_zero, exp_zero, mul_one, zero_mul, zero_sub, neg_div]
  calc
    (Real.Gamma (2 * α))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)
      ≤ (Real.Gamma (2 * α))⁻¹ *
          (exp (-r * x ^ 2 + x / (2 * r)) *
            ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-t ^ 2 / 2)) := by gcongr
    _ = Real.parabolicCylinderD (-2 * α) 0 * exp (-r * x ^ 2 + x / (2 * r)) := by
        rw [hD0]; ring

private lemma pcKernel_bound_nonpos {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ (m : ℕ) (C₀ C₁ : ℝ), ∀ x ≤ 0,
      pcKernel r α x ≤ (C₀ + C₁ * (-x) ^ m) * exp (x / (2 * r)) := by
  let m : ℕ := Nat.ceil (2 * α)
  have hm_ge : 2 * α ≤ (m : ℝ) := Nat.le_ceil (2 * α)
  have hGpos : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  let I₀ : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ (2 * α - 1)
  let J₀ : ℝ := ∫ u : ℝ, |u| ^ m * exp (-u ^ 2 / 2)
  let J₁ : ℝ := ∫ u : ℝ, exp (-u ^ 2 / 2)
  refine ⟨m, (Real.Gamma (2 * α))⁻¹ * (I₀ + (2 : ℝ) ^ m * J₀),
    (Real.Gamma (2 * α))⁻¹ * ((2 : ℝ) ^ m * √(2 * r) ^ m * J₁), fun x hx ↦ ?_⟩
  let z : ℝ := √(2 * r) * x
  have hz : z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) hx
  have hI_split :
      (∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) =
        (∫ t in Ioc (0 : ℝ) 1, t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) +
          ∫ t in Ioi (1 : ℝ), t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2) := by
    have hfull : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) (Ioi 0) := by
      have hpc : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1) * exp (-t ^ 2 / 2 - z * t)) (Ioi 0) := by
        have h1 := Real.integrableOn_parabolicCylinderDNeg (by linarith : 0 < 2 * α) z
        refine h1.congr_fun (fun t _ ↦ rfl) measurableSet_Ioi
      have hcmp : IntegrableOn
          (fun t : ℝ ↦ exp (-z ^ 2 / 2) * (t ^ (2 * α - 1) * exp (-t ^ 2 / 2 - z * t))) (Ioi 0) :=
        hpc.const_mul _
      exact hcmp.congr_fun (fun t _ ↦ by
        dsimp only
        rw [← mul_assoc, mul_comm (exp (-z ^ 2 / 2)) _, mul_assoc, ← exp_add]
        congr 2; ring) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hfull.mono_set Ioc_subset_Ioi_self) (hfull.mono_set (Ioi_subset_Ioi zero_le_one))
  have hIoc : (∫ t in Ioc (0 : ℝ) 1, t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) ≤ I₀ := by
    have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1)) (Ioc (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine setIntegral_mono_on ?_ hint_pow measurableSet_Ioc fun t ht ↦ ?_
    · refine hint_pow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le)]
      exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _)
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by norm_num)))
    · exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _)
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by norm_num)))
  have hpow_le : ∀ t : ℝ, 1 < t →
      t ^ (2 * α - 1) ≤ (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) := fun t ht ↦ by
    have h1 : t ^ (2 * α - 1) ≤ t ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    have h2 : t ^ (m : ℝ) = t ^ m := Real.rpow_natCast t m
    have htri : t ≤ |t + z| + (-z) := by
      have : t = (t + z) + (-z) := by ring
      linarith [le_abs_self (t + z)]
    have h3 : t ^ m ≤ (|t + z| + (-z)) ^ m :=
      pow_le_pow_left₀ (by linarith) htri m
    have h4 : (|t + z| + (-z)) ^ m ≤ (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) := by
      have ha : 0 ≤ |t + z| := abs_nonneg _
      have hb : 0 ≤ -z := neg_nonneg.mpr hz
      calc
        (|t + z| + (-z)) ^ m ≤ (2 * max |t + z| (-z)) ^ m := by
          gcongr; linarith [le_max_left |t + z| (-z), le_max_right |t + z| (-z)]
        _ = (2 : ℝ) ^ m * (max |t + z| (-z)) ^ m := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) := by
          gcongr
          rcases le_total |t + z| (-z) with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left (pow_nonneg ha m)
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right (pow_nonneg hb m)
    linarith [h1, h2, h3, h4]
  have hint_maj : Integrable (fun t : ℝ ↦
      (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) * exp (-(t + z) ^ 2 / 2)) := by
    have hbase1 : Integrable (fun u : ℝ ↦ |u| ^ m * exp (-u ^ 2 / 2)) := by
      have h := (pow_mul_exp_neg_sq_props' (by norm_num : (0 : ℝ) < 1 / 2) m).1
      refine h.norm.congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
      congr 1; ring_nf
    have hbase2 : Integrable (fun u : ℝ ↦ exp (-u ^ 2 / 2)) := by
      simpa using (pow_mul_exp_neg_sq_props' (by norm_num : (0 : ℝ) < 1 / 2) 0).1.congr
        (Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv, mul_comm])
    have hsum : Integrable (fun u : ℝ ↦
        (2 : ℝ) ^ m * (|u| ^ m * exp (-u ^ 2 / 2)) +
          ((2 : ℝ) ^ m * (-z) ^ m) * exp (-u ^ 2 / 2)) :=
      (hbase1.const_mul _).add (hbase2.const_mul _)
    exact (hsum.comp_add_right z).congr (Eventually.of_forall fun t ↦ by ring)
  have hIoi1 : (∫ t in Ioi (1 : ℝ), t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) ≤
      (2 : ℝ) ^ m * J₀ + (2 : ℝ) ^ m * (-z) ^ m * J₁ := by
    have hm1 : (∫ t in Ioi (1 : ℝ), t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) ≤
        ∫ t in Ioi (1 : ℝ), (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) * exp (-(t + z) ^ 2 / 2) := by
      refine setIntegral_mono_on ?_ hint_maj.integrableOn measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      · refine hint_maj.integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) (exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (hpow_le t ht) (exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (hpow_le t ht) (exp_pos _).le
    have hm2 : (∫ t in Ioi (1 : ℝ),
          (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) * exp (-(t + z) ^ 2 / 2)) ≤
        ∫ t : ℝ, (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) * exp (-(t + z) ^ 2 / 2) :=
      setIntegral_le_integral hint_maj (Eventually.of_forall fun t ↦
        mul_nonneg (mul_nonneg (by positivity)
          (add_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (neg_nonneg.mpr hz) _)))
          (exp_pos _).le)
    have hfull_eq : (∫ t : ℝ, (2 : ℝ) ^ m * (|t + z| ^ m + (-z) ^ m) * exp (-(t + z) ^ 2 / 2)) =
        (2 : ℝ) ^ m * J₀ + (2 : ℝ) ^ m * (-z) ^ m * J₁ := by
      rw [integral_add_right_eq_self
        (fun u ↦ (2 : ℝ) ^ m * (|u| ^ m + (-z) ^ m) * exp (-u ^ 2 / 2)) z]
      have h1 : Integrable (fun u : ℝ ↦ |u| ^ m * exp (-u ^ 2 / 2)) := by
        have h := (pow_mul_exp_neg_sq_props' (by norm_num : (0 : ℝ) < 1 / 2) m).1
        refine h.norm.congr (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
        congr 1; ring_nf
      have h2 : Integrable (fun u : ℝ ↦ exp (-u ^ 2 / 2)) := by
        simpa using (pow_mul_exp_neg_sq_props' (by norm_num : (0 : ℝ) < 1 / 2) 0).1.congr
          (Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv, mul_comm])
      rw [show (fun u : ℝ ↦ (2 : ℝ) ^ m * (|u| ^ m + (-z) ^ m) * exp (-u ^ 2 / 2)) =
          fun u ↦ (2 : ℝ) ^ m * (|u| ^ m * exp (-u ^ 2 / 2)) +
            ((2 : ℝ) ^ m * (-z) ^ m) * exp (-u ^ 2 / 2) from funext fun _ ↦ by ring,
        integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    linarith
  have hpc_eq : pcKernel r α x = (Real.Gamma (2 * α))⁻¹ * exp (x / (2 * r)) *
      ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2) := by
    rw [pcKernel_eq_integral hr x, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_left_comm, ← exp_add]
    congr 2; ring
  rw [hpc_eq, hI_split]
  have hzm : (-z) ^ m = √(2 * r) ^ m * (-x) ^ m := by
    dsimp [z]; rw [← mul_neg, mul_pow]
  calc
    (Real.Gamma (2 * α))⁻¹ * exp (x / (2 * r)) *
        ((∫ t in Ioc (0 : ℝ) 1, t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2)) +
          ∫ t in Ioi (1 : ℝ), t ^ (2 * α - 1) * exp (-(t + z) ^ 2 / 2))
      ≤ (Real.Gamma (2 * α))⁻¹ * exp (x / (2 * r)) *
          (I₀ + ((2 : ℝ) ^ m * J₀ + (2 : ℝ) ^ m * (-z) ^ m * J₁)) := by gcongr
    _ = ((Real.Gamma (2 * α))⁻¹ * (I₀ + (2 : ℝ) ^ m * J₀) +
          (Real.Gamma (2 * α))⁻¹ * ((2 : ℝ) ^ m * √(2 * r) ^ m * J₁) * (-x) ^ m) *
          exp (x / (2 * r)) := by
        rw [hzm]; ring

private lemma pcKernel_moment_props {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * pcKernel r α x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * pcKernel r α x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * pcKernel r α x) atBot (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ n * pcKernel r α x) :=
    (continuous_pow n).mul (Continuous.mul
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).div_const 2).add
        (continuous_id.div_const (2 * r))))
      ((Real.continuous_parabolicCylinderD (by linarith)).comp
        (continuous_const.mul continuous_id)))
  have hpc_nonneg : ∀ x : ℝ, 0 ≤ pcKernel r α x := fun x ↦
    mul_nonneg (exp_pos _).le (Real.parabolicCylinderD_pos (by linarith) _).le
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ n * pcKernel r α x) (Ioi 0) := by
    refine ((pow_mul_exp_neg_quad_props' hr (1 / (2 * r)) n).1.const_mul
      (Real.parabolicCylinderD (-2 * α) 0)).integrableOn.mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le n) (hpc_nonneg x))]
    have hb := pcKernel_bound_nonneg hr hα hx.le
    calc
      x ^ n * pcKernel r α x
        ≤ x ^ n * (Real.parabolicCylinderD (-2 * α) 0 * exp (-r * x ^ 2 + x / (2 * r))) := by
          gcongr
      _ = Real.parabolicCylinderD (-2 * α) 0 * (x ^ n * exp (-r * x ^ 2 + (1 / (2 * r)) * x)) := by
          ring_nf
  obtain ⟨m, C₀, C₁, hbot_bound⟩ := pcKernel_bound_nonpos hr hα
  have hint_neg : IntegrableOn (fun x : ℝ ↦ x ^ n * pcKernel r α x) (Iio 0) := by
    have hmaj : IntegrableOn (fun x : ℝ ↦
        C₀ * ((-x) ^ n * exp (x / (2 * r))) +
          C₁ * ((-x) ^ (n + m) * exp (x / (2 * r)))) (Iio 0) := by
      refine integrableOn_Iio_of_neg' ?_
      have h1 :=
        (integrableOn_pow_mul_exp_neg_Ioi (a := 1 / (2 * r)) (by positivity) n).const_mul C₀
      have h2 :=
        (integrableOn_pow_mul_exp_neg_Ioi (a := 1 / (2 * r)) (by positivity) (n + m)).const_mul C₁
      exact (IntegrableOn.add h1 h2).congr_fun (fun u _ ↦ by
        simp only [neg_neg, Pi.add_apply]; congr 2 <;> ring_nf) measurableSet_Ioi
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x (hx : x < 0)
    have hnx : 0 ≤ -x := neg_nonneg.mpr hx.le
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (hpc_nonneg x), abs_of_neg hx]
    calc
      (-x) ^ n * pcKernel r α x
        ≤ (-x) ^ n * ((C₀ + C₁ * (-x) ^ m) * exp (x / (2 * r))) := by
          gcongr; exact hbot_bound x hx.le
      _ = C₀ * ((-x) ^ n * exp (x / (2 * r))) + C₁ * ((-x) ^ (n + m) * exp (x / (2 * r))) := by
          rw [pow_add]; ring
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * pcKernel r α x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦
        Real.parabolicCylinderD (-2 * α) 0 * (x ^ n * exp (-r * x ^ 2 + (1 / (2 * r)) * x)))
        atTop (𝓝 0) := by
      simpa using (pow_mul_exp_neg_quad_props' hr (1 / (2 * r)) n).2.1.const_mul
        (Real.parabolicCylinderD (-2 * α) 0)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx n) (hpc_nonneg x)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hb := pcKernel_bound_nonneg hr hα hx
      calc
        x ^ n * pcKernel r α x
          ≤ x ^ n * (Real.parabolicCylinderD (-2 * α) 0 * exp (-r * x ^ 2 + x / (2 * r))) := by
            gcongr
        _ = Real.parabolicCylinderD (-2 * α) 0 *
              (x ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x)) := by ring_nf
  have hbot : Tendsto (fun x : ℝ ↦ x ^ n * pcKernel r α x) atBot (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦
        C₀ * ((-x) ^ n * exp (x / (2 * r))) + C₁ * ((-x) ^ (n + m) * exp (x / (2 * r))))
        atBot (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (-x) ^ n * exp (x / (2 * r))) atBot (𝓝 0) :=
        tendsto_atBot_of_symm' 1
          (tendsto_pow_mul_exp_neg_atTop' (a := 1 / (2 * r)) (by positivity) n)
          fun x _ ↦ by rw [one_mul, show -(1 / (2 * r)) * -x = x / (2 * r) by ring]
      have h2 : Tendsto (fun x : ℝ ↦ (-x) ^ (n + m) * exp (x / (2 * r))) atBot (𝓝 0) :=
        tendsto_atBot_of_symm' 1
          (tendsto_pow_mul_exp_neg_atTop' (a := 1 / (2 * r)) (by positivity) (n + m))
          fun x _ ↦ by rw [one_mul, show -(1 / (2 * r)) * -x = x / (2 * r) by ring]
      simpa using (h1.const_mul C₀).add (h2.const_mul C₁)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (hpc_nonneg x),
      abs_of_nonpos hx]
    calc
      (-x) ^ n * pcKernel r α x
        ≤ (-x) ^ n * ((C₀ + C₁ * (-x) ^ m) * exp (x / (2 * r))) :=
          mul_le_mul_of_nonneg_left (hbot_bound x hx) (pow_nonneg (neg_nonneg.mpr hx) n)
      _ = C₀ * ((-x) ^ n * exp (x / (2 * r))) + C₁ * ((-x) ^ (n + m) * exp (x / (2 * r))) := by
          rw [pow_add]; ring
  exact ⟨integrable_of_Iio_of_Ioi' hint_neg hint_pos, htop, hbot⟩

private lemma caseIV1PCW0_moment_props {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1PCW0 r α x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseIV1PCW0 r α x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseIV1PCW0 r α x) atBot (𝓝 0) := by
  have hm := pcKernel_moment_props hr hα n
  have heq : (fun x : ℝ ↦ x ^ n * caseIV1PCW0 r α x) =
      fun x ↦ (caseIV1PCNorm r α)⁻¹ * (x ^ n * pcKernel r α x) := funext fun x ↦ by
    rw [caseIV1PCW0_eq_pcKernel]; ring
  rw [heq]
  exact ⟨hm.1.const_mul _, by simpa using hm.2.1.const_mul _, by simpa using hm.2.2.const_mul _⟩

private lemma deriv_caseIV1PCW0_moment_props {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * deriv (caseIV1PCW0 r α) x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * deriv (caseIV1PCW0 r α) x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * deriv (caseIV1PCW0 r α) x) atBot (𝓝 0) := by
  have hm0 := pcKernel_moment_props hr hα n
  have hm1 := pcKernel_moment_props hr hα (n + 1)
  have hm2 := pcKernel_moment_props hr (by linarith : 0 < α + 1 / 2) n
  have heq : (fun x : ℝ ↦ x ^ n * deriv (caseIV1PCW0 r α) x) =
      fun x ↦ ((caseIV1PCNorm r α)⁻¹ * (1 / (2 * r))) * (x ^ n * pcKernel r α x) -
        ((caseIV1PCNorm r α)⁻¹ * (2 * r)) * (x ^ (n + 1) * pcKernel r α x) -
        ((caseIV1PCNorm r α)⁻¹ * (2 * α * √(2 * r))) * (x ^ n * pcKernel r (α + 1 / 2) x) := by
    funext x
    rw [deriv_caseIV1PCW0 hr hα x, pcKernel, pcKernel, show -2 * (α + 1 / 2) = -2 * α - 1 by ring,
      pow_succ]
    ring
  rw [heq]
  exact ⟨((hm0.1.const_mul _).sub (hm1.1.const_mul _)).sub (hm2.1.const_mul _),
    by simpa using ((hm0.2.1.const_mul _).sub (hm1.2.1.const_mul _)).sub (hm2.2.1.const_mul _),
    by simpa using ((hm0.2.2.const_mul _).sub (hm1.2.2.const_mul _)).sub (hm2.2.2.const_mul _)⟩

/-- Polynomial-moment integrability of `caseIV1PCW0 r α` on `ℝ` (`0 < r`, `0 < α`). -/
theorem integrable_pow_mul_caseIV1PCW0 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1PCW0 r α x) :=
  (caseIV1PCW0_moment_props hr hα n).1

/-- Polynomial-moment integrability of `caseIV1PCW1 r α` on `ℝ` (`0 < r`, `0 < α`). -/
theorem integrable_pow_mul_caseIV1PCW1 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1PCW1 r α x) := by
  have hm0 := pcKernel_moment_props hr hα n
  have hm2 := pcKernel_moment_props hr (by linarith : 0 < α + 1 / 2) n
  have heq : (fun x : ℝ ↦ x ^ n * caseIV1PCW1 r α x) =
      fun x ↦ ((caseIV1PCNorm r α)⁻¹ * (1 / (2 * r))) * (x ^ n * pcKernel r α x) -
        ((caseIV1PCNorm r α)⁻¹ * (√(2 * r) / (8 * r ^ 3))) *
          (x ^ n * pcKernel r (α + 1 / 2) x) := by
    funext x
    rw [caseIV1PCW1_apply, pcKernel, pcKernel, show -2 * (α + 1 / 2) = -2 * α - 1 by ring]
    ring
  rw [heq]
  exact (hm0.1.const_mul _).sub (hm2.1.const_mul _)

/-- Polynomial-moment integrability of `caseV1PCW1 s α` on `ℝ` (`0 < s`, `0 < α`). -/
theorem integrable_pow_mul_caseV1PCW1 {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseV1PCW1 s α x) :=
  ((deriv_caseIV1PCW0_moment_props hs hα n).1.neg).congr
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; rw [caseV1PCW1_apply]; ring)

private lemma integral_pcKernel {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∫ x : ℝ, pcKernel r α x = caseIV1PCNorm r α := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)
  have hinner : ∀ t : ℝ, (∫ x : ℝ, exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)) =
      √(π / r) * exp (1 / (16 * r ^ 3)) * exp (-t / (2 * r) ^ (3 / 2 : ℝ)) := fun t ↦ by
    let c : ℝ := t / √(2 * r) - 1 / (4 * r ^ 2)
    have h2r32 : (2 * r) ^ (3 / 2 : ℝ) = 2 * r * √(2 * r) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by positivity), rpow_one,
        Real.sqrt_eq_rpow]
    have hsq : √(2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
    have hexp : ∀ x : ℝ, x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2 =
        (-r * (x + c) ^ 2) + (1 / (16 * r ^ 3) - t / (2 * r) ^ (3 / 2 : ℝ)) := fun x ↦ by
      dsimp only [c]; rw [h2r32]
      have hx : (t + √(2 * r) * x) ^ 2 = t ^ 2 + 2 * t * √(2 * r) * x + (2 * r) * x ^ 2 := by
        calc
          (t + √(2 * r) * x) ^ 2 = t ^ 2 + 2 * t * √(2 * r) * x + √(2 * r) ^ 2 * x ^ 2 := by ring
          _ = t ^ 2 + 2 * t * √(2 * r) * x + (2 * r) * x ^ 2 := by rw [hsq]
      rw [hx]
      have hc : (x + (t / √(2 * r) - 1 / (4 * r ^ 2))) ^ 2 =
          x ^ 2 + 2 * x * t / √(2 * r) - x / (2 * r ^ 2) + t ^ 2 / (2 * r) -
            t / (2 * r ^ 2 * √(2 * r)) + 1 / (16 * r ^ 4) := by
        have h1 : (t / √(2 * r)) ^ 2 = t ^ 2 / (2 * r) := by rw [div_pow, hsq]
        calc
          (x + (t / √(2 * r) - 1 / (4 * r ^ 2))) ^ 2
            = x ^ 2 + 2 * x * (t / √(2 * r)) - 2 * x / (4 * r ^ 2) + (t / √(2 * r)) ^ 2 -
                2 * (t / √(2 * r)) / (4 * r ^ 2) + 1 / (16 * r ^ 4) := by ring
          _ = x ^ 2 + 2 * x * t / √(2 * r) - x / (2 * r ^ 2) + t ^ 2 / (2 * r) -
                t / (2 * r ^ 2 * √(2 * r)) + 1 / (16 * r ^ 4) := by rw [h1]; ring
      rw [hc]
      have hcross : r * (2 * x * t / √(2 * r)) = x * t * √(2 * r) := by
        have hpos : √(2 * r) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
        field_simp [hpos]
        rw [Real.sq_sqrt (by positivity)]; ring
      calc
        x / (2 * r) - (t ^ 2 + 2 * t * √(2 * r) * x + 2 * r * x ^ 2) / 2
          = x / (2 * r) - t ^ 2 / 2 - x * t * √(2 * r) - r * x ^ 2 := by ring
        _ = x / (2 * r) - t ^ 2 / 2 - r * (2 * x * t / √(2 * r)) - r * x ^ 2 := by rw [hcross]
        _ = -r * (x ^ 2 + 2 * x * t / √(2 * r) - x / (2 * r ^ 2) + t ^ 2 / (2 * r) -
              t / (2 * r ^ 2 * √(2 * r)) + 1 / (16 * r ^ 4)) +
              (1 / (16 * r ^ 3) - t / (2 * r * √(2 * r))) := by
            field_simp [hr.ne', (sqrt_pos.mpr (by positivity)).ne']; ring
    simp_rw [hexp, exp_add]
    rw [integral_mul_const, integral_add_right_eq_self (fun y ↦ exp (-r * y ^ 2)) c,
      integral_gaussian r, show 1 / (16 * r ^ 3) - t / (2 * r) ^ (3 / 2 : ℝ) =
        1 / (16 * r ^ 3) + (-t / (2 * r) ^ (3 / 2 : ℝ)) by ring, exp_add]
    ring
  have houter_int : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1) *
      (√(π / r) * exp (1 / (16 * r ^ 3)) * exp (-t / (2 * r) ^ (3 / 2 : ℝ)))) (Ioi 0) := by
    have hgamma : IntegrableOn (fun t : ℝ ↦
        t ^ (2 * α - 1) * exp (-(((2 * r) ^ (3 / 2 : ℝ))⁻¹ * t))) (Ioi 0) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2 * α) (by linarith)
        (by positivity : (0 : ℝ) < ((2 * r) ^ (3 / 2 : ℝ))⁻¹) le_rfl
    exact IntegrableOn.congr_fun (hgamma.const_mul (√(π / r) * exp (1 / (16 * r ^ 3))))
      (fun t _ ↦ by
        rw [show -t / (2 * r) ^ (3 / 2 : ℝ) = -(((2 * r) ^ (3 / 2 : ℝ))⁻¹ * t) by ring]; ring)
      measurableSet_Ioi
  have hprod : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hint_x : Integrable (fun x : ℝ ↦ exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)) := by
        have heq : (fun x : ℝ ↦ exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)) =
            fun x ↦ exp (-t ^ 2 / 2) *
              (x ^ 0 * exp (-r * x ^ 2 + (1 / (2 * r) - √(2 * r) * t) * x)) := by
          funext x
          have hsq : √(2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
          rw [pow_zero, one_mul, ← exp_add]
          congr 1; calc
            x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2
              = x / (2 * r) - (t ^ 2 + 2 * t * √(2 * r) * x + √(2 * r) ^ 2 * x ^ 2) / 2 := by ring
            _ = -t ^ 2 / 2 + (-r * x ^ 2 + (1 / (2 * r) - √(2 * r) * t) * x) := by rw [hsq]; ring
        rw [heq]
        exact (pow_mul_exp_neg_quad_props' hr (1 / (2 * r) - √(2 * r) * t) 0).1.const_mul _
      exact hint_x.const_mul (t ^ (2 * α - 1))
    · refine houter_int.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair, F]
      have hnn : ∀ x : ℝ, ‖t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2)‖ =
          t ^ (2 * α - 1) * exp (x / (2 * r) - (t + √(2 * r) * x) ^ 2 / 2) := fun x ↦
        Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
      simp_rw [hnn, integral_const_mul, hinner t]
  have hswap := integral_integral_swap hprod
  have hlhs : (∫ x : ℝ, ∫ t in Ioi (0 : ℝ), F x t) =
      Real.Gamma (2 * α) * ∫ x : ℝ, pcKernel r α x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [pcKernel_eq_integral hr x, ← mul_assoc,
      mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne', one_mul]
  have hrhs : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F x t) =
      Real.Gamma (2 * α) * caseIV1PCNorm r α := by
    have hcongr : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F x t) =
        √(π / r) * exp (1 / (16 * r ^ 3)) *
          ∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * exp (-(((2 * r) ^ (3 / 2 : ℝ))⁻¹ * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]
      rw [integral_const_mul, hinner t,
        show -t / (2 * r) ^ (3 / 2 : ℝ) = -(((2 * r) ^ (3 / 2 : ℝ))⁻¹ * t) by ring]
      ring
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2 * α)
      (r := ((2 * r) ^ (3 / 2 : ℝ))⁻¹) (by linarith) (by positivity),
      show (1 : ℝ) / ((2 * r) ^ (3 / 2 : ℝ))⁻¹ = (2 * r) ^ (3 / 2 : ℝ) by rw [one_div, inv_inv],
      ← rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 * α) = 3 * α by ring, caseIV1PCNorm_def]
    ring
  rw [hlhs, hrhs] at hswap
  exact mul_left_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne' hswap

/-- Total integral normalization `∫ x : ℝ, caseIV1PCW0 r α x = 1` for `0 < r` and `0 < α`. -/
theorem integral_caseIV1PCW0 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∫ x : ℝ, caseIV1PCW0 r α x = 1 := by
  simp_rw [caseIV1PCW0_eq_pcKernel]
  rw [integral_const_mul, integral_pcKernel hr hα,
    inv_mul_cancel₀ (caseIV1PCNorm_pos hr α).ne']

private lemma gammaCoeff_caseIV1PC_ne_zero {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (k : ℕ)
    (hk : 1 ≤ k) :
    gammaCoeff r r (1 / (2 * r) + 8 * r ^ 2 * α) 1 k ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]
  refine mul_ne_zero (by positivity) ?_
  rcases Nat.even_or_odd n with hn | hn <;> simp only [epsSign_def, hn.neg_one_pow]
  · norm_num
  · have heq : (-1 : ℝ) * (r - -1 * r) ^ 2 * r * (n : ℝ) -
        2⁻¹ * (1 - -1) * ((r + r) ^ 2 + 2 * (1 / (2 * r) + 8 * r ^ 2 * α)) * r + 1 =
        -4 * r ^ 3 * ((n : ℝ) + 1 + 4 * α) := by
      field_simp [hr.ne']; ring
    rw [heq]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hneg : -4 * r ^ 3 * ((n : ℝ) + 1 + 4 * α) < 0 := by nlinarith [pow_pos hr 3]
    exact hneg.ne

private lemma gammaCoeff_caseV1PC_ne_zero {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (k : ℕ)
    (hk : 1 ≤ k) :
    gammaCoeff (-s) s (1 / (2 * s) + 8 * s ^ 2 * α) (-16 * s ^ 3 * α) k ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]
  refine mul_ne_zero (by positivity) ?_
  rcases Nat.even_or_odd n with hn | hn <;> simp only [epsSign_def, hn.neg_one_pow]
  · have heq : (1 : ℝ) * (-s - 1 * s) ^ 2 * -s * (n : ℝ) -
        2⁻¹ * (1 - 1) * ((-s + s) ^ 2 + 2 * (1 / (2 * s) + 8 * s ^ 2 * α)) * -s +
          -16 * s ^ 3 * α =
        -4 * s ^ 3 * ((n : ℝ) + 4 * α) := by ring
    rw [heq]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hneg : -4 * s ^ 3 * ((n : ℝ) + 4 * α) < 0 := by nlinarith [pow_pos hs 3]
    exact hneg.ne
  · have heq : (-1 : ℝ) * (-s - -1 * s) ^ 2 * -s * (n : ℝ) -
        2⁻¹ * (1 - -1) * ((-s + s) ^ 2 + 2 * (1 / (2 * s) + 8 * s ^ 2 * α)) * -s +
          -16 * s ^ 3 * α = 1 := by
      field_simp [hs.ne']; ring
    rw [heq]
    norm_num

/-- Dual-sequence match for `(caseIV1PCW0 r α, caseIV1PCW1 r α)` in Subcase IV.1 (`r > 0`,
`α > 0`, with `β₀ = 1 / (4 * r ^ 2) - 4 * r * α`, `α₁ = 1 / (2 * r) + 8 * r ^ 2 * α`,
`γ = 1`, and `η = 16 * r ^ 3 * α`) under standard Lean axioms. -/
theorem caseIV1PC_eq_dualSeq {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    let β₀ : ℝ := 1 / (4 * r ^ 2) - 4 * r * α
    let α₁ : ℝ := 1 / (2 * r) + 8 * r ^ 2 * α
    let u₀ := weightFunctional univ (caseIV1PCW0 r α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 hr hα n).integrableOn
    let u₁ := weightFunctional univ (caseIV1PCW1 r α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW1 hr hα n).integrableOn
    u₀ = dualSeq r r β₀ α₁ 1 0 ∧ u₁ = dualSeq r r β₀ α₁ 1 1 := by
  intro β₀ α₁ u₀ u₁
  have hφ_eq : phiPoly r r β₀ α₁ 1 = 1 := by
    rw [phiPoly_def, deltaSeq_zero, deltaSeq_one, sub_self]; simp
  have hD_diff : Differentiable ℝ (caseIV1PCW0 r α) :=
    (contDiff_caseIV1PCW0 r hα).differentiable (by simp)
  have hD'_diff : Differentiable ℝ (deriv (caseIV1PCW0 r α)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_caseIV1PCW0 r hα)).2).differentiable (by simp)
  have hsys := system1_of_smooth_univ
    (φ := phiPoly r r β₀ α₁ 1) (ϑ := varthetaPoly r β₀ α₁) (χ := chiPoly β₀)
    (ϱ := varrhoPoly r r β₀) (natDegree_phiPoly_le_one r r β₀ α₁ 1)
    (w₀ := caseIV1PCW0 r α) (w₀' := deriv (caseIV1PCW0 r α))
    (w₀'' := deriv (deriv (caseIV1PCW0 r α))) (w₁ := caseIV1PCW1 r α)
    (η := etaParam r α₁ 1)
    (fun x ↦ (hD_diff x).hasDerivAt)
    (fun x ↦ (hD'_diff x).hasDerivAt)
    (integrable_pow_mul_caseIV1PCW0 hr hα) (integrable_pow_mul_caseIV1PCW1 hr hα)
    (fun n ↦ (caseIV1PCW0_moment_props hr hα n).2.2)
    (fun n ↦ (caseIV1PCW0_moment_props hr hα n).2.1)
    (fun n ↦ by
      simpa only [hφ_eq, eval_one, one_mul] using (deriv_caseIV1PCW0_moment_props hr hα n).2.2)
    (fun n ↦ by
      simpa only [hφ_eq, eval_one, one_mul] using (deriv_caseIV1PCW0_moment_props hr hα n).2.1)
    (fun x ↦ by
      have hode := caseIV1PCW0_ode hr hα x
      have h1 : 2 * r * (x - β₀) - α₁ = 2 * r * x - 1 / r := by
        dsimp only [β₀, α₁]; field_simp [hr.ne']; ring
      have h2 : -x + β₀ + 2 * r = -x + 1 / (4 * r ^ 2) - 4 * r * α + 2 * r := by
        dsimp only [β₀]; ring
      rw [hφ_eq, varthetaPoly_def, chiPoly_def]
      simp only [eval_one, one_mul, eval_sub, eval_mul, eval_C, eval_X, derivative_one, eval_zero,
        mul_zero, add_zero, eval_add, eval_neg, derivative_sub, derivative_mul, derivative_C,
        zero_mul, derivative_X, sub_zero, mul_one, zero_add]
      linear_combination hode + h1 * deriv (caseIV1PCW0 r α) x + h2 * caseIV1PCW0 r α x)
    (fun x ↦ by
      have hrel := caseIV1PC_relation hr hα x
      have hη_eq : etaParam r α₁ 1 = 16 * r ^ 3 * α := by
        rw [etaParam_def]; dsimp only [α₁]; field_simp [hr.ne']; ring
      rw [hφ_eq, varrhoPoly_def, deltaSeq_zero, hη_eq]
      simp only [eval_one, one_mul, eval_mul, eval_C, eval_sub, eval_X, derivative_one, eval_zero,
        add_zero]
      dsimp only [β₀]
      linear_combination hrel)
  have hη : etaParam r α₁ 1 ≠ 0 := by
    rw [etaParam_def]; dsimp only [α₁]
    rw [show 2 * r * (1 / (2 * r) + 8 * r ^ 2 * α) - 1 = 16 * r ^ 3 * α by
      field_simp [hr.ne']; ring]
    positivity
  have hδ₀ : deltaSeq r r 0 ≠ 0 := by rw [deltaSeq_zero]; positivity
  exact eq_dualSeq_of_system1 (by norm_num) hδ₀ hη
    (by simp only [u₀, weightFunctional_apply, setIntegral_univ, eval_one, one_mul]
        exact integral_caseIV1PCW0 hr hα)
    hsys.1 hsys.2

/-- Smooth `2`-orthogonality on `ℝ` for `(caseIV1PCW0 r α, caseIV1PCW1 r α)` in Subcase IV.1
for all `r > 0` and `α > 0`, under standard Lean axioms. -/
theorem caseIV1PC_isDOrthogonal {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    let β₀ : ℝ := 1 / (4 * r ^ 2) - 4 * r * α
    let α₁ : ℝ := 1 / (2 * r) + 8 * r ^ 2 * α
    let u₀ := weightFunctional univ (caseIV1PCW0 r α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 hr hα n).integrableOn
    let u₁ := weightFunctional univ (caseIV1PCW1 r α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW1 hr hα n).integrableOn
    IsDOrthogonal 2 (polySeq r r β₀ α₁ 1) ![u₀, u₁] :=
  let ⟨hu₀, hu₁⟩ := caseIV1PC_eq_dualSeq hr hα
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseIV1PC_ne_zero hr hα)

/-- Parameter-compatible Subcase IV.1 smooth `2`-orthogonality on `ℝ` for any `(r, β₀, α₁)`
satisfying `0 < r`, `α₁ = 1 / r - 2 * r * β₀`, and `0 < (2 * r * α₁ - 1) / (16 * r ^ 3)`, matching
the exact parameter hypotheses of `caseIV1PaperW0_jump_and_system1_erratum`. -/
theorem caseIV1PC_isDOrthogonal_of_params {r β₀ α₁ : ℝ} (hr : 0 < r)
    (hc₀ : α₁ = 1 / r - 2 * r * β₀) (hα : 0 < (2 * r * α₁ - 1) / (16 * r ^ 3)) :
    let α : ℝ := (2 * r * α₁ - 1) / (16 * r ^ 3)
    let u₀ := weightFunctional univ (caseIV1PCW0 r α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 hr hα n).integrableOn
    let u₁ := weightFunctional univ (caseIV1PCW1 r α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW1 hr hα n).integrableOn
    IsDOrthogonal 2 (polySeq r r β₀ α₁ 1) ![u₀, u₁] := by
  intro α u₀ u₁
  have hβ₀_eq : β₀ = 1 / (4 * r ^ 2) - 4 * r * α := by
    dsimp only [α]; rw [hc₀]; field_simp [hr.ne']; ring
  have hα₁_eq : α₁ = 1 / (2 * r) + 8 * r ^ 2 * α := by
    dsimp only [α]; field_simp [hr.ne']; ring
  have h := caseIV1PC_isDOrthogonal hr hα
  dsimp only at h
  rwa [← hβ₀_eq, ← hα₁_eq] at h

/-- Dual-sequence match for `(caseIV1PCW0 s α, caseV1PCW1 s α)` in Subcase V.1 (`s > 0`,
`α > 0`, with `r = -s`, `β₀ = 1 / (4 * s ^ 2) - 4 * s * α`, `α₁ = 1 / (2 * s) + 8 * s ^ 2 * α`,
`γ = -16 * s ^ 3 * α`, and `η = -1`) under standard Lean axioms. -/
theorem caseV1PC_eq_dualSeq {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    let β₀ : ℝ := 1 / (4 * s ^ 2) - 4 * s * α
    let α₁ : ℝ := 1 / (2 * s) + 8 * s ^ 2 * α
    let γ : ℝ := -16 * s ^ 3 * α
    let u₀ := weightFunctional univ (caseIV1PCW0 s α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 hs hα n).integrableOn
    let u₁ := weightFunctional univ (caseV1PCW1 s α)
      fun n ↦ (integrable_pow_mul_caseV1PCW1 hs hα n).integrableOn
    u₀ = dualSeq (-s) s β₀ α₁ γ 0 ∧ u₁ = dualSeq (-s) s β₀ α₁ γ 1 := by
  intro β₀ α₁ γ u₀ u₁
  have hη_eq : etaParam (-s) α₁ γ = -1 := by
    rw [etaParam_def]; dsimp only [α₁, γ]; field_simp [hs.ne']; ring
  have hD_diff : Differentiable ℝ (caseIV1PCW0 s α) :=
    (contDiff_caseIV1PCW0 s hα).differentiable (by simp)
  have hD'_diff : Differentiable ℝ (deriv (caseIV1PCW0 s α)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_caseIV1PCW0 s hα)).2).differentiable (by simp)
  have hsys := system2_of_smooth_univ
    (ϑ := varthetaPoly s β₀ α₁) (χ := chiPoly β₀) (η := etaParam (-s) α₁ γ)
    (w₀ := caseIV1PCW0 s α) (w₀' := deriv (caseIV1PCW0 s α))
    (w₀'' := deriv (deriv (caseIV1PCW0 s α))) (w₁ := caseV1PCW1 s α)
    (fun x ↦ (hD_diff x).hasDerivAt)
    (fun x ↦ (hD'_diff x).hasDerivAt)
    (integrable_pow_mul_caseIV1PCW0 hs hα) (integrable_pow_mul_caseV1PCW1 hs hα)
    (fun n ↦ (caseIV1PCW0_moment_props hs hα n).2.2)
    (fun n ↦ (caseIV1PCW0_moment_props hs hα n).2.1)
    (fun n ↦ (deriv_caseIV1PCW0_moment_props hs hα n).2.2)
    (fun n ↦ (deriv_caseIV1PCW0_moment_props hs hα n).2.1)
    (fun x ↦ by
      have hode := caseIV1PCW0_ode hs hα x
      have h1 : 2 * s * (x - β₀) - α₁ = 2 * s * x - 1 / s := by
        dsimp only [β₀, α₁]; field_simp [hs.ne']; ring
      have h2 : -x + β₀ + 2 * s = -x + 1 / (4 * s ^ 2) - 4 * s * α + 2 * s := by
        dsimp only [β₀]; ring
      rw [hη_eq, varthetaPoly_def, chiPoly_def]
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_neg, derivative_sub,
        derivative_mul, derivative_C, zero_mul, derivative_X, sub_zero, mul_one, zero_add]
      linear_combination -hode - h1 * deriv (caseIV1PCW0 s α) x - h2 * caseIV1PCW0 s α x)
    (fun x ↦ caseV1PCW1_apply s α x)
  have hγ : γ ≠ 0 := by
    dsimp only [γ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs.ne')) hα.ne'
  exact eq_dualSeq_of_system2 hγ (by rw [deltaSeq_zero]; ring)
    (by simp only [u₀, weightFunctional_apply, setIntegral_univ, eval_one, one_mul]
        exact integral_caseIV1PCW0 hs hα)
    hsys.1 hsys.2

/-- Smooth `2`-orthogonality on `ℝ` for `(caseIV1PCW0 s α, caseV1PCW1 s α)` in Subcase V.1
for all `s > 0` and `α > 0`, under standard Lean axioms. -/
theorem caseV1PC_isDOrthogonal {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    let β₀ : ℝ := 1 / (4 * s ^ 2) - 4 * s * α
    let α₁ : ℝ := 1 / (2 * s) + 8 * s ^ 2 * α
    let γ : ℝ := -16 * s ^ 3 * α
    let u₀ := weightFunctional univ (caseIV1PCW0 s α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 hs hα n).integrableOn
    let u₁ := weightFunctional univ (caseV1PCW1 s α)
      fun n ↦ (integrable_pow_mul_caseV1PCW1 hs hα n).integrableOn
    IsDOrthogonal 2 (polySeq (-s) s β₀ α₁ γ) ![u₀, u₁] :=
  let ⟨hu₀, hu₁⟩ := caseV1PC_eq_dualSeq hs hα
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseV1PC_ne_zero hs hα)

/-- Canonical `β₀ = 0`, `α₁ = 1 / s`, `γ = -1`, `η = -1` Subcase V.1 smooth `2`-orthogonality
on `ℝ` for every `s > 0` (setting `α = 1 / (16 * s ^ 3)`), generalizing
`caseV1Smooth_half_isDOrthogonal` from `s = 1 / 2` to all `s > 0` under standard Lean axioms. -/
theorem caseV1PC_canonical_isDOrthogonal {s : ℝ} (hs : 0 < s) :
    let α : ℝ := 1 / (16 * s ^ 3)
    have hα : 0 < α := by positivity
    let u₀ := weightFunctional univ (caseIV1PCW0 s α)
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 hs hα n).integrableOn
    let u₁ := weightFunctional univ (caseV1PCW1 s α)
      fun n ↦ (integrable_pow_mul_caseV1PCW1 hs hα n).integrableOn
    IsDOrthogonal 2 (polySeq (-s) s 0 (1 / s) (-1)) ![u₀, u₁] := by
  intro α hα u₀ u₁
  have hβ₀ : (1 / (4 * s ^ 2) - 4 * s * α : ℝ) = 0 := by
    dsimp only [α]; field_simp [hs.ne']; ring
  have hα₁ : (1 / (2 * s) + 8 * s ^ 2 * α : ℝ) = 1 / s := by
    dsimp only [α]; field_simp [hs.ne']; ring
  have hγ : (-16 * s ^ 3 * α : ℝ) = -1 := by
    dsimp only [α]; field_simp [hs.ne']
  have h := caseV1PC_isDOrthogonal hs hα
  dsimp only at h
  rwa [hβ₀, hα₁, hγ] at h

/-- Non-vacuity witnesses for `caseIV1PC_isDOrthogonal_of_params` and
`caseV1PC_canonical_isDOrthogonal` outside `α = 1 / 2` (`r = 1, β₀ = 0, α₁ = 1`, `α = 1 / 16`). -/
private example :
    let u₀ := weightFunctional univ (caseIV1PCW0 1 (1 / 16))
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 (r := 1) (α := 1 / 16)
        (by norm_num) (by norm_num) n).integrableOn
    let u₁ := weightFunctional univ (caseIV1PCW1 1 (1 / 16))
      fun n ↦ (integrable_pow_mul_caseIV1PCW1 (r := 1) (α := 1 / 16)
        (by norm_num) (by norm_num) n).integrableOn
    IsDOrthogonal 2 (polySeq (1 : ℝ) 1 0 1 1) ![u₀, u₁] := by
  have hα : ((2 * (1 : ℝ) * 1 - 1) / (16 * (1 : ℝ) ^ 3)) = 1 / 16 := by norm_num
  have h := caseIV1PC_isDOrthogonal_of_params (r := 1) (β₀ := 0) (α₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [hα] using h

private example :
    let u₀ := weightFunctional univ (caseIV1PCW0 1 (1 / 16))
      fun n ↦ (integrable_pow_mul_caseIV1PCW0 (r := 1) (α := 1 / 16)
        (by norm_num) (by norm_num) n).integrableOn
    let u₁ := weightFunctional univ (caseV1PCW1 1 (1 / 16))
      fun n ↦ (integrable_pow_mul_caseV1PCW1 (s := 1) (α := 1 / 16)
        (by norm_num) (by norm_num) n).integrableOn
    IsDOrthogonal 2 (polySeq (-1 : ℝ) 1 0 1 (-1)) ![u₀, u₁] := by
  have hα : ((1 : ℝ) / (16 * (1 : ℝ) ^ 3)) = 1 / 16 := by norm_num
  have h := caseV1PC_canonical_isDOrthogonal (s := 1) (by norm_num)
  simpa only [hα, div_one] using h

end SmoothParabolicCylinder

end Papers.arxiv_2212_11949

end
