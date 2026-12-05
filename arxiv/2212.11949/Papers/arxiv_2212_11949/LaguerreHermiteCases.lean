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

public import Papers.arxiv_2212_11949.IntegralReduction
public import Papers.arxiv_2212_11949.StarlikeSystem3Reduction
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Laguerre and Hermite Integral Representations

Formalizes Laguerre-type, Hermite-type, and shifted-parameter Laguerre integral representations
for 2-orthogonal polynomial dual pairs from Douak–Maroni (`arXiv:2212.11949`) under standard Lean
axioms, with half-line and sign counterexamples, repaired representations on `ℝ` and `(0, ∞)`,
and algebraic coefficient ratio properties. -/

public section
noncomputable section
namespace Papers.arxiv_2212_11949
open Filter MeasureTheory Polynomial Real Set TauCeti
open scoped Topology

private lemma pow_exp_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * exp (-(c * x))) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-(c * x))) atTop (𝓝 0) :=
  ⟨IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) + 1)
    (by positivity) hc le_rfl) (fun _ _ ↦ by rw [add_sub_cancel_right, rpow_natCast])
    measurableSet_Ioi, (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc).congr'
    (Eventually.mono (eventually_gt_atTop 0) fun _ _ ↦ by rw [rpow_natCast, neg_mul])⟩
private lemma pow_exp_bd_Ioi {g : ℝ → ℝ} {C c : ℝ} (hc : 0 < c) (hgc : ContinuousOn g (Ioi 0))
    (hg : ∀ x ∈ Ioi (0 : ℝ), ‖g x‖ ≤ C * exp (-(c * x))) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * g x) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * g x) atTop (𝓝 0) :=
  let hbd : ∀ x ∈ Ioi (0 : ℝ), ‖x ^ n * g x‖ ≤ C * (x ^ n * exp (-(c * x))) := fun x hx ↦ by
    simpa [norm_mul, norm_of_nonneg (pow_nonneg hx.le n), mul_left_comm] using
      mul_le_mul_of_nonneg_left (hg x hx) (pow_nonneg hx.le n)
  ⟨((pow_exp_Ioi n hc).1.const_mul C).mono' (((continuous_pow n).continuousOn.mul
    hgc).aestronglyMeasurable measurableSet_Ioi) (Eventually.mono (ae_restrict_mem
    measurableSet_Ioi) hbd), squeeze_zero_norm' (Eventually.mono (eventually_gt_atTop 0) hbd)
    (by simpa using (pow_exp_Ioi n hc).2.const_mul C)⟩
private lemma integrableOn_Iic_of_neg {f : ℝ → ℝ} (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) :
    IntegrableOn f (Iic 0) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio, ← (Measure.measurePreserving_neg
    (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using h
private lemma pow_exp_sq_prop (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * exp (-x ^ 2)) ∧
    Tendsto (fun x : ℝ ↦ x ^ n * exp (-x ^ 2)) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ x ^ n * exp (-x ^ 2)) atTop (𝓝 0) := by
  have hIoi := IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])) (fun _ _ ↦ by rw [rpow_natCast, neg_one_mul])
    measurableSet_Ioi
  have htop := squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun x hx ↦ by
    rw [norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (pow_nonneg (by linarith) _) :
    ∀ᶠ x in atTop, ‖x ^ n * exp (-x ^ 2)‖ ≤ x ^ n * exp (-(1 * x))) (pow_exp_Ioi n one_pos).2
  have hbot := (htop.comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n); rw [mul_zero] at hbot
  exact ⟨integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨integrableOn_Iic_of_neg (IntegrableOn.congr_fun (hIoi.const_mul ((-1 : ℝ) ^ n))
      (fun _ _ ↦ by rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul]) measurableSet_Ioi), hIoi⟩),
    hbot.congr fun _ ↦ by rw [Function.comp_apply, neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg], htop⟩
private lemma tendsto_nhdsWithin_eq {s : Set ℝ} {f g : ℝ → ℝ} {L : ℝ} (hc : Continuous g)
    (h0 : g 0 = L) (heq : ∀ᶠ x in 𝓝[s] 0, f x = g x) : Tendsto f (𝓝[s] 0) (𝓝 L) :=
  (h0 ▸ (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr'
    (heq.mono fun _ h ↦ h.symm)
private lemma integral_Ioi_moments_of_rel {w₀ w₁ : ℝ → ℝ} {δ L : ℝ}
    (hw₀ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ δ * w₁ t - w₀ t) (w₁ x) x)
    (hint₀ : IntegrableOn w₀ (Ioi 0)) (hint₁ : IntegrableOn w₁ (Ioi 0))
    (hint₁x : IntegrableOn (fun x : ℝ ↦ x * w₁ x) (Ioi 0))
    (h0 : Tendsto (fun x : ℝ ↦ δ * w₁ x - w₀ x) (𝓝[>] 0) (𝓝 L))
    (htop₀ : ∀ n ≤ 1, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (htop₁ : ∀ n ≤ 1, Tendsto (fun x : ℝ ↦ x ^ n * w₁ x) atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), w₁ x = -L ∧
      ∫ x in Ioi (0 : ℝ), x * w₁ x = (∫ x in Ioi (0 : ℝ), w₀ x) + δ * L := by
  have h0_int := integral_Ioi_of_hasDerivAt_nhdsGT_zero hw₀ hint₁ h0
    (by simpa using ((htop₁ 0 (by omega)).const_mul δ).sub (htop₀ 0 (by omega)))
  have hrel : IntegrableOn (fun x : ℝ ↦ δ * w₁ x - w₀ x) (Ioi 0) := (hint₁.const_mul δ).sub hint₀
  have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero (g := fun t ↦ t * (δ * w₁ t - w₀ t))
    (fun x hx ↦ ((hasDerivAt_id' x).mul (hw₀ x hx)).congr_deriv (by simp [Pi.add_apply]))
    (hrel.add hint₁x)
    (by simpa using (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul h0)
    (by simpa [pow_one, mul_sub, mul_left_comm] using
      ((htop₁ 1 le_rfl).const_mul δ).sub (htop₀ 1 le_rfl))
  simp only [Pi.add_apply] at hI; rw [integral_add hrel hint₁x,
    integral_sub (hint₁.const_mul δ) hint₀, integral_const_mul, h0_int, neg_zero] at hI
  exact ⟨h0_int, by linarith⟩
private lemma gammaCoeff_ne_zero_of_eta_zero {r s α₁ : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0)
    (heven : ∀ n : ℕ, (r - s) ^ 2 * (n : ℝ) + 2 * α₁ ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    gammaCoeff r s α₁ (2 * r * α₁) k ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [gammaCoeff_succ]
  refine mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) ?_
  rcases Nat.even_or_odd n with hn | hn <;> simp only [epsSign_def, hn.neg_one_pow]
  · rw [show (1 : ℝ) * (r - 1 * s) ^ 2 * r * n - 2⁻¹ * (1 - 1) * ((r + s) ^ 2 + 2 * α₁) * r +
      2 * r * α₁ = r * ((r - s) ^ 2 * n + 2 * α₁) by ring]; exact mul_ne_zero hr (heven n)
  · rw [show (-1 : ℝ) * (r - (-1) * s) ^ 2 * r * n - 2⁻¹ * (1 - (-1)) * ((r + s) ^ 2 + 2 * α₁) *
      r + 2 * r * α₁ = -((r + s) ^ 2 * r) * (n + 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hrs) hr)) (by positivity)
/-- Laguerre weight `w₀(x) = x ^ α * exp (-x) / Γ(α + 1)` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
def laguerreW0 (α x : ℝ) : ℝ := if 0 ≤ x then x ^ α * exp (-x) / Gamma (α + 1) else 0
/-- Pointwise evaluation of `laguerreW0`. -/
theorem laguerreW0_apply (α x : ℝ) :
    laguerreW0 α x = if 0 ≤ x then x ^ α * exp (-x) / Gamma (α + 1) else 0 := by rfl
/-- Repaired full-line companion Laguerre weight `w₁(x)` on `ℝ`. -/
def laguerreW1 (α x : ℝ) : ℝ := if 0 ≤ x then laguerreW0 α x - exp x / (2 : ℝ) ^ (α + 1) *
    (upperIncompleteGamma (α + 1) (2 * x) / Gamma (α + 1)) else -(1 / (2 : ℝ) ^ (α + 1)) * exp x
/-- Pointwise evaluation of `laguerreW1`. -/
theorem laguerreW1_apply (α x : ℝ) : laguerreW1 α x = if 0 ≤ x then laguerreW0 α x -
    exp x / (2 : ℝ) ^ (α + 1) * (upperIncompleteGamma (α + 1) (2 * x) / Gamma (α + 1))
  else -(1 / (2 : ℝ) ^ (α + 1)) * exp x := by rfl
/-- Half-line restriction of the companion Laguerre weight, vanishing on `(-∞, 0)`. -/
def laguerreIoiW1 (α x : ℝ) : ℝ := if 0 ≤ x then laguerreW1 α x else 0
/-- Pointwise evaluation of `laguerreIoiW1`. -/
theorem laguerreIoiW1_apply (α x : ℝ) :
    laguerreIoiW1 α x = if 0 ≤ x then laguerreW1 α x else 0 := by rfl
private def laguerreTail (α x : ℝ) : ℝ :=
  exp x / (2 : ℝ) ^ (α + 1) * (upperIncompleteGamma (α + 1) (2 * x) / Gamma (α + 1))
private def laguerreW0Deriv (α x : ℝ) : ℝ :=
  if 0 < x then (α * x ^ (α - 1) * exp (-x) - x ^ α * exp (-x)) / Gamma (α + 1) else 0
private lemma hasDerivAt_laguerreW0_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laguerreW0 α) (laguerreW0Deriv α x) x :=
  ((((hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).mul (by simpa using (hasDerivAt_neg x).exp :
    HasDerivAt (fun t : ℝ ↦ exp (-t)) (-exp (-x)) x)).div_const (Gamma (α + 1))).congr_deriv
    (by simp [laguerreW0Deriv, hx]; ring)).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hx) fun _ (hy : 0 < _) ↦ by simp [laguerreW0_apply, hy.le])
private lemma laguerreW0_ode_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (-x) * laguerreW0Deriv α x + (-x + α) * laguerreW0 α x = 0 := by
  simp only [laguerreW0Deriv, hx, ↓reduceIte, laguerreW0_apply, hx.le]
  linear_combination -(α * exp (-x) / Gamma (α + 1)) *
    (by rw [rpow_sub_one hx.ne', mul_div_cancel₀ _ hx.ne'] : x * x ^ (α - 1) = x ^ α)
private lemma hasDerivAt_laguerreW1_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laguerreW1 α) (laguerreW0Deriv α x + laguerreW1 α x) x := by
  have hR : HasDerivAt (laguerreTail α) (laguerreTail α x - laguerreW0 α x) x := by
    refine (((hasDerivAt_exp x).div_const _).mul (((hasDerivAt_upperIncompleteGamma (α + 1)
      (by linarith)).comp x ((hasDerivAt_id' x).const_mul 2)).div_const _)).congr_deriv ?_
    have hpow : (2 * x) ^ α * 2 = (2 : ℝ) ^ (α + 1) * x ^ α := by
      rw [mul_rpow (by positivity) hx.le, rpow_add (by positivity), rpow_one]; ring
    have hexp : exp x * exp (-(2 * x)) = exp (-x) := by rw [← exp_add]; congr 1; ring
    dsimp [laguerreTail]; simp only [add_sub_cancel_right, mul_one, laguerreW0_apply, hx.le,
      ↓reduceIte]; rw [add_comm, show exp x / (2 : ℝ) ^ (α + 1) * (-((2 * x) ^ α * exp (-(2 * x)))
        * 2 / Gamma (α + 1)) = -(exp x * exp (-(2 * x)) * ((2 * x) ^ α * 2)) / ((2 : ℝ) ^ (α + 1) *
      Gamma (α + 1)) by ring, hexp, hpow]; field_simp [(rpow_pos_of_pos two_pos (α + 1)).ne']; ring
  exact (((hasDerivAt_laguerreW0_pos α hx).sub hR).congr_deriv (by
    dsimp [laguerreTail]; simp only [laguerreW1_apply, hx.le, ↓reduceIte]; ring))
    |>.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun _ (hy : 0 < _) ↦ by
      simp [laguerreW1_apply, laguerreTail, hy.le])
private lemma laguerreTail_prop {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * laguerreTail α x) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * laguerreTail α x) atTop (𝓝 0) := by
  refine pow_exp_bd_Ioi (C := (2 : ℝ) ^ (α + 1)) (c := 1 / 2) (by norm_num)
    ((continuous_exp.div_const _).mul (((continuous_upperIncompleteGamma (by linarith)).comp
      (continuous_const.mul continuous_id)).div_const _)).continuousOn (fun x (hx : 0 < x) ↦ ?_) n
  have hG : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ α * exp (-(1 / 2 * t))) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (s := α + 1) (by linarith) (by norm_num) le_rfl
  have hmono := (integral_Ioi_rpow_mul_exp_neg_mul (α + 1) two_pos hx.le).symm.trans_le
    (((setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by linarith) two_pos
      hx.le) ((hint0.mono_set (Ioi_subset_Ioi hx.le)).const_mul (exp (-(3 / 2 * x))))
      measurableSet_Ioi fun t ht ↦ by
        simp only [add_sub_cancel_right]
        have hexp_le : rexp (-(2 * t)) ≤ rexp (-(3 / 2 * x) + -(1 / 2 * t)) :=
          exp_le_exp.mpr (by linarith [mem_Ioi.mp ht])
        refine (mul_le_mul_of_nonneg_left hexp_le (rpow_nonneg (hx.trans ht).le _)).trans_eq ?_
        rw [exp_add]; ring)
      |>.trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint0 (Eventually.mono (ae_restrict_mem measurableSet_Ioi)
        fun _ (ht : 0 < _) ↦ mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
        (ae_subset.mpr (by simp [sdiff_eq_empty.mpr (Ioi_subset_Ioi hx.le)]))) (exp_pos _).le))
  have hval := integral_Ioi_zero_rpow_mul_exp_neg_mul (s := α + 1) (c := 1 / 2) (by linarith)
    (by norm_num); simp only [add_sub_cancel_right] at hval; rw [hval] at hmono
  dsimp [laguerreTail]; rw [abs_of_nonneg (mul_nonneg (div_nonneg (exp_pos _).le
    (rpow_pos_of_pos two_pos _).le) (div_nonneg (upperIncompleteGamma_nonneg _ _) hG.le))]
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (exp_pos x).le)
    hG.le).trans_eq' (by rw [rpow_neg two_pos.le]; ring)).trans_eq (by
    rw [show (1 / 2 : ℝ) ^ (-(α + 1)) = (2 : ℝ) ^ (α + 1) by
      rw [one_div, inv_rpow two_pos.le, ← rpow_neg two_pos.le, neg_neg], ← mul_assoc, ← exp_add,
      show x + -(3 / 2 * x) = -(1 / 2 * x) by ring]; field_simp [hG.ne'])
/-- Moment integrability of `laguerreW0 α` on `(0, ∞)` for `0 ≤ α`. -/
theorem integrableOn_Ioi_pow_mul_laguerreW0 {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * laguerreW0 α x) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) + α + 1)
    (by positivity) one_pos le_rfl).div_const _) (fun x (hx : 0 < x) ↦ by
      simp only [laguerreW0_apply, hx.le, ↓reduceIte, add_sub_cancel_right]
      rw [rpow_add hx, rpow_natCast, one_mul]; ring) measurableSet_Ioi
/-- Moment integrability of `laguerreW0 α` on `ℝ` for `0 ≤ α`. -/
theorem integrable_pow_mul_laguerreW0 {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * laguerreW0 α x) :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨integrableOn_Iic_of_neg ((integrableOn_zero (μ := volume) (s := Ioi 0)).congr_fun
      (fun _ (hx : 0 < _) ↦ by
        simp [laguerreW0_apply, not_le.mpr (neg_lt_zero.mpr hx)]) measurableSet_Ioi),
      integrableOn_Ioi_pow_mul_laguerreW0 hα n⟩)
/-- Moment integrability of `laguerreW1 α` on `ℝ` for `0 ≤ α`. -/
theorem integrable_pow_mul_laguerreW1 {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * laguerreW1 α x) :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨integrableOn_Iic_of_neg (IntegrableOn.congr_fun ((pow_exp_Ioi n one_pos).1.const_mul
      (-(1 / (2 : ℝ) ^ (α + 1)) * (-1) ^ n)) (fun _ (hx : 0 < _) ↦ by
        simp only [laguerreW1_apply, not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, one_mul]
        rw [mul_assoc _ ((-1) ^ n), ← mul_assoc ((-1) ^ n), ← mul_pow]; ring) measurableSet_Ioi),
      IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_laguerreW0 hα n).sub
        (laguerreTail_prop hα n).1) (fun _ (hx : 0 < _) ↦ by
          dsimp only [Pi.sub_apply, laguerreTail]; simp [laguerreW1_apply, hx.le]; ring)
        measurableSet_Ioi⟩)
/-- Moment integrability of `laguerreIoiW1 α` on `(0, ∞)` for `0 ≤ α`. -/
theorem integrableOn_Ioi_pow_mul_laguerreIoiW1 {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * laguerreIoiW1 α x) (Ioi 0) :=
  (integrable_pow_mul_laguerreW1 hα n).integrableOn.congr_fun
    (fun _ (hx : 0 < _) ↦ by simp [laguerreIoiW1_apply, hx.le]) measurableSet_Ioi
private lemma tendsto_pow_mul_laguerreW0 (α : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * laguerreW0 α x) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * laguerreW0 α x) atTop (𝓝 0) :=
  ⟨tendsto_const_nhds.congr' (Eventually.mono (eventually_lt_atBot 0) fun _ hx ↦ by
    simp [laguerreW0_apply, not_le.mpr hx]),
      (by simpa [zero_div] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((n : ℝ) + α) 1 one_pos).div_const (Gamma (α + 1)) : Tendsto (fun x : ℝ ↦ x ^ ((n : ℝ) + α) *
        exp (-(1 * x)) / Gamma (α + 1)) atTop (𝓝 0)).congr' (Eventually.mono (eventually_gt_atTop 0)
      fun x (hx : 0 < x) ↦ by simp only [laguerreW0_apply, hx.le, ↓reduceIte]; rw [rpow_add hx,
        rpow_natCast, one_mul]; ring)⟩
private lemma tendsto_pow_mul_laguerreW1 {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * laguerreW1 α x) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * laguerreW1 α x) atTop (𝓝 0) :=
  ⟨(by simpa [mul_zero] using ((pow_exp_Ioi n one_pos).2.comp
      tendsto_neg_atBot_atTop).const_mul (-(1 / (2 : ℝ) ^ (α + 1)) * (-1 : ℝ) ^ n) :
      Tendsto (fun x : ℝ ↦ -(1 / (2 : ℝ) ^ (α + 1)) * (-1 : ℝ) ^ n * ((-x) ^ n * exp (-(1 * -x))))
        atBot (𝓝 0)).congr' (Eventually.mono (eventually_lt_atBot 0) fun _ hx ↦ by
      simp only [one_mul, neg_neg, laguerreW1_apply, not_le.mpr hx, ↓reduceIte]; rw [mul_assoc _
        ((-1 : ℝ) ^ n), ← mul_assoc ((-1 : ℝ) ^ n), ← mul_pow, neg_one_mul, neg_neg]; ring),
    (by simpa [sub_zero] using (tendsto_pow_mul_laguerreW0 α n).2.sub (laguerreTail_prop hα n).2 :
      Tendsto (fun x : ℝ ↦ x ^ n * laguerreW0 α x - x ^ n * laguerreTail α x) atTop (𝓝 0)).congr'
      (Eventually.mono (eventually_ge_atTop 0) fun _ hx ↦ by
        dsimp only [laguerreTail]; simp only [laguerreW1_apply, hx, ↓reduceIte]; ring)⟩
private lemma tendsto_sigma_laguerreW0_nhdsGT {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun x ↦ (sigmaPoly 1 0 (α + 1) (α + 1)).eval x * laguerreW0 α x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_eq (g := fun x : ℝ ↦ -(x ^ (α + 1) * exp (-x)) / Gamma (α + 1))
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (continuous_exp.comp continuous_neg)).neg.div_const _)
    (by simp [zero_rpow (by linarith : α + 1 ≠ 0)]) (Eventually.mono self_mem_nhdsWithin
      fun x (hx : 0 < x) ↦ by simp only [sigmaPoly_def, deltaSeq_one, eval_sub, eval_mul, eval_C,
        eval_X, laguerreW0_apply, hx.le, ↓reduceIte]; rw [rpow_add hx, rpow_one]; ring)
private lemma tendsto_rel_laguerre_nhdsGT {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun x : ℝ ↦ deltaSeq (1 : ℝ) 0 0 * laguerreW1 α x - laguerreW0 α x)
      (𝓝[>] 0) (𝓝 (-(1 / (2 : ℝ) ^ (α + 1)))) :=
  tendsto_nhdsWithin_eq (g := fun x ↦ -laguerreTail α x) ((continuous_exp.div_const _).mul
    (((continuous_upperIncompleteGamma (by linarith)).comp
      (continuous_const.mul continuous_id)).div_const _)).neg
    (by unfold laguerreTail; simp [upperIncompleteGamma_zero_right (by linarith : 0 < α + 1),
      div_self (Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'])
    (Eventually.mono self_mem_nhdsWithin fun _ (hx : 0 < _) ↦ by
      dsimp only [laguerreTail]; simp [deltaSeq_zero, laguerreW1_apply, hx.le])
/-- Normalization of `laguerreW0 α` on `(0, ∞)`. -/
theorem integral_Ioi_laguerreW0 {α : ℝ} (hα : 0 ≤ α) : ∫ x in Ioi (0 : ℝ), laguerreW0 α x = 1 := by
  rw [show ∫ x in Ioi (0 : ℝ), laguerreW0 α x =
      (∫ x in Ioi (0 : ℝ), x ^ ((α + 1) - 1) * exp (-(1 * x))) / Gamma (α + 1) by
    rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ioi fun _ (hx : 0 < _) ↦ by
      simp [laguerreW0_apply, hx.le], integral_Ioi_zero_rpow_mul_exp_neg_mul (by linarith) one_pos,
    one_rpow, one_mul, div_self (Gamma_pos_of_pos (by linarith)).ne']
/-- Normalization of `laguerreW0 α` on `ℝ`. -/
theorem integral_laguerreW0 {α : ℝ} (hα : 0 ≤ α) : ∫ x : ℝ, laguerreW0 α x = 1 := by
  have hint : Integrable (laguerreW0 α) := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_laguerreW0 hα 0
  rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)), setIntegral_union
    (Iio_disjoint_Ici le_rfl) measurableSet_Ici hint.integrableOn hint.integrableOn,
    setIntegral_eq_zero_of_forall_eq_zero fun _ (hx : _ < 0) ↦ by
      simp [laguerreW0_apply, not_le.mpr hx],
    zero_add, integral_Ici_eq_integral_Ioi, integral_Ioi_laguerreW0 hα]
/-- **Source erratum**: half-line `laguerreW1 α` with Dirac mass fails the relation on `X`. -/
theorem laguerre_Ioi_dirac_relation_erratum {α : ℝ} (hα : 0 ≤ α) :
    let u₀ := weightFunctional (Ioi 0) (laguerreW0 α) (integrableOn_Ioi_pow_mul_laguerreW0 hα)
    let u₁ := diracIntegralFunctional (Ioi 0) (laguerreW1 α)
      (fun n ↦ (integrable_pow_mul_laguerreW1 hα n).integrableOn) (-(2 : ℝ) ^ (-(α + 1)))
    (deltaSeq (1 : ℝ) 0 0 • distributionalDeriv u₁ - u₁) X - (distributionalDeriv u₀) X =
        1 / (2 : ℝ) ^ (α + 1) ∧
      deltaSeq (1 : ℝ) 0 0 • distributionalDeriv u₁ - u₁ ≠ distributionalDeriv u₀ := by
  intro u₀ u₁; have hm := integral_Ioi_moments_of_rel (w₀ := laguerreW0 α) (w₁ := laguerreW1 α)
    (δ := 1) (L := -(1 / (2 : ℝ) ^ (α + 1))) (fun x hx ↦ by
      simpa only [one_mul, add_sub_cancel_left] using
        ((hasDerivAt_laguerreW1_pos α hx).const_mul 1).fun_sub (hasDerivAt_laguerreW0_pos α hx))
    (by simpa only [pow_zero, one_mul] using integrableOn_Ioi_pow_mul_laguerreW0 hα 0)
    (by simpa only [pow_zero, one_mul] using (integrable_pow_mul_laguerreW1 hα 0).integrableOn)
    (by simpa only [pow_one] using (integrable_pow_mul_laguerreW1 hα 1).integrableOn)
    (by simpa [deltaSeq_zero] using tendsto_rel_laguerre_nhdsGT hα)
    (fun n _ ↦ (tendsto_pow_mul_laguerreW0 α n).2) (fun n _ ↦ (tendsto_pow_mul_laguerreW1 hα n).2)
  rw [neg_neg, integral_Ioi_laguerreW0 hα, one_mul, ← sub_eq_add_neg] at hm
  have hu₀ : u₀ 1 = 1 := by
    simp only [u₀, weightFunctional_apply, eval_one, one_mul, integral_Ioi_laguerreW0 hα]
  have hdisc : (deltaSeq (1 : ℝ) 0 0 • distributionalDeriv u₁ - u₁) X -
      (distributionalDeriv u₀) X = 1 / (2 : ℝ) ^ (α + 1) := by
    rw [system3_relation_eval, distributionalDeriv_apply, derivative_X, hu₀, deltaSeq_zero,
      zero_add, ← smul_eq_C_mul, one_smul, map_add]; simp only [u₁, diracIntegralFunctional_apply,
      eval_one, one_mul, mul_one, hm.1, rpow_neg two_pos.le, eval_X, mul_zero, add_zero, hm.2]; ring
  exact ⟨hdisc, fun h ↦ (one_div_pos.mpr (rpow_pos_of_pos two_pos (α + 1))).ne'
    (hdisc.symm.trans (sub_eq_zero.mpr (congrArg (· X) h)))⟩
/-- **Source erratum**: at `α = 0`, `∫ t in 0..x, (-exp (-t)) * exp (-t)` differs by `1`. -/
theorem laguerre_ibp_erratum_zero {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, -exp (-t) * exp (-t)) = (1 / 2 : ℝ) * (exp (-2 * x) - 1) ∧
      (∫ t in (0 : ℝ)..x, -exp (-t) * exp (-t)) ≠ laguerreW0 0 x * exp (-x) +
        (1 / (2 : ℝ) ^ ((0 : ℝ) + 1)) *
          (1 - upperIncompleteGamma ((0 : ℝ) + 1) (2 * x) / Gamma ((0 : ℝ) + 1)) := by
  have hval : (∫ t in (0 : ℝ)..x, -exp (-t) * exp (-t)) = (1 / 2 : ℝ) * (exp (-2 * x) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ (1 / 2 : ℝ) * exp (-2 * u))
      (fun t _ ↦ ((((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).const_mul (1 / 2 : ℝ)).congr_deriv
        (by rw [show exp (-2 * t) = exp (-t) * exp (-t) by rw [← exp_add]; congr 1; ring]; ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ -exp (-t) * exp (-t)).intervalIntegrable 0 x)]
    simp; ring
  refine ⟨hval, ?_⟩; rw [hval, zero_add, Gamma_one, div_one, rpow_one,
    show upperIncompleteGamma 1 (2 * x) = exp (-2 * x) by
      simpa [neg_mul] using upperIncompleteGamma_one_left (x := 2 * x) (by linarith),
    laguerreW0_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h, zero_add, rpow_zero, Gamma_one,
    div_one, one_mul, show exp (-x) * exp (-x) = exp (-2 * x) by rw [← exp_add]; congr 1; ring]
  linarith
/-- **Repaired distributional representation (Laguerre-type on `ℝ`)**. -/
theorem laguerre_system3 {α : ℝ} (hα : 0 ≤ α) :
    let u₀ := weightFunctional univ (laguerreW0 α)
      fun n ↦ (integrable_pow_mul_laguerreW0 hα n).integrableOn
    let u₁ := weightFunctional univ (laguerreW1 α)
      fun n ↦ (integrable_pow_mul_laguerreW1 hα n).integrableOn
    (leftMulFunctional (sigmaPoly 1 0 (α + 1) (α + 1)) (distributionalDeriv u₀) +
        leftMulFunctional (tauPoly 1 0 (α + 1)) u₀ = 0) ∧
      deltaSeq (1 : ℝ) 0 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ :=
  system3_of_split_zero_univ (Lσ := 0) (Lrel := -(1 / (2 : ℝ) ^ (α + 1)))
    (fun x hx ↦ ((hasDerivAt_const x (0 : ℝ)).congr_deriv (by
      simp [laguerreW0Deriv, not_lt.mpr hx.le])).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hx) fun _ (hy : _ < 0) ↦ by
        simp [laguerreW0_apply, not_le.mpr hy]))
    (fun _ hx ↦ hasDerivAt_laguerreW0_pos α hx) (fun x hx ↦
      (((hasDerivAt_exp x).const_mul (-(1 / (2 : ℝ) ^ (α + 1)))).congr_deriv (by
        simp [laguerreW0Deriv, laguerreW1_apply, not_lt.mpr hx.le,
          not_le.mpr hx])).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hx) fun _ (hy : _ < 0) ↦ by
          simp [laguerreW1_apply, not_le.mpr hy]))
    (fun _ hx ↦ hasDerivAt_laguerreW1_pos α hx)
    (integrable_pow_mul_laguerreW0 hα) (integrable_pow_mul_laguerreW1 hα)
    (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun _ (hx : _ < 0) ↦ by
      simp [laguerreW0_apply, not_le.mpr hx])) (tendsto_sigma_laguerreW0_nhdsGT hα)
    (tendsto_nhdsWithin_eq (continuous_exp.const_mul (-(1 / (2 : ℝ) ^ (α + 1)))) (by simp)
      (Eventually.mono self_mem_nhdsWithin fun _ (hx : _ < 0) ↦ by
        simp [laguerreW0_apply, laguerreW1_apply, not_le.mpr hx]))
    (tendsto_rel_laguerre_nhdsGT hα) (fun n ↦ (tendsto_pow_mul_laguerreW0 α n).1)
    (fun n ↦ (tendsto_pow_mul_laguerreW0 α n).2) (fun n ↦ (tendsto_pow_mul_laguerreW1 hα n).1)
    (fun n ↦ (tendsto_pow_mul_laguerreW1 hα n).2)
    (fun _ (hx : _ < 0) ↦ by simp [laguerreW0Deriv, laguerreW0_apply, not_lt.mpr hx.le,
      not_le.mpr hx])
    (fun x hx ↦ by simpa [sigmaPoly_def, tauPoly_def, deltaSeq_one] using laguerreW0_ode_pos α hx)
    (fun _ (hx : _ < 0) ↦ by simp [deltaSeq_zero, laguerreW0Deriv, not_lt.mpr hx.le])
    (fun _ _ ↦ by simp [deltaSeq_zero])
/-- **Dual sequence identification (Laguerre-type on `ℝ`)**. -/
theorem laguerre_eq_dualSeq {α : ℝ} (hα : 0 ≤ α) :
    let u₀ := weightFunctional univ (laguerreW0 α)
      fun n ↦ (integrable_pow_mul_laguerreW0 hα n).integrableOn
    let u₁ := weightFunctional univ (laguerreW1 α)
      fun n ↦ (integrable_pow_mul_laguerreW1 hα n).integrableOn
    u₀ = dualSeq 1 0 (α + 1) (α + 1) (2 * (α + 1)) 0 ∧
      u₁ = dualSeq 1 0 (α + 1) (α + 1) (2 * (α + 1)) 1 :=
  eq_dualSeq_of_system3 (by linarith) (by simp [etaParam_def]) (by
    rw [weightFunctional_apply, setIntegral_univ]; simpa using integral_laguerreW0 hα)
    (laguerre_system3 hα).1 (laguerre_system3 hα).2
/-- **2-Orthogonality for Laguerre-type weights on `ℝ`**. -/
theorem laguerre_isDOrthogonal {α : ℝ} (hα : 0 ≤ α) :
    let u₀ := weightFunctional univ (laguerreW0 α)
      fun n ↦ (integrable_pow_mul_laguerreW0 hα n).integrableOn
    let u₁ := weightFunctional univ (laguerreW1 α)
      fun n ↦ (integrable_pow_mul_laguerreW1 hα n).integrableOn
    IsDOrthogonal 2 (polySeq (1 : ℝ) 0 (α + 1) (α + 1) (2 * (α + 1))) ![u₀, u₁] :=
  isDOrthogonal_of_eq_dualSeq (laguerre_eq_dualSeq hα).1 (laguerre_eq_dualSeq hα).2 fun k hk ↦ by
    simpa using gammaCoeff_ne_zero_of_eta_zero (r := (1 : ℝ)) (s := 0) (α₁ := α + 1)
      one_ne_zero (by norm_num) (fun _ ↦ by positivity) k hk
/-- Normalized Gaussian (Hermite) weight `w₀(x) = (√π)⁻¹ * exp (-x ^ 2)` on `ℝ`. -/
def hermiteW0 (x : ℝ) : ℝ := (sqrt Real.pi)⁻¹ * exp (-x ^ 2)
/-- Pointwise evaluation of `hermiteW0`. -/
theorem hermiteW0_apply (x : ℝ) : hermiteW0 x = (sqrt Real.pi)⁻¹ * exp (-x ^ 2) := by rfl
/-- Half-line companion Hermite weight supported on `[0, ∞)`. -/
def hermiteIoiW1 (μ x : ℝ) : ℝ := if 0 ≤ x then μ * hermiteW0 x + (1 / 2) * μ ^ 2 *
    exp (μ ^ 2 / 4) * (Real.erf (x + μ / 2) - Real.erf (μ / 2)) * exp (μ * x) else 0
/-- Pointwise evaluation of `hermiteIoiW1`. -/
theorem hermiteIoiW1_apply (μ x : ℝ) : hermiteIoiW1 μ x = if 0 ≤ x then μ * hermiteW0 x +
    (1 / 2) * μ ^ 2 * exp (μ ^ 2 / 4) * (Real.erf (x + μ / 2) - Real.erf (μ / 2)) * exp (μ * x)
  else 0 := by rfl
/-- Repaired smooth full-line companion Hermite weight `w₁(x)` on `ℝ`. -/
def hermiteUnivW1 (μ x : ℝ) : ℝ := μ * hermiteW0 x + (1 / 2) * μ ^ 2 * exp (μ ^ 2 / 4) *
    (1 + Real.erf (x + μ / 2)) * exp (μ * x)
/-- Pointwise evaluation of `hermiteUnivW1`. -/
theorem hermiteUnivW1_apply (μ x : ℝ) : hermiteUnivW1 μ x = μ * hermiteW0 x + (1 / 2) *
    μ ^ 2 * exp (μ ^ 2 / 4) * (1 + Real.erf (x + μ / 2)) * exp (μ * x) := by rfl
private def hermiteTail (μ x : ℝ) : ℝ :=
  (1 / 2) * μ ^ 2 * exp (μ ^ 2 / 4) * (1 + Real.erf (x + μ / 2)) * exp (μ * x)
private lemma deltaSeq_hermite_zero {μ : ℝ} (hμ : μ ≠ 0) :
    deltaSeq ((2 * μ)⁻¹) ((2 * μ)⁻¹) 0 = μ⁻¹ := by simp only [deltaSeq_zero]; field_simp [hμ]; ring
private lemma hasDerivAt_hermiteW0 (x : ℝ) : HasDerivAt hermiteW0 (-2 * x * hermiteW0 x) x :=
  ((((hasDerivAt_pow 2 x).fun_neg).exp).const_mul (sqrt Real.pi)⁻¹).congr_deriv
    (by simp only [hermiteW0_apply]; ring)
private lemma hasDerivAt_hermiteUnivW1 (μ x : ℝ) :
    HasDerivAt (hermiteUnivW1 μ) (μ * (-2 * x * hermiteW0 x) + μ * hermiteUnivW1 μ x) x := by
  have herf : HasDerivAt (fun t ↦ 1 + Real.erf (t + μ / 2))
      (2 / sqrt Real.pi * exp (-(x + μ / 2) ^ 2)) x := by
    simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_erf (x + μ / 2)).comp x
      ((hasDerivAt_id' x).add_const _)).const_add 1
  have hT : HasDerivAt (hermiteTail μ) (μ ^ 2 * hermiteW0 x + μ * hermiteTail μ x) x := by
    refine (((herf.fun_mul (by simpa using ((hasDerivAt_id' x).const_mul μ).exp)).const_mul
      ((1 / 2) * μ ^ 2 * exp (μ ^ 2 / 4))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp [hermiteTail]; ring)
    have hexp : exp (μ ^ 2 / 4) * exp (-(x + μ / 2) ^ 2) * exp (μ * x) = exp (-x ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    dsimp [hermiteTail]; rw [hermiteW0_apply, ← hexp]; ring
  exact (((hasDerivAt_hermiteW0 x).const_mul μ).fun_add hT).congr_deriv
    (by dsimp [hermiteUnivW1, hermiteTail]; ring)
/-- Moment integrability of `hermiteW0` on `ℝ`. -/
theorem integrable_pow_mul_hermiteW0 (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * hermiteW0 x) :=
  ((pow_exp_sq_prop n).1.const_mul (sqrt Real.pi)⁻¹).congr
    (ae_of_all _ fun _ ↦ by simp only [hermiteW0_apply]; ring)
private lemma tendsto_pow_mul_hermiteW0 (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * hermiteW0 x) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * hermiteW0 x) atTop (𝓝 0) :=
  ⟨(by simpa [mul_zero] using (pow_exp_sq_prop n).2.1.const_mul (sqrt Real.pi)⁻¹ :
      Tendsto (fun x ↦ (sqrt Real.pi)⁻¹ * (x ^ n * exp (-x ^ 2))) atBot (𝓝 0)).congr fun _ ↦ by
      simp only [hermiteW0_apply]; ring,
   (by simpa [mul_zero] using (pow_exp_sq_prop n).2.2.const_mul (sqrt Real.pi)⁻¹ :
      Tendsto (fun x ↦ (sqrt Real.pi)⁻¹ * (x ^ n * exp (-x ^ 2))) atTop (𝓝 0)).congr fun _ ↦ by
      simp only [hermiteW0_apply]; ring⟩
private lemma hermiteTail_neg_bound {μ x : ℝ} (hx : x ≤ -(μ / 2) - 1) :
    0 ≤ hermiteTail μ x ∧
      hermiteTail μ x ≤ (1 / 2) * μ ^ 2 * (sqrt Real.pi)⁻¹ * exp (-x ^ 2) := by
  let u : ℝ := -(x + μ / 2); have hu : 1 ≤ u := by dsimp [u]; linarith
  have hlt := Real.erfc_lt_erfcAsympSum_odd 0 (by linarith : 0 < u)
  simp only [mul_zero, zero_add, Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    Real.erfcAsympCoeff_zero, div_one, mul_one] at hlt
  have hle : Real.erfc u ≤ (sqrt Real.pi)⁻¹ * exp (-u ^ 2) :=
    hlt.le.trans ((div_le_div_of_nonneg_left (exp_pos _).le (sqrt_pos.mpr pi_pos)
      (by simpa using mul_le_mul_of_nonneg_left hu (sqrt_pos.mpr pi_pos).le)).trans_eq
      (div_eq_inv_mul _ _))
  have hexp : exp (μ ^ 2 / 4) * exp (-u ^ 2) * exp (μ * x) = exp (-x ^ 2) := by
    rw [← exp_add, ← exp_add]; congr 1; dsimp [u]; ring
  have herfc : 1 + Real.erf (x + μ / 2) = Real.erfc u := by
    rw [Real.erfc_def, show u = -(x + μ / 2) from rfl, Real.erf_neg]; ring
  dsimp [hermiteTail]; rw [herfc]; exact ⟨by positivity [Real.erfc_pos u],
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (exp_pos _).le).trans_eq (by rw [← hexp]; ring)⟩
private lemma hermiteUnivW1_prop {μ : ℝ} (hμ : μ < 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * hermiteUnivW1 μ x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * hermiteUnivW1 μ x) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * hermiteUnivW1 μ x) atTop (𝓝 0) := by
  have hcont : Continuous (hermiteTail μ) := by unfold hermiteTail; fun_prop
  have hIoi := pow_exp_bd_Ioi (g := hermiteTail μ) (C := μ ^ 2 * exp (μ ^ 2 / 4)) (c := -μ)
    (by linarith) hcont.continuousOn (fun x _ ↦ by
      have hb := abs_lt.mp (Real.abs_erf_lt_one (x + μ / 2)); dsimp [hermiteTail]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |1 + Real.erf (x + μ / 2)| ≤ 2) (by positivity))
        (exp_pos _).le).trans_eq (by rw [neg_mul, neg_neg]; ring)) n
  let C : ℝ := (1 / 2) * μ ^ 2 * (sqrt Real.pi)⁻¹; let a : ℝ := min (-(μ / 2) - 1) 0
  have hbot : ∀ x ≤ -(μ / 2) - 1, ‖x ^ n * hermiteTail μ x‖ ≤ C * ‖x ^ n * exp (-x ^ 2)‖ :=
    fun x hx ↦ by rw [norm_eq_abs, abs_mul, abs_of_nonneg (hermiteTail_neg_bound hx).1,
      norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]; exact (mul_le_mul_of_nonneg_left
        (hermiteTail_neg_bound hx).2 (abs_nonneg _)).trans_eq (by dsimp [C]; ring)
  have hleft : IntegrableOn (fun x : ℝ ↦ x ^ n * hermiteTail μ x) (Iic 0) :=
    (IntegrableOn.union (((pow_exp_sq_prop n).1.norm.const_mul C).integrableOn.mono'
      (((continuous_pow n).fun_mul hcont).continuousOn.aestronglyMeasurable measurableSet_Iic)
      (Eventually.mono (ae_restrict_mem measurableSet_Iic) fun x (hx : x ≤ a) ↦
        hbot x (hx.trans (min_le_left _ _))))
      (((continuous_pow n).fun_mul hcont).continuousOn.integrableOn_Icc)).mono_set
      fun x (hx : x ≤ 0) ↦ (le_or_gt x a).elim Or.inl fun hlt ↦ Or.inr ⟨hlt.le, hx⟩
  exact ⟨(((integrable_pow_mul_hermiteW0 n).const_mul μ).add (integrableOn_univ.mp
      ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr ⟨hleft, hIoi.1⟩))).congr
      (ae_of_all _ fun _ ↦ by dsimp [hermiteUnivW1, hermiteTail]; ring),
    by simpa [hermiteUnivW1_apply, hermiteTail, mul_left_comm, mul_add] using
      ((tendsto_pow_mul_hermiteW0 n).1.const_mul μ).add (squeeze_zero_norm'
        (Eventually.mono (eventually_le_atBot (-(μ / 2) - 1)) hbot)
        (by simpa using (pow_exp_sq_prop n).2.1.norm.const_mul C)),
    by simpa [hermiteUnivW1_apply, hermiteTail, mul_left_comm, mul_add] using
      ((tendsto_pow_mul_hermiteW0 n).2.const_mul μ).add hIoi.2⟩
/-- Moment integrability of `hermiteUnivW1 μ` on `ℝ` for `μ < 0`. -/
theorem integrable_pow_mul_hermiteUnivW1 {μ : ℝ} (hμ : μ < 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * hermiteUnivW1 μ x) := (hermiteUnivW1_prop hμ n).1
/-- Moment integrability of `hermiteIoiW1 μ` on `(0, ∞)` for `μ < 0`. -/
theorem integrableOn_Ioi_pow_mul_hermiteIoiW1 {μ : ℝ} (hμ : μ < 0) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * hermiteIoiW1 μ x) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrable_pow_mul_hermiteUnivW1 hμ n).integrableOn.sub
    ((pow_exp_Ioi n (by linarith : 0 < -μ)).1.const_mul
      (2⁻¹ * μ ^ 2 * exp (μ ^ 2 / 4) * (1 + Real.erf (μ / 2)))))
    (fun _ (hx : 0 < _) ↦ by dsimp only [Pi.sub_apply]; simp only [hermiteIoiW1_apply,
      hermiteUnivW1_apply, hx.le, ↓reduceIte]; rw [neg_mul, neg_neg]; ring) measurableSet_Ioi
/-- Normalization of `hermiteW0` on `ℝ`: `∫ x, hermiteW0 x = 1`. -/
theorem integral_hermiteW0 : ∫ x : ℝ, hermiteW0 x = 1 := by
  have hg := integral_gaussian 1; simp only [neg_one_mul, div_one] at hg
  simp_rw [hermiteW0_apply, integral_const_mul, hg, inv_mul_cancel₀ (sqrt_ne_zero'.mpr pi_pos)]
/-- Half-line mass of `hermiteW0`: `∫ x in Ioi 0, hermiteW0 x = 1 / 2`. -/
theorem integral_Ioi_hermiteW0 : ∫ x in Ioi (0 : ℝ), hermiteW0 x = 1 / 2 := by
  have hg := integral_gaussian_Ioi 1; simp only [neg_one_mul, div_one] at hg
  simp_rw [hermiteW0_apply, integral_const_mul, hg, ← mul_div_assoc,
    inv_mul_cancel₀ (sqrt_ne_zero'.mpr pi_pos)]
/-- **Source erratum**: half-line `hermiteIoiW1 μ` paired with `hermiteW0` fails on `X`. -/
theorem hermite_Ioi_relation_erratum {μ : ℝ} (hμ : μ < 0) :
    let u₀ := weightFunctional univ hermiteW0 fun n ↦ (integrable_pow_mul_hermiteW0 n).integrableOn
    let u₁ := weightFunctional (Ioi 0) (hermiteIoiW1 μ) (integrableOn_Ioi_pow_mul_hermiteIoiW1 hμ)
    (distributionalDeriv u₀) X = -1 ∧
      (deltaSeq ((2 * μ)⁻¹) ((2 * μ)⁻¹) 0 • distributionalDeriv u₁ - u₁) X = -(1 / 2 : ℝ) ∧
      deltaSeq ((2 * μ)⁻¹) ((2 * μ)⁻¹) 0 • distributionalDeriv u₁ - u₁ ≠
        distributionalDeriv u₀ := by
  intro u₀ u₁; let c : ℝ := 2⁻¹ * μ ^ 2 * exp (μ ^ 2 / 4) * (1 + Real.erf (μ / 2))
  have hm := integral_Ioi_moments_of_rel (w₀ := hermiteW0) (w₁ := hermiteIoiW1 μ) (δ := μ⁻¹)
    (L := 0) (fun x hx ↦ (((((hasDerivAt_hermiteUnivW1 μ x).fun_sub
      (((hasDerivAt_id' x).const_mul μ).exp.const_mul c)).const_mul μ⁻¹).fun_sub
      (hasDerivAt_hermiteW0 x)).congr_deriv (by simp only [hermiteIoiW1_apply,
        hermiteUnivW1_apply, hx.le, ↓reduceIte, c]; field_simp [hμ.ne]; ring)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hx) fun _ (hy : 0 < _) ↦ by
        simp only [hermiteIoiW1_apply, hermiteUnivW1_apply, hy.le, ↓reduceIte, c]; ring))
    (by simpa only [pow_zero, one_mul] using (integrable_pow_mul_hermiteW0 0).integrableOn)
    (by simpa only [pow_zero, one_mul] using integrableOn_Ioi_pow_mul_hermiteIoiW1 hμ 0)
    (by simpa only [pow_one] using integrableOn_Ioi_pow_mul_hermiteIoiW1 hμ 1)
    (tendsto_nhdsWithin_eq (by fun_prop : Continuous fun x : ℝ ↦ μ⁻¹ * (2⁻¹ * μ ^ 2 *
      exp (μ ^ 2 / 4) * (Real.erf (x + μ / 2) - Real.erf (μ / 2)) * exp (μ * x))) (by simp)
      (Eventually.mono self_mem_nhdsWithin fun _ (hx : 0 < _) ↦ by
        simp only [hermiteIoiW1_apply, hx.le, ↓reduceIte]; field_simp [hμ.ne]; ring))
    (fun n _ ↦ (tendsto_pow_mul_hermiteW0 n).2) (fun n _ ↦ by
      have hs := (hermiteUnivW1_prop hμ n).2.2.sub
        (by simpa using (pow_exp_Ioi n (by linarith : 0 < -μ)).2.const_mul c); rw [sub_zero] at hs
      exact hs.congr' (Eventually.mono (eventually_ge_atTop 0) fun _ hx ↦ by
        simp only [hermiteIoiW1_apply, hermiteUnivW1_apply, hx, ↓reduceIte, c]; ring))
  rw [neg_zero, mul_zero, add_zero, integral_Ioi_hermiteW0] at hm
  have hu₀ : (distributionalDeriv u₀) X = -1 := by
    simp only [u₀, distributionalDeriv_apply, derivative_X, weightFunctional_apply,
      setIntegral_univ, eval_one, one_mul, integral_hermiteW0]
  have hu₁ : (deltaSeq ((2 * μ)⁻¹) ((2 * μ)⁻¹) 0 • distributionalDeriv u₁ - u₁) X = -(1 / 2) := by
    rw [system3_relation_eval, deltaSeq_hermite_zero hμ.ne, show C μ⁻¹ * derivative X + X =
      μ⁻¹ • (1 : ℝ[X]) + X by simp [smul_eq_C_mul], map_add, map_smul, smul_eq_mul]
    simp only [u₁, weightFunctional_apply, eval_one, one_mul, eval_X, hm.1, hm.2, mul_zero,
      zero_add]
  exact ⟨hu₀, hu₁, fun h ↦ by linarith [congrArg (· X) h]⟩
/-- **Repaired distributional representation (Hermite-type on `ℝ`)**. -/
theorem hermite_system3 {μ : ℝ} (hμ : μ < 0) :
    let r : ℝ := (2 * μ)⁻¹
    let u₀ := weightFunctional univ hermiteW0 fun n ↦ (integrable_pow_mul_hermiteW0 n).integrableOn
    let u₁ := weightFunctional univ (hermiteUnivW1 μ)
      fun n ↦ (integrable_pow_mul_hermiteUnivW1 hμ n).integrableOn
    (leftMulFunctional (sigmaPoly r r 0 (1 / 2)) (distributionalDeriv u₀) +
        leftMulFunctional (tauPoly r r 0) u₀ = 0) ∧
      deltaSeq r r 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ :=
  system3_of_smooth_univ hasDerivAt_hermiteW0 (hasDerivAt_hermiteUnivW1 μ)
    integrable_pow_mul_hermiteW0 (integrable_pow_mul_hermiteUnivW1 hμ)
    (fun n ↦ (tendsto_pow_mul_hermiteW0 n).1) (fun n ↦ (tendsto_pow_mul_hermiteW0 n).2)
    (fun n ↦ (hermiteUnivW1_prop hμ n).2.1) (fun n ↦ (hermiteUnivW1_prop hμ n).2.2)
    (fun _ ↦ by simp [sigmaPoly_def, tauPoly_def, deltaSeq_one]; ring)
    (fun _ ↦ by rw [deltaSeq_hermite_zero hμ.ne]; field_simp [hμ.ne]; ring)
/-- **Dual sequence identification (Hermite-type on `ℝ`)**. -/
theorem hermite_eq_dualSeq {μ : ℝ} (hμ : μ < 0) :
    let r : ℝ := (2 * μ)⁻¹
    let u₀ := weightFunctional univ hermiteW0 fun n ↦ (integrable_pow_mul_hermiteW0 n).integrableOn
    let u₁ := weightFunctional univ (hermiteUnivW1 μ)
      fun n ↦ (integrable_pow_mul_hermiteUnivW1 hμ n).integrableOn
    u₀ = dualSeq r r 0 (1 / 2) r 0 ∧ u₁ = dualSeq r r 0 (1 / 2) r 1 :=
  eq_dualSeq_of_system3 (inv_ne_zero (by linarith)) (by simp [etaParam_def]; ring)
    (by rw [weightFunctional_apply, setIntegral_univ]; simpa using integral_hermiteW0)
    (hermite_system3 hμ).1 (hermite_system3 hμ).2
/-- **2-Orthogonality for Hermite-type weights on `ℝ`**. -/
theorem hermite_isDOrthogonal {μ : ℝ} (hμ : μ < 0) :
    let r : ℝ := (2 * μ)⁻¹
    let u₀ := weightFunctional univ hermiteW0 fun n ↦ (integrable_pow_mul_hermiteW0 n).integrableOn
    let u₁ := weightFunctional univ (hermiteUnivW1 μ)
      fun n ↦ (integrable_pow_mul_hermiteUnivW1 hμ n).integrableOn
    IsDOrthogonal 2 (polySeq r r 0 (1 / 2) r) ![u₀, u₁] := by
  intro r _ _; have hr : r ≠ 0 := inv_ne_zero (by linarith)
  have hgam := gammaCoeff_ne_zero_of_eta_zero (r := r) (s := r) (α₁ := (1 / 2 : ℝ)) hr
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hr) (fun _ ↦ by norm_num)
  rw [show (2 : ℝ) * r * (1 / 2) = r by ring] at hgam
  exact isDOrthogonal_of_eq_dualSeq (hermite_eq_dualSeq hμ).1 (hermite_eq_dualSeq hμ).2 hgam
/-- Erroneous shifted-parameter Laguerre companion weight with `-` before `γ`. -/
def laguerreVI2W1_bad (ν α x : ℝ) : ℝ := ν * laguerreW0 α x - (ν ^ 2 * exp (ν * x) /
    ((ν + 1) ^ (α + 1) * Gamma (α + 1))) * lowerIncompleteGamma (α + 1) ((ν + 1) * x)
/-- Pointwise evaluation of `laguerreVI2W1_bad`. -/
theorem laguerreVI2W1_bad_apply (ν α x : ℝ) : laguerreVI2W1_bad ν α x =
    ν * laguerreW0 α x - (ν ^ 2 * exp (ν * x) / ((ν + 1) ^ (α + 1) * Gamma (α + 1))) *
      lowerIncompleteGamma (α + 1) ((ν + 1) * x) := by rfl
/-- Repaired shifted-parameter Laguerre companion weight with `+` before `γ`. -/
def laguerreVI2W1 (ν α x : ℝ) : ℝ := ν * laguerreW0 α x + (ν ^ 2 * exp (ν * x) /
    ((ν + 1) ^ (α + 1) * Gamma (α + 1))) * lowerIncompleteGamma (α + 1) ((ν + 1) * x)
/-- Pointwise evaluation of `laguerreVI2W1`. -/
theorem laguerreVI2W1_apply (ν α x : ℝ) : laguerreVI2W1 ν α x = ν * laguerreW0 α x +
    (ν ^ 2 * exp (ν * x) / ((ν + 1) ^ (α + 1) * Gamma (α + 1))) *
      lowerIncompleteGamma (α + 1) ((ν + 1) * x) := by rfl
private def laguerreVI2Tail (ν α x : ℝ) : ℝ := (ν ^ 2 * exp (ν * x) /
    ((ν + 1) ^ (α + 1) * Gamma (α + 1))) * lowerIncompleteGamma (α + 1) ((ν + 1) * x)
private lemma laguerreVI2_rs_props {r s ν : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0)
    (hr_def : r = (ν⁻¹ + 1) / 2) (hs_def : s = (ν⁻¹ - 1) / 2) :
    deltaSeq r s 0 = ν⁻¹ ∧ deltaSeq r s 1 = -1 ∧ r < 0 ∧ r + s = ν⁻¹ ∧ r - s = 1 := by
  have hr : r < 0 := by linarith [show ν⁻¹ + 1 < 0 by nlinarith [mul_inv_cancel₀ hν₀.ne]]
  refine ⟨?_, ?_, hr, ?_, ?_⟩ <;> simp only [deltaSeq_zero, deltaSeq_one, hr_def, hs_def] <;> ring
private lemma hasDerivAt_laguerreVI2Tail {ν α x : ℝ} (hν₁ : -1 < ν) (hα : 0 ≤ α) (hx : 0 < x) :
    HasDerivAt (laguerreVI2Tail ν α) (ν * laguerreVI2Tail ν α x + ν ^ 2 * laguerreW0 α x) x := by
  have hν1 : 0 < ν + 1 := by linarith
  refine ((((((hasDerivAt_id' x).const_mul ν).exp.const_mul (ν ^ 2)).div_const
    ((ν + 1) ^ (α + 1) * Gamma (α + 1))).mul
      ((hasDerivAt_lowerIncompleteGamma (by linarith : 0 < α + 1) (mul_pos hν1 hx)).comp x
        ((hasDerivAt_id' x).const_mul (ν + 1)))).congr_deriv ?_)
  have hexp : exp (ν * x) * exp (-((ν + 1) * x)) = exp (-x) := by rw [← exp_add]; congr 1; ring
  have hpow : ((ν + 1) * x) ^ α * (ν + 1) = (ν + 1) ^ (α + 1) * x ^ α := by
    rw [mul_rpow hν1.le hx.le, rpow_add hν1, rpow_one]; ring
  dsimp [laguerreVI2Tail]; simp only [add_sub_cancel_right, mul_one, laguerreW0_apply, hx.le,
    ↓reduceIte]; rw [show ν ^ 2 * exp (ν * x) / ((ν + 1) ^ (α + 1) * Gamma (α + 1)) *
      (((ν + 1) * x) ^ α * exp (-((ν + 1) * x)) * (ν + 1)) = ν ^ 2 * ((((ν + 1) * x) ^ α *
        (ν + 1) * (exp (ν * x) * exp (-((ν + 1) * x)))) / ((ν + 1) ^ (α + 1) * Gamma (α + 1))) by
      ring, hpow, hexp, mul_assoc ((ν + 1) ^ (α + 1)),
      mul_div_mul_left _ _ (rpow_pos_of_pos hν1 _).ne']; ring
private lemma laguerreVI2Tail_prop {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0) (hα : 0 ≤ α) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * laguerreVI2Tail ν α x) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * laguerreVI2Tail ν α x) atTop (𝓝 0) := by
  have hG : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hnu : 0 < (ν + 1) ^ (α + 1) := rpow_pos_of_pos (by linarith) _
  refine pow_exp_bd_Ioi (C := ν ^ 2 / (ν + 1) ^ (α + 1)) (c := -ν) (by linarith) (by
    unfold laguerreVI2Tail; fun_prop : Continuous (laguerreVI2Tail ν α)).continuousOn
    (fun _ _ ↦ ?_) n; dsimp [laguerreVI2Tail]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (lowerIncompleteGamma_nonneg _ _))]
  exact (mul_le_mul_of_nonneg_left (lowerIncompleteGamma_le_Gamma (by linarith) _)
    (by positivity)).trans_eq (by rw [neg_mul, neg_neg]; field_simp [hnu.ne', hG.ne'])
private lemma tendsto_laguerreVI2Tail_nhdsGT_zero (ν α : ℝ) :
    Tendsto (laguerreVI2Tail ν α) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_eq (by unfold laguerreVI2Tail; fun_prop) (by unfold laguerreVI2Tail; simp)
    (Eventually.of_forall fun _ ↦ rfl)
/-- Moment integrability of `laguerreVI2W1 ν α` on `(0, ∞)`. -/
theorem integrableOn_Ioi_pow_mul_laguerreVI2W1 {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0)
    (hα : 0 ≤ α) (n : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ n * laguerreVI2W1 ν α x) (Ioi 0) :=
  IntegrableOn.congr_fun (((integrableOn_Ioi_pow_mul_laguerreW0 hα n).const_mul ν).add
    (laguerreVI2Tail_prop hν₁ hν₀ hα n).1) (fun _ _ ↦ by
      dsimp only [Pi.add_apply, laguerreVI2W1, laguerreVI2Tail]; ring) measurableSet_Ioi
/-- Moment integrability of `laguerreVI2W1_bad ν α` on `(0, ∞)`. -/
theorem integrableOn_Ioi_pow_mul_laguerreVI2W1_bad {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0)
    (hα : 0 ≤ α) (n : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ n * laguerreVI2W1_bad ν α x) (Ioi 0) :=
  IntegrableOn.congr_fun (((integrableOn_Ioi_pow_mul_laguerreW0 hα n).const_mul ν).sub
    (laguerreVI2Tail_prop hν₁ hν₀ hα n).1) (fun _ _ ↦ by
      dsimp only [Pi.sub_apply, laguerreVI2W1_bad, laguerreVI2Tail]; ring) measurableSet_Ioi
/-- **Source erratum**: `laguerreVI2W1_bad ν α` fails the companion ODE by `-2 * ν ^ 2 * w₀`. -/
theorem laguerreVI2W1_bad_ode_erratum {ν α x : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0) (hα : 0 ≤ α)
    (hx : 0 < x) : deriv (laguerreVI2W1_bad ν α) x - ν * laguerreVI2W1_bad ν α x -
      ν * deriv (laguerreW0 α) x = -2 * ν ^ 2 * laguerreW0 α x ∧
    deriv (laguerreVI2W1_bad ν α) x - ν * laguerreVI2W1_bad ν α x ≠ ν * deriv (laguerreW0 α) x := by
  have hbad : HasDerivAt (laguerreVI2W1_bad ν α)
      (ν * laguerreW0Deriv α x + ν * laguerreVI2W1_bad ν α x - 2 * ν ^ 2 * laguerreW0 α x) x :=
    (((hasDerivAt_laguerreW0_pos α hx).const_mul ν).fun_sub
      (hasDerivAt_laguerreVI2Tail hν₁ hα hx)).congr_deriv
      (by dsimp only [laguerreVI2W1_bad, laguerreVI2Tail]; ring)
  have hdiff : deriv (laguerreVI2W1_bad ν α) x - ν * laguerreVI2W1_bad ν α x -
      ν * deriv (laguerreW0 α) x = -2 * ν ^ 2 * laguerreW0 α x := by
    rw [hbad.deriv, (hasDerivAt_laguerreW0_pos α hx).deriv]; ring
  refine ⟨hdiff, fun h ↦ ?_⟩; rw [sub_eq_zero.mpr h] at hdiff
  have hw0 : 0 < laguerreW0 α x := by
    simp only [laguerreW0_apply, hx.le, ↓reduceIte]
    positivity [Gamma_pos_of_pos (by linarith : 0 < α + 1)]
  nlinarith [sq_pos_of_ne_zero hν₀.ne]
/-- **Source erratum**: `∫ x in Ioi 0, laguerreVI2W1_bad ν α x = 2 * ν ≠ 0`. -/
theorem laguerreVI2W1_bad_integral_erratum {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0) (hα : 0 ≤ α) :
    ∫ x in Ioi (0 : ℝ), laguerreVI2W1_bad ν α x = 2 * ν ∧
      ∫ x in Ioi (0 : ℝ), laguerreVI2W1_bad ν α x ≠ 0 := by
  have hint1 : IntegrableOn (laguerreVI2W1_bad ν α) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_Ioi_pow_mul_laguerreVI2W1_bad hν₁ hν₀ hα 0
  have hint2 : IntegrableOn (fun x : ℝ ↦ 2 * ν * laguerreW0 α x) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_laguerreW0 hα 0).const_mul (2 * ν))
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero (g := fun t ↦ -(ν⁻¹ * laguerreVI2Tail ν α t))
    (g' := fun x ↦ laguerreVI2W1_bad ν α x - 2 * ν * laguerreW0 α x) (fun x hx ↦
      ((((hasDerivAt_laguerreVI2Tail hν₁ hα hx).const_mul ν⁻¹).fun_neg).congr_deriv
        (by dsimp only [laguerreVI2Tail, laguerreVI2W1_bad]; field_simp [hν₀.ne]; ring)))
    (hint1.fun_sub hint2) (by simpa using ((tendsto_laguerreVI2Tail_nhdsGT_zero ν α).const_mul
      ν⁻¹).neg) (by simpa using ((by simpa only [pow_zero, one_mul] using
        (laguerreVI2Tail_prop hν₁ hν₀ hα 0).2 : Tendsto (laguerreVI2Tail ν α) atTop
          (𝓝 0)).const_mul ν⁻¹).neg)
  rw [integral_sub hint1 hint2, integral_const_mul, integral_Ioi_laguerreW0 hα, neg_zero] at hI
  exact ⟨by linarith, by linarith⟩
/-- **Repaired distributional representation (shifted Laguerre on `(0, ∞)`)**. -/
theorem laguerreVI2_system3 {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0) (hα : 0 ≤ α) :
    let r : ℝ := (ν⁻¹ + 1) / 2; let s : ℝ := (ν⁻¹ - 1) / 2
    let u₀ := weightFunctional (Ioi 0) (laguerreW0 α) (integrableOn_Ioi_pow_mul_laguerreW0 hα)
    let u₁ := weightFunctional (Ioi 0) (laguerreVI2W1 ν α)
      (integrableOn_Ioi_pow_mul_laguerreVI2W1 hν₁ hν₀ hα)
    (leftMulFunctional (sigmaPoly r s (α + 1) (α + 1)) (distributionalDeriv u₀) +
        leftMulFunctional (tauPoly r s (α + 1)) u₀ = 0) ∧
      deltaSeq r s 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ := by
  intro r s; obtain ⟨hδ₀, hδ₁, _, _, _⟩ := laguerreVI2_rs_props (r := r) (s := s) hν₁ hν₀ rfl rfl
  have hsig : sigmaPoly r s (α + 1) (α + 1) = sigmaPoly (1 : ℝ) 0 (α + 1) (α + 1) := by
    simp [sigmaPoly_def, hδ₁]
  simpa only [diracIntegralFunctional_zero_right] using system3_of_Ioi_dirac (w₀ := laguerreW0 α)
    (w₁ := laguerreVI2W1 ν α) (w₁' := fun x ↦ ν * laguerreW0Deriv α x + ν * laguerreVI2W1 ν α x)
    (δ₀ := deltaSeq r s 0) (lam₀ := 0) (lam₁ := 0) (Lσ := 0) (Lrel := 0)
    (σ := sigmaPoly r s (α + 1) (α + 1)) (τ := tauPoly r s (α + 1))
    (fun _ hx ↦ hasDerivAt_laguerreW0_pos α hx) (fun _ hx ↦
      (((hasDerivAt_laguerreW0_pos α hx).const_mul ν).fun_add
        (hasDerivAt_laguerreVI2Tail hν₁ hα hx)).congr_deriv
        (by dsimp only [laguerreVI2W1, laguerreVI2Tail]; ring))
    (integrableOn_Ioi_pow_mul_laguerreW0 hα) (integrableOn_Ioi_pow_mul_laguerreVI2W1 hν₁ hν₀ hα)
    (hsig ▸ tendsto_sigma_laguerreW0_nhdsGT hα) ((by simpa using
      (tendsto_laguerreVI2Tail_nhdsGT_zero ν α).const_mul ν⁻¹ : Tendsto (fun x : ℝ ↦ ν⁻¹ *
        laguerreVI2Tail ν α x) (𝓝[>] 0) (𝓝 0)).congr' (Eventually.mono self_mem_nhdsWithin
        fun _ _ ↦ by rw [hδ₀]; dsimp only [laguerreVI2W1, laguerreVI2Tail]; field_simp [hν₀.ne]
                     ring))
    (fun n ↦ (tendsto_pow_mul_laguerreW0 α n).2) (fun n ↦ by
      have h := ((tendsto_pow_mul_laguerreW0 α n).2.const_mul ν).add
        (laguerreVI2Tail_prop hν₁ hν₀ hα n).2; rw [mul_zero, zero_add] at h
      exact h.congr' (Eventually.of_forall fun _ ↦ by
        dsimp only [laguerreVI2W1, laguerreVI2Tail]; ring))
    (fun x hx ↦ by simpa [sigmaPoly_def, tauPoly_def, hδ₁] using laguerreW0_ode_pos α hx)
    (fun _ _ ↦ by rw [hδ₀]; field_simp [hν₀.ne]; ring) (by simp) (by simp) (by simp) (by simp)
/-- **Dual sequence identification (shifted Laguerre on `(0, ∞)`)**. -/
theorem laguerreVI2_eq_dualSeq {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0) (hα : 0 ≤ α) :
    let r : ℝ := (ν⁻¹ + 1) / 2; let s : ℝ := (ν⁻¹ - 1) / 2; let γ : ℝ := 2 * r * (α + 1)
    let u₀ := weightFunctional (Ioi 0) (laguerreW0 α) (integrableOn_Ioi_pow_mul_laguerreW0 hα)
    let u₁ := weightFunctional (Ioi 0) (laguerreVI2W1 ν α)
      (integrableOn_Ioi_pow_mul_laguerreVI2W1 hν₁ hν₀ hα)
    u₀ = dualSeq r s (α + 1) (α + 1) γ 0 ∧ u₁ = dualSeq r s (α + 1) (α + 1) γ 1 := by
  intro r s γ; obtain ⟨_, _, hr, _, _⟩ := laguerreVI2_rs_props (r := r) (s := s) hν₁ hν₀ rfl rfl
  exact eq_dualSeq_of_system3 (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne) (by linarith))
    (by simp [etaParam_def])
    (by rw [weightFunctional_apply]; simpa using integral_Ioi_laguerreW0 hα)
    (laguerreVI2_system3 hν₁ hν₀ hα).1 (laguerreVI2_system3 hν₁ hν₀ hα).2
/-- **2-Orthogonality for shifted-parameter Laguerre weights on `(0, ∞)`**. -/
theorem laguerreVI2_isDOrthogonal {ν α : ℝ} (hν₁ : -1 < ν) (hν₀ : ν < 0) (hα : 0 ≤ α) :
    let r : ℝ := (ν⁻¹ + 1) / 2; let s : ℝ := (ν⁻¹ - 1) / 2; let γ : ℝ := 2 * r * (α + 1)
    let u₀ := weightFunctional (Ioi 0) (laguerreW0 α) (integrableOn_Ioi_pow_mul_laguerreW0 hα)
    let u₁ := weightFunctional (Ioi 0) (laguerreVI2W1 ν α)
      (integrableOn_Ioi_pow_mul_laguerreVI2W1 hν₁ hν₀ hα)
    IsDOrthogonal 2 (polySeq r s (α + 1) (α + 1) γ) ![u₀, u₁] := by
  intro r s γ _ _
  obtain ⟨_, _, hr, hrs, hd⟩ := laguerreVI2_rs_props (r := r) (s := s) hν₁ hν₀ rfl rfl
  exact isDOrthogonal_of_eq_dualSeq (laguerreVI2_eq_dualSeq hν₁ hν₀ hα).1
    (laguerreVI2_eq_dualSeq hν₁ hν₀ hα).2 (gammaCoeff_ne_zero_of_eta_zero hr.ne
      (hrs ▸ inv_ne_zero hν₀.ne) fun n ↦ by rw [hd]; linarith [Nat.cast_nonneg (α := ℝ) n])
/-- Explicit ratio formula for `tildeAlphaCoeff`. -/
theorem tildeAlphaCoeff_eq_div {K : Type*} [Field K] [CharZero K] (r s α₁ : K) (n : ℕ) :
    tildeAlphaCoeff r s α₁ n = ((n : K) / ((n : K) + 1)) * alphaCoeff r s α₁ (n + 1) := by
  rw [div_mul_eq_mul_div, ← tildeAlphaCoeff_eq,
    mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
/-- Explicit ratio formula for `tildeGammaCoeff`. -/
theorem tildeGammaCoeff_eq_div {K : Type*} [Field K] [CharZero K] (r s α₁ γ : K) (n : ℕ) :
    tildeGammaCoeff r s α₁ γ n = ((n : K) / ((n : K) + 2)) * gammaCoeff r s α₁ γ (n + 1) := by
  rw [div_mul_eq_mul_div, ← tildeGammaCoeff_eq,
    mul_div_cancel_left₀ _ (by exact_mod_cast (show n + 2 ≠ 0 by omega))]
/-- Shifted rational coefficient ratio sequence `ρ_n = (n + ρ + 1) / (n + ρ)`. -/
def rhoRatioAii {K : Type*} [Field K] (ρ : K) (n : ℕ) : K := ((n : K) + ρ + 1) / ((n : K) + ρ)
/-- Pointwise evaluation of `rhoRatioAii`. -/
theorem rhoRatioAii_apply {K : Type*} [Field K] (ρ : K) (n : ℕ) :
    rhoRatioAii ρ n = ((n : K) + ρ + 1) / ((n : K) + ρ) := by rfl
/-- Avoidance of non-positive integers `ρ ∉ ℤ≤0` is equivalent to `∀ n : ℕ, (n : K) + ρ ≠ 0`. -/
theorem not_mem_nonpos_int_iff {K : Type*} [Field K] (ρ : K) :
    (∀ k : ℤ, k ≤ 0 → ρ ≠ (k : K)) ↔ ∀ n : ℕ, (n : K) + ρ ≠ 0 :=
  ⟨fun h n hn ↦ h (-(n : ℤ)) (by omega) (by push_cast; linear_combination hn), fun h k hk hρ ↦
    h (-k).toNat (by rw [show ((-k).toNat : K) = -(k : K) by rw [← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega), Int.cast_neg], hρ]; ring)⟩
/-- Non-vanishing of `rhoRatioAii ρ n` (and difference from `1`) when `ρ ∉ ℤ≤0`. -/
theorem rhoRatioAii_ne_zero {K : Type*} [Field K] {ρ : K} (hρ : ∀ k : ℤ, k ≤ 0 → ρ ≠ (k : K))
    (n : ℕ) : rhoRatioAii ρ n ≠ 0 ∧ rhoRatioAii ρ n ≠ 1 := by
  have hall := (not_mem_nonpos_int_iff ρ).mp hρ
  refine ⟨div_ne_zero (by simpa [Nat.cast_add, add_assoc, add_comm] using hall (n + 1)) (hall n),
    fun heq ↦ one_ne_zero (by linear_combination (div_eq_one_iff_eq (hall n)).mp heq : (1 : K) = 0)⟩
/-- Asymptotic ratio `rhoRatioAii ρ n → 1` as `n → ∞` over `ℝ`. -/
theorem tendsto_rhoRatioAii_atTop (ρ : ℝ) : Tendsto (fun n : ℕ ↦ rhoRatioAii ρ n) atTop (𝓝 1) := by
  have hadd := tendsto_atTop_add_const_right atTop ρ tendsto_natCast_atTop_atTop
  exact (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hadd) :
    Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + ρ)⁻¹) atTop (𝓝 1)).congr'
    (Eventually.mono (hadd.eventually_gt_atTop 0) fun _ hn ↦ by
      dsimp only; rw [rhoRatioAii_apply]; field_simp [hn.ne'])
end Papers.arxiv_2212_11949
end
