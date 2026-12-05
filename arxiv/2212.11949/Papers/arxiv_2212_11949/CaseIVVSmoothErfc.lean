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
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Smooth `erfc` Integral Representations for Subcases IV.1 and V.1

Formalizes the smooth (`C^∞(ℝ)`) complementary error-function (`TauCeti.Real.erfc`) integral
representations in the parabolic Cases IV.1 (`r > 0`) and V.1 (`s > 0`, including `s = 1 / 2`) of
Douak–Maroni (`arXiv:2212.11949`) under standard Lean axioms, overcoming the corner derivative jump
of the piecewise `U(α; 1/2; r x^2)` candidate at `x = 0` when `α = 1 / 2`.

## Main declarations

* Parabolic smooth `erfc` weights and normalization:
  `Papers.«arxiv-2212.11949».caseIV1SmoothNorm`,
  `Papers.«arxiv-2212.11949».caseIV1SmoothW0`,
  `Papers.«arxiv-2212.11949».caseIV1SmoothW1`,
  `Papers.«arxiv-2212.11949».caseV1SmoothW1`, and
  `Papers.«arxiv-2212.11949».integral_caseIV1SmoothW0`.
* Differential equations, moments, dual-sequence matching, and 2-orthogonality:
  `Papers.«arxiv-2212.11949».caseIV1SmoothW0_ode`,
  `Papers.«arxiv-2212.11949».caseIV1Smooth_eq_dualSeq`,
  `Papers.«arxiv-2212.11949».caseIV1Smooth_isDOrthogonal`,
  `Papers.«arxiv-2212.11949».caseV1Smooth_eq_dualSeq`,
  `Papers.«arxiv-2212.11949».caseV1Smooth_isDOrthogonal`, and
  `Papers.«arxiv-2212.11949».caseV1Smooth_half_isDOrthogonal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

/-! ### 1. Gaussian-Decay, Moment, and Endpoint Helpers -/

section DecayHelpers

private lemma integrable_of_Iio_of_Ioi {f : ℝ → ℝ} (hl : IntegrableOn f (Iio 0))
    (hr : IntegrableOn f (Ioi 0)) : Integrable f :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨by rwa [integrableOn_Iic_iff_integrableOn_Iio], hr⟩)

private lemma integrableOn_Iio_of_neg {f : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) : IntegrableOn f (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using h

private lemma tendsto_atBot_of_symm {f g : ℝ → ℝ} (c : ℝ) (hg : Tendsto g atTop (𝓝 0))
    (heq : ∀ x < 0, c * g (-x) = f x) : Tendsto f atBot (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ c * g (-x)) atBot (𝓝 0) := by
    have ht := (hg.comp tendsto_neg_atBot_atTop).const_mul c
    rw [mul_zero] at ht
    exact ht.congr fun _ ↦ rfl
  exact h0.congr' (Eventually.mono (eventually_lt_atBot 0) heq)

private lemma tendsto_sum_zero {α : Type*} {l : Filter α} {s : Finset ℕ} {f : ℕ → α → ℝ}
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 0)) : Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hk ih =>
    simpa [Finset.sum_insert hk] using (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pow_mul_exp_neg_sq_props {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atBot (𝓝 0) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
      (fun _ _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi
  have hint : Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) :=
    integrable_of_Iio_of_Ioi (integrableOn_Iio_of_neg
      (IntegrableOn.congr_fun (hIoi.const_mul ((-1 : ℝ) ^ n))
        (fun _ _ ↦ by rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul])
        measurableSet_Ioi)) hIoi
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h0 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (n : ℝ)).tendsto_zero_of_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
    exact h0.congr' (Eventually.mono (eventually_gt_atTop 0) fun _ _ ↦ by
      change _ ^ (n : ℝ) * _ = _ ^ n * _; rw [rpow_natCast, neg_mul])
  exact ⟨hint, htop, tendsto_atBot_of_symm ((-1 : ℝ) ^ n) htop fun _ _ ↦ by
    rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]⟩

private lemma pow_mul_exp_neg_quad_props {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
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
      ((pow_mul_exp_neg_sq_props ha k).1.comp_sub_right c).const_mul _
  have hlim_s : ∀ {l : Filter ℝ},
      (∀ k : ℕ, Tendsto (fun x : ℝ ↦ x ^ k * exp (-a * x ^ 2)) l (𝓝 0)) →
      Tendsto (fun x : ℝ ↦ x - c) l l →
      Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * K *
        ((x - c) ^ k * exp (-a * (x - c) ^ 2))) l (𝓝 0) := fun hk hl ↦
    tendsto_sum_zero fun k _ ↦ by
      simpa using ((hk k).comp hl).const_mul ((n.choose k : ℝ) * c ^ (n - k) * K)
  exact ⟨hint_s.congr (Eventually.of_forall fun x ↦ (hshift x).symm),
    (hlim_s (fun k ↦ (pow_mul_exp_neg_sq_props ha k).2.1)
      (tendsto_atTop_add_const_right atTop (-c) tendsto_id)).congr (fun x ↦ (hshift x).symm),
    (hlim_s (fun k ↦ (pow_mul_exp_neg_sq_props ha k).2.2)
      (tendsto_atBot_add_const_right atBot (-c) tendsto_id)).congr (fun x ↦ (hshift x).symm)⟩

private lemma erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ exp (-x ^ 2) := by
  have hkom := TauCeti.Real.erfc_le_komatsu hx
  have hsqrt4 : 2 / sqrt π ≤ sqrt (x ^ 2 + 4 / π) := by
    have h1 : 4 / π ≤ x ^ 2 + 4 / π := le_add_of_nonneg_left (sq_nonneg x)
    have h2 : sqrt (4 / π) = 2 / sqrt π := by
      rw [sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    exact h2 ▸ sqrt_le_sqrt h1
  have hden : 2 ≤ sqrt π * (x + sqrt (x ^ 2 + 4 / π)) := by
    calc (2 : ℝ) = sqrt π * (2 / sqrt π) := by
          field_simp [(sqrt_pos.mpr pi_pos).ne']
      _ ≤ sqrt π * (x + sqrt (x ^ 2 + 4 / π)) := by
          gcongr; linarith
  have hfrac : 2 / (sqrt π * (x + sqrt (x ^ 2 + 4 / π))) ≤ 1 :=
    (div_le_one (by positivity)).mpr hden
  exact hkom.trans (by simpa using mul_le_mul_of_nonneg_right hfrac (exp_pos _).le)

end DecayHelpers

/-! ### 2. Smooth `erfc` Weights, Derivatives, Normalization, and Orthogonality -/

section SmoothErfcWeights

/-- Normalization constant `4 * r * exp (1 / (16 * r ^ 3))` for the smooth `erfc` weight. -/
def caseIV1SmoothNorm (r : ℝ) : ℝ := 4 * r * exp (1 / (16 * r ^ 3))

/-- Definitional unfolding of `caseIV1SmoothNorm`. -/
theorem caseIV1SmoothNorm_def (r : ℝ) :
    caseIV1SmoothNorm r = 4 * r * exp (1 / (16 * r ^ 3)) := by rfl

/-- Strict positivity of `caseIV1SmoothNorm r` for `0 < r`. -/
theorem caseIV1SmoothNorm_pos {r : ℝ} (hr : 0 < r) : 0 < caseIV1SmoothNorm r := by
  rw [caseIV1SmoothNorm_def]; positivity

/-- Primary smooth (`C^∞(ℝ)`) complementary error-function weight for Cases IV.1 and V.1. -/
def caseIV1SmoothW0 (r x : ℝ) : ℝ :=
  (caseIV1SmoothNorm r)⁻¹ * (exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x))

/-- Definitional unfolding of `caseIV1SmoothW0`. -/
theorem caseIV1SmoothW0_def (r x : ℝ) :
    caseIV1SmoothW0 r x =
      (caseIV1SmoothNorm r)⁻¹ * (exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x)) := by rfl

/-- Pointwise evaluation of `caseIV1SmoothW0`. -/
@[simp]
theorem caseIV1SmoothW0_apply (r x : ℝ) :
    caseIV1SmoothW0 r x =
      (caseIV1SmoothNorm r)⁻¹ * (exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x)) := by rfl

/-- Strict positivity of `caseIV1SmoothW0 r x` on `ℝ` for `0 < r`. -/
theorem caseIV1SmoothW0_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 < caseIV1SmoothW0 r x := by
  rw [caseIV1SmoothW0_apply]
  exact mul_pos (inv_pos.mpr (caseIV1SmoothNorm_pos hr))
    (mul_pos (exp_pos _) (TauCeti.Real.erfc_pos _))

/-- Companion smooth `erfc`-Gaussian weight `w₁(x)` for Subcase IV.1 (`r > 0`). -/
def caseIV1SmoothW1 (r x : ℝ) : ℝ :=
  (8 * r ^ 3 * caseIV1SmoothNorm r)⁻¹ *
    ((2 * r * x + 4 * r ^ 2) * exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x) -
      (2 * sqrt r / sqrt π) * exp (-r * x ^ 2 + x / (2 * r)))

/-- Definitional unfolding of `caseIV1SmoothW1`. -/
theorem caseIV1SmoothW1_def (r x : ℝ) :
    caseIV1SmoothW1 r x =
      (8 * r ^ 3 * caseIV1SmoothNorm r)⁻¹ *
        ((2 * r * x + 4 * r ^ 2) * exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x) -
          (2 * sqrt r / sqrt π) * exp (-r * x ^ 2 + x / (2 * r))) := by rfl

/-- Pointwise evaluation of `caseIV1SmoothW1`. -/
@[simp]
theorem caseIV1SmoothW1_apply (r x : ℝ) :
    caseIV1SmoothW1 r x =
      (8 * r ^ 3 * caseIV1SmoothNorm r)⁻¹ *
        ((2 * r * x + 4 * r ^ 2) * exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x) -
          (2 * sqrt r / sqrt π) * exp (-r * x ^ 2 + x / (2 * r))) := by rfl

/-- Companion weight `w₁(x) = -deriv (caseIV1SmoothW0 s) x` for Subcase V.1 (`s > 0`). -/
def caseV1SmoothW1 (s x : ℝ) : ℝ := -deriv (caseIV1SmoothW0 s) x

/-- Definitional unfolding of `caseV1SmoothW1`. -/
theorem caseV1SmoothW1_def (s x : ℝ) : caseV1SmoothW1 s x = -deriv (caseIV1SmoothW0 s) x := by rfl

/-- Pointwise evaluation of `caseV1SmoothW1`. -/
@[simp]
theorem caseV1SmoothW1_apply (s x : ℝ) :
    caseV1SmoothW1 s x = -deriv (caseIV1SmoothW0 s) x := by rfl

private def smoothKernel (r x : ℝ) : ℝ :=
  exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x)

private def smoothKernelDeriv (r x : ℝ) : ℝ :=
  (2 * r)⁻¹ * smoothKernel r x - (2 * sqrt r / sqrt π) * exp (-r * x ^ 2 + x / (2 * r))

private lemma hasDerivAt_smoothKernel {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (smoothKernel r) (smoothKernelDeriv r x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ exp (t / (2 * r))) ((2 * r)⁻¹ * exp (x / (2 * r))) x := by
    refine (((hasDerivAt_id' x).div_const (2 * r)).exp).congr_deriv ?_
    rw [one_div, mul_comm]
  have h2 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (sqrt r * t))
      (-(2 / sqrt π * exp (-(sqrt r * x) ^ 2)) * sqrt r) x := by
    have hsc : HasDerivAt (fun t : ℝ ↦ sqrt r * t) (sqrt r) x := by
      simpa using (hasDerivAt_id x).const_mul (sqrt r)
    exact (TauCeti.Real.hasDerivAt_erfc (sqrt r * x)).comp x hsc
  refine (h1.mul h2).congr_deriv ?_
  have hexp : exp (x / (2 * r)) * exp (-(sqrt r * x) ^ 2) = exp (-r * x ^ 2 + x / (2 * r)) := by
    rw [mul_pow, sq_sqrt hr.le, ← exp_add]; congr 1; ring
  dsimp only [smoothKernelDeriv, smoothKernel]
  calc (2 * r)⁻¹ * exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x) +
        exp (x / (2 * r)) * (-(2 / sqrt π * exp (-(sqrt r * x) ^ 2)) * sqrt r)
      = (2 * r)⁻¹ * (exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x)) -
        (2 * sqrt r / sqrt π) * (exp (x / (2 * r)) * exp (-(sqrt r * x) ^ 2)) := by ring
    _ = _ := by rw [hexp]

private lemma hasDerivAt_smoothKernelDeriv {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (smoothKernelDeriv r)
      ((1 / r - 2 * r * x) * smoothKernelDeriv r x + (x - 1 / (4 * r ^ 2)) * smoothKernel r x)
      x := by
  have hp : HasDerivAt (fun t : ℝ ↦ -r * t ^ 2) (-2 * r * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (-r)).congr_deriv (by norm_num; ring)
  have hl : HasDerivAt (fun t : ℝ ↦ t / (2 * r)) (1 / (2 * r)) x :=
    (hasDerivAt_id' x).div_const (2 * r)
  have he : HasDerivAt (fun t : ℝ ↦ exp (-r * t ^ 2 + t / (2 * r)))
      ((-2 * r * x + (2 * r)⁻¹) * exp (-r * x ^ 2 + x / (2 * r))) x :=
    (hp.fun_add hl).exp.congr_deriv (by rw [one_div]; ring)
  refine (((hasDerivAt_smoothKernel hr x).const_mul (2 * r)⁻¹).sub
    (he.const_mul (2 * sqrt r / sqrt π))).congr_deriv ?_
  dsimp only [smoothKernelDeriv]
  field_simp [hr.ne']; ring

/-- First derivative identity for `caseIV1SmoothW0 r` on `ℝ` (`0 < r`). -/
theorem hasDerivAt_caseIV1SmoothW0 {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (caseIV1SmoothW0 r)
      ((caseIV1SmoothNorm r)⁻¹ *
        ((2 * r)⁻¹ * exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x) -
          (2 * sqrt r / sqrt π) * exp (-r * x ^ 2 + x / (2 * r)))) x := by
  refine ((hasDerivAt_smoothKernel hr x).const_mul (caseIV1SmoothNorm r)⁻¹).congr_deriv ?_
  dsimp only [smoothKernelDeriv, smoothKernel]; ring

/-- Explicit `deriv` formula for `caseIV1SmoothW0 r` on `ℝ` (`0 < r`). -/
theorem deriv_caseIV1SmoothW0 {r : ℝ} (hr : 0 < r) (x : ℝ) :
    deriv (caseIV1SmoothW0 r) x =
      (caseIV1SmoothNorm r)⁻¹ *
        ((2 * r)⁻¹ * exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x) -
          (2 * sqrt r / sqrt π) * exp (-r * x ^ 2 + x / (2 * r))) :=
  (hasDerivAt_caseIV1SmoothW0 hr x).deriv

/-- Explicit formula for `caseV1SmoothW1 s` on `ℝ` (`0 < s`). -/
theorem caseV1SmoothW1_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    caseV1SmoothW1 s x =
      (caseIV1SmoothNorm s)⁻¹ *
        ((2 * sqrt s / sqrt π) * exp (-s * x ^ 2 + x / (2 * s)) -
          (2 * s)⁻¹ * exp (x / (2 * s)) * TauCeti.Real.erfc (sqrt s * x)) := by
  rw [caseV1SmoothW1_apply, deriv_caseIV1SmoothW0 hs]; ring

/-- Second derivative identity for `caseIV1SmoothW0 r` on `ℝ` (`0 < r`). -/
theorem hasDerivAt_deriv_caseIV1SmoothW0 {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (deriv (caseIV1SmoothW0 r))
      ((1 / r - 2 * r * x) * deriv (caseIV1SmoothW0 r) x +
        (x - 1 / (4 * r ^ 2)) * caseIV1SmoothW0 r x) x := by
  have heq : deriv (caseIV1SmoothW0 r) = fun t ↦ (caseIV1SmoothNorm r)⁻¹ * smoothKernelDeriv r t :=
    funext fun t ↦ by
      rw [deriv_caseIV1SmoothW0 hr t]; dsimp only [smoothKernelDeriv, smoothKernel]; ring
  rw [heq]
  refine ((hasDerivAt_smoothKernelDeriv hr x).const_mul (caseIV1SmoothNorm r)⁻¹).congr_deriv ?_
  dsimp only [smoothKernelDeriv, smoothKernel]
  rw [caseIV1SmoothW0_apply]
  ring

/-- Second-order differential equation `(4.62)`/`(4.71)` satisfied smoothly on all of `ℝ` by
`caseIV1SmoothW0 r` when `β₀ = 1 / (4 * r ^ 2) - 2 * r` and `α₁ = 1 / (2 * r) + 4 * r ^ 2`. -/
theorem caseIV1SmoothW0_ode {r : ℝ} (hr : 0 < r) (x : ℝ) :
    let β₀ : ℝ := 1 / (4 * r ^ 2) - 2 * r
    let α₁ : ℝ := 1 / (2 * r) + 4 * r ^ 2
    deriv (deriv (caseIV1SmoothW0 r)) x +
      (2 * r * x - 2 * r * β₀ - α₁) * deriv (caseIV1SmoothW0 r) x +
      (-x + β₀ + 2 * r) * caseIV1SmoothW0 r x = 0 := by
  intro β₀ α₁
  rw [(hasDerivAt_deriv_caseIV1SmoothW0 hr x).deriv]
  dsimp only [β₀, α₁]
  field_simp [hr.ne']; ring

/-- Companion relation `(4.63)` linking `caseIV1SmoothW1 r` and `caseIV1SmoothW0 r` on `ℝ`. -/
theorem caseIV1Smooth_relation {r : ℝ} (hr : 0 < r) (x : ℝ) :
    let β₀ : ℝ := 1 / (4 * r ^ 2) - 2 * r
    let α₁ : ℝ := 1 / (2 * r) + 4 * r ^ 2
    etaParam r α₁ 1 * caseIV1SmoothW1 r x =
      deriv (caseIV1SmoothW0 r) x + 2 * r * (x - β₀) * caseIV1SmoothW0 r x := by
  intro β₀ α₁
  rw [etaParam_def, deriv_caseIV1SmoothW0 hr, caseIV1SmoothW1_apply, caseIV1SmoothW0_apply]
  have hnorm : caseIV1SmoothNorm r ≠ 0 := (caseIV1SmoothNorm_pos hr).ne'
  have hη : 2 * r * α₁ - 1 = 8 * r ^ 3 := by dsimp only [α₁]; field_simp [hr.ne']; ring
  rw [hη]
  dsimp only [β₀]
  field_simp [hr.ne', hnorm]; ring

private lemma smoothKernel_moment_props {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * smoothKernel r x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * smoothKernel r x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * smoothKernel r x) atBot (𝓝 0) := by
  have hq := pow_mul_exp_neg_quad_props hr (1 / (2 * r)) n
  have hbd_top : ∀ x ≥ (0 : ℝ), ‖x ^ n * smoothKernel r x‖ ≤
      x ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x) := fun x hx ↦ by
    have hpos : 0 ≤ x ^ n * smoothKernel r x :=
      mul_nonneg (pow_nonneg hx n) (mul_nonneg (exp_pos _).le (TauCeti.Real.erfc_pos _).le)
    rw [norm_of_nonneg hpos, smoothKernel, show x / (2 * r) = 1 / (2 * r) * x by ring,
      show -r * x ^ 2 + 1 / (2 * r) * x = (1 / (2 * r) * x) + (- (sqrt r * x) ^ 2) by
        rw [mul_pow, sq_sqrt hr.le]; ring, exp_add]
    have h1 := erfc_le_exp_neg_sq (mul_nonneg (sqrt_nonneg r) hx)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
      (pow_nonneg hx n)
  have hc : Continuous (smoothKernel r) := by
    unfold smoothKernel
    exact (continuous_exp.comp (by fun_prop)).mul
      (TauCeti.Real.continuous_erfc.comp (continuous_const.mul continuous_id))
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * smoothKernel r x) (Ioi 0) :=
    hq.1.integrableOn.mono' ((continuous_pow n).mul hc).aestronglyMeasurable
      (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun x (hx : 0 < x) ↦ hbd_top x hx.le)
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * smoothKernel r x) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop 0) hbd_top) hq.2.1
  have hbd_bot : ∀ x < (0 : ℝ), ‖x ^ n * smoothKernel r x‖ ≤
      2 * ((-x) ^ n * exp (-(1 / (2 * r) * (-x)))) := fun x hx ↦ by
    have h2 := (TauCeti.Real.erfc_lt_two (sqrt r * x)).le
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_neg hx, smoothKernel,
      norm_of_nonneg (mul_nonneg (exp_pos _).le (TauCeti.Real.erfc_pos _).le),
      show -(1 / (2 * r) * (-x)) = x / (2 * r) by ring]
    calc (-x) ^ n * (exp (x / (2 * r)) * TauCeti.Real.erfc (sqrt r * x))
        ≤ (-x) ^ n * (exp (x / (2 * r)) * 2) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (exp_pos _).le) (pow_nonneg (neg_pos.mpr hx).le n)
      _ = 2 * ((-x) ^ n * exp (x / (2 * r))) := by ring
  have hc_neg : IntegrableOn (fun u : ℝ ↦ u ^ n * exp (-(1 / (2 * r) * u))) (Ioi 0) :=
    TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n (by positivity : 0 < 1 / (2 * r))
  have hIio : IntegrableOn (fun x : ℝ ↦ x ^ n * smoothKernel r x) (Iio 0) := by
    refine integrableOn_Iio_of_neg ?_
    refine (hc_neg.const_mul 2).mono'
      ((((continuous_pow n).comp continuous_neg).mul
        (hc.comp continuous_neg)).aestronglyMeasurable)
      (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun u (hu : 0 < u) ↦ ?_)
    have h0 := hbd_bot (-u) (neg_lt_zero.mpr hu)
    simpa only [neg_neg, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg] using h0
  have hbot : Tendsto (fun x : ℝ ↦ x ^ n * smoothKernel r x) atBot (𝓝 0) := by
    have hlim_neg : Tendsto (fun u : ℝ ↦ 2 * (u ^ n * exp (-(1 / (2 * r) * u)))) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / (2 * r))
        (by positivity)).const_mul 2
      simpa only [mul_zero] using ht.congr' (Eventually.mono (eventually_gt_atTop 0) fun _ _ ↦ by
        rw [rpow_natCast, ← neg_mul])
    exact squeeze_zero_norm' (Eventually.mono (eventually_lt_atBot 0) hbd_bot)
      (hlim_neg.comp tendsto_neg_atBot_atTop)
  exact ⟨integrable_of_Iio_of_Ioi hIio hIoi, htop, hbot⟩

private lemma caseIV1SmoothW0_moment_props {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1SmoothW0 r x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseIV1SmoothW0 r x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseIV1SmoothW0 r x) atBot (𝓝 0) := by
  have hm := smoothKernel_moment_props hr n
  have heq : ∀ x : ℝ, (caseIV1SmoothNorm r)⁻¹ * (x ^ n * smoothKernel r x) =
      x ^ n * caseIV1SmoothW0 r x := fun x ↦ by
    rw [caseIV1SmoothW0_apply, smoothKernel]; ring
  have htop := hm.2.1.const_mul (caseIV1SmoothNorm r)⁻¹
  have hbot := hm.2.2.const_mul (caseIV1SmoothNorm r)⁻¹
  rw [mul_zero] at htop hbot
  exact ⟨(hm.1.const_mul _).congr (Eventually.of_forall heq), htop.congr heq, hbot.congr heq⟩

private lemma deriv_caseIV1SmoothW0_moment_props {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * deriv (caseIV1SmoothW0 r) x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * deriv (caseIV1SmoothW0 r) x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * deriv (caseIV1SmoothW0 r) x) atBot (𝓝 0) := by
  have hw0 := caseIV1SmoothW0_moment_props hr n
  have hq := pow_mul_exp_neg_quad_props hr (1 / (2 * r)) n
  let c₁ : ℝ := (2 * r)⁻¹
  let c₂ : ℝ := (caseIV1SmoothNorm r)⁻¹ * (2 * sqrt r / sqrt π)
  have heq : ∀ x : ℝ, c₁ * (x ^ n * caseIV1SmoothW0 r x) -
      c₂ * (x ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x)) =
      x ^ n * deriv (caseIV1SmoothW0 r) x := fun x ↦ by
    rw [deriv_caseIV1SmoothW0 hr, caseIV1SmoothW0_apply]; dsimp only [c₁, c₂]; ring
  have htop := (hw0.2.1.const_mul c₁).sub (hq.2.1.const_mul c₂)
  have hbot := (hw0.2.2.const_mul c₁).sub (hq.2.2.const_mul c₂)
  rw [mul_zero, mul_zero, sub_zero] at htop hbot
  exact ⟨((hw0.1.const_mul c₁).sub (hq.1.const_mul c₂)).congr (Eventually.of_forall heq),
    htop.congr heq, hbot.congr heq⟩

/-- Polynomial-moment integrability of `caseIV1SmoothW0 r` on `ℝ` (`0 < r`). -/
theorem integrable_pow_mul_caseIV1SmoothW0 {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1SmoothW0 r x) :=
  (caseIV1SmoothW0_moment_props hr n).1

/-- Polynomial-moment integrability of `caseIV1SmoothW1 r` on `ℝ` (`0 < r`). -/
theorem integrable_pow_mul_caseIV1SmoothW1 {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1SmoothW1 r x) := by
  have h1 := integrable_pow_mul_caseIV1SmoothW0 hr (n + 1)
  have h0 := integrable_pow_mul_caseIV1SmoothW0 hr n
  have hd := (deriv_caseIV1SmoothW0_moment_props hr n).1
  let β₀ : ℝ := 1 / (4 * r ^ 2) - 2 * r
  have heq : ∀ x : ℝ, (8 * r ^ 3)⁻¹ * ((x ^ n * deriv (caseIV1SmoothW0 r) x) +
      2 * r * (x ^ (n + 1) * caseIV1SmoothW0 r x) -
      2 * r * β₀ * (x ^ n * caseIV1SmoothW0 r x)) = x ^ n * caseIV1SmoothW1 r x := fun x ↦ by
    have hrel := caseIV1Smooth_relation hr x
    dsimp only at hrel
    rw [etaParam_def, show 2 * r * (1 / (2 * r) + 4 * r ^ 2) - 1 = 8 * r ^ 3 by
      field_simp [hr.ne']; ring] at hrel
    dsimp only [β₀]
    rw [pow_succ x n]
    have hmul : (8 * r ^ 3) * (x ^ n * caseIV1SmoothW1 r x) =
        x ^ n * deriv (caseIV1SmoothW0 r) x +
          2 * r * (x ^ n * x * caseIV1SmoothW0 r x) -
          2 * r * (1 / (4 * r ^ 2) - 2 * r) * (x ^ n * caseIV1SmoothW0 r x) := by
      linear_combination x ^ n * hrel
    rw [← hmul]; field_simp [hr.ne']
  exact (((hd.add (h1.const_mul (2 * r))).sub (h0.const_mul (2 * r * β₀))).const_mul
    (8 * r ^ 3)⁻¹).congr (Eventually.of_forall heq)

/-- Polynomial-moment integrability of `caseV1SmoothW1 s` on `ℝ` (`0 < s`). -/
theorem integrable_pow_mul_caseV1SmoothW1 {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseV1SmoothW1 s x) :=
  (deriv_caseIV1SmoothW0_moment_props hs n).1.neg.congr
    (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.neg_apply]; rw [caseV1SmoothW1_apply]; ring)

/-- Total integral normalization `∫ x : ℝ, caseIV1SmoothW0 r x = 1` for `0 < r` under standard
Lean axioms, proved by integration by parts and Gaussian completion of the square. -/
theorem integral_caseIV1SmoothW0 {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, caseIV1SmoothW0 r x = 1 := by
  have hint_w : Integrable (caseIV1SmoothW0 r) :=
    (integrable_pow_mul_caseIV1SmoothW0 hr 0).congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_d : Integrable (deriv (caseIV1SmoothW0 r)) :=
    (deriv_caseIV1SmoothW0_moment_props hr 0).1.congr (Eventually.of_forall fun _ ↦ by simp)
  have hbot : Tendsto (caseIV1SmoothW0 r) atBot (𝓝 0) :=
    (caseIV1SmoothW0_moment_props hr 0).2.2.congr fun _ ↦ by simp
  have htop : Tendsto (caseIV1SmoothW0 r) atTop (𝓝 0) :=
    (caseIV1SmoothW0_moment_props hr 0).2.1.congr fun _ ↦ by simp
  have hibp : ∫ x : ℝ, deriv (caseIV1SmoothW0 r) x = 0 := by
    simpa [sub_self] using integral_of_hasDerivAt_of_tendsto
      (fun x ↦ (hasDerivAt_caseIV1SmoothW0 hr x).congr_deriv (deriv_caseIV1SmoothW0 hr x).symm)
      hint_d hbot htop
  let c : ℝ := 1 / (4 * r ^ 2)
  have hgauss : ∫ x : ℝ, exp (-r * x ^ 2 + x / (2 * r)) =
      exp (1 / (16 * r ^ 3)) * sqrt (π / r) := by
    have hsq : ∀ x : ℝ, -r * x ^ 2 + x / (2 * r) = -r * (x - c) ^ 2 + 1 / (16 * r ^ 3) := fun x ↦ by
      dsimp [c]; field_simp [hr.ne']; ring
    simp_rw [hsq, exp_add, integral_mul_const, mul_comm _ (exp (1 / (16 * r ^ 3)))]
    rw [integral_sub_right_eq_self (fun t : ℝ ↦ exp (-r * t ^ 2)) c, integral_gaussian]
  have hint_g : Integrable (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r))) :=
    (pow_mul_exp_neg_quad_props hr (1 / (2 * r)) 0).1.congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [pow_zero, one_mul, one_div]; ring_nf)
  have hd_eq : ∀ x : ℝ, deriv (caseIV1SmoothW0 r) x = (2 * r)⁻¹ * caseIV1SmoothW0 r x -
      ((caseIV1SmoothNorm r)⁻¹ * (2 * sqrt r / sqrt π)) * exp (-r * x ^ 2 + x / (2 * r)) :=
    fun x ↦ by rw [deriv_caseIV1SmoothW0 hr, caseIV1SmoothW0_apply]; ring
  simp_rw [hd_eq] at hibp
  rw [integral_sub (hint_w.const_mul _) (hint_g.const_mul _), integral_const_mul,
    integral_const_mul, hgauss] at hibp
  have hrel : (2 * r)⁻¹ * ∫ x : ℝ, caseIV1SmoothW0 r x =
      (caseIV1SmoothNorm r)⁻¹ * (2 * sqrt r / sqrt π) *
        (exp (1 / (16 * r ^ 3)) * sqrt (π / r)) := by
    linarith
  have hsqr : sqrt r * sqrt (π / r) = sqrt π := by
    rw [sqrt_div pi_pos.le, mul_div_cancel₀ _ (sqrt_pos.mpr hr).ne']
  rw [caseIV1SmoothNorm_def] at hrel
  have h2 : (2 * r)⁻¹ * ∫ x : ℝ, caseIV1SmoothW0 r x = (2 * r)⁻¹ := by
    calc (2 * r)⁻¹ * ∫ x : ℝ, caseIV1SmoothW0 r x
        = (4 * r * exp (1 / (16 * r ^ 3)))⁻¹ * (2 / sqrt π) * exp (1 / (16 * r ^ 3)) *
          (sqrt r * sqrt (π / r)) := by linear_combination hrel
      _ = (2 * r)⁻¹ := by
          rw [hsqr]
          field_simp [hr.ne', (exp_pos (1 / (16 * r ^ 3))).ne', (sqrt_pos.mpr pi_pos).ne']
          ring
  exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero two_ne_zero hr.ne')) (h2.trans (mul_one _).symm)

private lemma gammaCoeff_caseIV1Smooth_ne_zero {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : 1 ≤ k) :
    gammaCoeff r r (1 / (2 * r) + 4 * r ^ 2) 1 k ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]
  refine mul_ne_zero ?_ ?_
  · positivity
  rcases Nat.even_or_odd n with hn | hn <;> simp only [epsSign_def, hn.neg_one_pow]
  · norm_num
  · have heq : (-1 : ℝ) * (r - -1 * r) ^ 2 * r * (n : ℝ) -
        2⁻¹ * (1 - -1) * ((r + r) ^ 2 + 2 * (1 / (2 * r) + 4 * r ^ 2)) * r + 1 =
        -4 * r ^ 3 * ((n : ℝ) + 3) := by
      field_simp [hr.ne']; ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)

private lemma gammaCoeff_caseV1Smooth_ne_zero {s : ℝ} (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    gammaCoeff (-s) s (1 / (2 * s) + 4 * s ^ 2) (-8 * s ^ 3) k ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]
  refine mul_ne_zero ?_ ?_
  · positivity
  rcases Nat.even_or_odd n with hn | hn <;> simp only [epsSign_def, hn.neg_one_pow]
  · have heq : (1 : ℝ) * (-s - 1 * s) ^ 2 * (-s) * (n : ℝ) -
        2⁻¹ * (1 - 1) * ((-s + s) ^ 2 + 2 * (1 / (2 * s) + 4 * s ^ 2)) * (-s) + -8 * s ^ 3 =
        -4 * s ^ 3 * ((n : ℝ) + 2) := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)
  · have heq : (-1 : ℝ) * (-s - -1 * s) ^ 2 * (-s) * (n : ℝ) -
        2⁻¹ * (1 - -1) * ((-s + s) ^ 2 + 2 * (1 / (2 * s) + 4 * s ^ 2)) * (-s) + -8 * s ^ 3 =
        1 := by
      field_simp [hs.ne']; ring
    rw [heq]
    exact one_ne_zero

/-- Dual-sequence match for `(caseIV1SmoothW0 r, caseIV1SmoothW1 r)` in Subcase IV.1 (`r > 0`)
under standard Lean axioms, with `β₀ = 1 / (4 * r ^ 2) - 2 * r`, `α₁ = 1 / (2 * r) + 4 * r ^ 2`,
and `γ = 1`. -/
theorem caseIV1Smooth_eq_dualSeq {r : ℝ} (hr : 0 < r) :
    let β₀ : ℝ := 1 / (4 * r ^ 2) - 2 * r
    let α₁ : ℝ := 1 / (2 * r) + 4 * r ^ 2
    let u₀ := weightFunctional univ (caseIV1SmoothW0 r)
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW0 hr n).integrableOn
    let u₁ := weightFunctional univ (caseIV1SmoothW1 r)
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW1 hr n).integrableOn
    u₀ = dualSeq r r β₀ α₁ 1 0 ∧ u₁ = dualSeq r r β₀ α₁ 1 1 := by
  intro β₀ α₁ u₀ u₁
  have hφ_eq : phiPoly r r β₀ α₁ 1 = 1 := by
    rw [phiPoly_def, deltaSeq_zero, deltaSeq_one, sub_self]
    simp
  have hsys := system1_of_smooth_univ
    (φ := phiPoly r r β₀ α₁ 1) (ϑ := varthetaPoly r β₀ α₁) (χ := chiPoly β₀)
    (ϱ := varrhoPoly r r β₀) (natDegree_phiPoly_le_one r r β₀ α₁ 1)
    (w₀ := caseIV1SmoothW0 r) (w₀' := deriv (caseIV1SmoothW0 r))
    (w₀'' := deriv (deriv (caseIV1SmoothW0 r))) (w₁ := caseIV1SmoothW1 r)
    (η := etaParam r α₁ 1)
    (fun x ↦ (hasDerivAt_caseIV1SmoothW0 hr x).congr_deriv (deriv_caseIV1SmoothW0 hr x).symm)
    (fun x ↦ (hasDerivAt_deriv_caseIV1SmoothW0 hr x).congr_deriv
      ((hasDerivAt_deriv_caseIV1SmoothW0 hr x).deriv.symm))
    (integrable_pow_mul_caseIV1SmoothW0 hr) (integrable_pow_mul_caseIV1SmoothW1 hr)
    (fun n ↦ (caseIV1SmoothW0_moment_props hr n).2.2)
    (fun n ↦ (caseIV1SmoothW0_moment_props hr n).2.1)
    (fun n ↦ by
      simpa only [hφ_eq, eval_one, one_mul] using (deriv_caseIV1SmoothW0_moment_props hr n).2.2)
    (fun n ↦ by
      simpa only [hφ_eq, eval_one, one_mul] using (deriv_caseIV1SmoothW0_moment_props hr n).2.1)
    (fun x ↦ by
      have hode := caseIV1SmoothW0_ode hr x
      dsimp only at hode
      rw [hφ_eq, varthetaPoly_def, chiPoly_def]
      simp [-caseIV1SmoothW0_apply]
      dsimp only [β₀, α₁] at hode ⊢
      linear_combination hode)
    (fun x ↦ by
      have hrel := caseIV1Smooth_relation hr x
      dsimp only at hrel
      rw [hφ_eq, varrhoPoly_def, deltaSeq_zero]
      simp [-caseIV1SmoothW0_apply, -caseIV1SmoothW1_apply]
      dsimp only [β₀, α₁] at hrel ⊢
      linear_combination hrel)
  have hη : etaParam r α₁ 1 ≠ 0 := by
    rw [etaParam_def]; dsimp only [α₁]
    rw [show 2 * r * (1 / (2 * r) + 4 * r ^ 2) - 1 = 8 * r ^ 3 by field_simp [hr.ne']; ring]
    positivity
  have hδ₀ : deltaSeq r r 0 ≠ 0 := by
    rw [deltaSeq_zero]; positivity
  exact eq_dualSeq_of_system1 (by norm_num) hδ₀ hη
    (by simp only [u₀, weightFunctional_apply, setIntegral_univ, eval_one, one_mul]
        exact integral_caseIV1SmoothW0 hr)
    hsys.1 hsys.2

/-- Smooth `2`-orthogonality on `ℝ` for `(caseIV1SmoothW0 r, caseIV1SmoothW1 r)` in Subcase IV.1
(`r > 0`) under standard Lean axioms. -/
theorem caseIV1Smooth_isDOrthogonal {r : ℝ} (hr : 0 < r) :
    let β₀ : ℝ := 1 / (4 * r ^ 2) - 2 * r
    let α₁ : ℝ := 1 / (2 * r) + 4 * r ^ 2
    let u₀ := weightFunctional univ (caseIV1SmoothW0 r)
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW0 hr n).integrableOn
    let u₁ := weightFunctional univ (caseIV1SmoothW1 r)
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW1 hr n).integrableOn
    IsDOrthogonal 2 (polySeq r r β₀ α₁ 1) ![u₀, u₁] :=
  let ⟨hu₀, hu₁⟩ := caseIV1Smooth_eq_dualSeq hr
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseIV1Smooth_ne_zero hr)

/-- Dual-sequence match for `(caseIV1SmoothW0 s, caseV1SmoothW1 s)` in Subcase V.1 (`s > 0`,
with `r = -s`, `β₀ = 1 / (4 * s ^ 2) - 2 * s`, `α₁ = 1 / (2 * s) + 4 * s ^ 2`, `γ = -8 * s ^ 3`,
and `η = -1`) under standard Lean axioms. -/
theorem caseV1Smooth_eq_dualSeq {s : ℝ} (hs : 0 < s) :
    let β₀ : ℝ := 1 / (4 * s ^ 2) - 2 * s
    let α₁ : ℝ := 1 / (2 * s) + 4 * s ^ 2
    let γ : ℝ := -8 * s ^ 3
    let u₀ := weightFunctional univ (caseIV1SmoothW0 s)
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW0 hs n).integrableOn
    let u₁ := weightFunctional univ (caseV1SmoothW1 s)
      fun n ↦ (integrable_pow_mul_caseV1SmoothW1 hs n).integrableOn
    u₀ = dualSeq (-s) s β₀ α₁ γ 0 ∧ u₁ = dualSeq (-s) s β₀ α₁ γ 1 := by
  intro β₀ α₁ γ u₀ u₁
  have hη_eq : etaParam (-s) α₁ γ = -1 := by
    rw [etaParam_def]; dsimp only [α₁, γ]; field_simp [hs.ne']; ring
  have hsys := system2_of_smooth_univ
    (ϑ := varthetaPoly s β₀ α₁) (χ := chiPoly β₀) (η := etaParam (-s) α₁ γ)
    (w₀ := caseIV1SmoothW0 s) (w₀' := deriv (caseIV1SmoothW0 s))
    (w₀'' := deriv (deriv (caseIV1SmoothW0 s))) (w₁ := caseV1SmoothW1 s)
    (fun x ↦ (hasDerivAt_caseIV1SmoothW0 hs x).congr_deriv (deriv_caseIV1SmoothW0 hs x).symm)
    (fun x ↦ (hasDerivAt_deriv_caseIV1SmoothW0 hs x).congr_deriv
      ((hasDerivAt_deriv_caseIV1SmoothW0 hs x).deriv.symm))
    (integrable_pow_mul_caseIV1SmoothW0 hs) (integrable_pow_mul_caseV1SmoothW1 hs)
    (fun n ↦ (caseIV1SmoothW0_moment_props hs n).2.2)
    (fun n ↦ (caseIV1SmoothW0_moment_props hs n).2.1)
    (fun n ↦ (deriv_caseIV1SmoothW0_moment_props hs n).2.2)
    (fun n ↦ (deriv_caseIV1SmoothW0_moment_props hs n).2.1)
    (fun x ↦ by
      have hode := caseIV1SmoothW0_ode hs x
      dsimp only at hode
      rw [hη_eq, varthetaPoly_def, chiPoly_def]
      simp [-caseIV1SmoothW0_apply]
      dsimp only [β₀, α₁] at hode ⊢
      linear_combination -hode)
    (fun x ↦ caseV1SmoothW1_apply s x)
  have hγ : γ ≠ 0 := by dsimp only [γ]; positivity
  exact eq_dualSeq_of_system2 hγ (by rw [deltaSeq_zero]; ring)
    (by simp only [u₀, weightFunctional_apply, setIntegral_univ, eval_one, one_mul]
        exact integral_caseIV1SmoothW0 hs)
    hsys.1 hsys.2

/-- Smooth `2`-orthogonality on `ℝ` for `(caseIV1SmoothW0 s, caseV1SmoothW1 s)` in Subcase V.1
(`s > 0`) under standard Lean axioms. -/
theorem caseV1Smooth_isDOrthogonal {s : ℝ} (hs : 0 < s) :
    let β₀ : ℝ := 1 / (4 * s ^ 2) - 2 * s
    let α₁ : ℝ := 1 / (2 * s) + 4 * s ^ 2
    let γ : ℝ := -8 * s ^ 3
    let u₀ := weightFunctional univ (caseIV1SmoothW0 s)
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW0 hs n).integrableOn
    let u₁ := weightFunctional univ (caseV1SmoothW1 s)
      fun n ↦ (integrable_pow_mul_caseV1SmoothW1 hs n).integrableOn
    IsDOrthogonal 2 (polySeq (-s) s β₀ α₁ γ) ![u₀, u₁] :=
  let ⟨hu₀, hu₁⟩ := caseV1Smooth_eq_dualSeq hs
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseV1Smooth_ne_zero hs)

/-- Canonical `β₀ = 0, α₁ = 2, γ = -1, η = -1` specialization of `caseV1Smooth_isDOrthogonal` at
`s = 1 / 2` under standard Lean axioms. -/
theorem caseV1Smooth_half_isDOrthogonal :
    let hs : (0 : ℝ) < 1 / 2 := by norm_num
    let u₀ := weightFunctional univ (caseIV1SmoothW0 (1 / 2))
      fun n ↦ (integrable_pow_mul_caseIV1SmoothW0 hs n).integrableOn
    let u₁ := weightFunctional univ (caseV1SmoothW1 (1 / 2))
      fun n ↦ (integrable_pow_mul_caseV1SmoothW1 hs n).integrableOn
    IsDOrthogonal 2 (polySeq (-1 / 2 : ℝ) (1 / 2) 0 2 (-1)) ![u₀, u₁] := by
  have h := caseV1Smooth_isDOrthogonal (s := 1 / 2) (by norm_num)
  simpa only [show (1 : ℝ) / (4 * (1 / 2 : ℝ) ^ 2) - 2 * (1 / 2) = 0 by norm_num,
    show (1 : ℝ) / (2 * (1 / 2 : ℝ)) + 4 * (1 / 2) ^ 2 = 2 by norm_num,
    show -8 * (1 / 2 : ℝ) ^ 3 = -1 by norm_num,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using h

end SmoothErfcWeights

end Papers.arxiv_2212_11949

end
