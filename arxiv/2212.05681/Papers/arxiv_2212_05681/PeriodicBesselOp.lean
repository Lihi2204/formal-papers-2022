module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A. Belyaev, Andrei A. Shkalikov,
   "Multipliers in the scale of periodic Bessel potential spaces with smoothness indices of
   different signs", arXiv:2212.05681, https://arxiv.org/abs/2212.05681. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2212_05681.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodization Equivalence and the Periodic Bessel Potential Operator `J_{s,π}`

Formalizes Section 4 of `arXiv:2212.05681v1` (Alexei A. Belyaev and Andrei A. Shkalikov):
- `action_of_distribution_on_function`: pairing `u(f) = ∑_k c_k(u) C_{-k}(f)` on `𝓓'(𝕋ⁿ) × 𝓓(𝕋ⁿ)`.
- `funcShift`, `schwartzShift`, `distShift`, `IsPeriodicTemperedDist`, `fourierBasisTempered`:
  translation operators and `2π`-periodic tempered distributions `𝒮'_{2π}(ℝⁿ)`.
- `schwartzPeriodize`, `unperiodizeLift`, `periodizeDist`, `unperiodizeDist`, `periodizationEquiv`,
  `periodization_of_toric_D_prime_tfae`, `exists_periodicTemperedDist_of_hasPolyGrowth`:
  periodization equivalence and linear homeomorphism `G : 𝓓'(𝕋ⁿ) ≃L[ℂ] 𝒮'_{2π}(ℝⁿ)`.
- `paperFourierSchwartz`, `paperFourierDist`, `besselSymbol`, `schwartzJ`, `temperedJ`:
  unitary Fourier transforms and Bessel potential operators `𝕁_s` and `J_s`.
- `J_s_periodicity`, `periodizeDist_regularDistOfSmooth`,
  `J_s_periodicity_on_regular_distributions`, `periodicJ`, `smoothPeriodicJ`,
  `J_s_pi_eigenfunctions`, `periodicJ_comp`, `periodicJEquiv`: invariance of `𝒮'_{2π}(ℝⁿ)` under
  `J_s` and the periodic Bessel operator `J_{s,π}` on `𝓓'(𝕋ⁿ)`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set SchwartzMap
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap InnerProductSpace ContDiff
open scoped FourierTransform

namespace Papers.arxiv_2212_05681

variable {n : ℕ}

/-! ### Section 1: Action of a periodic distribution on a smooth test function -/

/-- Pairing of `u ∈ 𝓓'(𝕋ⁿ)` with `f ∈ 𝓓(𝕋ⁿ)` via Fourier coefficients:
`∑_{k ∈ ℤⁿ} c_k(u) C_{-k}(f)` converges unconditionally to `u(f)`. -/
theorem action_of_distribution_on_function (u : PeriodicDist n) (f : SmoothTorus n) :
    HasSum (fun k : Fin n → ℤ ↦ distFourierCoeff u k * fourierCoeff f (-k)) (u f) := by
  have h1 : HasSum (fun k : Fin n → ℤ ↦ fourierCoeff f k * u (fourierBasisFn k)) (u f) := by
    refine ((hasSum_fourierSeries_smoothTorus f).map u.toLinearMap.toAddMonoidHom
      u.continuous).congr_fun fun k ↦ ?_
    change _ = u (fourierCoeff f k • fourierBasisFn k); rw [map_smul, smul_eq_mul]
  have h2 (k : Fin n → ℤ) : u (fourierBasisFn k) = distFourierCoeff u (-k) := by
    have hu : HasSum (fun l : Fin n → ℤ ↦
        distFourierCoeff u l * regularDistOfSmooth (fourierBasisFn l) (fourierBasisFn k))
        (u (fourierBasisFn k)) := by
      rw [HasSum, SummationFilter.unconditional_filter]
      exact ((tendsto_periodicDist_iff.1 (hasSum_fourierSeries_periodicDist u))
        (fourierBasisFn k)).congr fun _ ↦ by simp [smul_eq_mul]
    refine hu.unique ((hasSum_ite_eq (-k) (distFourierCoeff u (-k))).congr_fun fun l ↦ ?_)
    rw [regularDistOfSmooth_fourierBasisFn]; by_cases h : l = -k <;> simp [h]
  simp_rw [h2] at h1
  exact ((Equiv.neg (Fin n → ℤ)).hasSum_iff.2 h1).congr_fun fun k ↦ by simp [mul_comm]
/-- Series form of `action_of_distribution_on_function`: `u(f) = ∑' k, c_k(u) * C_{-k}(f)`. -/
theorem action_of_distribution_on_function_tsum (u : PeriodicDist n) (f : SmoothTorus n) :
    u f = ∑' k : Fin n → ℤ, distFourierCoeff u k * fourierCoeff f (-k) :=
  (action_of_distribution_on_function u f).tsum_eq.symm

/-! ### Section 2: Shift operators and `2π`-periodic tempered distributions -/

/-- The functional shift operator `τ_h`: `(funcShift h f)(x) = f(x - h)`. -/
def funcShift (h : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ := f (x - h)
theorem funcShift_def (h : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : funcShift h f x = f (x - h) := (rfl)
@[simp] theorem funcShift_apply (h : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : funcShift h f x = f (x - h) := (rfl)
@[simp] theorem funcShift_zero (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    funcShift (0 : EuclideanSpace ℝ (Fin n)) f = f := by funext x; simp
theorem funcShift_add (h₁ h₂ : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    funcShift h₁ (funcShift h₂ f) = funcShift (h₁ + h₂) f := by funext x; simp [sub_sub]
/-- Functional shift `τ_h` as a continuous linear endomorphism of `𝓢(ℝⁿ, ℂ)`. -/
def schwartzShift (h : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x - h)
    (by fun_prop) (Isometry.of_dist_eq fun x y ↦ dist_sub_right x y h).antilipschitzWith
theorem schwartzShift_def (h : EuclideanSpace ℝ (Fin n)) :
    schwartzShift h = SchwartzMap.compCLMOfAntilipschitz ℂ
      (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x - h)
      (by fun_prop) (Isometry.of_dist_eq fun x y ↦ dist_sub_right x y h).antilipschitzWith := (rfl)
@[simp] theorem schwartzShift_apply (h : EuclideanSpace ℝ (Fin n))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    schwartzShift h f x = f (x - h) := (rfl)
theorem coe_schwartzShift (h : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (schwartzShift h f : EuclideanSpace ℝ (Fin n) → ℂ) = funcShift h f := (rfl)
@[simp] theorem schwartzShift_zero : schwartzShift (0 : EuclideanSpace ℝ (Fin n)) =
    ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := by ext f x; simp
theorem schwartzShift_add (h₁ h₂ : EuclideanSpace ℝ (Fin n)) :
    schwartzShift h₁ ∘L schwartzShift h₂ = schwartzShift (h₁ + h₂) := by ext f x; simp [sub_sub]
@[simp] theorem schwartzShift_schwartzShift (h₁ h₂ : EuclideanSpace ℝ (Fin n))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzShift h₁ (schwartzShift h₂ f) = schwartzShift (h₁ + h₂) f := by
  rw [← ContinuousLinearMap.comp_apply, schwartzShift_add]
/-- Distributional shift `T_h` on `𝓢'(ℝⁿ, ℂ)`: `(T_h u)(φ) = u(τ_{-h} φ)`. -/
def distShift (h : EuclideanSpace ℝ (Fin n)) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (schwartzShift (-h))
theorem distShift_def (h : EuclideanSpace ℝ (Fin n)) :
    distShift h = PointwiseConvergenceCLM.precomp ℂ (schwartzShift (-h)) := (rfl)
@[simp] theorem distShift_apply (h : EuclideanSpace ℝ (Fin n))
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    distShift h u φ = u (schwartzShift (-h) φ) := (rfl)
@[simp] theorem distShift_zero : distShift (0 : EuclideanSpace ℝ (Fin n)) =
    ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := by ext u φ; simp
theorem distShift_add (h₁ h₂ : EuclideanSpace ℝ (Fin n)) :
    distShift h₁ ∘L distShift h₂ = distShift (h₁ + h₂) := by ext u φ; simp [add_comm]
@[simp] theorem distShift_distShift (h₁ h₂ : EuclideanSpace ℝ (Fin n))
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    distShift h₁ (distShift h₂ u) = distShift (h₁ + h₂) u := by
  rw [← ContinuousLinearMap.comp_apply, distShift_add]
/-- Shifting the Dirac delta at the origin by `h` produces `δ_h`. -/
@[simp] theorem distShift_delta_zero (h : EuclideanSpace ℝ (Fin n)) :
    distShift h (TemperedDistribution.delta 0) = TemperedDistribution.delta h := by ext φ; simp

private def twoPiVec (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))
private theorem twoPiVec_apply (k : Fin n → ℤ) (i : Fin n) :
    twoPiVec k i = 2 * Real.pi * (k i : ℝ) := rfl
private theorem twoPiVec_zero : twoPiVec (0 : Fin n → ℤ) = 0 := by ext i; simp [twoPiVec_apply]
private theorem twoPiVec_neg (k : Fin n → ℤ) : twoPiVec (-k) = -twoPiVec k := by
  ext i; simp [twoPiVec_apply]
private theorem twoPiVec_add (k l : Fin n → ℤ) : twoPiVec (k + l) = twoPiVec k + twoPiVec l := by
  ext i; simp [twoPiVec_apply, mul_add]
private theorem twoPiVec_sub (k l : Fin n → ℤ) : twoPiVec (k - l) = twoPiVec k - twoPiVec l := by
  ext i; simp [twoPiVec_apply, mul_sub]
private theorem twoPiVec_injective (n : ℕ) : Function.Injective (twoPiVec (n := n)) := by
  intro k l h; ext i
  exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h)
private theorem liftToRn_add_twoPiVec {α : Type*} (f : Torus n → α) (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : liftToRn f (x + twoPiVec k) = liftToRn f x := by
  convert liftToRn_periodic f k x using 2; ext i; simp [twoPiVec_apply, mul_comm]

/-- A tempered distribution `u ∈ 𝓢'(ℝⁿ, ℂ)` is `2π`-periodic if `T_{2π k}(u) = u` for all `k`. -/
def IsPeriodicTemperedDist (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  ∀ k : Fin n → ℤ, distShift (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))) u = u
theorem isPeriodicTemperedDist_def (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    IsPeriodicTemperedDist u =
      ∀ k : Fin n → ℤ, distShift (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))) u = u := (rfl)
@[simp] theorem isPeriodicTemperedDist_iff {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    IsPeriodicTemperedDist u ↔
      ∀ k : Fin n → ℤ, distShift (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))) u = u := Iff.rfl
/-- The complex submodule `𝒮'_{2π}(ℝⁿ)` of `2π`-periodic tempered distributions in `𝓢'(ℝⁿ, ℂ)`. -/
def periodicTemperedDistSubmodule (n : ℕ) : Submodule ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) where
  carrier := {u | IsPeriodicTemperedDist u}
  zero_mem' _ := by simp
  add_mem' {u v} hu hv k := by rw [map_add, hu k, hv k]
  smul_mem' c {u} hu k := by rw [map_smul, hu k]
@[simp] theorem mem_periodicTemperedDistSubmodule {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    u ∈ periodicTemperedDistSubmodule n ↔ IsPeriodicTemperedDist u := Iff.rfl
/-- The subspace `𝒮'_{2π}(ℝⁿ)` is weak-* closed in `𝓢'(ℝⁿ, ℂ)`. -/
theorem isClosed_periodicTemperedDistSubmodule (n : ℕ) :
    IsClosed (periodicTemperedDistSubmodule n : Set 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  rw [show (periodicTemperedDistSubmodule n : Set 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      ⋂ k : Fin n → ℤ, {u | distShift (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))) u = u}
    by ext u; simp]
  exact isClosed_iInter fun _ ↦ isClosed_eq (distShift _).continuous continuous_id
/-- The trigonometric basis lift `g_k(x) = (2π)^{-n/2} e^{i ⟨k, x⟩}` has temperate growth. -/
theorem fourierBasisLift_hasTemperateGrowth (k : Fin n → ℤ) :
    Function.HasTemperateGrowth (fourierBasisLift k) := by
  let kv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  have hexp : Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp ((inner ℝ kv x : ℂ) * Complex.I)) :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (Function.hasTemperateGrowth_inner_right kv)
  have hsum (x : EuclideanSpace ℝ (Fin n)) : (∑ i : Fin n, (k i : ℝ) * x i) = inner ℝ kv x := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, kv, mul_comm]
  rw [show fourierBasisLift k = fun x : EuclideanSpace ℝ (Fin n) ↦
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ kv x : ℂ) * Complex.I) from funext fun x ↦ by
    rw [fourierBasisLift_def]; congr 2; rw [← hsum x]; push_cast; ring]
  exact (Function.HasTemperateGrowth.const _).mul hexp
/-- The `2π`-periodic regular tempered distribution `𝐠_k ∈ 𝒮'(ℝⁿ)` generated by `g_k`. -/
def fourierBasisTempered (k : Fin n → ℤ) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  (fourierBasisLift_hasTemperateGrowth k).toTemperedDistribution volume
theorem fourierBasisTempered_def (k : Fin n → ℤ) : fourierBasisTempered k =
    (fourierBasisLift_hasTemperateGrowth k).toTemperedDistribution volume := (rfl)
@[simp] theorem fourierBasisTempered_apply (k : Fin n → ℤ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierBasisTempered k φ = ∫ x, φ x * fourierBasisLift k x := (rfl)
/-- Every exponential distribution `fourierBasisTempered k` belongs to `𝒮'_{2π}(ℝⁿ)`. -/
theorem isPeriodicTemperedDist_fourierBasisTempered (k : Fin n → ℤ) :
    IsPeriodicTemperedDist (fourierBasisTempered k) := by
  intro m; ext φ
  rw [distShift_apply, fourierBasisTempered_apply, fourierBasisTempered_apply]
  have hsub (x : EuclideanSpace ℝ (Fin n)) :
      (schwartzShift (-twoPiVec m) φ) x * fourierBasisLift k x =
        φ (x + twoPiVec m) * fourierBasisLift k (x + twoPiVec m) := by
    rw [schwartzShift_apply, sub_neg_eq_add, ← liftToRn_fourierBasisFn, liftToRn_add_twoPiVec]
  change ∫ x, (schwartzShift (-twoPiVec m) φ) x * fourierBasisLift k x = _
  simp_rw [hsub]; exact integral_add_right_eq_self (fun y ↦ φ y * fourierBasisLift k y) (twoPiVec m)

/-! ### Section 3: Periodization equivalence and linear homeomorphism `G` -/

private theorem summable_inv_one_add_norm_pow_int (n : ℕ) :
    Summable fun k : Fin n → ℤ ↦ ((1 + ‖k‖) ^ (n + 1))⁻¹ := by
  simpa [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)

private theorem one_add_norm_le_of_norm_le {R : ℝ} (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) (m : Fin n → ℤ) : 1 + ‖m‖ ≤ (1 + R) * (1 + ‖x + twoPiVec m‖) := by
  have hm : ‖m‖ ≤ ‖x + twoPiVec m‖ + R := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
    have h1 : ‖m i‖ = |(m i : ℝ)| := by rw [← Int.norm_cast_real, Real.norm_eq_abs]
    have h2 : |(m i : ℝ)| ≤ |twoPiVec m i| := by
      rw [twoPiVec_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])
    have h3 : |twoPiVec m i| ≤ ‖twoPiVec m‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (twoPiVec m) i
    have h4 : ‖twoPiVec m‖ ≤ ‖x + twoPiVec m‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + twoPiVec m) x
    linarith
  nlinarith [norm_nonneg (x + twoPiVec m)]

private theorem norm_iteratedFDeriv_translate_le {R : ℝ} (hR : 0 ≤ R)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {j d : ℕ} (hj : j ≤ d) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) (m : Fin n → ℤ) :
    ‖iteratedFDeriv ℝ j φ (x + twoPiVec m)‖ ≤
      ((2 * (1 + R)) ^ (n + 1) *
        (Finset.Iic (n + 1, d)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ) *
        ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
  let S := (Finset.Iic (n + 1, d)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hpeetre := pow_le_pow_left₀ (by positivity) (one_add_norm_le_of_norm_le hR hx m) (n + 1)
  have hsch : (1 + ‖x + twoPiVec m‖) ^ (n + 1) * ‖iteratedFDeriv ℝ j φ (x + twoPiVec m)‖ ≤
      2 ^ (n + 1) * S :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n + 1, d)) le_rfl hj φ
      (x + twoPiVec m)
  calc ‖iteratedFDeriv ℝ j φ (x + twoPiVec m)‖ * (1 + ‖m‖) ^ (n + 1)
      ≤ ‖iteratedFDeriv ℝ j φ (x + twoPiVec m)‖ *
          ((1 + R) ^ (n + 1) * (1 + ‖x + twoPiVec m‖) ^ (n + 1)) := by rw [← mul_pow]; gcongr
    _ = (1 + R) ^ (n + 1) *
          ((1 + ‖x + twoPiVec m‖) ^ (n + 1) * ‖iteratedFDeriv ℝ j φ (x + twoPiVec m)‖) := by ring
    _ ≤ (1 + R) ^ (n + 1) * (2 ^ (n + 1) * S) := mul_le_mul_of_nonneg_left hsch (by positivity)
    _ = (2 * (1 + R)) ^ (n + 1) * S := by rw [mul_pow]; ring

private theorem summable_schwartz_translate (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : Summable fun m : Fin n → ℤ ↦ φ (x + twoPiVec m) := by
  let B := (2 * (1 + ‖x‖)) ^ (n + 1) *
    (Finset.Iic (n + 1, 0)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ
  refine Summable.of_norm_bounded ((summable_inv_one_add_norm_pow_int n).mul_left B) fun m ↦ ?_
  simpa [B, norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_translate_le (norm_nonneg x) φ (le_refl 0) le_rfl m

private theorem exists_shift_mem_piCube (y : EuclideanSpace ℝ (Fin n)) :
    ∃ x ∈ piCube n, ∃ m : Fin n → ℤ, y = x + twoPiVec m := by
  let m : Fin n → ℤ := fun i ↦ ⌊(y i + Real.pi) / (2 * Real.pi)⌋
  let x : EuclideanSpace ℝ (Fin n) := y - twoPiVec m
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨x, mem_piCube.2 fun i ↦ ⟨?_, ?_⟩, m, by simp [x]⟩
  · have hle := (le_div_iff₀ hpi).1 (Int.floor_le ((y i + Real.pi) / (2 * Real.pi)))
    rw [mul_comm] at hle; simp only [x, m, PiLp.sub_apply, twoPiVec_apply]; linarith
  · have hlt := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one ((y i + Real.pi) / (2 * Real.pi)))
    rw [add_mul, one_mul, mul_comm _ (2 * Real.pi)] at hlt
    simp only [x, m, PiLp.sub_apply, twoPiVec_apply]; linarith

private theorem norm_le_of_mem_piCube {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ piCube n) :
    ‖x‖ ≤ Real.pi * Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
  calc ∑ i : Fin n, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin n, Real.pi ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨h1, h2⟩ := mem_piCube.1 hx i; rw [Real.norm_eq_abs, sq_abs]
        exact sq_le_sq.2 (by rw [abs_of_pos Real.pi_pos]; exact abs_le.2 ⟨h1, h2⟩)
    _ = (Real.pi * Real.sqrt n) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring

private def cubeCutoffBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) where
  rIn := Real.pi * Real.sqrt n + 1
  rOut := Real.pi * Real.sqrt n + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
private def cubeCutoffSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (((cubeCutoffBump n).hasCompactSupport.comp_left Complex.ofReal_zero :
    HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦ ((cubeCutoffBump n x : ℝ) : ℂ)
    ).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (cubeCutoffBump n).contDiff))
private theorem cubeCutoffSchwartz_apply (x : EuclideanSpace ℝ (Fin n)) :
    cubeCutoffSchwartz n x = ((cubeCutoffBump n x : ℝ) : ℂ) := rfl
private theorem cubeCutoffSchwartz_eventuallyEq_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ piCube n) : (cubeCutoffSchwartz n : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[𝓝 x] 1 := by
  have hlt : ‖x‖ < (cubeCutoffBump n).rIn :=
    (norm_le_of_mem_piCube hx).trans_lt (by simp [cubeCutoffBump])
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)] with y hy
  rw [cubeCutoffSchwartz_apply, (cubeCutoffBump n).one_of_mem_closedBall
    (Metric.ball_subset_closedBall hy), Complex.ofReal_one, Pi.one_apply]
private theorem cubeCutoffSchwartz_eventuallyEq_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (cubeCutoffBump n).rOut) :
    (cubeCutoffSchwartz n : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  rw [cubeCutoffSchwartz_apply, (cubeCutoffBump n).zero_of_le_dist
    (not_lt.1 fun hlt ↦ hy (Metric.mem_closedBall.2 hlt.le)), Complex.ofReal_zero, Pi.zero_apply]

private theorem contDiff_and_bound_periodizeRaw :
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' m : Fin n → ℤ, φ (x + twoPiVec m))) ∧
    ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∀ j ≤ d, ∀ y : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ j (fun x ↦ ∑' m : Fin n → ℤ, φ' (x + twoPiVec m)) y‖ ≤
          C * (Finset.Iic (n + 1, d)).sup
            (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ') := by
  let b := cubeCutoffSchwartz n; let R := (cubeCutoffBump n).rOut
  have hR : 0 ≤ R := (cubeCutoffBump n).rOut_pos.le
  let cSum : ℝ := ∑' m : Fin n → ℤ, ((1 + ‖m‖) ^ (n + 1))⁻¹
  have hcSum : 0 ≤ cSum := tsum_nonneg fun _ ↦ by positivity
  let termFn (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (m : Fin n → ℤ)
      (z : EuclideanSpace ℝ (Fin n)) : ℂ := b z * φ' (z + twoPiVec m)
  have hterm_smooth (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (m : Fin n → ℤ) :
      ContDiff ℝ (⊤ : ℕ∞) (termFn φ' m) :=
    (b.smooth ⊤).mul ((φ'.smooth ⊤).comp (contDiff_id.add contDiff_const))
  let termBound (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℕ) : ℝ :=
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i b) *
      ((2 * (1 + R)) ^ (n + 1) *
        (Finset.Iic (n + 1, k)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ')
  have hterm_le (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℕ) (m : Fin n → ℤ)
      (x : EuclideanSpace ℝ (Fin n)) :
      ‖iteratedFDeriv ℝ k (termFn φ' m) x‖ ≤ termBound φ' k * ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
    have hnonneg : 0 ≤ termBound φ' k * ((1 + ‖m‖) ^ (n + 1))⁻¹ :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
        (mul_nonneg (by positivity) (apply_nonneg _ _))) (by positivity)
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
      have htr_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ φ' (z + twoPiVec m)) :=
        (φ'.smooth ⊤).comp (contDiff_id.add contDiff_const)
      refine (norm_iteratedFDeriv_mul_le (b.smooth ⊤) htr_smooth x (mod_cast le_top)).trans ?_
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i b x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun z ↦ φ' (z + twoPiVec m)) x‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i b *
              (((2 * (1 + R)) ^ (n + 1) * (Finset.Iic (n + 1, k)).sup
                (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ') *
                ((1 + ‖m‖) ^ (n + 1))⁻¹) := Finset.sum_le_sum fun i _ ↦ by
            rw [iteratedFDeriv_comp_add_right]
            have hb_i := b.norm_iteratedFDeriv_le_seminorm ℝ i x
            have hφ_i := norm_iteratedFDeriv_translate_le hR φ' (Nat.sub_le k i) hxR m; gcongr
        _ = termBound φ' k * ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
            dsimp only [termBound]; rw [← Finset.sum_mul]; ring
    · have h0 : termFn φ' m =ᶠ[𝓝 x] 0 := by
        filter_upwards [cubeCutoffSchwartz_eventuallyEq_zero hx] with z hz
        dsimp [termFn]; simp [b, hz]
      rw [(h0.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact hnonneg
  have hG_smooth (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' m : Fin n → ℤ, termFn φ' m x) :=
    contDiff_tsum (f := termFn φ')
      (v := fun k m ↦ termBound φ' k * ((1 + ‖m‖) ^ (n + 1))⁻¹) (hterm_smooth φ')
      (fun _ _ ↦ (summable_inv_one_add_norm_pow_int n).mul_left _) (fun k m x _ ↦ hterm_le φ' k m x)
  have hF_per (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n))
      (m : Fin n → ℤ) :
      (∑' l : Fin n → ℤ, φ' (x + twoPiVec m + twoPiVec l)) =
        ∑' l : Fin n → ℤ, φ' (x + twoPiVec l) := by
    rw [show (fun l : Fin n → ℤ ↦ φ' (x + twoPiVec m + twoPiVec l)) =
      fun l ↦ φ' (x + twoPiVec (m + l)) from funext fun _ ↦ by rw [add_assoc, twoPiVec_add]]
    exact (Equiv.addLeft m).tsum_eq (fun l ↦ φ' (x + twoPiVec l))
  have hFG_eq (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {x : EuclideanSpace ℝ (Fin n)}
      (hx : x ∈ piCube n) :
      (fun z ↦ ∑' m : Fin n → ℤ, φ' (z + twoPiVec m)) =ᶠ[𝓝 x]
        fun z ↦ ∑' m : Fin n → ℤ, termFn φ' m z := by
    filter_upwards [cubeCutoffSchwartz_eventuallyEq_one hx] with z hz; dsimp [termFn]; simp [b, hz]
  have hF_smooth (φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' m : Fin n → ℤ, φ' (x + twoPiVec m)) := by
    rw [contDiff_iff_contDiffAt]; intro y; obtain ⟨x, hx, m, rfl⟩ := exists_shift_mem_piCube y
    have hca := ((hG_smooth φ').contDiffAt).congr_of_eventuallyEq (hFG_eq φ' hx)
    rw [show (fun z ↦ ∑' l : Fin n → ℤ, φ' (z + twoPiVec l)) =
        (fun z ↦ ∑' l : Fin n → ℤ, φ' (z + twoPiVec l)) ∘ (fun z ↦ z - twoPiVec m) from
      funext fun z ↦ by
        dsimp only [Function.comp_apply]
        conv_lhs => rw [show z = (z - twoPiVec m) + twoPiVec m by abel]
        exact hF_per φ' (z - twoPiVec m) m]
    exact ContDiffAt.comp (x + twoPiVec m) (by simpa only [add_sub_cancel_right] using hca)
      (contDiff_id.sub contDiff_const).contDiffAt
  refine ⟨hF_smooth, fun d ↦ ?_⟩
  let K_d : ℝ := (∑ j ∈ Finset.range (d + 1),
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i b) *
    (2 * (1 + R)) ^ (n + 1) * cSum
  have hK_nonneg : 0 ≤ K_d := mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (by positivity)) hcSum
  refine ⟨K_d, hK_nonneg, fun φ' j hj y ↦ ?_⟩
  obtain ⟨x, hx, m, rfl⟩ := exists_shift_mem_piCube y
  let Fφ : EuclideanSpace ℝ (Fin n) → ℂ := fun w ↦ ∑' l : Fin n → ℤ, φ' (w + twoPiVec l)
  have hiter_shift : iteratedFDeriv ℝ j Fφ (x + twoPiVec m) = iteratedFDeriv ℝ j Fφ x := by
    have hshift_eq : Fφ = fun z ↦ Fφ (z - twoPiVec m) := funext fun z ↦ by
      dsimp only [Fφ]; conv_lhs => rw [show z = (z - twoPiVec m) + twoPiVec m by abel]
      exact hF_per φ' (z - twoPiVec m) m
    conv_lhs => rw [hshift_eq]
    rw [iteratedFDeriv_comp_sub j (twoPiVec m) (x + twoPiVec m), add_sub_cancel_right]
  change ‖iteratedFDeriv ℝ j Fφ (x + twoPiVec m)‖ ≤ _
  rw [hiter_shift, ((hFG_eq φ' hx).iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_tsum_apply (f := termFn φ') (N := (⊤ : ℕ∞))
      (v := fun k l ↦ termBound φ' k * ((1 + ‖l‖) ^ (n + 1))⁻¹) (hterm_smooth φ')
      (fun _ _ ↦ (summable_inv_one_add_norm_pow_int n).mul_left _)
      (fun k l z _ ↦ hterm_le φ' k l z) (mod_cast le_top)]
  have hsum_norm : Summable fun l : Fin n → ℤ ↦ ‖iteratedFDeriv ℝ j (termFn φ' l) x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ hterm_le φ' j l x)
      ((summable_inv_one_add_norm_pow_int n).mul_left _)
  refine (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum (fun l ↦ hterm_le φ' j l x)
      ((summable_inv_one_add_norm_pow_int n).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  have hsup_mono : (Finset.Iic (n + 1, j)).sup
      (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ' ≤
      (Finset.Iic (n + 1, d)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ' :=
    Seminorm.le_def.1 (Finset.sup_mono (Finset.Iic_subset_Iic.2 (Prod.mk_le_mk.2 ⟨le_rfl, hj⟩))) φ'
  have hbin_le := Finset.single_le_sum
    (f := fun r ↦ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i b)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  dsimp only [termBound, K_d, cSum]
  calc (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i b) *
        ((2 * (1 + R)) ^ (n + 1) * (Finset.Iic (n + 1, j)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ') * cSum
      ≤ (∑ r ∈ Finset.range (d + 1),
          ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i b) *
        ((2 * (1 + R)) ^ (n + 1) * (Finset.Iic (n + 1, d)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ') * cSum := by gcongr
    _ = K_d * (Finset.Iic (n + 1, d)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ' := by dsimp only [K_d]; ring

private def torusSection (z : Torus n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.pi * (AddCircle.equivIco 1 0 (torusEquivUnitAddTorus n z i) : ℝ)
private theorem torusCover_eq_iff {x y : EuclideanSpace ℝ (Fin n)} :
    torusCover x = torusCover y ↔ ∃ m : Fin n → ℤ, y = x + twoPiVec m := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← (torusEquivUnitAddTorus n).injective.eq_iff, torusEquivUnitAddTorus_torusCover,
    torusEquivUnitAddTorus_torusCover, TauCeti.UnitAddTorus.coe_eq_coe_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · ext i; have hi := congr_fun hm i; dsimp only [Pi.add_apply] at hi
    rw [PiLp.add_apply, twoPiVec_apply]
    have hmul := congrArg ((2 * Real.pi) * ·) hi; field_simp at hmul ⊢; linarith
  · funext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hm
    simp only [PiLp.add_apply, twoPiVec_apply] at hi; dsimp only [Pi.add_apply]; rw [hi]; field_simp
private theorem torusCover_torusSection (z : Torus n) : torusCover (torusSection z) = z := by
  apply (torusEquivUnitAddTorus n).injective; rw [torusEquivUnitAddTorus_torusCover]; ext i
  dsimp only [torusSection]
  rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), AddCircle.coe_equivIco]
private theorem liftToRn_comp_torusSection {α : Type*} {F : EuclideanSpace ℝ (Fin n) → α}
    (hper : ∀ x (m : Fin n → ℤ), F (x + twoPiVec m) = F x) :
    liftToRn (fun z : Torus n ↦ F (torusSection z)) = F := funext fun x ↦ by
  rw [liftToRn_apply]
  obtain ⟨m, hm⟩ := torusCover_eq_iff.1 (torusCover_torusSection (torusCover x)).symm
  rw [hm, hper]

private def periodizeRaw (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : ℂ := ∑' m : Fin n → ℤ, φ (x + twoPiVec m)
private theorem periodizeRaw_add_twoPiVec (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) (m : Fin n → ℤ) :
    periodizeRaw φ (x + twoPiVec m) = periodizeRaw φ x := by
  dsimp only [periodizeRaw]
  rw [show (fun l : Fin n → ℤ ↦ φ (x + twoPiVec m + twoPiVec l)) =
    fun l ↦ φ (x + twoPiVec (m + l)) from funext fun _ ↦ by rw [add_assoc, twoPiVec_add]]
  exact (Equiv.addLeft m).tsum_eq fun l ↦ φ (x + twoPiVec l)
private def schwartzPeriodizeFun (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : SmoothTorus n where
  toFun z := periodizeRaw φ (torusSection z)
  smooth' := by
    rw [liftToRn_comp_torusSection (periodizeRaw_add_twoPiVec φ)]
    exact contDiff_and_bound_periodizeRaw.1 φ
private theorem liftToRn_schwartzPeriodizeFun (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    liftToRn (schwartzPeriodizeFun φ) = periodizeRaw φ :=
  liftToRn_comp_torusSection (periodizeRaw_add_twoPiVec φ)

/-- `2π`-periodization of `φ ∈ 𝓢(ℝⁿ, ℂ)` into `schwartzPeriodize φ ∈ 𝓓(𝕋ⁿ)` with
`(schwartzPeriodize φ)(Π(x)) = ∑' m : ℤⁿ, φ(x + 2π m)`. -/
def schwartzPeriodize : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] SmoothTorus n :=
  let L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] SmoothTorus n :=
    { toFun := schwartzPeriodizeFun
      map_add' := fun φ ψ ↦ SmoothTorus.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := surjective_torusCover n z
        rw [SmoothTorus.coe_add, ← liftToRn_apply (schwartzPeriodizeFun (φ + ψ)),
          ← liftToRn_apply (schwartzPeriodizeFun φ), ← liftToRn_apply (schwartzPeriodizeFun ψ),
          liftToRn_schwartzPeriodizeFun, liftToRn_schwartzPeriodizeFun,
          liftToRn_schwartzPeriodizeFun]
        exact (summable_schwartz_translate φ x).tsum_add (summable_schwartz_translate ψ x)
      map_smul' := fun c φ ↦ SmoothTorus.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := surjective_torusCover n z
        rw [RingHom.id_apply, SmoothTorus.coe_smul, ← liftToRn_apply (schwartzPeriodizeFun (c • φ)),
          ← liftToRn_apply (schwartzPeriodizeFun φ), liftToRn_schwartzPeriodizeFun,
          liftToRn_schwartzPeriodizeFun]
        exact tsum_mul_left }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ)
      (withSeminorms_torusSeminormFamily n) L <| Seminorm.IsBounded.of_real fun d ↦ by
        obtain ⟨C, _, hC⟩ := contDiff_and_bound_periodizeRaw (n := n) |>.2 d
        refine ⟨Finset.Iic (n + 1, d), C, fun φ ↦ ?_⟩
        rw [torusSeminormFamily_apply]; refine torusSeminorm_le_iff.2 fun j hj y ↦ ?_
        change ‖iteratedFDeriv ℝ j (liftToRn (schwartzPeriodizeFun φ)) y‖ ≤ _
        rw [liftToRn_schwartzPeriodizeFun]; exact hC φ j hj y }

/-- Lift of `schwartzPeriodize φ` to `ℝⁿ` is the lattice sum `∑' m : ℤⁿ, φ(x + 2π m)`. -/
theorem liftToRn_schwartzPeriodize (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftToRn (schwartzPeriodize φ) x =
      ∑' m : Fin n → ℤ, φ (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))) :=
  congrFun (liftToRn_schwartzPeriodizeFun φ) x
@[simp] theorem schwartzPeriodize_torusCover (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    schwartzPeriodize φ (torusCover x) =
      ∑' m : Fin n → ℤ, φ (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))) := by
  rw [← liftToRn_apply (schwartzPeriodize φ), liftToRn_schwartzPeriodize]
/-- `schwartzPeriodize` is invariant under shifts in `2π ℤⁿ`. -/
@[simp] theorem schwartzPeriodize_schwartzShift (m : Fin n → ℤ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzPeriodize (schwartzShift (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))) φ) =
      schwartzPeriodize φ := by
  ext z; obtain ⟨x, rfl⟩ := surjective_torusCover n z
  rw [schwartzPeriodize_torusCover, schwartzPeriodize_torusCover]
  change ∑' l : Fin n → ℤ, (schwartzShift (twoPiVec m) φ) (x + twoPiVec l) =
    ∑' l : Fin n → ℤ, φ (x + twoPiVec l)
  rw [show (fun l : Fin n → ℤ ↦ (schwartzShift (twoPiVec m) φ) (x + twoPiVec l)) =
      fun l ↦ φ (x + twoPiVec (l - m)) from
    funext fun _ ↦ by rw [schwartzShift_apply, add_sub_assoc, ← twoPiVec_sub]]
  exact (Equiv.subRight m).tsum_eq fun l ↦ φ (x + twoPiVec l)

private def twoPiLattice (n : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := Set.range (twoPiVec (n := n))
  zero_mem' := ⟨0, twoPiVec_zero⟩
  add_mem' := by rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact ⟨k + l, twoPiVec_add k l⟩
  neg_mem' := by rintro _ ⟨k, rfl⟩; exact ⟨-k, twoPiVec_neg k⟩
private def twoPiLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ twoPiLattice n :=
  Equiv.ofBijective (fun k ↦ ⟨twoPiVec k, k, rfl⟩)
    ⟨fun _ _ h ↦ twoPiVec_injective n (congrArg Subtype.val h),
     fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
private instance instCountableTwoPiLattice (n : ℕ) : Countable (twoPiLattice n) :=
  (twoPiLatticeEquiv n).countable_iff.mp inferInstance

private theorem isAddFundamentalDomain_piCubeIoc (n : ℕ) :
    IsAddFundamentalDomain (twoPiLattice n) (piCubeIoc n) volume := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine IsAddFundamentalDomain.mk' (measurableSet_piCubeIoc n).nullMeasurableSet fun x ↦ ?_
  let k : Fin n → ℤ := fun i ↦ -⌈(x i - Real.pi) / (2 * Real.pi)⌉
  have hmem : (⟨twoPiVec k, k, rfl⟩ : twoPiLattice n) +ᵥ x ∈ piCubeIoc n :=
    mem_piCubeIoc.2 fun i ↦ by
      change -Real.pi < (twoPiVec k + x) i ∧ (twoPiVec k + x) i ≤ Real.pi
      simp only [PiLp.add_apply, twoPiVec_apply, k, Int.cast_neg]
      have hle := (div_le_iff₀ hpi).1 (Int.le_ceil ((x i - Real.pi) / (2 * Real.pi)))
      have hlt := mul_lt_mul_of_pos_right
        (Int.ceil_lt_add_one ((x i - Real.pi) / (2 * Real.pi))) hpi
      rw [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at hlt
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨twoPiVec k, k, rfl⟩, hmem, ?_⟩
  rintro ⟨_, l, rfl⟩ hl; refine Subtype.ext (congrArg twoPiVec (funext fun i ↦ ?_))
  obtain ⟨hy1, hy2⟩ := mem_piCubeIoc.1 hl i
  change -Real.pi < (twoPiVec l + x) i at hy1; change (twoPiVec l + x) i ≤ Real.pi at hy2
  simp only [PiLp.add_apply, twoPiVec_apply] at hy1 hy2
  have hceil : ⌈(x i - Real.pi) / (2 * Real.pi)⌉ = -l i := Int.ceil_eq_iff.2
    ⟨(lt_div_iff₀ hpi).2 (by push_cast; linarith), (div_le_iff₀ hpi).2 (by push_cast; linarith)⟩
  simp [k, hceil]

/-- Pairing `regularDistOfSmooth (fourierBasisFn k)` with `schwartzPeriodize φ` equals
`fourierBasisTempered k φ`. -/
theorem regularDistOfSmooth_fourierBasisFn_schwartzPeriodize (k : Fin n → ℤ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    regularDistOfSmooth (fourierBasisFn k) (schwartzPeriodize φ) = fourierBasisTempered k φ := by
  rw [regularDistOfSmooth_apply, integral_torusMeasure_eq_setIntegral_piCube,
    fourierBasisTempered_apply]
  have hprod_int : Integrable (fun x ↦ φ x * fourierBasisLift k x) volume :=
    ((SchwartzMap.smulLeftCLM ℂ (fourierBasisLift k) φ).integrable (μ := volume)).congr
      (ae_of_all _ fun x ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (fourierBasisLift_hasTemperateGrowth k),
          smul_eq_mul, mul_comm])
  rw [(isAddFundamentalDomain_piCubeIoc n).integral_eq_tsum'' _ hprod_int,
    ← (twoPiLatticeEquiv n).tsum_eq]
  have hterm_eq (m : Fin n → ℤ) :
      (∫ x in piCubeIoc n,
        (φ (twoPiLatticeEquiv n m +ᵥ x) * fourierBasisLift k (twoPiLatticeEquiv n m +ᵥ x))) =
        ∫ x in piCube n, φ (x + twoPiVec m) * fourierBasisLift k x := by
    rw [setIntegral_congr_set (piCubeIoc_ae_eq_piCube n)]
    refine setIntegral_congr_fun (measurableSet_piCube n) fun x _ ↦ ?_
    change φ (twoPiVec m + x) * fourierBasisLift k (twoPiVec m + x) = _
    rw [add_comm (twoPiVec m) x, ← liftToRn_fourierBasisFn, liftToRn_add_twoPiVec]
  simp_rw [hterm_eq]
  have hl_fin : (∑' m : Fin n → ℤ,
      ∫⁻ x in piCube n, ‖φ (x + twoPiVec m) * fourierBasisLift k x‖ₑ) ≠ ⊤ := by
    have hl1 := (isAddFundamentalDomain_piCubeIoc n).lintegral_eq_tsum''
      (fun x ↦ ‖φ x * fourierBasisLift k x‖ₑ)
    rw [← (twoPiLatticeEquiv n).tsum_eq] at hl1
    have hl_term (m : Fin n → ℤ) :
        (∫⁻ x in piCube n, ‖φ (x + twoPiVec m) * fourierBasisLift k x‖ₑ) =
          ∫⁻ x in piCubeIoc n, ‖φ (twoPiLatticeEquiv n m +ᵥ x) *
            fourierBasisLift k (twoPiLatticeEquiv n m +ᵥ x)‖ₑ := by
      rw [setLIntegral_congr (piCubeIoc_ae_eq_piCube n).symm]
      refine setLIntegral_congr_fun (measurableSet_piCubeIoc n) fun x _ ↦ ?_
      change _ = ‖φ (twoPiVec m + x) * fourierBasisLift k (twoPiVec m + x)‖ₑ
      rw [add_comm (twoPiVec m) x, ← liftToRn_fourierBasisFn, liftToRn_add_twoPiVec]
    simp_rw [hl_term, ← hl1]; exact hprod_int.2.ne
  rw [← integral_tsum (f := fun (m : Fin n → ℤ) x ↦ φ (x + twoPiVec m) * fourierBasisLift k x)
    (fun _ ↦ ((φ.continuous.comp (continuous_id.add continuous_const)).mul
      (fourierBasisLift_hasTemperateGrowth k).1.continuous).aestronglyMeasurable) hl_fin]
  refine setIntegral_congr_fun (measurableSet_piCube n) fun x _ ↦ ?_
  rw [liftToRn_apply, mul_comm (fourierBasisFn k (torusCover x)),
    ← liftToRn_apply (schwartzPeriodize φ) x, ← liftToRn_apply (fourierBasisFn k) x,
    liftToRn_schwartzPeriodize, liftToRn_fourierBasisFn, ← tsum_mul_right]; rfl

private def pouDenominator (n : ℕ) : SmoothTorus n := schwartzPeriodize (cubeCutoffSchwartz n)
private theorem one_le_re_liftToRn_pouDenominator (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ (liftToRn (pouDenominator n) x).re := by
  rw [pouDenominator, liftToRn_schwartzPeriodize]
  have hsum_c := summable_schwartz_translate (cubeCutoffSchwartz n) x
  have hsum_r : Summable fun m : Fin n → ℤ ↦ cubeCutoffBump n (x + twoPiVec m) := by
    simpa [cubeCutoffSchwartz_apply] using Complex.reCLM.summable hsum_c
  have hre : (∑' m : Fin n → ℤ,
      cubeCutoffSchwartz n (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ)))).re =
      ∑' m : Fin n → ℤ, cubeCutoffBump n (x + twoPiVec m) := by
    change Complex.reCLM (∑' m : Fin n → ℤ, cubeCutoffSchwartz n (x + twoPiVec m)) = _
    rw [Complex.reCLM.map_tsum hsum_c]; rfl
  rw [hre]; obtain ⟨y, hy, m₀, hxm⟩ := exists_shift_mem_piCube x
  have h1 : cubeCutoffBump n (x + twoPiVec (-m₀)) = 1 := by
    rw [show x + twoPiVec (-m₀) = y by rw [hxm, twoPiVec_neg]; abel]
    exact (cubeCutoffBump n).one_of_mem_closedBall <| mem_closedBall_zero_iff.2 <|
      (norm_le_of_mem_piCube hy).trans (by simp [cubeCutoffBump])
  rw [← h1]; exact hsum_r.le_tsum (-m₀) fun _ _ ↦ (cubeCutoffBump n).nonneg' _
private theorem liftToRn_pouDenominator_ne_zero (x : EuclideanSpace ℝ (Fin n)) :
    liftToRn (pouDenominator n) x ≠ 0 := by
  intro h0; have := one_le_re_liftToRn_pouDenominator x; rw [h0, Complex.zero_re] at this; linarith

private def pouCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let hc : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        cubeCutoffSchwartz n x * (liftToRn (pouDenominator n) x)⁻¹) :=
    ((cubeCutoffBump n).hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  hc.toSchwartzMap <| ((cubeCutoffSchwartz n).smooth ⊤).mul
    ((pouDenominator n).smooth.inv liftToRn_pouDenominator_ne_zero)
private theorem pouCutoff_apply (x : EuclideanSpace ℝ (Fin n)) :
    pouCutoff n x = cubeCutoffSchwartz n x * (liftToRn (pouDenominator n) x)⁻¹ := rfl
private theorem pouCutoff_eventuallyEq_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (cubeCutoffBump n).rOut) :
    (pouCutoff n : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[𝓝 x] 0 := by
  filter_upwards [cubeCutoffSchwartz_eventuallyEq_zero hx] with y hy
  change cubeCutoffSchwartz n y * _ = 0; rw [hy, Pi.zero_apply, zero_mul]
private theorem schwartzPeriodize_pouCutoff (n : ℕ) : schwartzPeriodize (pouCutoff n) = 1 := by
  ext z; obtain ⟨x, rfl⟩ := surjective_torusCover n z
  rw [schwartzPeriodize_torusCover, SmoothTorus.coe_one,
    show (fun m : Fin n → ℤ ↦
        pouCutoff n (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ)))) =
      fun m ↦ cubeCutoffSchwartz n (x + twoPiVec m) * (liftToRn (pouDenominator n) x)⁻¹ from
      funext fun m ↦ by
        change pouCutoff n (x + twoPiVec m) = _; rw [pouCutoff_apply, liftToRn_add_twoPiVec],
    tsum_mul_right,
    show (∑' m : Fin n → ℤ, cubeCutoffSchwartz n (x + twoPiVec m)) =
      liftToRn (pouDenominator n) x by rw [pouDenominator, liftToRn_schwartzPeriodize]; rfl]
  exact mul_inv_cancel₀ (liftToRn_pouDenominator_ne_zero x)

private def unperiodizeBnd (n k m : ℕ) : ℝ :=
  (cubeCutoffBump n).rOut ^ k * ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (pouCutoff n)
private theorem unperiodizeBnd_nonneg (k m : ℕ) : 0 ≤ unperiodizeBnd n k m :=
  mul_nonneg (pow_nonneg (cubeCutoffBump n).rOut_pos.le k) <|
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
private theorem unperiodizeLift_bound (k m : ℕ) (f : SmoothTorus n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y ↦ pouCutoff n y * liftToRn f y) x‖ ≤
      unperiodizeBnd n k m * torusSeminorm n m f := by
  let χ := pouCutoff n; let R := (cubeCutoffBump n).rOut
  have hR0 : 0 ≤ R := (cubeCutoffBump n).rOut_pos.le
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    have hpow : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg x) hxR k
    have hleib := norm_iteratedFDeriv_mul_le (χ.smooth m)
      (f.smooth.of_le (mod_cast le_top)) x le_rfl
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y ↦ χ y * liftToRn f y) x‖
        ≤ R ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (m - i) (liftToRn f) x‖ :=
          mul_le_mul hpow hleib (norm_nonneg _) (pow_nonneg hR0 k)
      _ ≤ R ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            SchwartzMap.seminorm ℝ 0 i χ * torusSeminorm n m f :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            have h1 := χ.norm_iteratedFDeriv_le_seminorm ℝ i x
            have h2 := norm_iteratedFDeriv_le_torusSeminorm (Nat.sub_le m i) f x; gcongr)
            (pow_nonneg hR0 k)
      _ = unperiodizeBnd n k m * torusSeminorm n m f := by
          dsimp only [unperiodizeBnd, χ, R]; rw [← Finset.sum_mul, mul_assoc]
  · have h0 : (fun y ↦ χ y * liftToRn f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [pouCutoff_eventuallyEq_zero hx] with y hy
      change pouCutoff n y * _ = 0; rw [hy, Pi.zero_apply, zero_mul]
    rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (unperiodizeBnd_nonneg k m) (apply_nonneg _ _)

private def unperiodizeLiftFun (f : SmoothTorus n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun x := pouCutoff n x * liftToRn f x
  smooth' := ((pouCutoff n).smooth ⊤).mul f.smooth
  decay' k m := ⟨unperiodizeBnd n k m * torusSeminorm n m f, unperiodizeLift_bound k m f⟩
private theorem unperiodizeLiftFun_apply (f : SmoothTorus n) (x : EuclideanSpace ℝ (Fin n)) :
    unperiodizeLiftFun f x = pouCutoff n x * liftToRn f x := rfl

/-- Smooth right-inverse to `schwartzPeriodize`: multiplies `liftToRn f` by a fixed smooth
compactly supported partition-of-unity cutoff `χ` with `schwartzPeriodize χ = 1`. -/
def unperiodizeLift : SmoothTorus n →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let L : SmoothTorus n →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    { toFun := unperiodizeLiftFun
      map_add' := fun _ _ ↦ SchwartzMap.ext fun _ ↦ by simp [unperiodizeLiftFun_apply, mul_add]
      map_smul' := fun _ _ ↦ SchwartzMap.ext fun _ ↦ by
        simp [unperiodizeLiftFun_apply, mul_left_comm] }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded
      (withSeminorms_torusSeminormFamily n)
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ) L <|
      Seminorm.IsBounded.of_real fun ⟨k, m⟩ ↦ ⟨{m}, unperiodizeBnd n k m, fun f ↦ by
        rw [schwartzSeminormFamily_apply, Finset.sup_singleton, torusSeminormFamily_apply]
        exact SchwartzMap.seminorm_le_bound ℂ k m (unperiodizeLiftFun f)
          (mul_nonneg (unperiodizeBnd_nonneg k m) (apply_nonneg _ _))
          (unperiodizeLift_bound k m f)⟩ }
private theorem unperiodizeLift_apply_private (f : SmoothTorus n)
    (x : EuclideanSpace ℝ (Fin n)) : unperiodizeLift f x = pouCutoff n x * liftToRn f x := rfl
@[simp] theorem schwartzPeriodize_unperiodizeLift (f : SmoothTorus n) :
    schwartzPeriodize (unperiodizeLift f) = f := by
  ext z; obtain ⟨x, rfl⟩ := surjective_torusCover n z
  rw [schwartzPeriodize_torusCover, show (fun m : Fin n → ℤ ↦
      unperiodizeLift f (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ)))) =
      fun m ↦ pouCutoff n (x + twoPiVec m) * liftToRn f x from funext fun m ↦ by
    change unperiodizeLift f (x + twoPiVec m) = _
    rw [unperiodizeLift_apply_private, liftToRn_add_twoPiVec], tsum_mul_right]
  have h1 := congrArg (fun g : SmoothTorus n ↦ g (torusCover x)) (schwartzPeriodize_pouCutoff n)
  rw [schwartzPeriodize_torusCover, SmoothTorus.coe_one] at h1
  change (∑' m : Fin n → ℤ,
    pouCutoff n (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ)))) *
      liftToRn f x = f (torusCover x)
  rw [h1, one_mul, liftToRn_apply]

private theorem hasSum_schwartzMap_of_bound {ψ : (Fin n → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {Φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hpt : ∀ x, HasSum (fun m ↦ ψ m x) (Φ x))
    (hbd : ∀ k j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (ψ m) x‖ ≤ C * ((1 + ‖m‖) ^ (n + 1))⁻¹) :
    HasSum ψ Φ := by
  rw [HasSum, SummationFilter.unconditional_filter,
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ).tendsto_nhds]
  rintro ⟨k, j⟩ ε hε; choose C hC0 hC using fun k' j' ↦ hbd k' j'
  have hsum_w : Summable fun m : Fin n → ℤ ↦ C k j * ((1 + ‖m‖) ^ (n + 1))⁻¹ :=
    (summable_inv_one_add_norm_pow_int n).mul_left (C k j)
  let totalW : ℝ := ∑' m : Fin n → ℤ, C k j * ((1 + ‖m‖) ^ (n + 1))⁻¹
  have htend : Tendsto (fun s : Finset (Fin n → ℤ) ↦
      ∑' m : {m // m ∉ s}, C k j * ((1 + ‖m.1‖) ^ (n + 1))⁻¹) atTop (𝓝 0) := by
    have hsub (s : Finset (Fin n → ℤ)) :
        (∑' m : {m // m ∉ s}, C k j * ((1 + ‖m.1‖) ^ (n + 1))⁻¹) =
          totalW - ∑ m ∈ s, C k j * ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
      dsimp only [totalW]; linarith [hsum_w.sum_add_tsum_subtype_compl s]
    simp_rw [hsub, ← sub_self totalW]; exact (tendsto_const_nhds (x := totalW)).sub hsum_w.hasSum
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with s hs
  rw [schwartzSeminormFamily_apply, ← map_neg_eq_map, neg_sub]
  refine (SchwartzMap.seminorm_le_bound ℂ k j (Φ - ∑ m ∈ s, ψ m)
    (tsum_nonneg fun _ ↦ mul_nonneg (hC0 k j) (by positivity)) fun x ↦ ?_).trans_lt hs
  have hdiff_fn : (⇑(Φ - ∑ m ∈ s, ψ m) : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun y ↦ ∑' m : {m // m ∉ s}, ψ m.1 y := funext fun y ↦ by
    simp only [sub_apply, sum_apply]
    rw [← (hpt y).tsum_eq, ← (hpt y).summable.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  rw [hdiff_fn, iteratedFDeriv_tsum_apply (f := fun (m : {m // m ∉ s}) y ↦ ψ m.1 y) (N := (⊤ : ℕ∞))
    (v := fun r (m : {m // m ∉ s}) ↦ C 0 r * ((1 + ‖m.1‖) ^ (n + 1))⁻¹)
    (fun m ↦ (ψ m.1).smooth ⊤)
    (fun r _ ↦ ((summable_inv_one_add_norm_pow_int n).mul_left (C 0 r)).subtype _)
    (fun r m z _ ↦ by simpa using hC 0 r m.1 z) (mod_cast le_top)]
  have hsum_iter : Summable fun m : {m // m ∉ s} ↦ ‖iteratedFDeriv ℝ j (ψ m.1) x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa using hC 0 j m.1 x)
      (((summable_inv_one_add_norm_pow_int n).mul_left (C 0 j)).subtype _)
  calc ‖x‖ ^ k * ‖∑' m : {m // m ∉ s}, iteratedFDeriv ℝ j (ψ m.1) x‖
      ≤ ‖x‖ ^ k * ∑' m : {m // m ∉ s}, ‖iteratedFDeriv ℝ j (ψ m.1) x‖ := by
        gcongr; exact norm_tsum_le_tsum_norm hsum_iter
    _ = ∑' m : {m // m ∉ s}, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (ψ m.1) x‖ := tsum_mul_left.symm
    _ ≤ ∑' m : {m // m ∉ s}, C k j * ((1 + ‖m.1‖) ^ (n + 1))⁻¹ :=
        (hsum_iter.mul_left _).tsum_le_tsum (fun m ↦ hC k j m.1 x) (hsum_w.subtype _)

private theorem apply_unperiodizeLift_schwartzPeriodize
    {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : IsPeriodicTemperedDist u)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    u (unperiodizeLift (schwartzPeriodize φ)) = u φ := by
  let χ := pouCutoff n; let R := (cubeCutoffBump n).rOut
  have hR0 : 0 ≤ R := (cubeCutoffBump n).rOut_pos.le
  let ψ : (Fin n → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    fun m ↦ SchwartzMap.smulLeftCLM ℂ χ (schwartzShift (-twoPiVec m) φ)
  let η : (Fin n → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun m ↦ schwartzShift (twoPiVec m) (ψ m)
  have hψ_apply (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      ψ m x = χ x * φ (x + twoPiVec m) := by
    dsimp [ψ]; rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, schwartzShift_apply,
      sub_neg_eq_add, smul_eq_mul]
  have hη_apply (m : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) :
      η m y = χ (y - twoPiVec m) * φ y := by
    dsimp [η]; rw [schwartzShift_apply, hψ_apply, sub_add_cancel]
  have hsum_ψ : HasSum ψ (unperiodizeLift (schwartzPeriodize φ)) := by
    refine hasSum_schwartzMap_of_bound (fun x ↦ ?_) (fun k j ↦ ?_)
    · rw [unperiodizeLift_apply_private, liftToRn_schwartzPeriodize]
      exact ((summable_schwartz_translate φ x).hasSum.mul_left (χ x)).congr_fun
        fun m ↦ hψ_apply m x
    · let C : ℝ := unperiodizeBnd n k j * ((2 * (1 + R)) ^ (n + 1) *
        (Finset.Iic (n + 1, j)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ)
      have hC0 : 0 ≤ C := mul_nonneg (unperiodizeBnd_nonneg k j)
        (mul_nonneg (by positivity) (apply_nonneg _ _))
      refine ⟨C, hC0, fun m x ↦ ?_⟩
      rw [show (ψ m : EuclideanSpace ℝ (Fin n) → ℂ) = fun z ↦ χ z * φ (z + twoPiVec m) from
        funext (hψ_apply m)]
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
        have hpow : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg x) hxR k
        have htr : ContDiff ℝ j (fun z ↦ φ (z + twoPiVec m)) :=
          (φ.smooth j).comp (contDiff_id.add contDiff_const)
        have hleib := norm_iteratedFDeriv_mul_le (χ.smooth j) htr x le_rfl
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun z ↦ χ z * φ (z + twoPiVec m)) x‖
            ≤ R ^ k * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i χ x‖ *
                ‖iteratedFDeriv ℝ (j - i) (fun z ↦ φ (z + twoPiVec m)) x‖ :=
              mul_le_mul hpow hleib (norm_nonneg _) (pow_nonneg hR0 k)
          _ ≤ R ^ k * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                SchwartzMap.seminorm ℝ 0 i χ *
                (((2 * (1 + R)) ^ (n + 1) * (Finset.Iic (n + 1, j)).sup
                  (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ) *
                  ((1 + ‖m‖) ^ (n + 1))⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                rw [iteratedFDeriv_comp_add_right]
                have h1 := χ.norm_iteratedFDeriv_le_seminorm ℝ i x
                have h2 := norm_iteratedFDeriv_translate_le hR0 φ (Nat.sub_le j i) hxR m
                gcongr) (pow_nonneg hR0 k)
          _ = C * ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
              dsimp only [C, unperiodizeBnd, χ, R]; rw [← Finset.sum_mul]; ring
      · have h0 : (fun z ↦ χ z * φ (z + twoPiVec m)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [pouCutoff_eventuallyEq_zero hx] with z hz
          change pouCutoff n z * _ = 0; rw [hz, Pi.zero_apply, zero_mul]
        rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
          mul_zero]
        exact mul_nonneg hC0 (by positivity)
  have hsum_η : HasSum η φ := by
    refine hasSum_schwartzMap_of_bound (fun y ↦ ?_) (fun k j ↦ ?_)
    · have hχ1 := congrArg (fun g : SmoothTorus n ↦ g (torusCover y))
        (schwartzPeriodize_pouCutoff n)
      rw [schwartzPeriodize_torusCover, SmoothTorus.coe_one] at hχ1
      have hhas_pos : HasSum (fun m : Fin n → ℤ ↦ χ (y + twoPiVec m)) 1 := by
        have hs := (summable_schwartz_translate χ y).hasSum
        rwa [show (∑' m : Fin n → ℤ, χ (y + twoPiVec m)) = 1 from hχ1] at hs
      have hhas_neg : HasSum (fun m : Fin n → ℤ ↦ χ (y - twoPiVec m)) 1 :=
        ((Equiv.neg (Fin n → ℤ)).hasSum_iff.2 hhas_pos).congr_fun fun m ↦ by
          simp [twoPiVec_neg, sub_eq_add_neg]
      simpa only [hη_apply, one_mul] using hhas_neg.mul_right (φ y)
    · let S_φ := (Finset.Iic (k + n + 1, j)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ
      let C : ℝ := (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i χ) *
        ((1 + R) ^ (n + 1) * (2 ^ (k + n + 1) * S_φ))
      have hC0 : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (apply_nonneg _ _)))
      refine ⟨C, hC0, fun m y ↦ ?_⟩
      rw [show (η m : EuclideanSpace ℝ (Fin n) → ℂ) = fun z ↦ χ (z + -twoPiVec m) * φ z from
        funext fun z ↦ by rw [hη_apply, sub_eq_add_neg]]
      by_cases hy : y + -twoPiVec m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · have hyR : ‖y + -twoPiVec m‖ ≤ R := mem_closedBall_zero_iff.1 hy
        have hpeetre : 1 + ‖m‖ ≤ (1 + R) * (1 + ‖y‖) := by
          simpa using one_add_norm_le_of_norm_le hR0 hyR m
        have hdecay (i : ℕ) :
            ‖y‖ ^ k * ‖iteratedFDeriv ℝ (j - i) φ y‖ ≤
              ((1 + R) ^ (n + 1) * (2 ^ (k + n + 1) * S_φ)) * ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          have hp := pow_le_pow_left₀ (by positivity) hpeetre (n + 1)
          have hyk : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg y) (by linarith) k
          have hsch : (1 + ‖y‖) ^ (k + n + 1) * ‖iteratedFDeriv ℝ (j - i) φ y‖ ≤
              2 ^ (k + n + 1) * S_φ :=
            SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + n + 1, j)) le_rfl
              (Nat.sub_le j i) φ y
          calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ (j - i) φ y‖ * (1 + ‖m‖) ^ (n + 1)
              ≤ (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ (j - i) φ y‖ *
                  ((1 + R) ^ (n + 1) * (1 + ‖y‖) ^ (n + 1)) := by rw [← mul_pow]; gcongr
            _ = (1 + R) ^ (n + 1) *
                  ((1 + ‖y‖) ^ (k + n + 1) * ‖iteratedFDeriv ℝ (j - i) φ y‖) := by
                rw [pow_add]; ring
            _ ≤ (1 + R) ^ (n + 1) * (2 ^ (k + n + 1) * S_φ) :=
                mul_le_mul_of_nonneg_left hsch (by positivity)
        have htr : ContDiff ℝ j (fun z ↦ χ (z + -twoPiVec m)) :=
          (χ.smooth j).comp (contDiff_id.add contDiff_const)
        have hleib := norm_iteratedFDeriv_mul_le htr (φ.smooth j) y le_rfl
        calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ j (fun z ↦ χ (z + -twoPiVec m) * φ z) y‖
            ≤ ‖y‖ ^ k * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun z ↦ χ (z + -twoPiVec m)) y‖ *
                ‖iteratedFDeriv ℝ (j - i) φ y‖ := by gcongr
          _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i χ (y + -twoPiVec m)‖ *
                (‖y‖ ^ k * ‖iteratedFDeriv ℝ (j - i) φ y‖) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [iteratedFDeriv_comp_add_right]; ring
          _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i χ *
                (((1 + R) ^ (n + 1) * (2 ^ (k + n + 1) * S_φ)) *
                  ((1 + ‖m‖) ^ (n + 1))⁻¹) := Finset.sum_le_sum fun i _ ↦ by
              have h1 := χ.norm_iteratedFDeriv_le_seminorm ℝ i (y + -twoPiVec m)
              have h2 := hdecay i; gcongr
          _ = C * ((1 + ‖m‖) ^ (n + 1))⁻¹ := by
              dsimp only [C]; rw [← Finset.sum_mul]; ring
      · have h0 : (fun z ↦ χ (z + -twoPiVec m) * φ z) =ᶠ[𝓝 y] 0 := by
          have hc : ContinuousAt (fun z ↦ z + -twoPiVec m) y := by fun_prop
          filter_upwards [hc.eventually (pouCutoff_eventuallyEq_zero hy)] with z hz
          change pouCutoff n (z + -twoPiVec m) * _ = 0; rw [hz, Pi.zero_apply, zero_mul]
        rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
          mul_zero]
        exact mul_nonneg hC0 (by positivity)
  refine (hsum_ψ.map u.toLinearMap.toAddMonoidHom u.continuous).unique
    ((hsum_η.map u.toLinearMap.toAddMonoidHom u.continuous).congr_fun fun m ↦ ?_)
  change u (ψ m) = u (schwartzShift (twoPiVec m) (ψ m))
  have hm := congrArg (fun w : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ↦ w (ψ m)) (hu (-m)).symm
  rw [distShift_apply, show -(WithLp.toLp 2 fun i : Fin n ↦ 2 * Real.pi * ((-m) i : ℝ)) =
    twoPiVec m by ext i; simp [twoPiVec_apply]] at hm; exact hm

/-- Periodization of `u ∈ 𝓓'(𝕋ⁿ)` to `G(u) = ũ ∈ 𝓢'(ℝⁿ, ℂ)`:
`(periodizeDist u)(φ) = u(schwartzPeriodize φ)`. -/
def periodizeDist : PeriodicDist n →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ schwartzPeriodize
theorem periodizeDist_def :
    periodizeDist (n := n) = PointwiseConvergenceCLM.precomp ℂ schwartzPeriodize := (rfl)
@[simp] theorem periodizeDist_apply (u : PeriodicDist n) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    periodizeDist u φ = u (schwartzPeriodize φ) := (rfl)
/-- Every periodized distribution `periodizeDist u` belongs to `𝒮'_{2π}(ℝⁿ)`. -/
theorem isPeriodicTemperedDist_periodizeDist (u : PeriodicDist n) :
    IsPeriodicTemperedDist (periodizeDist u) := by
  intro m; ext φ
  rw [distShift_apply, periodizeDist_apply, periodizeDist_apply,
    show -(WithLp.toLp 2 fun i : Fin n ↦ 2 * Real.pi * (m i : ℝ)) =
      WithLp.toLp 2 fun i ↦ 2 * Real.pi * ((-m) i : ℝ) by ext i; simp,
    schwartzPeriodize_schwartzShift]
/-- Periodization sends the regular torus basis element `𝐟_k` to `𝐠_k ∈ 𝒮'_{2π}(ℝⁿ)`. -/
@[simp] theorem periodizeDist_fourierBasisFn (k : Fin n → ℤ) :
    periodizeDist (regularDistOfSmooth (fourierBasisFn k)) = fourierBasisTempered k :=
  ContinuousLinearMap.ext (regularDistOfSmooth_fourierBasisFn_schwartzPeriodize k)
/-- Weak-* Fourier series expansion `G(u) = ∑_{k ∈ ℤⁿ} c_k(u) • 𝐠_k` in `𝓢'(ℝⁿ, ℂ)`. -/
theorem hasSum_periodizeDist (u : PeriodicDist n) :
    HasSum (fun k : Fin n → ℤ ↦ distFourierCoeff u k • fourierBasisTempered k)
      (periodizeDist u) := by
  refine ((hasSum_fourierSeries_periodicDist u).map
    periodizeDist.toLinearMap.toAddMonoidHom periodizeDist.continuous).congr_fun fun k ↦ ?_
  change _ = periodizeDist (distFourierCoeff u k • regularDistOfSmooth (fourierBasisFn k))
  rw [map_smul, periodizeDist_fourierBasisFn]

/-- Continuous linear map `unperiodizeDist : 𝓢'(ℝⁿ, ℂ) →L[ℂ] 𝓓'(𝕋ⁿ)` restricting onto
`𝒮'_{2π}(ℝⁿ)` as the inverse `G⁻¹` of `periodizeDist`. -/
def unperiodizeDist : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] PeriodicDist n :=
  PointwiseConvergenceCLM.precomp ℂ unperiodizeLift
theorem unperiodizeDist_def :
    unperiodizeDist (n := n) = PointwiseConvergenceCLM.precomp ℂ unperiodizeLift := (rfl)
@[simp] theorem unperiodizeDist_apply (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (f : SmoothTorus n) :
    unperiodizeDist u f = u (unperiodizeLift f) := (rfl)
@[simp] theorem unperiodizeDist_periodizeDist (u : PeriodicDist n) :
    unperiodizeDist (periodizeDist u) = u := by
  ext f; rw [unperiodizeDist_apply, periodizeDist_apply, schwartzPeriodize_unperiodizeLift]
theorem periodizeDist_unperiodizeDist {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : IsPeriodicTemperedDist u) : periodizeDist (unperiodizeDist u) = u :=
  ContinuousLinearMap.ext (apply_unperiodizeLift_schwartzPeriodize hu)
@[simp] theorem unperiodizeDist_fourierBasisTempered (k : Fin n → ℤ) :
    unperiodizeDist (fourierBasisTempered k) = regularDistOfSmooth (fourierBasisFn k) := by
  rw [← periodizeDist_fourierBasisFn, unperiodizeDist_periodizeDist]

/-- Every sequence `d` of at most polynomial growth synthesizes `u₀ ∈ 𝒮'_{2π}(ℝⁿ)` as the weak-*
sum `∑_{k ∈ ℤⁿ} d_k • 𝐠_k`. -/
theorem exists_periodicTemperedDist_of_hasPolyGrowth {d : (Fin n → ℤ) → ℂ}
    (hd : HasPolyGrowth d) :
    ∃ u₀ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ),
      IsPeriodicTemperedDist u₀ ∧
        HasSum (fun k : Fin n → ℤ ↦ d k • fourierBasisTempered k) u₀ := by
  obtain ⟨v₀, ⟨_, hv₀⟩, _⟩ := exists_periodicDist_of_hasPolyGrowth hd
  exact ⟨periodizeDist v₀, isPeriodicTemperedDist_periodizeDist v₀,
    by simpa only [hv₀] using hasSum_periodizeDist v₀⟩

/-- Fourier characterization of `2π`-periodic tempered distributions `u ∈ 𝒮'(ℝⁿ, ℂ)`:
equivalence of `(1)` `2π`-periodicity, `(2)` weak-* Fourier expansion with polynomially bounded
coefficients, and `(3)` existence of `v ∈ 𝓓'(𝕋ⁿ)` whose weak-* trigonometric expansions transfer
to `u`. -/
theorem periodization_of_toric_D_prime_tfae (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    List.TFAE
      [IsPeriodicTemperedDist u,
       ∃ d : (Fin n → ℤ) → ℂ,
         HasPolyGrowth d ∧ HasSum (fun k : Fin n → ℤ ↦ d k • fourierBasisTempered k) u,
       ∃ v : PeriodicDist n, ∀ D : (Fin n → ℤ) → ℂ,
         HasSum (fun k : Fin n → ℤ ↦ D k • regularDistOfSmooth (fourierBasisFn k)) v →
           HasSum (fun k : Fin n → ℤ ↦ D k • fourierBasisTempered k) u] := by
  tfae_have 1 → 3 := fun hu ↦ ⟨unperiodizeDist u, fun D hD ↦ by
    rw [← periodizeDist_unperiodizeDist hu]
    refine (hD.map periodizeDist.toLinearMap.toAddMonoidHom periodizeDist.continuous).congr_fun
      fun k ↦ ?_
    change _ = periodizeDist (D k • regularDistOfSmooth (fourierBasisFn k))
    rw [map_smul, periodizeDist_fourierBasisFn]⟩
  tfae_have 3 → 2 := fun ⟨v, hv⟩ ↦
    ⟨distFourierCoeff v, hasPolyGrowth_distFourierCoeff v,
      hv (distFourierCoeff v) (hasSum_fourierSeries_periodicDist v)⟩
  tfae_have 2 → 1 := fun ⟨d, _, hsum⟩ ↦ by
    rw [← mem_periodicTemperedDistSubmodule]
    exact (isClosed_periodicTemperedDistSubmodule n).mem_of_tendsto hsum
      (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (d k)
        (mem_periodicTemperedDistSubmodule.2 (isPeriodicTemperedDist_fourierBasisTempered k)))
  tfae_finish

/-- The canonical `ℂ`-linear homeomorphism `G : 𝓓'(𝕋ⁿ) ≃L[ℂ] 𝒮'_{2π}(ℝⁿ)`. -/
def periodizationEquiv (n : ℕ) : PeriodicDist n ≃L[ℂ] periodicTemperedDistSubmodule n :=
  ContinuousLinearEquiv.equivOfInverse
    (periodizeDist.codRestrict (periodicTemperedDistSubmodule n)
      isPeriodicTemperedDist_periodizeDist)
    (unperiodizeDist.comp (periodicTemperedDistSubmodule n).subtypeL)
    unperiodizeDist_periodizeDist fun u ↦ Subtype.ext (periodizeDist_unperiodizeDist u.2)
@[simp] theorem coe_periodizationEquiv_apply (u : PeriodicDist n) :
    (periodizationEquiv n u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = periodizeDist u := (rfl)
@[simp] theorem periodizationEquiv_symm_apply (u : periodicTemperedDistSubmodule n) :
    (periodizationEquiv n).symm u = unperiodizeDist u.1 := (rfl)

/-! ### Section 4: Unitary Fourier transform and Bessel operator `J_s` on `𝓢` and `𝓢'` -/

private def scaleInvTwoPiCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (2 * Real.pi)⁻¹
    (by positivity)).toContinuousLinearEquiv
private def paperFourierSchwartzCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE n) ∘L
      FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
private def paperFourierInvSchwartzCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE n) ∘L
      FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
private theorem paperFourierSchwartzCLM_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : paperFourierSchwartzCLM n f x =
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) ((2 * Real.pi)⁻¹ • x) := by
  simp [paperFourierSchwartzCLM, scaleInvTwoPiCLE, SchwartzMap.fourier_coe]
private theorem paperFourierInvSchwartzCLM_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : paperFourierInvSchwartzCLM n f x =
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      (𝓕⁻ (f : EuclideanSpace ℝ (Fin n) → ℂ)) ((2 * Real.pi)⁻¹ • x) := by
  simp [paperFourierInvSchwartzCLM, scaleInvTwoPiCLE, SchwartzMap.fourierInv_coe]

private theorem two_pi_inv_jacobian_cancel (n : ℕ) :
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((|((2 * Real.pi)⁻¹ : ℝ) ^ n|⁻¹ : ℝ) : ℂ)) = 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [inv_pow, abs_of_pos (inv_pos.2 (pow_pos hpi n)), inv_inv, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1; rw [← Real.rpow_add hpi, ← Real.rpow_natCast, ← Real.rpow_add hpi,
    show -(n : ℝ) / 2 + -(n : ℝ) / 2 + (n : ℝ) = 0 by ring, Real.rpow_zero]

private theorem paperFourierInv_paperFourier (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    paperFourierInvSchwartzCLM n (paperFourierSchwartzCLM n f) = f := by
  ext y; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE n)
    (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) f)
  change paperFourierInvSchwartzCLM n
    ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • g) y = f y
  rw [map_smul, smul_apply, smul_eq_mul, paperFourierInvSchwartzCLM_apply,
    show (g : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) ((2 * Real.pi)⁻¹ • x) from
      funext fun x ↦ by simp [g, scaleInvTwoPiCLE, SchwartzMap.fourier_coe],
    TauCeti.fourierInv_comp_smul _ (2 * Real.pi)⁻¹ ((2 * Real.pi)⁻¹ • y),
    finrank_euclideanSpace_fin, inv_inv, smul_smul, mul_inv_cancel₀ hpi, one_smul,
    Complex.real_smul, ← mul_assoc, ← mul_assoc]
  have hmul := two_pi_inv_jacobian_cancel n; rw [← mul_assoc] at hmul
  rw [hmul, one_mul, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

private theorem paperFourier_paperFourierInv (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    paperFourierSchwartzCLM n (paperFourierInvSchwartzCLM n f) = f := by
  ext y; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE n)
    (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) f)
  change paperFourierSchwartzCLM n
    ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • g) y = f y
  rw [map_smul, smul_apply, smul_eq_mul, paperFourierSchwartzCLM_apply,
    show (g : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ (𝓕⁻ (f : EuclideanSpace ℝ (Fin n) → ℂ)) ((2 * Real.pi)⁻¹ • x) from
      funext fun x ↦ by simp [g, scaleInvTwoPiCLE, SchwartzMap.fourierInv_coe],
    TauCeti.fourier_comp_smul _ (2 * Real.pi)⁻¹ ((2 * Real.pi)⁻¹ • y),
    finrank_euclideanSpace_fin, inv_inv, smul_smul, mul_inv_cancel₀ hpi, one_smul,
    Complex.real_smul, ← mul_assoc, ← mul_assoc]
  have hmul := two_pi_inv_jacobian_cancel n; rw [← mul_assoc] at hmul
  rw [hmul, one_mul, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]

/-- Unitary Fourier transform `(𝓕 f)(x) = (2π)^{-n/2} ∫ e^{-i ⟨y, x⟩} f(y) dy` on `𝓢(ℝⁿ, ℂ)`. -/
def paperFourierSchwartz : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (paperFourierSchwartzCLM n) (paperFourierInvSchwartzCLM n)
    paperFourierInv_paperFourier paperFourier_paperFourierInv
/-- Integral formula for the unitary Fourier transform on `𝓢(ℝⁿ, ℂ)`. -/
theorem paperFourierSchwartz_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : paperFourierSchwartz f x =
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * ∫ y, Complex.exp (-Complex.I * ⟪y, x⟫_ℝ) * f y := by
  change paperFourierSchwartzCLM n f x = _
  rw [paperFourierSchwartzCLM_apply, Real.fourier_eq]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]; congr 2
  rw [inner_smul_right]; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast; field_simp
/-- Integral formula for the inverse unitary Fourier transform on `𝓢(ℝⁿ, ℂ)`. -/
theorem paperFourierSchwartz_symm_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : paperFourierSchwartz.symm f x =
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * ∫ y, Complex.exp (Complex.I * ⟪y, x⟫_ℝ) * f y := by
  change paperFourierInvSchwartzCLM n f x = _
  rw [paperFourierInvSchwartzCLM_apply, Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]; congr 2
  rw [inner_neg_right, inner_smul_right, neg_neg]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

/-- Distributional unitary Fourier transform on `𝓢'(ℝⁿ, ℂ)`. -/
def paperFourierDist :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (PointwiseConvergenceCLM.precomp ℂ paperFourierSchwartz.toContinuousLinearMap)
    (PointwiseConvergenceCLM.precomp ℂ paperFourierSchwartz.symm.toContinuousLinearMap)
    (fun u ↦ by ext φ; change u (paperFourierSchwartz (paperFourierSchwartz.symm φ)) = u φ; simp)
    (fun u ↦ by ext φ; change u (paperFourierSchwartz.symm (paperFourierSchwartz φ)) = u φ; simp)
@[simp] theorem paperFourierDist_apply (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    paperFourierDist u φ = u (paperFourierSchwartz φ) := (rfl)
@[simp] theorem paperFourierDist_symm_apply (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    paperFourierDist.symm u φ = u (paperFourierSchwartz.symm φ) := (rfl)

/-- Unitary distributional Fourier transform of `𝐠_k` is the Dirac delta `δ_{(k)}` at `k ∈ ℤⁿ`. -/
@[simp] theorem paperFourierDist_fourierBasisTempered (k : Fin n → ℤ) :
    paperFourierDist (fourierBasisTempered k) =
      TemperedDistribution.delta (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) := by
  let kv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  ext ψ; rw [paperFourierDist_apply, fourierBasisTempered_apply, TemperedDistribution.delta_apply]
  have hinv := paperFourierSchwartz_symm_apply (paperFourierSchwartz ψ) kv
  rw [paperFourierSchwartz.symm_apply_apply] at hinv; rw [hinv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [fourierBasisLift_def, show ⟪x, kv⟫_ℝ = ∑ i : Fin n, (k i : ℝ) * x i by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, kv]]; push_cast; ring
@[simp] theorem paperFourierDist_symm_delta_int (k : Fin n → ℤ) :
    paperFourierDist.symm (TemperedDistribution.delta (WithLp.toLp 2 (fun i ↦ (k i : ℝ)))) =
      fourierBasisTempered k := by
  rw [← paperFourierDist_fourierBasisTempered k, paperFourierDist.symm_apply_apply]

/-- The Bessel potential symbol `φ_s(x) = (1 + ‖x‖²)^{s/2}` on `ℝⁿ`. -/
def besselSymbol (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ := (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
theorem besselSymbol_def (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    besselSymbol s x = (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := (rfl)
@[simp] theorem besselSymbol_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    besselSymbol s x = (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := (rfl)
@[simp] theorem besselSymbol_zero : besselSymbol (n := n) 0 = fun _ ↦ 1 := by funext x; simp
theorem besselSymbol_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    besselSymbol (s + t) x = besselSymbol s x * besselSymbol t x := by
  simp only [besselSymbol_apply]
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), add_div]
theorem besselSymbol_mul_neg (s : ℝ) : besselSymbol (n := n) s * besselSymbol (-s) = 1 := by
  funext x; rw [Pi.mul_apply, ← besselSymbol_add, add_neg_cancel, besselSymbol_zero, Pi.one_apply]
theorem besselSymbol_intVec (s : ℝ) (k : Fin n → ℤ) :
    besselSymbol s (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) =
      (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) := by
  rw [besselSymbol_apply, freqNormSq_def]; congr 3
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs]
/-- For every `s ∈ ℝ`, the Bessel symbol `φ_s(x) = (1 + ‖x‖²)^{s/2}` has temperate growth. -/
@[fun_prop] theorem besselSymbol_hasTemperateGrowth (s : ℝ) :
    Function.HasTemperateGrowth (besselSymbol (n := n) s) := by
  rw [funext (besselSymbol_def s)]
  exact Complex.hasTemperateGrowth_ofReal.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (s / 2))

private theorem smulLeftCLM_besselSymbol_cancel (s : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (besselSymbol s) (SchwartzMap.smulLeftCLM ℂ (besselSymbol (-s)) f) =
      f := by
  ext x; rw [SchwartzMap.smulLeftCLM_apply_apply (besselSymbol_hasTemperateGrowth s),
    SchwartzMap.smulLeftCLM_apply_apply (besselSymbol_hasTemperateGrowth (-s)),
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← besselSymbol_add]; simp
private def besselMulSchwartzEquiv (s : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.smulLeftCLM ℂ (besselSymbol s)) (SchwartzMap.smulLeftCLM ℂ (besselSymbol (-s)))
    (fun f ↦ by simpa using smulLeftCLM_besselSymbol_cancel (-s) f)
    (smulLeftCLM_besselSymbol_cancel s)
private def besselMulTemperedEquiv (s : ℝ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (TemperedDistribution.smulLeftCLM ℂ (besselSymbol s))
    (TemperedDistribution.smulLeftCLM ℂ (besselSymbol (-s)))
    (fun u ↦ by
      ext φ; simp only [TemperedDistribution.smulLeftCLM_apply_apply]
      exact congrArg u ((besselMulSchwartzEquiv s).apply_symm_apply φ))
    (fun u ↦ by
      ext φ; simp only [TemperedDistribution.smulLeftCLM_apply_apply]
      exact congrArg u ((besselMulSchwartzEquiv s).symm_apply_apply φ))

/-- The Bessel potential operator `𝕁_s = 𝓕⁻¹ ∘ 𝔸_{φ_s} ∘ 𝓕` on `𝓢(ℝⁿ, ℂ)`. -/
def schwartzJ (s : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  paperFourierSchwartz.trans ((besselMulSchwartzEquiv s).trans paperFourierSchwartz.symm)
theorem schwartzJ_apply (s : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzJ s f = paperFourierSchwartz.symm
      (SchwartzMap.smulLeftCLM ℂ (besselSymbol s) (paperFourierSchwartz f)) := (rfl)
/-- The Bessel potential operator `J_s = 𝓕⁻¹ ∘ A_{φ_s} ∘ 𝓕` on `𝓢'(ℝⁿ, ℂ)`. -/
def temperedJ (s : ℝ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  paperFourierDist.trans ((besselMulTemperedEquiv s).trans paperFourierDist.symm)
theorem temperedJ_apply (s : ℝ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedJ s u = paperFourierDist.symm
      (TemperedDistribution.smulLeftCLM ℂ (besselSymbol s) (paperFourierDist u)) := (rfl)
@[simp] theorem temperedJ_fourierBasisTempered (s : ℝ) (k : Fin n → ℤ) :
    temperedJ s (fourierBasisTempered k) =
      (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) • fourierBasisTempered k := by
  let kv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  have hmul : TemperedDistribution.smulLeftCLM ℂ (besselSymbol s) (TemperedDistribution.delta kv) =
      (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) • TemperedDistribution.delta kv := by
    ext f; rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
      SchwartzMap.smulLeftCLM_apply_apply (besselSymbol_hasTemperateGrowth s)]
    dsimp only [kv]; rw [besselSymbol_intVec, smul_eq_mul]
    simp [TemperedDistribution.delta_apply]
  rw [temperedJ_apply, paperFourierDist_fourierBasisTempered, hmul, map_smul,
    paperFourierDist_symm_delta_int]

/-! ### Section 5: Periodicity of `J_s` on periodic distributions and smooth functions -/

private theorem one_add_freqNormSq_rpow_le (s : ℝ) (k : Fin n → ℤ) :
    (1 + freqNormSq k) ^ (s / 2) ≤ (1 + freqNorm k) ^ (2 * ⌈max 0 s⌉₊) := by
  let N : ℕ := ⌈max 0 s⌉₊
  have h1 : (1 : ℝ) ≤ 1 + freqNormSq k := by linarith [freqNormSq_nonneg k]
  have hexp : s / 2 ≤ (N : ℝ) := by
    have hsN : s ≤ (N : ℝ) := (le_max_right 0 s).trans (Nat.le_ceil _)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hquad : 1 + freqNormSq k ≤ (1 + freqNorm k) ^ 2 := by
    rw [← freqNorm_sq]; nlinarith [freqNorm_nonneg k]
  calc (1 + freqNormSq k) ^ (s / 2)
      ≤ (1 + freqNormSq k) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hexp
    _ = (1 + freqNormSq k) ^ N := Real.rpow_natCast _ N
    _ ≤ ((1 + freqNorm k) ^ 2) ^ N := pow_le_pow_left₀ (by positivity) hquad N
    _ = (1 + freqNorm k) ^ (2 * N) := (pow_mul _ 2 N).symm

private theorem hasPolyGrowth_besselWeight_mul (s : ℝ) {d : (Fin n → ℤ) → ℂ}
    (hd : HasPolyGrowth d) :
    HasPolyGrowth (fun k : Fin n → ℤ ↦ (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * d k) := by
  obtain ⟨m, K, hK, hbd⟩ := hasPolyGrowth_iff.1 hd
  refine hasPolyGrowth_iff.2 ⟨2 * ⌈max 0 s⌉₊ + m, K, hK, fun k ↦ ?_⟩
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [freqNormSq_nonneg k]) _)]
  calc (1 + freqNormSq k) ^ (s / 2) * ‖d k‖
      ≤ (1 + freqNorm k) ^ (2 * ⌈max 0 s⌉₊) * (K * (1 + freqNorm k) ^ m) :=
        mul_le_mul (one_add_freqNormSq_rpow_le s k) (hbd k) (norm_nonneg _)
          (pow_nonneg (by linarith [freqNorm_nonneg k]) _)
    _ = K * (1 + freqNorm k) ^ (2 * ⌈max 0 s⌉₊ + m) := by rw [pow_add]; ring

/-- Action of `J_s` on the periodization `ũ = periodizeDist u` of any `u ∈ 𝓓'(𝕋ⁿ)`:
`∑_k (1 + |k|²)^{s/2} c_k(u) 𝐠_k` converges weak-* to `v₀ ∈ 𝒮'_{2π}(ℝⁿ)` with `J_s(ũ) = v₀`. -/
theorem J_s_periodicity (s : ℝ) (u : PeriodicDist n) :
    ∃ v₀ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ), IsPeriodicTemperedDist v₀ ∧
      HasSum (fun k : Fin n → ℤ ↦
        ((((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * distFourierCoeff u k) •
          fourierBasisTempered k) v₀ ∧ temperedJ s (periodizeDist u) = v₀ := by
  obtain ⟨v₀, hv₀_per, hv₀_sum⟩ := exists_periodicTemperedDist_of_hasPolyGrowth
    (hasPolyGrowth_besselWeight_mul s (hasPolyGrowth_distFourierCoeff u))
  refine ⟨v₀, hv₀_per, hv₀_sum, ?_⟩
  refine ((hasSum_periodizeDist u).map (temperedJ s).toLinearMap.toAddMonoidHom
    (temperedJ s).continuous |>.congr_fun fun k ↦ ?_).unique hv₀_sum
  change _ = temperedJ s (distFourierCoeff u k • fourierBasisTempered k)
  rw [map_smul, temperedJ_fourierBasisTempered, smul_smul, mul_comm]
/-- Weak-* Fourier expansion of the periodization `f̃` of `𝐟` for `f ∈ 𝓓(𝕋ⁿ)`. -/
theorem periodizeDist_regularDistOfSmooth (f : SmoothTorus n) :
    HasSum (fun k : Fin n → ℤ ↦ fourierCoeff f k • fourierBasisTempered k)
      (periodizeDist (regularDistOfSmooth f)) := by
  simpa only [distFourierCoeff_regularDistOfSmooth] using
    hasSum_periodizeDist (regularDistOfSmooth f)
private theorem hasRapidDecay_besselWeight_mul (s : ℝ) {c : (Fin n → ℤ) → ℂ}
    (hc : HasRapidDecay c) :
    HasRapidDecay (fun k : Fin n → ℤ ↦ (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * c k) := by
  rw [hasRapidDecay_iff] at hc ⊢; intro N; let M : ℕ := 2 * ⌈max 0 s⌉₊
  obtain ⟨K, hK, hbd⟩ := hc (N + M)
  refine ⟨4 * 2 ^ M * K, by positivity, fun k ↦ ?_⟩
  let r := freqNorm k; have hr : 0 ≤ r := freqNorm_nonneg k
  have h1 : (1 + freqNormSq k) ^ (s / 2) ≤ 2 ^ M * (1 + r ^ M) := by
    refine (one_add_freqNormSq_rpow_le s k).trans ((add_pow_le zero_le_one hr M).trans ?_)
    rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le M 1]
  have hprod : (1 + r ^ M) * (1 + r ^ N) ≤ 4 * (1 + r ^ (N + M)) := by
    rcases le_total r 1 with hr1 | hr1
    · have hM1 : r ^ M ≤ 1 := pow_le_one₀ hr hr1; have hN1 : r ^ N ≤ 1 := pow_le_one₀ hr hr1
      calc (1 + r ^ M) * (1 + r ^ N)
          ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ ≤ 4 * (1 + r ^ (N + M)) := by linarith [pow_nonneg hr (N + M)]
    · have hM_le : r ^ M ≤ r ^ (N + M) := pow_le_pow_right₀ hr1 (Nat.le_add_left M N)
      have hN_le : r ^ N ≤ r ^ (N + M) := pow_le_pow_right₀ hr1 (Nat.le_add_right N M)
      have hmul : r ^ M * r ^ N = r ^ (N + M) := by rw [← pow_add, add_comm]
      nlinarith [pow_nonneg hr (N + M)]
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [freqNormSq_nonneg k]) _),
    le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (pow_nonneg hr N))]
  have hck := (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (pow_nonneg hr (N + M)))).1 (hbd k)
  calc (1 + freqNormSq k) ^ (s / 2) * ‖c k‖ * (1 + r ^ N)
      ≤ (2 ^ M * (1 + r ^ M)) * ‖c k‖ * (1 + r ^ N) := by gcongr
    _ = 2 ^ M * ‖c k‖ * ((1 + r ^ M) * (1 + r ^ N)) := by ring
    _ ≤ 2 ^ M * ‖c k‖ * (4 * (1 + r ^ (N + M))) := by gcongr
    _ = 4 * 2 ^ M * (‖c k‖ * (1 + r ^ (N + M))) := by ring
    _ ≤ 4 * 2 ^ M * K := by gcongr
/-- Action of `J_s` on the periodization of a smooth regular distribution `𝐟` (`f ∈ 𝓓(𝕋ⁿ)`):
there exists `g ∈ 𝓓(𝕋ⁿ)` with `𝐠 = ∑_k (1 + |k|²)^{s/2} C_k(f) 𝐟_k` and `J_s(f̃) = g̃`. -/
theorem J_s_periodicity_on_regular_distributions (s : ℝ) (f : SmoothTorus n) :
    ∃ g : SmoothTorus n,
      HasSum (fun k : Fin n → ℤ ↦
        ((((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * fourierCoeff f k) •
          regularDistOfSmooth (fourierBasisFn k)) (regularDistOfSmooth g) ∧
      temperedJ s (periodizeDist (regularDistOfSmooth f)) =
        periodizeDist (regularDistOfSmooth g) := by
  obtain ⟨g, _, hg_coeff⟩ := exists_smoothTorus_of_hasRapidDecay
    (hasRapidDecay_besselWeight_mul s (hasRapidDecay_fourierCoeff_of_smooth f))
  refine ⟨g, by simpa only [distFourierCoeff_regularDistOfSmooth, hg_coeff] using
    hasSum_fourierSeries_periodicDist (regularDistOfSmooth g), ?_⟩
  obtain ⟨v₀, _, hv₀_sum, hJ_eq⟩ := J_s_periodicity s (regularDistOfSmooth f)
  simp only [distFourierCoeff_regularDistOfSmooth] at hv₀_sum; rw [hJ_eq]
  exact hv₀_sum.unique (by simpa only [hg_coeff] using periodizeDist_regularDistOfSmooth g)

/-! ### Section 6: The periodic Bessel potential operator `J_{s,π}` on `𝓓'(𝕋ⁿ)` -/

/-- The periodic Bessel potential operator `J_{s,π} : 𝓓'(𝕋ⁿ) →L[ℂ] 𝓓'(𝕋ⁿ)`, defined as
`G⁻¹ ∘ J_s ∘ G` and characterized by `∑_{k ∈ ℤⁿ} (1 + |k|²)^{s/2} c_k(u) • 𝐟_k`. -/
def periodicJ (s : ℝ) : PeriodicDist n →L[ℂ] PeriodicDist n :=
  unperiodizeDist ∘L (temperedJ s).toContinuousLinearMap ∘L periodizeDist
theorem periodicJ_def (s : ℝ) : periodicJ (n := n) s =
    unperiodizeDist ∘L (temperedJ s).toContinuousLinearMap ∘L periodizeDist := (rfl)
/-- Commutative diagram relating `J_{s,π}` and `J_s` via `G`: `G(J_{s,π}(u)) = J_s(G(u))`. -/
@[simp] theorem periodizeDist_periodicJ (s : ℝ) (u : PeriodicDist n) :
    periodizeDist (periodicJ s u) = temperedJ s (periodizeDist u) := by
  obtain ⟨v₀, hv₀_per, _, hJ⟩ := J_s_periodicity s u
  rw [periodicJ_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change periodizeDist (unperiodizeDist (temperedJ s (periodizeDist u))) = _
  rw [hJ, periodizeDist_unperiodizeDist hv₀_per]
/-- `J_s` preserves `2π`-periodicity of tempered distributions. -/
theorem isPeriodicTemperedDist_temperedJ (s : ℝ) {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : IsPeriodicTemperedDist u) : IsPeriodicTemperedDist (temperedJ s u) := by
  rw [← periodizeDist_unperiodizeDist hu, ← periodizeDist_periodicJ]
  exact isPeriodicTemperedDist_periodizeDist _
/-- Explicit `G⁻¹ ∘ J_s ∘ G` conjugation formula for `periodicJ` using `periodizationEquiv`. -/
theorem periodicJ_eq_conj_temperedJ (s : ℝ) (u : PeriodicDist n) :
    periodicJ s u = (periodizationEquiv n).symm ⟨temperedJ s (periodizationEquiv n u),
      mem_periodicTemperedDistSubmodule.2 (isPeriodicTemperedDist_temperedJ s
        (mem_periodicTemperedDistSubmodule.1 (periodizationEquiv n u).2))⟩ := by
  ext f; simp [periodicJ_def]
/-- Weak-* Fourier series characterization of `J_{s,π}(u)` in `𝓓'(𝕋ⁿ)`. -/
theorem hasSum_periodicJ (s : ℝ) (u : PeriodicDist n) :
    HasSum (fun k : Fin n → ℤ ↦
      ((((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * distFourierCoeff u k) •
        regularDistOfSmooth (fourierBasisFn k)) (periodicJ s u) := by
  obtain ⟨v₀, _, hv₀_sum, hJ⟩ := J_s_periodicity s u
  rw [show periodicJ s u = unperiodizeDist v₀ by rw [← hJ]; rfl]
  refine (hv₀_sum.map unperiodizeDist.toLinearMap.toAddMonoidHom
    unperiodizeDist.continuous).congr_fun fun k ↦ ?_
  change _ = unperiodizeDist
    (((((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * distFourierCoeff u k) • fourierBasisTempered k)
  rw [map_smul, unperiodizeDist_fourierBasisTempered]
/-- Generalized Fourier coefficients `c_k(J_{s,π}(u)) = (1 + |k|²)^{s/2} c_k(u)`. -/
@[simp] theorem distFourierCoeff_periodicJ (s : ℝ) (u : PeriodicDist n) (k : Fin n → ℤ) :
    distFourierCoeff (periodicJ s u) k =
      (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * distFourierCoeff u k := by
  rw [distFourierCoeff_def]
  have hsum : HasSum (fun l : Fin n → ℤ ↦
      ((((1 + freqNormSq l) ^ (s / 2) : ℝ) : ℂ) * distFourierCoeff u l) *
        regularDistOfSmooth (fourierBasisFn l) (fourierBasisFn (-k)))
      (periodicJ s u (fourierBasisFn (-k))) := by
    rw [HasSum, SummationFilter.unconditional_filter]
    exact ((tendsto_periodicDist_iff.1 (hasSum_periodicJ s u)) (fourierBasisFn (-k))).congr
      fun _ ↦ by simp [smul_eq_mul]
  refine hsum.unique ((hasSum_ite_eq k _).congr_fun fun l ↦ ?_)
  rw [regularDistOfSmooth_fourierBasisFn, neg_neg]; by_cases hlk : l = k <;> simp [hlk]
/-- Action of `J_{s,π}` on smooth functions `f ∈ 𝓓(𝕋ⁿ)`, returning `g` with `J_{s,π}(𝐟) = 𝐠`. -/
def smoothPeriodicJ (s : ℝ) (f : SmoothTorus n) : SmoothTorus n :=
  (J_s_periodicity_on_regular_distributions s f).choose
@[simp] theorem regularDistOfSmooth_smoothPeriodicJ (s : ℝ) (f : SmoothTorus n) :
    regularDistOfSmooth (smoothPeriodicJ s f) = periodicJ s (regularDistOfSmooth f) := by
  have h := congrArg unperiodizeDist
    (J_s_periodicity_on_regular_distributions s f).choose_spec.2.symm
  change unperiodizeDist (periodizeDist (regularDistOfSmooth (smoothPeriodicJ s f))) =
    periodicJ s (regularDistOfSmooth f) at h
  rwa [unperiodizeDist_periodizeDist] at h
@[simp] theorem fourierCoeff_smoothPeriodicJ (s : ℝ) (f : SmoothTorus n) (k : Fin n → ℤ) :
    fourierCoeff (smoothPeriodicJ s f) k =
      (((1 + freqNormSq k) ^ (s / 2) : ℝ) : ℂ) * fourierCoeff f k := by
  rw [← distFourierCoeff_regularDistOfSmooth, regularDistOfSmooth_smoothPeriodicJ,
    distFourierCoeff_periodicJ, distFourierCoeff_regularDistOfSmooth]
/-- Smooth regular distributions `𝐃(𝕋ⁿ)` are preserved by `J_{s,π}` for every `s ∈ ℝ`. -/
theorem exists_smooth_periodicJ_regularDistOfSmooth (s : ℝ) (f : SmoothTorus n) :
    ∃ g : SmoothTorus n, periodicJ s (regularDistOfSmooth f) = regularDistOfSmooth g :=
  ⟨smoothPeriodicJ s f, (regularDistOfSmooth_smoothPeriodicJ s f).symm⟩
/-- `J_{s,π}` maps the submodule `smoothRegularDistSubmodule n` (`𝐃(𝕋ⁿ)`) into itself. -/
theorem periodicJ_mem_smoothRegularDistSubmodule (s : ℝ) {u : PeriodicDist n}
    (hu : u ∈ smoothRegularDistSubmodule n) : periodicJ s u ∈ smoothRegularDistSubmodule n := by
  obtain ⟨f, rfl⟩ := mem_smoothRegularDistSubmodule.1 hu
  exact mem_smoothRegularDistSubmodule.2
    ⟨smoothPeriodicJ s f, regularDistOfSmooth_smoothPeriodicJ s f⟩
@[simp] theorem smoothPeriodicJ_star (s : ℝ) (f : SmoothTorus n) :
    smoothPeriodicJ s (star f) = star (smoothPeriodicJ s f) := by
  apply regularDistOfSmooth_injective
  refine periodicDist_ext_of_distFourierCoeff_eq fun k ↦ ?_
  have hstar (g : SmoothTorus n) : fourierCoeff ⇑(star g) k = conj (fourierCoeff g (-k)) := by
    simpa [funext (SmoothTorus.coe_star g)] using (conj_fourierCoeff g (-k)).symm
  rw [distFourierCoeff_regularDistOfSmooth, distFourierCoeff_regularDistOfSmooth,
    fourierCoeff_smoothPeriodicJ, hstar, hstar, fourierCoeff_smoothPeriodicJ, map_mul,
    Complex.conj_ofReal, freqNormSq_neg]
/-- Compatibility of `J_{s,π}` with complex conjugation on smooth regular distributions. -/
theorem periodicJ_star_smooth (s : ℝ) (f : SmoothTorus n) :
    periodicJ s (regularDistOfSmooth (star f)) =
      regularDistOfSmooth (star (smoothPeriodicJ s f)) := by
  rw [← regularDistOfSmooth_smoothPeriodicJ, smoothPeriodicJ_star]
/-- Eigenfunction identity `J_{s,π}(𝐟_m) = (1 + |m|²)^{s/2} • 𝐟_m` for every `m ∈ ℤⁿ`. -/
@[simp] theorem periodicJ_fourierBasisFn (s : ℝ) (m : Fin n → ℤ) :
    periodicJ s (regularDistOfSmooth (fourierBasisFn m)) =
      (((1 + freqNormSq m) ^ (s / 2) : ℝ) : ℂ) • regularDistOfSmooth (fourierBasisFn m) := by
  refine periodicDist_ext_of_distFourierCoeff_eq fun k ↦ ?_
  rw [distFourierCoeff_periodicJ, distFourierCoeff_smul, distFourierCoeff_regularDistOfSmooth,
    fourierCoeff_fourierBasisFn]; by_cases hmk : m = k <;> simp [hmk]
/-- The countable family `(𝐟_k | k ∈ ℤⁿ)` forms a weak-* Schauder basis of `𝓓'(𝕋ⁿ)` consisting of
eigenfunctions of `J_{s,π}` with eigenvalues `(1 + |k|²)^{s/2}`. -/
theorem J_s_pi_eigenfunctions (s : ℝ) :
    (∀ u : PeriodicDist n, ∃! c : (Fin n → ℤ) → ℂ,
      HasSum (fun k : Fin n → ℤ ↦ c k • regularDistOfSmooth (fourierBasisFn k)) u) ∧
    ∀ m : Fin n → ℤ, periodicJ s (regularDistOfSmooth (fourierBasisFn m)) =
      (((1 + freqNormSq m) ^ (s / 2) : ℝ) : ℂ) • regularDistOfSmooth (fourierBasisFn m) := by
  refine ⟨fun u ↦ ⟨distFourierCoeff u, hasSum_fourierSeries_periodicDist u, fun c hc ↦ ?_⟩,
    periodicJ_fourierBasisFn s⟩
  funext k
  have hk : HasSum (fun l : Fin n → ℤ ↦
      c l * regularDistOfSmooth (fourierBasisFn l) (fourierBasisFn (-k)))
      (u (fourierBasisFn (-k))) := by
    rw [HasSum, SummationFilter.unconditional_filter]
    exact ((tendsto_periodicDist_iff.1 hc) (fourierBasisFn (-k))).congr
      fun _ ↦ by simp [smul_eq_mul]
  rw [distFourierCoeff_def]; refine (hasSum_ite_eq k (c k)).unique (hk.congr_fun fun l ↦ ?_)
  rw [regularDistOfSmooth_fourierBasisFn, neg_neg]; by_cases hlk : l = k <;> simp [hlk]
@[simp] theorem smoothPeriodicJ_one (s : ℝ) : smoothPeriodicJ s (1 : SmoothTorus n) = 1 := by
  have h1 : (1 : SmoothTorus n) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • fourierBasisFn 0 := by
    ext z; rw [SmoothTorus.coe_one, SmoothTorus.coe_smul, fourierBasisFn_apply]
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  apply regularDistOfSmooth_injective
  rw [regularDistOfSmooth_smoothPeriodicJ, h1, regularDistOfSmooth_smul, map_smul,
    periodicJ_fourierBasisFn, freqNormSq_zero]; simp
@[simp] theorem periodicJ_regularDistOfSmooth_one (s : ℝ) :
    periodicJ s (regularDistOfSmooth (1 : SmoothTorus n)) = regularDistOfSmooth 1 := by
  rw [← regularDistOfSmooth_smoothPeriodicJ, smoothPeriodicJ_one]
/-- Semigroup law for `J_{s,π}`: `J_{s,π} ∘ J_{t,π} = J_{s+t,π}`. -/
theorem periodicJ_comp (s t : ℝ) :
    periodicJ (n := n) s ∘L periodicJ t = periodicJ (s + t) := by
  ext1 u; refine periodicDist_ext_of_distFourierCoeff_eq fun k ↦ ?_
  rw [ContinuousLinearMap.comp_apply, distFourierCoeff_periodicJ, distFourierCoeff_periodicJ,
    distFourierCoeff_periodicJ, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by linarith [freqNormSq_nonneg k] : 0 < 1 + freqNormSq k), add_div]
@[simp] theorem periodicJ_periodicJ_apply (s t : ℝ) (u : PeriodicDist n) :
    periodicJ s (periodicJ t u) = periodicJ (s + t) u := by
  rw [← ContinuousLinearMap.comp_apply, periodicJ_comp]
/-- Commutativity of `J_{s,π}` and `J_{t,π}`: `J_{s,π} ∘ J_{t,π} = J_{t,π} ∘ J_{s,π}`. -/
theorem periodicJ_comp_comm (s t : ℝ) :
    periodicJ (n := n) s ∘L periodicJ t = periodicJ t ∘L periodicJ s := by
  rw [periodicJ_comp, periodicJ_comp, add_comm]
/-- Identity property at `s = 0`: `J_{0,π} = Id_{𝓓'(𝕋ⁿ)}`. -/
@[simp] theorem periodicJ_zero :
    periodicJ (n := n) 0 = ContinuousLinearMap.id ℂ (PeriodicDist n) := by
  ext1 u; exact periodicDist_ext_of_distFourierCoeff_eq fun _ ↦ by simp
theorem periodicJ_zero_apply (u : PeriodicDist n) : periodicJ 0 u = u := by
  rw [periodicJ_zero, ContinuousLinearMap.id_apply]
/-- Left inverse property: `J_{-s,π} ∘ J_{s,π} = Id_{𝓓'(𝕋ⁿ)}`. -/
@[simp] theorem periodicJ_neg_comp (s : ℝ) :
    periodicJ (n := n) (-s) ∘L periodicJ s = ContinuousLinearMap.id ℂ (PeriodicDist n) := by
  rw [periodicJ_comp, neg_add_cancel, periodicJ_zero]
/-- Right inverse property: `J_{s,π} ∘ J_{-s,π} = Id_{𝓓'(𝕋ⁿ)}`. -/
@[simp] theorem periodicJ_comp_neg (s : ℝ) :
    periodicJ (n := n) s ∘L periodicJ (-s) = ContinuousLinearMap.id ℂ (PeriodicDist n) := by
  rw [periodicJ_comp, add_neg_cancel, periodicJ_zero]
/-- `J_{s,π}` packaged as a `ℂ`-linear homeomorphism `𝓓'(𝕋ⁿ) ≃L[ℂ] 𝓓'(𝕋ⁿ)` with inverse
`J_{-s,π}`. -/
def periodicJEquiv (s : ℝ) : PeriodicDist n ≃L[ℂ] PeriodicDist n :=
  ContinuousLinearEquiv.equivOfInverse (periodicJ s) (periodicJ (-s))
    (fun u ↦ by rw [periodicJ_periodicJ_apply, neg_add_cancel, periodicJ_zero_apply])
    (fun u ↦ by rw [periodicJ_periodicJ_apply, add_neg_cancel, periodicJ_zero_apply])
@[simp] theorem periodicJEquiv_apply (s : ℝ) (u : PeriodicDist n) :
    periodicJEquiv s u = periodicJ s u := (rfl)
@[simp] theorem periodicJEquiv_symm (s : ℝ) :
    (periodicJEquiv (n := n) s).symm = periodicJEquiv (-s) := by ext u; rfl

end Papers.arxiv_2212_05681
