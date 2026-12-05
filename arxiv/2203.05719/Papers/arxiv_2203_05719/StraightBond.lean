module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05719.ReflectedBivariate
public import Papers.arxiv_2203_05719.TwoFactorPDE
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Survival Probability and Zero-Coupon Straight Bond Pricing Formula (Theorem 1)

This module formalizes Section 2.2 of Hyong-Chol O, Dae-Song Choe, and Gyong-Dok Rim,
*Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk*
(`arXiv:2203.05719v1`):

* `survivalProb`: the survival probability `W(x, t) = N(d₁) - (x / B) N(d₂)` of equations
  `(2.17)`–`(2.18)`, its absorbing-barrier PDE `(2.15)`, spatial derivative `W_x(x, t) > 0`,
  strict monotonicity, bounds `0 < W(x, t) < 1`, and asymptotic/terminal limits `W(+∞, t) = 1` and
  `W(x, T⁻) = 1`.
* `straightBondPrice` and `theorem1`: Theorem 1 (`(2.19)`–`(2.20)`), proving that
  `C(r, V, t) = [R + W(V / Z, t)(1 - R)] Z(r, t)` solves the two-factor structural PDE `(2.8)`
  on `Σ` with default boundary condition `(2.11)` and terminal condition `(2.9)`, satisfies
  `C_V(r, V, t) > 0` and `R Z(r, t) < C(r, V, t) < Z(r, t)`, and is strictly increasing in `V`.
* `remark2_zero_recovery`, `remark2_full_recovery`, and `remark2_certain_default`: the special
  cases of Remark 2 (`R = 0`, `R = 1`, and `W = 0`).

## Source correspondence

* Equations `(2.15)`–`(2.18)` (`main.tex`, lines 190–215):
  `survivalProb`, `survivalProb_solves_pde`, `deriv_survivalProb_x_pos`, `survivalProb_pos`,
  `survivalProb_lt_one`, `tendsto_survivalProb_atTop`, `tendsto_survivalProb_terminal`.
* Theorem 1 (`(2.19)`–`(2.20)`, `main.tex`, lines 221–229): `straightBondPrice` and `theorem1`.
* Remark 2 (`main.tex`, line 231): `remark2_zero_recovery`, `remark2_full_recovery`,
  `remark2_certain_default`.

## Formalization notes

* Uses the corrected numeraire variance `numeraireVolSq` (`+ 2 ρ s_r B̄(t, T) s_V`) in place of the
  unadjusted sign in equation `(2.13)`; see `Papers.«arxiv-2203.05719».ErrataCounterexample` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open MeasureTheory ProbabilityTheory Real Set Filter Topology intervalIntegral TauCeti.Probability

/-- Survival probability `W(x, t) = N(d₁) - (x / B) N(d₂)` of equations `(2.17)`–`(2.18)` of
`arXiv:2203.05719v1` with `d₁ = d(x / B, t, T)` and `d₂ = d(B / x, t, T)`. -/
noncomputable def survivalProb (θ s_r s_V ρ B T x t : ℝ) : ℝ :=
  let τ := integratedVar θ s_r s_V ρ t T T
  stdNormCDF (normDist (x / B) τ) - (x / B) * stdNormCDF (normDist (B / x) τ)

/-- Definitional equation for `survivalProb`. -/
theorem survivalProb_def (θ s_r s_V ρ B T x t : ℝ) :
    survivalProb θ s_r s_V ρ B T x t =
      let τ := integratedVar θ s_r s_V ρ t T T
      stdNormCDF (normDist (x / B) τ) - (x / B) * stdNormCDF (normDist (B / x) τ) :=
  rfl

/-- Absorbing default boundary condition `W(B, t) = 0` from equation `(2.15)` and `(2.17)`. -/
@[simp]
theorem survivalProb_barrier (θ s_r s_V ρ : ℝ) {B : ℝ} (hB : B ≠ 0) (T t : ℝ) :
    survivalProb θ s_r s_V ρ B T B t = 0 := by
  simp [survivalProb_def, div_self hB]

/-- Reflected lognormal representation `W(x, t) = reflectedLognormalExpectation 1_{(B,∞)} B x τ`
for `0 < B`, `0 < x`, `t < T`, `|ρ| < 1`, and `s_V ≠ 0`. -/
theorem survivalProb_eq_reflectedLognormalExpectation {θ s_r s_V ρ B T x t : ℝ}
    (hB : 0 < B) (hx : 0 < x) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    survivalProb θ s_r s_V ρ B T x t =
      reflectedLognormalExpectation ((Ioi B).indicator (1 : ℝ → ℝ)) B x
        (integratedVar θ s_r s_V ρ t T T) := by
  have hτ : 0 < integratedVar θ s_r s_V ρ t T T :=
    integratedVar_pos_of_asset_vol_ne_zero htT hρ hsV
  exact (reflectedLognormalExpectation_indicator_Ioi hB hx hτ).symm

private lemma differentiableAt_deriv_of_contDiffAt_two_sb {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hclm : ContDiffAt ℝ 1 (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt
  exact (hclm.comp x hf1).differentiableAt (by norm_num)

/-- Backward parabolic PDE `(2.15)` satisfied by `W(x, t)`:
`W_t + (1 / 2) σ_x(t; T)^2 x^2 W_xx = 0` for `x > B > 0` and `t < T`. -/
theorem survivalProb_solves_pde {θ s_r s_V ρ B T x t : ℝ}
    (hB : 0 < B) (hx : B < x) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ survivalProb θ s_r s_V ρ B T y t) x ∧
      DifferentiableAt ℝ (Function.uncurry (fun y u ↦ survivalProb θ s_r s_V ρ B T y u)) (x, t) ∧
      deriv (fun u ↦ survivalProb θ s_r s_V ρ B T x u) t +
        1 / 2 * numeraireVolSq θ s_r s_V ρ t T * x ^ 2 *
          deriv (deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t)) x = 0 := by
  have hx0 : 0 < x := hB.trans hx
  let ψ : ℝ → ℝ := (Ioi B).indicator (1 : ℝ → ℝ)
  let F : ℝ → ℝ → ℝ := reflectedLognormalExpectation ψ B
  have hmeas : Measurable ψ := measurable_const.indicator measurableSet_Ioi
  have hbdd : ∀ y > 0, |ψ y| ≤ 1 := fun y _ ↦ by
    by_cases hy : y ∈ Ioi B <;> simp [ψ, hy]
  have hτ0 : 0 < integratedVar θ s_r s_V ρ t T T :=
    integratedVar_pos_of_asset_vol_ne_zero htT hρ hsV
  obtain ⟨hF_cd, hF_diff, hF_pde⟩ :=
    reflectedLognormalExpectation_pde hmeas hbdd hB hx0 hτ0
  have hF_joint : DifferentiableAt ℝ (Function.uncurry F)
      (x, integratedVar θ s_r s_V ρ t T T) :=
    differentiableAt_uncurry_reflectedLognormalExpectation hmeas hbdd hB hx0 hτ0
  have hev_x : (fun y ↦ survivalProb θ s_r s_V ρ B T y t) =ᶠ[𝓝 x] fun y ↦
      F y (integratedVar θ s_r s_V ρ t T T) := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    exact survivalProb_eq_reflectedLognormalExpectation hB hy htT hρ hsV
  have hW_cd : ContDiffAt ℝ 2 (fun y ↦ survivalProb θ s_r s_V ρ B T y t) x :=
    hF_cd.congr_of_eventuallyEq hev_x
  have hτ_diff : DifferentiableAt ℝ (fun u ↦ integratedVar θ s_r s_V ρ u T T) t :=
    (hasDerivAt_integratedVar_left θ s_r s_V ρ t T T).differentiableAt
  have hev_joint : Function.uncurry (fun y u ↦ survivalProb θ s_r s_V ρ B T y u) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ Function.uncurry F (p.1, integratedVar θ s_r s_V ρ p.2 T T) := by
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (Ioi_mem_nhds hx0) (Iio_mem_nhds htT)] with p hp
    exact survivalProb_eq_reflectedLognormalExpectation hB hp.1 hp.2 hρ hsV
  have hW_diff : DifferentiableAt ℝ
      (Function.uncurry (fun y u ↦ survivalProb θ s_r s_V ρ B T y u)) (x, t) := by
    have hmap_diff : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ (p.1, integratedVar θ s_r s_V ρ p.2 T T)) (x, t) :=
      (differentiableAt_fst (𝕜 := ℝ)).prodMk
        (DifferentiableAt.comp (g := fun u ↦ integratedVar θ s_r s_V ρ u T T)
          (x, t) hτ_diff (differentiableAt_snd (𝕜 := ℝ)))
    exact (DifferentiableAt.comp (g := Function.uncurry F) (x, t) hF_joint
      hmap_diff).congr_of_eventuallyEq hev_joint
  have hev_t : (fun u ↦ survivalProb θ s_r s_V ρ B T x u) =ᶠ[𝓝 t]
      fun u ↦ F x (integratedVar θ s_r s_V ρ u T T) := by
    filter_upwards [Iio_mem_nhds htT] with u hu
    exact survivalProb_eq_reflectedLognormalExpectation hB hx0 hu hρ hsV
  have hcomp_t : HasDerivAt (fun u ↦ F x (integratedVar θ s_r s_V ρ u T T))
      (deriv (fun τ ↦ F x τ) (integratedVar θ s_r s_V ρ t T T) *
        (-numeraireVolSq θ s_r s_V ρ t T)) t :=
    HasDerivAt.comp (h₂ := fun τ ↦ F x τ) t hF_diff.hasDerivAt
      (hasDerivAt_integratedVar_left θ s_r s_V ρ t T T)
  have hWt : deriv (fun u ↦ survivalProb θ s_r s_V ρ B T x u) t =
      deriv (fun τ ↦ F x τ) (integratedVar θ s_r s_V ρ t T T) *
        (-numeraireVolSq θ s_r s_V ρ t T) := by
    rw [hev_t.deriv_eq, hcomp_t.deriv]
  have hWxx : deriv (deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t)) x =
      deriv (deriv (fun y ↦ F y (integratedVar θ s_r s_V ρ t T T))) x := by
    have hev_d1 : (deriv fun y ↦ survivalProb θ s_r s_V ρ B T y t) =ᶠ[𝓝 x]
        deriv fun y ↦ F y (integratedVar θ s_r s_V ρ t T T) := hev_x.deriv
    exact hev_d1.deriv_eq
  refine ⟨hW_cd, hW_diff, ?_⟩
  rw [hWt, hWxx]
  dsimp [F, ψ] at hF_pde ⊢
  linear_combination (-numeraireVolSq θ s_r s_V ρ t T) * hF_pde

/-! ### 1. Gaussian Mills Ratio and Strict Positivity of `W_x` -/

private theorem stdNormCDF_le_gaussianPDFReal_div_neg {z : ℝ} (hz : z < 0) :
    stdNormCDF z ≤ gaussianPDFReal 0 1 z / (-z) := by
  have hnegz : 0 < -z := neg_pos.mpr hz
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (-u * f u) u := by
    intro u
    have h := hasDerivAt_gaussianPDFReal 0 1 u
    simpa only [NNReal.coe_one, sub_zero, div_one] using h
  have hf_cont : Continuous f := by
    have hfn : f = fun u ↦ (√(2 * π))⁻¹ * exp (-(u ^ 2 / 2)) :=
      funext gaussianPDFReal_zero_one
    rw [hfn]
    fun_prop
  have hf'_cont : Continuous (fun u ↦ -u * f u) := continuous_neg.mul hf_cont
  have hbound_n : ∀ n : ℕ,
      ∫ u in Ioc (-(n : ℝ)) z, f u ≤ gaussianPDFReal 0 1 z / (-z) := by
    intro n
    by_cases hn : -(n : ℝ) ≤ z
    · have hle : (∫ u in (-(n : ℝ))..z, f u) ≤
          ∫ u in (-(n : ℝ))..z, (-z)⁻¹ * (-u * f u) := by
        refine intervalIntegral.integral_mono_on hn (hf_cont.intervalIntegrable _ _)
          ((hf'_cont.const_mul (-z)⁻¹).intervalIntegrable _ _) fun u hu ↦ ?_
        have hu_neg : -z ≤ -u := by linarith [hu.2]
        have hf_nonneg : 0 ≤ f u := gaussianPDFReal_nonneg 0 1 u
        have h1 : -z * f u ≤ -u * f u := mul_le_mul_of_nonneg_right hu_neg hf_nonneg
        calc f u = (-z)⁻¹ * (-z * f u) := by
              rw [← mul_assoc, inv_mul_cancel₀ hnegz.ne', one_mul]
          _ ≤ (-z)⁻¹ * (-u * f u) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnegz.le)
      have hftc : (∫ u in (-(n : ℝ))..z, (-u * f u)) = f z - f (-(n : ℝ)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ hf_deriv u) (hf'_cont.intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc] at hle
      have hfn_nonneg : 0 ≤ f (-(n : ℝ)) := gaussianPDFReal_nonneg 0 1 _
      have hsub : (-z)⁻¹ * (f z - f (-(n : ℝ))) ≤ (-z)⁻¹ * f z :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnegz.le)
      rw [intervalIntegral.integral_of_le hn] at hle
      rw [div_eq_inv_mul]
      exact hle.trans hsub
    · have hemp : Ioc (-(n : ℝ)) z = ∅ := Ioc_eq_empty (by linarith)
      rw [hemp, setIntegral_empty]
      exact div_nonneg (gaussianPDFReal_nonneg 0 1 z) hnegz.le
  have htend : Tendsto (fun n : ℕ ↦ ∫ u : ℝ, (Ioc (-(n : ℝ)) z).indicator f u)
      atTop (𝓝 (∫ u : ℝ, (Iic z).indicator f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun n ↦ (hf_cont.aestronglyMeasurable.indicator measurableSet_Ioc))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun u ↦ ?_)
      (integrable_gaussianPDFReal 0 1)
      (ae_of_all _ fun u ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hu : u ∈ Ioc (-(n : ℝ)) z
      · rw [indicator_of_mem hu, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
      · rw [indicator_of_notMem hu, abs_zero]
        exact gaussianPDFReal_nonneg 0 1 u
    · by_cases huz : u ≤ z
      · have hev : ∀ᶠ n : ℕ in atTop, u ∈ Ioc (-(n : ℝ)) z := by
          obtain ⟨N, hN⟩ := exists_nat_gt (-u)
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨?_, huz⟩⟩
          have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          linarith
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        simp [hn, huz]
      · have huz' : u ∉ Iic z := huz
        simp [huz, huz']
  have hlim_eq : (∫ u : ℝ, (Iic z).indicator f u) = stdNormCDF z := by
    rw [MeasureTheory.integral_indicator measurableSet_Iic,
      integral_Iic_gaussianPDFReal 0 one_ne_zero z,
      ← cdf_gaussianReal_eq 0 one_ne_zero z, ← stdNormCDF_def]
  rw [← hlim_eq]
  refine le_of_tendsto' htend fun n ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioc]
  exact hbound_n n

private theorem gaussianPDFReal_normDist_inv_identity {x B τ : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hτ : 0 < τ) :
    (x / B) * gaussianPDFReal 0 1 (normDist (B / x) τ) =
      gaussianPDFReal 0 1 (normDist (x / B) τ) := by
  have hsq : √τ ≠ 0 := (sqrt_pos.mpr hτ).ne'
  have hsq2 : √τ ^ 2 = τ := sq_sqrt hτ.le
  have hinv : normDist (B / x) τ = -normDist (x / B) τ - √τ := by
    have h := normDist_inv (x / B) hτ
    rwa [inv_div] at h
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, hinv]
  have hexp : exp (-((-normDist (x / B) τ - √τ) ^ 2 / 2)) =
      (B / x) * exp (-(normDist (x / B) τ ^ 2 / 2)) := by
    have hquad : -((-normDist (x / B) τ - √τ) ^ 2 / 2) =
        -(log (x / B)) + (-(normDist (x / B) τ ^ 2 / 2)) := by
      rw [normDist_def]
      field_simp [hsq]
      nlinarith [hsq2]
    rw [hquad, exp_add, exp_neg, exp_log (div_pos hx hB), inv_div]
  rw [hexp]
  field_simp [hx.ne', hB.ne']

/-- Exact spatial derivative `W_x(x, t)` of the survival probability for `x > 0` and `t < T`. -/
theorem hasDerivAt_survivalProb_x {θ s_r s_V ρ B T x t : ℝ}
    (hB : 0 < B) (hx : 0 < x) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    let τ := integratedVar θ s_r s_V ρ t T T
    HasDerivAt (fun y ↦ survivalProb θ s_r s_V ρ B T y t)
      ((2 / (x * √τ)) * gaussianPDFReal 0 1 (normDist (x / B) τ) -
        (1 / B) * stdNormCDF (normDist (B / x) τ)) x := by
  intro τ
  have hτ : 0 < τ := integratedVar_pos_of_asset_vol_ne_zero htT hρ hsV
  have hsq : √τ ≠ 0 := (sqrt_pos.mpr hτ).ne'
  have hd1 : HasDerivAt (fun y : ℝ ↦ normDist (y / B) τ) (1 / (x * √τ)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / B) (1 / B) x := (hasDerivAt_id x).div_const B
    have h2 : HasDerivAt log (x / B)⁻¹ (x / B) := Real.hasDerivAt_log (div_pos hx hB).ne'
    have h3 : HasDerivAt (fun y : ℝ ↦ (log (y / B) - τ / 2) / √τ)
        (((x / B)⁻¹ * (1 / B)) / √τ) x :=
      ((h2.comp x h1).sub_const (τ / 2)).div_const (√τ)
    convert h3 using 1
    · ext y; rw [normDist_def]
    · field_simp [hx.ne', hB.ne', hsq]
  have hd2 : HasDerivAt (fun y : ℝ ↦ normDist (B / y) τ) (-(1 / (x * √τ))) x := by
    have hinv : HasDerivAt (fun y : ℝ ↦ B * y⁻¹) (B * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx.ne').const_mul B
    have h1 : HasDerivAt (fun y : ℝ ↦ B / y) (-B / x ^ 2) x := by
      convert hinv using 1
      · ext y; rw [div_eq_mul_inv]
      · ring
    have h2 : HasDerivAt log (B / x)⁻¹ (B / x) := Real.hasDerivAt_log (div_pos hB hx).ne'
    have h3 : HasDerivAt (fun y : ℝ ↦ (log (B / y) - τ / 2) / √τ)
        (((B / x)⁻¹ * (-B / x ^ 2)) / √τ) x :=
      ((h2.comp x h1).sub_const (τ / 2)).div_const (√τ)
    convert h3 using 1
    · ext y; rw [normDist_def]
    · field_simp [hx.ne', hB.ne', hsq]
  have hN1 : HasDerivAt (fun y ↦ stdNormCDF (normDist (y / B) τ))
      (gaussianPDFReal 0 1 (normDist (x / B) τ) * (1 / (x * √τ))) x :=
    (hasDerivAt_stdNormCDF (normDist (x / B) τ)).comp x hd1
  have hN2 : HasDerivAt (fun y ↦ stdNormCDF (normDist (B / y) τ))
      (gaussianPDFReal 0 1 (normDist (B / x) τ) * (-(1 / (x * √τ)))) x :=
    (hasDerivAt_stdNormCDF (normDist (B / x) τ)).comp x hd2
  have hprod : HasDerivAt (fun y ↦ (y / B) * stdNormCDF (normDist (B / y) τ))
      ((1 / B) * stdNormCDF (normDist (B / x) τ) +
        (x / B) * (gaussianPDFReal 0 1 (normDist (B / x) τ) * (-(1 / (x * √τ))))) x := by
    simpa [id_eq] using ((hasDerivAt_id x).div_const B).fun_mul hN2
  have hsub := hN1.fun_sub hprod
  convert hsub using 1
  · ext y; rfl
  · have hid := gaussianPDFReal_normDist_inv_identity hx hB hτ
    field_simp [hx.ne', hB.ne', hsq] at hid ⊢
    rw [← hid]
    ring

/-- Strict positivity of the spatial derivative `W_x(x, t) > 0` for `x > B > 0` and `t < T`
from equation `(2.17)` of `arXiv:2203.05719v1`. -/
theorem deriv_survivalProb_x_pos {θ s_r s_V ρ B T x t : ℝ}
    (hB : 0 < B) (hx : B < x) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    0 < deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t) x := by
  have hx0 : 0 < x := hB.trans hx
  let τ := integratedVar θ s_r s_V ρ t T T
  have hτ : 0 < τ := integratedVar_pos_of_asset_vol_ne_zero htT hρ hsV
  have hsq : 0 < √τ := sqrt_pos.mpr hτ
  rw [(hasDerivAt_survivalProb_x hB hx0 htT hρ hsV).deriv]
  have hlog_neg : log (B / x) < 0 := log_neg (div_pos hB hx0) ((div_lt_one hx0).mpr hx)
  have hd2_neg : normDist (B / x) τ < 0 := by
    rw [normDist_def]
    exact div_neg_of_neg_of_pos (by linarith) hsq
  have hmills : stdNormCDF (normDist (B / x) τ) ≤
      gaussianPDFReal 0 1 (normDist (B / x) τ) / (-normDist (B / x) τ) :=
    stdNormCDF_le_gaussianPDFReal_div_neg hd2_neg
  have hneg_d2 : √τ / 2 < -normDist (B / x) τ := by
    rw [normDist_def, ← neg_div, lt_div_iff₀ hsq]
    have hsq2 : √τ ^ 2 = τ := sq_sqrt hτ.le
    nlinarith
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (normDist (B / x) τ) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hstrict : gaussianPDFReal 0 1 (normDist (B / x) τ) / (-normDist (B / x) τ) <
      (2 / √τ) * gaussianPDFReal 0 1 (normDist (B / x) τ) := by
    rw [div_lt_iff₀ (neg_pos.mpr hd2_neg)]
    have h1 : 1 < (2 / √τ) * (-normDist (B / x) τ) := by
      rw [div_mul_eq_mul_div, one_lt_div hsq]
      linarith
    nlinarith
  have hid := gaussianPDFReal_normDist_inv_identity hx0 hB hτ
  have hterm : (2 / (x * √τ)) * gaussianPDFReal 0 1 (normDist (x / B) τ) =
      (1 / B) * ((2 / √τ) * gaussianPDFReal 0 1 (normDist (B / x) τ)) := by
    rw [← hid]
    field_simp [hx0.ne', hB.ne', hsq.ne']
  dsimp only [τ] at hterm ⊢
  rw [hterm, ← mul_sub]
  exact mul_pos (one_div_pos.mpr hB) (sub_pos.mpr (hmills.trans_lt hstrict))

/-- Strict monotonicity of `x ↦ W(x, t)` on `[B, ∞)` for `B > 0` and `t < T`. -/
theorem strictMonoOn_survivalProb {θ s_r s_V ρ B T t : ℝ}
    (hB : 0 < B) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    StrictMonoOn (fun x ↦ survivalProb θ s_r s_V ρ B T x t) (Ici B) := by
  have hcont : ContinuousOn (fun x ↦ survivalProb θ s_r s_V ρ B T x t) (Ici B) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hB hx
    exact (hasDerivAt_survivalProb_x hB hx0 htT hρ hsV).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ interior (Ici B),
      0 < deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t) x := by
    intro x hx
    rw [interior_Ici] at hx
    exact deriv_survivalProb_x_pos hB hx htT hρ hsV
  exact strictMonoOn_of_deriv_pos (convex_Ici B) hcont hpos

/-- Positivity `0 < W(x, t)` for `x > B > 0` and `t < T` from equation `(2.17)`. -/
theorem survivalProb_pos {θ s_r s_V ρ B T x t : ℝ}
    (hB : 0 < B) (hx : B < x) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    0 < survivalProb θ s_r s_V ρ B T x t := by
  have h0 : survivalProb θ s_r s_V ρ B T B t = 0 := survivalProb_barrier θ s_r s_V ρ hB.ne' T t
  rw [← h0]
  exact strictMonoOn_survivalProb hB htT hρ hsV le_rfl (le_of_lt hx) hx

/-- Upper bound `W(x, t) < 1` for `x > 0` and `B > 0` from equation `(2.17)`. -/
theorem survivalProb_lt_one {θ s_r s_V ρ B T x t : ℝ} (hB : 0 < B) (hx : 0 < x) :
    survivalProb θ s_r s_V ρ B T x t < 1 := by
  rw [survivalProb_def]
  dsimp only
  have h1 := stdNormCDF_lt_one (normDist (x / B) (integratedVar θ s_r s_V ρ t T T))
  have h2 := stdNormCDF_pos (normDist (B / x) (integratedVar θ s_r s_V ρ t T T))
  have hxb : 0 < x / B := div_pos hx hB
  nlinarith

/-- Spatial infinity limit `lim_{x → +∞} W(x, t) = 1` from equation `(2.17)`. -/
theorem tendsto_survivalProb_atTop {θ s_r s_V ρ B T t : ℝ}
    (hB : 0 < B) (htT : t < T) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    Tendsto (fun x ↦ survivalProb θ s_r s_V ρ B T x t) atTop (𝓝 1) := by
  let τ := integratedVar θ s_r s_V ρ t T T
  have hτ : 0 < τ := integratedVar_pos_of_asset_vol_ne_zero htT hρ hsV
  have hsq : 0 < √τ := sqrt_pos.mpr hτ
  have hd1_top : Tendsto (fun x : ℝ ↦ normDist (x / B) τ) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x / B) atTop atTop :=
      tendsto_id.atTop_div_const hB
    have h2 : Tendsto (fun x : ℝ ↦ log (x / B) - τ / 2) atTop atTop :=
      (tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
    exact h2.atTop_div_const hsq
  have hN1 : Tendsto (fun x : ℝ ↦ stdNormCDF (normDist (x / B) τ)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal (0 : ℝ) 1)).comp hd1_top
  have hterm2 : Tendsto (fun x : ℝ ↦ (x / B) * stdNormCDF (normDist (B / x) τ)) atTop (𝓝 0) := by
    have hd2_bot : Tendsto (fun x : ℝ ↦ normDist (B / x) τ) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ ↦ x / B) atTop atTop := tendsto_id.atTop_div_const hB
      have h2 : Tendsto (fun x : ℝ ↦ -log (x / B) - τ / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.comp h1)).atBot_add tendsto_const_nhds
      refine (h2.atBot_div_const hsq).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [normDist_def, Real.log_div hB.ne' hx.ne', Real.log_div hx.ne' hB.ne']
      ring
    have hneg_top : Tendsto (fun x : ℝ ↦ -normDist (B / x) τ) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hd2_bot
    have hinv_zero : Tendsto (fun x : ℝ ↦ (-normDist (B / x) τ)⁻¹ * (√(2 * π))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hneg_top).mul_const (√(2 * π))⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (div_pos hx hB).le (stdNormCDF_pos _).le
    · filter_upwards [eventually_gt_atTop B] with x hx
      have hx0 : 0 < x := hB.trans hx
      have hd2_neg : normDist (B / x) τ < 0 := by
        rw [normDist_def]
        exact div_neg_of_neg_of_pos
          (by linarith [log_neg (div_pos hB hx0) ((div_lt_one hx0).mpr hx)]) hsq
      have hmills := stdNormCDF_le_gaussianPDFReal_div_neg hd2_neg
      have hid := gaussianPDFReal_normDist_inv_identity hx0 hB hτ
      have hpdf_le : gaussianPDFReal 0 1 (normDist (x / B) τ) ≤ (√(2 * π))⁻¹ := by
        rw [gaussianPDFReal_zero_one]
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
          have : 0 ≤ normDist (x / B) τ ^ 2 := sq_nonneg _
          linarith))
      calc (x / B) * stdNormCDF (normDist (B / x) τ)
          ≤ (x / B) * (gaussianPDFReal 0 1 (normDist (B / x) τ) / (-normDist (B / x) τ)) :=
            mul_le_mul_of_nonneg_left hmills (div_pos hx0 hB).le
        _ = (-normDist (B / x) τ)⁻¹ * ((x / B) * gaussianPDFReal 0 1 (normDist (B / x) τ)) := by
            ring
        _ = (-normDist (B / x) τ)⁻¹ * gaussianPDFReal 0 1 (normDist (x / B) τ) := by rw [hid]
        _ ≤ (-normDist (B / x) τ)⁻¹ * (√(2 * π))⁻¹ :=
            mul_le_mul_of_nonneg_left hpdf_le (inv_nonneg.mpr (neg_nonneg.mpr hd2_neg.le))
  have hsub := hN1.sub hterm2
  rw [sub_zero] at hsub
  exact hsub.congr fun x ↦ (survivalProb_def θ s_r s_V ρ B T x t).symm

/-- Terminal limit `lim_{(y, t') → (x, T⁻)} W(y, t') = 1` for `x > B > 0` from equation `(2.15)`. -/
theorem tendsto_survivalProb_terminal {θ s_r s_V ρ B T x : ℝ}
    (hB : 0 < B) (hx : B < x) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ survivalProb θ s_r s_V ρ B T p.1 p.2)
      (𝓝 x ×ˢ 𝓝[<] T) (𝓝 1) := by
  let ψ : ℝ → ℝ := (Ioi B).indicator (1 : ℝ → ℝ)
  have hmeas : Measurable ψ := measurable_const.indicator measurableSet_Ioi
  have hbdd : ∀ y > 0, |ψ y| ≤ 1 := fun y _ ↦ by
    by_cases hy : y ∈ Ioi B <;> simp [ψ, hy]
  have hsupp : ∀ y ∈ Ioc 0 B, ψ y = 0 := fun y hy ↦ by
    simp [ψ, not_lt.mpr hy.2]
  have hcont : ContinuousAt ψ x := by
    have hev : ψ =ᶠ[𝓝 x] 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [ψ, hy]
    exact continuousAt_const.congr hev.symm
  have hlim0 := tendsto_reflectedLognormalExpectation_zero hmeas hbdd hsupp hcont hB hx
  have hψx : ψ x = 1 := by simp [ψ, hx]
  rw [hψx] at hlim0
  have hτ_lim : Tendsto (fun t : ℝ ↦ integratedVar θ s_r s_V ρ t T T) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont_int : Continuous (fun t ↦ integratedVar θ s_r s_V ρ t T T) := by
        simp only [integratedVar_def]
        have hprim := intervalIntegral.continuous_primitive (μ := volume)
          (fun a b ↦ (continuous_numeraireVolSq θ s_r s_V ρ T).intervalIntegrable a b) T
        exact hprim.neg.congr fun t ↦ (intervalIntegral.integral_symm T t).symm
      have h0 : integratedVar θ s_r s_V ρ T T T = 0 := integratedVar_self θ s_r s_V ρ T T
      rw [← h0]
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact integratedVar_pos_of_asset_vol_ne_zero ht hρ hsV
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ (p.1, integratedVar θ s_r s_V ρ p.2 T T))
      (𝓝 x ×ˢ 𝓝[<] T) (𝓝 x ×ˢ 𝓝[>] 0) :=
    Tendsto.prodMk tendsto_fst (hτ_lim.comp tendsto_snd)
  refine (hlim0.comp hmap).congr' ?_
  filter_upwards [prod_mem_prod (Ioi_mem_nhds (hB.trans hx)) self_mem_nhdsWithin] with p hp
  exact (survivalProb_eq_reflectedLognormalExpectation hB hp.1 hp.2 hρ hsV).symm

/-! ### 2. Zero-Coupon Straight Bond Price and Theorem 1 -/

/-- Price `C(r, V, t) = [R + W(V / Z(r, t; T), t)(1 - R)] Z(r, t; T)` of the defaultable
zero-coupon straight bond from equation `(2.19)` of `arXiv:2203.05719v1`. -/
noncomputable def straightBondPrice (θ μ s_r s_V ρ B R r V t T : ℝ) : ℝ :=
  let Z := vasicekBondPrice θ μ s_r r t T
  (R + survivalProb θ s_r s_V ρ B T (V / Z) t * (1 - R)) * Z

/-- Definitional equation for `straightBondPrice`. -/
theorem straightBondPrice_def (θ μ s_r s_V ρ B R r V t T : ℝ) :
    straightBondPrice θ μ s_r s_V ρ B R r V t T =
      let Z := vasicekBondPrice θ μ s_r r t T
      (R + survivalProb θ s_r s_V ρ B T (V / Z) t * (1 - R)) * Z :=
  rfl

/-- Survival/default recovery decomposition `(2.16)`:
`C(r, V, t) = W(V / Z, t) Z + [1 - W(V / Z, t)] R Z`. -/
theorem straightBondPrice_eq_survival_decomposition (θ μ s_r s_V ρ B R r V t T : ℝ) :
    straightBondPrice θ μ s_r s_V ρ B R r V t T =
      let Z := vasicekBondPrice θ μ s_r r t T
      let W := survivalProb θ s_r s_V ρ B T (V / Z) t
      W * Z + (1 - W) * R * Z := by
  rw [straightBondPrice_def]
  dsimp only
  ring

/-- Default boundary condition `(2.11)`: `C(r, B Z(r, t; T), t) = R Z(r, t; T)` for `B ≠ 0`. -/
@[simp]
theorem straightBondPrice_barrier (θ μ s_r s_V ρ : ℝ) {B : ℝ} (hB : B ≠ 0)
    (R r t T : ℝ) :
    straightBondPrice θ μ s_r s_V ρ B R r (B * vasicekBondPrice θ μ s_r r t T) t T =
      R * vasicekBondPrice θ μ s_r r t T := by
  rw [straightBondPrice_def]
  dsimp only
  have hZ : vasicekBondPrice θ μ s_r r t T ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r t T
  have hdiv : B * vasicekBondPrice θ μ s_r r t T / vasicekBondPrice θ μ s_r r t T = B := by
    field_simp [hZ]
  rw [hdiv, survivalProb_barrier θ s_r s_V ρ hB T t]
  ring

/-- Terminal payoff limit `lim_{(V', t') → (V, T⁻)} C(r, V', t') = 1` from equation `(2.9)`
for `V > B = B Z(r, T; T)`. -/
theorem tendsto_straightBondPrice_terminal {θ μ s_r s_V ρ B R r V T : ℝ}
    (hB : 0 < B) (hBV : B < V) (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ straightBondPrice θ μ s_r s_V ρ B R r p.1 p.2 T)
      (𝓝 V ×ˢ 𝓝[<] T) (𝓝 1) := by
  have hZ_cont : Continuous (fun t ↦ vasicekBondPrice θ μ s_r r t T) :=
    (contDiff_vasicekBondPrice_time θ μ s_r r T (n := 0)).continuous
  have hZT : vasicekBondPrice θ μ s_r r T T = 1 := vasicekBondPrice_self θ μ s_r r T
  have hZ_lim : Tendsto (fun t ↦ vasicekBondPrice θ μ s_r r t T) (𝓝[<] T) (𝓝 1) := by
    rw [← hZT]
    exact hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv_lim : Tendsto (fun p : ℝ × ℝ ↦ p.1 / vasicekBondPrice θ μ s_r r p.2 T)
      (𝓝 V ×ˢ 𝓝[<] T) (𝓝 V) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 / vasicekBondPrice θ μ s_r r p.2 T)
        (𝓝 V ×ˢ 𝓝[<] T) (𝓝 (V / 1)) :=
      tendsto_fst.div (hZ_lim.comp tendsto_snd) one_ne_zero
    rwa [div_one] at h1
  have hW_lim := (tendsto_survivalProb_terminal (θ := θ) (s_r := s_r) hB hBV hρ hsV).comp
    (Tendsto.prodMk hdiv_lim tendsto_snd)
  have hprice_lim : Tendsto (fun p : ℝ × ℝ ↦
      (R + survivalProb θ s_r s_V ρ B T (p.1 / vasicekBondPrice θ μ s_r r p.2 T) p.2 * (1 - R)) *
        vasicekBondPrice θ μ s_r r p.2 T)
      (𝓝 V ×ˢ 𝓝[<] T) (𝓝 ((R + 1 * (1 - R)) * 1)) :=
    ((tendsto_const_nhds.add (hW_lim.mul_const (1 - R))).mul (hZ_lim.comp tendsto_snd))
  have hval : (R + 1 * (1 - R)) * 1 = 1 := by ring
  rw [hval] at hprice_lim
  exact hprice_lim

/-- **Theorem 1** (`(2.19)`–`(2.20)` of `arXiv:2203.05719v1`):
Under Assumptions 1–7 (`θ ≠ 0`, `B > 0`, `0 ≤ R < 1`, `|ρ| < 1`, `s_V ≠ 0`), on the solvency
domain `Σ = {(r, V, t) : 0 < t < T, r > 0, V > B Z(r, t; T)}`:
1. `C(r, V, t) = [R + W(V / Z(r, t; T), t)(1 - R)] Z(r, t; T)`.
2. `C` solves the two-factor structural PDE `(2.8)` at `(r, V, t)`.
3. `C_V(r, V, t) > 0`.
4. `0 ≤ R Z(r, t; T) < C(r, V, t) < Z(r, t; T)`.
5. `V ↦ C(r, V, t)` is strictly increasing on `[B Z(r, t; T), ∞)`. -/
theorem theorem1 {θ μ s_r s_V ρ B R r V t T : ℝ}
    (hθ : θ ≠ 0) (hB : 0 < B) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hρ : |ρ| < 1) (hsV : s_V ≠ 0)
    (hdom : (r, V, t) ∈ structuralDomain θ μ s_r B T) :
    let Z := vasicekBondPrice θ μ s_r r t T
    straightBondPrice θ μ s_r s_V ρ B R r V t T =
        (R + survivalProb θ s_r s_V ρ B T (V / Z) t * (1 - R)) * Z ∧
      twoFactorBondPDE θ μ s_r s_V ρ
        (fun r' V' t' ↦ straightBondPrice θ μ s_r s_V ρ B R r' V' t' T) r V t = 0 ∧
      0 < deriv (fun V' ↦ straightBondPrice θ μ s_r s_V ρ B R r V' t T) V ∧
      0 < straightBondPrice θ μ s_r s_V ρ B R r V t T ∧
      R * Z < straightBondPrice θ μ s_r s_V ρ B R r V t T ∧
      straightBondPrice θ μ s_r s_V ρ B R r V t T < Z ∧
      StrictMonoOn (fun V' ↦ straightBondPrice θ μ s_r s_V ρ B R r V' t T) (Ici (B * Z)) := by
  intro Z
  rcases hdom with ⟨_, htT, _, hBV⟩
  have hZ_pos : 0 < Z := vasicekBondPrice_pos θ μ s_r r t T
  have hx : B < V / Z := (lt_div_iff₀ hZ_pos).mpr hBV
  have hx0 : 0 < V / Z := hB.trans hx
  let u : ℝ → ℝ → ℝ := fun x s ↦ R + survivalProb θ s_r s_V ρ B T x s * (1 - R)
  obtain ⟨hW_cd, hW_diff, hW_pde⟩ := survivalProb_solves_pde hB hx htT hρ hsV
  have hu_joint : DifferentiableAt ℝ (Function.uncurry u) (V / Z, t) :=
    (differentiableAt_const R).add (hW_diff.mul_const (1 - R))
  have hu_x : ∀ᶠ y in 𝓝 (V / Z), DifferentiableAt ℝ (fun w ↦ u w t) y := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    exact (differentiableAt_const R).add
      ((hasDerivAt_survivalProb_x hB hy htT hρ hsV).differentiableAt.mul_const (1 - R))
  have hu_xx : DifferentiableAt ℝ (deriv (fun w ↦ u w t)) (V / Z) := by
    have hd1 : (deriv (fun w ↦ u w t)) = fun w ↦
        deriv (fun z ↦ survivalProb θ s_r s_V ρ B T z t) w * (1 - R) := by
      ext w
      dsimp [u]
      rw [deriv_const_add, deriv_mul_const_field]
    rw [hd1]
    exact (differentiableAt_deriv_of_contDiffAt_two_sb hW_cd).mul_const (1 - R)
  have hu_pde : deriv (fun s ↦ u (V / Z) s) t +
      1 / 2 * numeraireVolSq θ s_r s_V ρ t T * (V / Z) ^ 2 *
        deriv (deriv (fun y ↦ u y t)) (V / Z) = 0 := by
    have hut : deriv (fun s ↦ u (V / Z) s) t =
        deriv (fun s ↦ survivalProb θ s_r s_V ρ B T (V / Z) s) t * (1 - R) := by
      dsimp [u]
      rw [deriv_const_add, deriv_mul_const_field]
    have huxx : deriv (deriv (fun y ↦ u y t)) (V / Z) =
        deriv (deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t)) (V / Z) * (1 - R) := by
      have hd1 : (deriv (fun y ↦ u y t)) = fun y ↦
          deriv (fun z ↦ survivalProb θ s_r s_V ρ B T z t) y * (1 - R) := by
        ext y
        dsimp [u]
        rw [deriv_const_add, deriv_mul_const_field]
      rw [hd1, deriv_mul_const_field]
    rw [hut, huxx]
    linear_combination (1 - R) * hW_pde
  have h2pde : twoFactorBondPDE θ μ s_r s_V ρ
      (fun r' V' t' ↦ straightBondPrice θ μ s_r s_V ρ B R r' V' t' T) r V t = 0 := by
    have heq : (fun r' V' t' ↦ straightBondPrice θ μ s_r s_V ρ B R r' V' t' T) =
        fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
          u (V' / vasicekBondPrice θ μ s_r r' t' T) t' := by
      ext r' V' t'
      rw [straightBondPrice_def]
      ring
    rw [heq, twoFactorBondPDE_numeraire_transform hθ hu_joint hu_x hu_xx]
    rw [hu_pde, mul_zero]
  have hCV_pos : 0 < deriv (fun V' ↦ straightBondPrice θ μ s_r s_V ρ B R r V' t T) V := by
    have hW_der :=
      (hasDerivAt_survivalProb_x (θ := θ) (s_r := s_r) hB hx0 htT
        hρ hsV).differentiableAt.hasDerivAt
    have hdiv_der : HasDerivAt (fun V' : ℝ ↦ V' / Z) (1 / Z) V :=
      (hasDerivAt_id V).div_const Z
    have hC_der : HasDerivAt (fun V' ↦ straightBondPrice θ μ s_r s_V ρ B R r V' t T)
        (((deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t) (V / Z) * (1 / Z)) *
          (1 - R)) * Z) V := by
      have h1 := ((hW_der.comp V hdiv_der).mul_const (1 - R)).const_add R |>.mul_const Z
      exact h1
    rw [hC_der.deriv]
    have hWx_pos := deriv_survivalProb_x_pos (θ := θ) (s_r := s_r) hB hx htT hρ hsV
    have h1R : 0 < 1 - R := sub_pos.mpr hR1
    have hsimp : ((deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t) (V / Z) * (1 / Z)) *
        (1 - R)) * Z =
        deriv (fun y ↦ survivalProb θ s_r s_V ρ B T y t) (V / Z) * (1 - R) := by
      field_simp [hZ_pos.ne']
    rw [hsimp]
    exact mul_pos hWx_pos h1R
  have hW_pos := survivalProb_pos (θ := θ) (s_r := s_r) hB hx htT hρ hsV
  have hW_lt1 := survivalProb_lt_one (θ := θ) (s_r := s_r) (s_V := s_V) (ρ := ρ)
    (T := T) (t := t) hB hx0
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hlow : R * Z < straightBondPrice θ μ s_r s_V ρ B R r V t T := by
    rw [straightBondPrice_def]
    dsimp only
    nlinarith [mul_pos hW_pos h1R]
  have hpos : 0 < straightBondPrice θ μ s_r s_V ρ B R r V t T :=
    lt_of_le_of_lt (mul_nonneg hR0 hZ_pos.le) hlow
  have hhigh : straightBondPrice θ μ s_r s_V ρ B R r V t T < Z := by
    rw [straightBondPrice_def]
    dsimp only
    have h1 : R + survivalProb θ s_r s_V ρ B T (V / Z) t * (1 - R) < 1 := by nlinarith
    nlinarith
  have hmono : StrictMonoOn (fun V' ↦ straightBondPrice θ μ s_r s_V ρ B R r V' t T)
      (Ici (B * Z)) := by
    intro V₁ hV₁ V₂ hV₂ hlt
    dsimp only
    rw [straightBondPrice_def, straightBondPrice_def]
    dsimp only
    have hx₁ : B ≤ V₁ / Z := (le_div_iff₀ hZ_pos).mpr hV₁
    have hx₂ : B ≤ V₂ / Z := (le_div_iff₀ hZ_pos).mpr hV₂
    have hxlt : V₁ / Z < V₂ / Z := div_lt_div_of_pos_right hlt hZ_pos
    have hWlt := strictMonoOn_survivalProb (θ := θ) (s_r := s_r) hB htT hρ hsV hx₁ hx₂ hxlt
    nlinarith
  exact ⟨rfl, h2pde, hCV_pos, hpos, hlow, hhigh, hmono⟩

/-! ### 3. Remark 2 Special Cases -/

/-- **Remark 2 (zero recovery `R = 0`)**: when nothing is recovered upon default,
`C(r, V, t) = W(V / Z(r, t; T), t) * Z(r, t; T)`. -/
@[simp]
theorem remark2_zero_recovery (θ μ s_r s_V ρ B r V t T : ℝ) :
    straightBondPrice θ μ s_r s_V ρ B 0 r V t T =
      survivalProb θ s_r s_V ρ B T (V / vasicekBondPrice θ μ s_r r t T) t *
        vasicekBondPrice θ μ s_r r t T := by
  simp [straightBondPrice_def]

/-- **Remark 2 (full recovery `R = 1`)**: when there is no loss upon default,
`C(r, V, t) = Z(r, t; T)`. -/
@[simp]
theorem remark2_full_recovery (θ μ s_r s_V ρ B r V t T : ℝ) :
    straightBondPrice θ μ s_r s_V ρ B 1 r V t T =
      vasicekBondPrice θ μ s_r r t T := by
  simp [straightBondPrice_def]

/-- **Remark 2 (certain default `W = 0`)**: when survival probability is zero,
`C(r, V, t) = R * Z(r, t; T)`. -/
theorem remark2_certain_default {θ μ s_r s_V ρ B R r V t T : ℝ}
    (hW : survivalProb θ s_r s_V ρ B T (V / vasicekBondPrice θ μ s_r r t T) t = 0) :
    straightBondPrice θ μ s_r s_V ρ B R r V t T =
      R * vasicekBondPrice θ μ s_r r t T := by
  rw [straightBondPrice_def]
  dsimp only
  rw [hW]
  ring

end Papers.arxiv_2203_05719
