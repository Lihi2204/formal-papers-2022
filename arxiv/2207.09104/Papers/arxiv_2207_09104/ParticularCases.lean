module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Nauryz, "Nonlinear Stefan Problem for
   one-phase generalized heat equation with heat flux and convective boundary condition",
   arXiv:2207.09104 (2022-07-19), https://arxiv.org/abs/2207.09104. Original paper copyright (c)
   2022 T. A. Nauryz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09104.ConvectiveExistence
public import Papers.arxiv_2207_09104.HeatFluxExistence

/-!
# Nonlinear One-Phase Generalized Stefan Problem: Particular Cases and Non-Vacuity Witnesses

Closed-form analytical solutions for constant thermal coefficients, linear thermal-coefficient
existence theory without artificial clamping, and concrete non-degenerate witnesses with genuinely
non-constant thermal properties for T. A. Nauryz, *Nonlinear Stefan Problem for one-phase
generalized heat equation with heat flux and convective boundary condition*
(`main.tex`, `arXiv:2207.09104`).

## Main declarations

- **Section 4.1 — Constant thermal coefficients**: `Papers.arxiv_2207_09104.tirskiiE_const_one`,
  `Papers.arxiv_2207_09104.tirskiiPhi_const_one`,
  `Papers.arxiv_2207_09104.constHeatFluxProfile`,
  `Papers.arxiv_2207_09104.constHeatFluxProfile_def`,
  `Papers.arxiv_2207_09104.continuous_constHeatFluxProfile`,
  `Papers.arxiv_2207_09104.existsUnique_heatFlux_const_root`,
  `Papers.arxiv_2207_09104.existsUnique_heatFlux_const_stefanSol`,
  `Papers.arxiv_2207_09104.constConvectiveProfile`,
  `Papers.arxiv_2207_09104.constConvectiveProfile_def`,
  `Papers.arxiv_2207_09104.continuous_constConvectiveProfile`,
  `Papers.arxiv_2207_09104.existsUnique_convective_const_root`,
  `Papers.arxiv_2207_09104.existsUnique_convective_const_stefanSol`.
- **Section 4.2 — Linear thermal coefficients**: `Papers.arxiv_2207_09104.linSpecHeat`,
  `Papers.arxiv_2207_09104.linSpecHeat_def`, `Papers.arxiv_2207_09104.linThermalCond`,
  `Papers.arxiv_2207_09104.linThermalCond_def`, `Papers.arxiv_2207_09104.constDensity`,
  `Papers.arxiv_2207_09104.constDensity_def`,
  `Papers.arxiv_2207_09104.dimlessThermalCond_linThermalCond`,
  `Papers.arxiv_2207_09104.dimlessHeatCap_linSpecHeat`,
  `Papers.arxiv_2207_09104.exists_convective_linear_stefanSol`,
  `Papers.arxiv_2207_09104.tirskiiE_linear_matched`.
- **Intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2207_09104.heatFlux_nondegenerate_witness`,
  `Papers.arxiv_2207_09104.convective_linear_nondegenerate_witness`.

## Source correspondence

- Section 4.1 (`\eqref{e20}`–`\eqref{e25}`): `tirskiiE_const_one`, `tirskiiPhi_const_one`,
  `constHeatFluxProfile`, `existsUnique_heatFlux_const_root`,
  `existsUnique_heatFlux_const_stefanSol`.
- Section 4.1 (`\eqref{e26}`–`\eqref{e28}`): `constConvectiveProfile`,
  `existsUnique_convective_const_root`, `existsUnique_convective_const_stefanSol`.
- Section 4.2 (`\eqref{e29}`–`\eqref{e34}`): `linSpecHeat`, `linThermalCond`, `constDensity`,
  `dimlessThermalCond_linThermalCond`, `dimlessHeatCap_linSpecHeat`,
  `exists_convective_linear_stefanSol`, `tirskiiE_linear_matched`.

## Formalization Notes

- `\eqref{e22}` and `\eqref{e23}` (`main.tex`): omit the `\alpha_0^\nu` prefactor from `tirskiiPhi`
  (`tirskiiPhi_const_one`, `constHeatFluxProfile`).
- `\eqref{e25}` (`main.tex`): omits `\theta_m` in the numerator and states root existence without
  the sharp lower-endpoint condition `\alpha_0^{\nu + 1} < \phi(\alpha_0)`
  (`existsUnique_heatFlux_const_root`, `existsUnique_heatFlux_const_stefanSol`).
- `\eqref{e26}` and `\eqref{e28}` (`main.tex`): write `\alpha_0^\nu p^* / a` instead of
  `\alpha_0^\nu p^* / 2` in the denominator, omit `p^*` in the numerator of `\eqref{e28}`, and
  omit the sharp lower-endpoint condition `\alpha_0^{\nu + 1} < a \alpha_0^\nu p^* \mathrm{Ste} / 2`
  (`constConvectiveProfile`, `existsUnique_convective_const_root`,
  `existsUnique_convective_const_stefanSol`).
- Section 4.2 (`\eqref{e30}`–`\eqref{e34}`, `main.tex`): substitutes `\alpha_0 = 1, \xi = 2` as if
  those were bounds on the range of `u_2` (which actually satisfies `0 < u_2 \le 1`), treats the
  two-sided inequality `1 + \alpha u_2, 1 + \beta u_2` as constant inside `E` and `\Phi` when
  `\alpha \ne \beta`, and writes `1 + 2\beta` inside the incomplete gamma arguments; we establish
  exact reduction of `E` in the matched-slope case `\alpha = \beta` (`tirskiiE_linear_matched`) and
  prove genuine unclamped linear-coefficient PDE/ODE existence
  (`exists_convective_linear_stefanSol`) by restricting the clamped-linear fixed-point solution via
  `0 < u_2 \le 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open Filter MeasureTheory Set

open scoped Interval Topology

/-! ### 1. Constant Thermal Coefficients -/

section ConstantThermalCoeffs

/-- Closed-form evaluation of `tirskiiE` for unit dimensionless thermal coefficients
(`L^* = 1`, `N^* = 1`, `\eqref{e21}`). -/
theorem tirskiiE_const_one (a α₀ η : ℝ) (u : ℝ → ℝ) :
    tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) a α₀ η u = Real.exp (-(1 / a) * (η ^ 2 - α₀ ^ 2)) := by
  rw [tirskiiE_def]
  congr 1
  simp only [div_self one_ne_zero, mul_one, integral_id]
  ring

/-- Closed-form evaluation of `tirskiiPhi` for unit dimensionless thermal coefficients
(`L^* = 1`, `N^* = 1`, `\eqref{e22}` repaired with the `\alpha_0^\nu` prefactor). -/
theorem tirskiiPhi_const_one {a ν α₀ η : ℝ} (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀)
    (hη : α₀ ≤ η) (u : ℝ → ℝ) :
    tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ η u =
      α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a)) := by
  have hinv_pos : 0 < 1 / a := div_pos zero_lt_one ha
  have hcongr :
      (∫ s in α₀..η, tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) a α₀ s u / (s ^ ν * 1)) =
        Real.exp (α₀ ^ 2 / a) * ∫ s in α₀..η, Real.exp (-(1 / a) * s ^ 2) / s ^ ν := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [tirskiiE_const_one, mul_one, ← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  have hapow : (1 / a) ^ ((ν - 1) / 2) = a ^ ((1 - ν) / 2) := by
    rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
    congr 1
    ring
  rw [tirskiiPhi_def, hcongr, integral_exp_neg_mul_sq_div_rpow hinv_pos hα₀ hη hν, hapow]
  have harg1 : 1 / a * η ^ 2 = η ^ 2 / a := one_div_mul_eq_div a (η ^ 2)
  have harg2 : 1 / a * α₀ ^ 2 = α₀ ^ 2 / a := one_div_mul_eq_div a (α₀ ^ 2)
  rw [harg1, harg2]
  ring

/-- Closed-form dimensionless similarity profile `u_2(\eta)` for the heat-flux Stefan problem with
constant thermal coefficients (`\eqref{e23}`, repaired with `\alpha_0^\nu`). -/
def constHeatFluxProfile (a ν α₀ q_star ξ η : ℝ) : ℝ :=
  q_star * α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
    (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a))

/-- Definitional formula for `constHeatFluxProfile`. -/
theorem constHeatFluxProfile_def (a ν α₀ q_star ξ η : ℝ) :
    constHeatFluxProfile a ν α₀ q_star ξ η =
      q_star * α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a)) := rfl

@[simp, grind =]
theorem constHeatFluxProfile_self (a ν α₀ q_star ξ : ℝ) :
    constHeatFluxProfile a ν α₀ q_star ξ ξ = 0 := by
  simp [constHeatFluxProfile_def]

/-- Global continuity of `η ↦ constHeatFluxProfile a ν α₀ q_star ξ η`. -/
theorem continuous_constHeatFluxProfile (a ν α₀ q_star ξ : ℝ) :
    Continuous (constHeatFluxProfile a ν α₀ q_star ξ) := by
  have hgamma :
      Continuous (fun η : ℝ ↦ TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a)) :=
    (TauCeti.continuous_lowerIncompleteGamma ((1 - ν) / 2)).comp
      ((continuous_pow 2).div_const a)
  exact continuous_const.mul (continuous_const.sub hgamma)

private lemma constHeatFluxProfile_eq_integral_rhs {a ν α₀ q_star ξ η : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hη : α₀ ≤ η) (u : ℝ → ℝ) :
    constHeatFluxProfile a ν α₀ q_star ξ η =
      q_star * (tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u -
        tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ η u) := by
  rw [constHeatFluxProfile_def, tirskiiPhi_const_one ha hν hα₀ hξ u,
    tirskiiPhi_const_one ha hν hα₀ hη u]
  ring

private lemma existsUnique_pos_root_of_strictAntiOn {f : ℝ → ℝ} {α₀ ν : ℝ}
    (hα₀ : 0 < α₀) (hν : -1 < ν) (hf_cont : ContinuousOn f (Ici α₀))
    (hf_anti : StrictAntiOn f (Ici α₀)) (hf_top : Tendsto f atTop (𝓝 0))
    (h_low : α₀ ^ (ν + 1) < f α₀) :
    ∃! ξ, α₀ < ξ ∧ f ξ = ξ ^ (ν + 1) := by
  let g : ℝ → ℝ := fun ξ ↦ f ξ - ξ ^ (ν + 1)
  have hg_cont : ContinuousOn g (Ici α₀) :=
    hf_cont.sub (continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hα₀.trans_le hξ).ne')
  have hg_anti : StrictAntiOn g (Ici α₀) := fun x hx y hy hxy ↦
    sub_lt_sub (hf_anti hx hy hxy)
      (Real.rpow_lt_rpow (hα₀.le.trans hx) hxy (by linarith : 0 < ν + 1))
  have hg_bot : Tendsto g atTop atBot := by
    have hrpow_top : Tendsto (fun ξ : ℝ ↦ ξ ^ (ν + 1)) atTop atTop :=
      tendsto_rpow_atTop (by linarith : 0 < ν + 1)
    have hneg_bot : Tendsto (fun ξ : ℝ ↦ -(ξ ^ (ν + 1))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hrpow_top
    simpa only [g, sub_eq_add_neg] using hf_top.add_atBot hneg_bot
  have h0_mem : (0 : ℝ) ∈ Iio (g α₀) := sub_pos.mpr h_low
  obtain ⟨ξ, hξ_gt, hξ_eq⟩ := intermediate_value_Ioi' hg_cont hg_bot h0_mem
  refine ⟨ξ, ⟨hξ_gt, sub_eq_zero.mp hξ_eq⟩, ?_⟩
  rintro ξ' ⟨hξ'_gt, hξ'_eq⟩
  exact hg_anti.injOn hξ'_gt.le hξ_gt.le ((sub_eq_zero.mpr hξ'_eq).trans hξ_eq.symm)

/-- Existence and uniqueness of the melting-front parameter `\xi > \alpha_0` solving the repaired
transcendental equation `\eqref{e24}`–`\eqref{e25}` for constant thermal coefficients. -/
theorem existsUnique_heatFlux_const_root {a ν α₀ q_star lam₀ θ_m l_m γ_m : ℝ}
    (ha : 0 < a) (hν : -1 < ν) (hα₀ : 0 < α₀) (hq : 0 < q_star) (hlam₀ : 0 < lam₀)
    (hθm : 0 < θ_m) (hl_m : 0 < l_m) (hγ_m : 0 < γ_m)
    (h_low : α₀ ^ (ν + 1) < q_star * α₀ ^ ν * lam₀ * θ_m / (2 * l_m * γ_m)) :
    ∃! ξ, α₀ < ξ ∧
      q_star * α₀ ^ ν * lam₀ * θ_m * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
        (2 * l_m * γ_m) = ξ ^ (ν + 1) := by
  let C₀ : ℝ := q_star * α₀ ^ ν * lam₀ * θ_m / (2 * l_m * γ_m)
  have hC₀ : 0 < C₀ :=
    div_pos
      (mul_pos (mul_pos (mul_pos hq (Real.rpow_pos_of_pos hα₀ ν)) hlam₀) hθm)
      (mul_pos (mul_pos zero_lt_two hl_m) hγ_m)
  let f : ℝ → ℝ :=
    fun ξ ↦ q_star * α₀ ^ ν * lam₀ * θ_m * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
      (2 * l_m * γ_m)
  have hf_eq : f = phiUpper C₀ a 1 1 α₀ := by
    ext ξ
    dsimp only [f, C₀]
    rw [phiUpper_def, mul_one, div_mul_eq_mul_div]
  have hf_cont : ContinuousOn f (Ici α₀) := by
    rw [hf_eq]
    exact (continuous_phiUpper C₀ a 1 1 α₀).continuousOn
  have hf_anti : StrictAntiOn f (Ici α₀) := by
    rw [hf_eq]
    exact (strictAntiOn_phiUpper hC₀ ha zero_lt_one zero_lt_one).mono
      (Ici_subset_Ici.mpr hα₀.le)
  have hf_top : Tendsto f atTop (𝓝 0) := by
    rw [hf_eq]
    exact tendsto_phiUpper_atTop ha zero_lt_one zero_lt_one
  have hf_low : α₀ ^ (ν + 1) < f α₀ := by
    rw [hf_eq, phiUpper_self]
    exact h_low
  exact existsUnique_pos_root_of_strictAntiOn hα₀ hν hf_cont hf_anti hf_top hf_low

/-- Complete closed-form similarity ODE and dimensional Stefan PDE solution for constant thermal
coefficients with prescribed heat flux (`\eqref{e20}`–`\eqref{e25}`, repaired). -/
theorem existsUnique_heatFlux_const_stefanSol
    {ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a q_star : ℝ}
    (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hθm : 0 < θ_m)
    (hl_m : 0 < l_m) (hγ_m : 0 < γ_m) (hP₀ : 0 < P₀)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hq : q_star = P₀ * Real.exp (-α₀ ^ 2) / (lam₀ * θ_m * Real.sqrt Real.pi))
    (h_low : α₀ < q_star * lam₀ * θ_m / (2 * l_m * γ_m)) :
    (∃! ξ, α₀ < ξ ∧
      q_star * α₀ ^ ν * lam₀ * θ_m * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
        (2 * l_m * γ_m) = ξ ^ (ν + 1)) ∧
    ∀ ξ, α₀ < ξ →
      q_star * α₀ ^ ν * lam₀ * θ_m * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
          (2 * l_m * γ_m) = ξ ^ (ν + 1) →
        IsHeatFluxODEBVP (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ q_star
          (2 * l_m * γ_m / (θ_m * lam₀)) ξ (constHeatFluxProfile a ν α₀ q_star ξ) ∧
        IsHeatFluxStefanSol (fun _ ↦ c₀) (fun _ ↦ ρ₀) (fun _ ↦ lam₀) ν α₀ θ_m l_m γ_m P₀
          (fun z t ↦ θ_m * (constHeatFluxProfile a ν α₀ q_star ξ (similarityVar z t) + 1))
          (fun t ↦ 2 * ξ * Real.sqrt t) := by
  have ha_pos : 0 < a := by rw [ha]; exact div_pos hlam₀ (mul_pos hc₀ hρ₀)
  have hq_pos : 0 < q_star := by
    rw [hq]
    exact div_pos (mul_pos hP₀ (Real.exp_pos _))
      (mul_pos (mul_pos hlam₀ hθm) (Real.sqrt_pos.mpr Real.pi_pos))
  have h_low_rpow : α₀ ^ (ν + 1) < q_star * α₀ ^ ν * lam₀ * θ_m / (2 * l_m * γ_m) := by
    rw [Real.rpow_add_one hα₀.ne' ν]
    have hmul := mul_lt_mul_of_pos_left h_low (Real.rpow_pos_of_pos hα₀ ν)
    linarith [show α₀ ^ ν * (q_star * lam₀ * θ_m / (2 * l_m * γ_m)) =
      q_star * α₀ ^ ν * lam₀ * θ_m / (2 * l_m * γ_m) by ring,
      show α₀ ^ ν * α₀ = α₀ ^ ν * α₀ by rfl]
  refine ⟨existsUnique_heatFlux_const_root ha_pos (by linarith : -1 < ν) hα₀ hq_pos hlam₀ hθm
    hl_m hγ_m h_low_rpow, ?_⟩
  intro ξ hξ hroot
  have hcoeff : IsCoeffBoundedLipschitz (fun _ ↦ 1) (fun _ ↦ 1) 1 1 0 1 1 0 :=
    isCoeffBoundedLipschitz_const zero_lt_one zero_lt_one
  let M : ℝ := 2 * l_m * γ_m / (θ_m * lam₀)
  have hM_pos : 0 < M :=
    div_pos (mul_pos (mul_pos zero_lt_two hl_m) hγ_m) (mul_pos hθm hlam₀)
  let u₂ : ℝ → ℝ := constHeatFluxProfile a ν α₀ q_star ξ
  have hu_cont : ContinuousOn u₂ (Icc α₀ ξ) :=
    (continuous_constHeatFluxProfile a ν α₀ q_star ξ).continuousOn
  have hu_int : ∀ η ∈ Icc α₀ ξ,
      u₂ η = q_star * (tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u₂ -
        tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ η u₂) :=
    fun η hη ↦ constHeatFluxProfile_eq_integral_rhs ha_pos hν hα₀ hξ.le hη.1 u₂
  have hxi_eq :
      q_star * α₀ ^ ν * tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) a α₀ ξ u₂ / (M * 1) = ξ ^ (ν + 1) := by
    rw [tirskiiE_const_one, mul_one]
    dsimp only [M]
    rw [← hroot]
    field_simp [hθm.ne', hlam₀.ne', hl_m.ne', hγ_m.ne']
  have hode : IsHeatFluxODEBVP (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ q_star M ξ u₂ :=
    (isHeatFluxODEBVP_iff_integral hcoeff hα₀ hξ ha_pos hM_pos.ne' hu_cont).mpr ⟨hu_int, hxi_eq⟩
  have hL_eq : dimlessThermalCond (fun _ ↦ lam₀) lam₀ θ_m θ_m = fun _ ↦ 1 := by
    ext y; rw [dimlessThermalCond_def, div_self hlam₀.ne']
  have hN_eq : dimlessHeatCap (fun _ ↦ c₀) (fun _ ↦ ρ₀) c₀ ρ₀ θ_m θ_m = fun _ ↦ 1 := by
    ext y; rw [dimlessHeatCap_def, div_self (mul_ne_zero hc₀.ne' hρ₀.ne')]
  have hode_dim :
      IsHeatFluxODEBVP (dimlessThermalCond (fun _ ↦ lam₀) lam₀ θ_m θ_m)
        (dimlessHeatCap (fun _ ↦ c₀) (fun _ ↦ ρ₀) c₀ ρ₀ θ_m θ_m) a ν α₀ q_star M ξ u₂ := by
    rwa [hL_eq, hN_eq]
  have hpde := isHeatFluxStefanSol_of_odeBVP hα₀ ha_pos hθm.ne' hlam₀.ne' hc₀.ne' hρ₀.ne' ha
    hlam₀.ne' hq rfl hode_dim
  exact ⟨hode, hpde⟩

/-- Closed-form dimensionless similarity profile `u_2(\eta)` for the convective Stefan problem with
constant thermal coefficients (`\eqref{e26}`, repaired with `\alpha_0^\nu` and denominator `1/2`).
-/
def constConvectiveProfile (a ν α₀ p_star ξ η : ℝ) : ℝ :=
  (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a)))) /
    (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a))))

/-- Definitional formula for `constConvectiveProfile`. -/
theorem constConvectiveProfile_def (a ν α₀ p_star ξ η : ℝ) :
    constConvectiveProfile a ν α₀ p_star ξ η =
      (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a)))) /
        (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a)))) := rfl

@[simp, grind =]
theorem constConvectiveProfile_self {a ν α₀ p_star ξ : ℝ} (ha : 0 < a) (hα₀ : 0 < α₀)
    (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star) :
    constConvectiveProfile a ν α₀ p_star ξ ξ = 1 := by
  rw [constConvectiveProfile_def]
  have hsq : α₀ ^ 2 / a ≤ ξ ^ 2 / a := div_le_div_of_nonneg_right (by nlinarith) ha.le
  have hgam : 0 ≤ TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a) :=
    sub_nonneg.mpr (TauCeti.lowerIncompleteGamma_monotone ((1 - ν) / 2) hsq)
  have hpref : 0 ≤ p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2)) :=
    mul_nonneg hp (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hα₀.le ν) zero_le_two)
      (Real.exp_pos _).le) (Real.rpow_nonneg ha.le _))
  have hden : 0 < 1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a))) := by
    nlinarith
  exact div_self hden.ne'

/-- Global continuity of `η ↦ constConvectiveProfile a ν α₀ p_star ξ η`. -/
theorem continuous_constConvectiveProfile (a ν α₀ p_star ξ : ℝ) :
    Continuous (constConvectiveProfile a ν α₀ p_star ξ) := by
  have hgamma :
      Continuous (fun η : ℝ ↦ TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 / a)) :=
    (TauCeti.continuous_lowerIncompleteGamma ((1 - ν) / 2)).comp
      ((continuous_pow 2).div_const a)
  exact (continuous_const.add
    (continuous_const.mul (continuous_const.mul (hgamma.sub continuous_const)))).div_const _

private lemma constConvectiveProfile_eq_integral_rhs {a ν α₀ p_star ξ η : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hη : α₀ ≤ η) (u : ℝ → ℝ) :
    constConvectiveProfile a ν α₀ p_star ξ η =
      (1 + p_star * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ η u) /
        (1 + p_star * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u) := by
  rw [constConvectiveProfile_def, tirskiiPhi_const_one ha hν hα₀ hη u,
    tirskiiPhi_const_one ha hν hα₀ hξ u]

/-- Existence and uniqueness of the melting-front parameter `\xi > \alpha_0` solving the repaired
convective transcendental equation `\eqref{e27}`–`\eqref{e28}` for constant thermal coefficients. -/
theorem existsUnique_convective_const_root {a ν α₀ p_star ste : ℝ}
    (ha : 0 < a) (hν_lo : -1 < ν) (hν_hi : ν < 1) (hα₀ : 0 < α₀)
    (hp : 0 < p_star) (hste : 0 < ste)
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * p_star * ste / 2) :
    ∃! ξ, α₀ < ξ ∧
      a * α₀ ^ ν * p_star * ste * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
        (2 * (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a))))) = ξ ^ (ν + 1) := by
  let K : ℝ := p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2))
  have hK_pos : 0 < K :=
    mul_pos hp (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hα₀ ν) zero_lt_two)
      (Real.exp_pos _)) (Real.rpow_pos_of_pos ha _))
  let D : ℝ → ℝ := fun ξ ↦
    2 * (1 + K * (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a)))
  let N : ℝ → ℝ := fun ξ ↦ a * α₀ ^ ν * p_star * ste * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2))
  let f : ℝ → ℝ := fun ξ ↦ N ξ / D ξ
  have hN_pos : ∀ ξ, 0 < N ξ := fun ξ ↦
    mul_pos (mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hα₀ ν)) hp) hste) (Real.exp_pos _)
  have hD_ge_two : ∀ ξ ∈ Ici α₀, 2 ≤ D ξ := by
    intro ξ hξ
    have hsq : α₀ ^ 2 / a ≤ ξ ^ 2 / a :=
      div_le_div_of_nonneg_right (by nlinarith [mem_Ici.mp hξ]) ha.le
    have hgam : 0 ≤ TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a) :=
      sub_nonneg.mpr (TauCeti.lowerIncompleteGamma_monotone ((1 - ν) / 2) hsq)
    dsimp only [D]
    nlinarith [mul_nonneg hK_pos.le hgam]
  have hN_eq : N = phiUpper (a * α₀ ^ ν * p_star * ste) a 1 1 α₀ := by
    ext ξ; dsimp only [N]; rw [phiUpper_def, mul_one]
  have hf_cont : ContinuousOn f (Ici α₀) := by
    have hN_cont : ContinuousOn N (Ici α₀) := by
      rw [hN_eq]; exact (continuous_phiUpper _ a 1 1 α₀).continuousOn
    have hD_cont : ContinuousOn D (Ici α₀) :=
      continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        (((TauCeti.continuous_lowerIncompleteGamma ((1 - ν) / 2)).comp
          ((continuous_pow 2).div_const a)).continuousOn.sub continuousOn_const)))
    exact hN_cont.div hD_cont fun ξ hξ ↦ (zero_lt_two.trans_le (hD_ge_two ξ hξ)).ne'
  have hf_anti : StrictAntiOn f (Ici α₀) := by
    intro x hx y hy hxy
    have hshape : 0 < (1 - ν) / 2 := by linarith [hν_hi]
    have hN_anti : N y < N x := by
      rw [hN_eq]
      exact strictAntiOn_phiUpper
        (mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hα₀ ν)) hp) hste)
        ha zero_lt_one zero_lt_one (hα₀.le.trans hx) (hα₀.le.trans hy) hxy
    have hD_lt : D x < D y := by
      have hsq : x ^ 2 / a < y ^ 2 / a :=
        div_lt_div_of_pos_right (by nlinarith [hα₀.le.trans hx, hxy]) ha
      have hgam := TauCeti.strictMonoOn_lowerIncompleteGamma hshape
        (div_nonneg (sq_nonneg x) ha.le) (div_nonneg (sq_nonneg y) ha.le) hsq
      dsimp only [D]
      nlinarith [hK_pos]
    have hDx_pos : 0 < D x := zero_lt_two.trans_le (hD_ge_two x hx)
    calc
      N y / D y < N y / D x := div_lt_div_of_pos_left (hN_pos y) hDx_pos hD_lt
      _ < N x / D x := div_lt_div_of_pos_right hN_anti hDx_pos
  have hf_top : Tendsto f atTop (𝓝 0) := by
    have hN_top : Tendsto (fun ξ ↦ N ξ / 2) atTop (𝓝 0) := by
      rw [hN_eq]
      simpa only [zero_div] using
        (tendsto_phiUpper_atTop (C₀ := a * α₀ ^ ν * p_star * ste) ha zero_lt_one
          zero_lt_one).div_const 2
    refine squeeze_zero' ?_ ?_ hN_top
    · filter_upwards [eventually_ge_atTop α₀] with ξ hξ
      exact div_nonneg (hN_pos ξ).le (zero_lt_two.trans_le (hD_ge_two ξ hξ)).le
    · filter_upwards [eventually_ge_atTop α₀] with ξ hξ
      exact div_le_div_of_nonneg_left (hN_pos ξ).le zero_lt_two (hD_ge_two ξ hξ)
  have hf_low : α₀ ^ (ν + 1) < f α₀ := by
    have hf0 : f α₀ = a * α₀ ^ ν * p_star * ste / 2 := by
      dsimp only [f, N, D]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_zero]
    rwa [hf0]
  have hroot := existsUnique_pos_root_of_strictAntiOn hα₀ hν_lo hf_cont hf_anti hf_top hf_low
  convert hroot using 3 with ξ
  dsimp only [f, N, D, K]
  ring_nf

/-- Complete closed-form similarity ODE and dimensional Stefan PDE solution for constant thermal
coefficients with convective boundary condition (`\eqref{e20}`, `\eqref{e26}`–`\eqref{e28}`,
repaired). -/
theorem existsUnique_convective_const_stefanSol
    {ν α₀ θ_m θ_star l_m γ_m q lam₀ c₀ ρ₀ a p_star ste : ℝ}
    (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hθ : θ_m ≠ θ_star)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀) (hq : 0 < q) (hste : 0 < ste)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hp : p_star = q / (lam₀ * Real.sqrt Real.pi))
    (hste_eq : l_m * γ_m / (lam₀ * (θ_star - θ_m)) = 1 / (a * ste))
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * p_star * ste / 2) :
    (∃! ξ, α₀ < ξ ∧
      a * α₀ ^ ν * p_star * ste * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
        (2 * (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a))))) = ξ ^ (ν + 1)) ∧
    ∀ ξ, α₀ < ξ →
      a * α₀ ^ ν * p_star * ste * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) /
          (2 * (1 + p_star * (α₀ ^ ν / 2 * Real.exp (α₀ ^ 2 / a) * a ^ ((1 - ν) / 2) *
            (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 / a) -
              TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 / a))))) = ξ ^ (ν + 1) →
        IsConvectiveODEBVP (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ p_star ste ξ
          (constConvectiveProfile a ν α₀ p_star ξ) ∧
        IsConvectiveStefanSol (fun _ ↦ c₀) (fun _ ↦ ρ₀) (fun _ ↦ lam₀)
          ν α₀ θ_m θ_star l_m γ_m q
          (fun z t ↦ θ_star + (θ_m - θ_star) *
            constConvectiveProfile a ν α₀ p_star ξ (similarityVar z t))
          (fun t ↦ 2 * ξ * Real.sqrt t) := by
  have ha_pos : 0 < a := by rw [ha]; exact div_pos hlam₀ (mul_pos hc₀ hρ₀)
  have hp_pos : 0 < p_star := by
    rw [hp]; exact div_pos hq (mul_pos hlam₀ (Real.sqrt_pos.mpr Real.pi_pos))
  refine ⟨existsUnique_convective_const_root ha_pos (by linarith : -1 < ν) hν hα₀ hp_pos hste
    h_low, ?_⟩
  intro ξ hξ hroot
  have hcoeff : IsCoeffBoundedLipschitz (fun _ ↦ 1) (fun _ ↦ 1) 1 1 0 1 1 0 :=
    isCoeffBoundedLipschitz_const zero_lt_one zero_lt_one
  let u₂ : ℝ → ℝ := constConvectiveProfile a ν α₀ p_star ξ
  have hu_cont : ContinuousOn u₂ (Icc α₀ ξ) :=
    (continuous_constConvectiveProfile a ν α₀ p_star ξ).continuousOn
  have hu_int : ∀ η ∈ Icc α₀ ξ,
      u₂ η = (1 + p_star * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ η u₂) /
        (1 + p_star * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u₂) :=
    fun η hη ↦ constConvectiveProfile_eq_integral_rhs ha_pos hν hα₀ hξ.le hη.1 u₂
  have hxi_eq :
      a * α₀ ^ ν * p_star * ste * tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) a α₀ ξ u₂ /
        (2 * (1 + p_star * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u₂)) = ξ ^ (ν + 1) := by
    rw [tirskiiE_const_one, tirskiiPhi_const_one ha_pos hν hα₀ hξ.le u₂]
    exact hroot
  have hode : IsConvectiveODEBVP (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ p_star ste ξ u₂ :=
    (isConvectiveODEBVP_iff_integral hcoeff hα₀ hξ ha_pos hp_pos.le hste.ne' hu_cont).mpr
      ⟨hu_int, hxi_eq⟩
  have hL_eq : dimlessThermalCond (fun _ ↦ lam₀) lam₀ θ_star (θ_m - θ_star) = fun _ ↦ 1 := by
    ext y; rw [dimlessThermalCond_def, div_self hlam₀.ne']
  have hN_eq : dimlessHeatCap (fun _ ↦ c₀) (fun _ ↦ ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star) =
      fun _ ↦ 1 := by
    ext y; rw [dimlessHeatCap_def, div_self (mul_ne_zero hc₀.ne' hρ₀.ne')]
  have hode_dim :
      IsConvectiveODEBVP (dimlessThermalCond (fun _ ↦ lam₀) lam₀ θ_star (θ_m - θ_star))
        (dimlessHeatCap (fun _ ↦ c₀) (fun _ ↦ ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star))
        a ν α₀ p_star ste ξ u₂ := by
    rwa [hL_eq, hN_eq]
  have hpde := isConvectiveStefanSol_of_odeBVP hα₀ ha_pos hθ hlam₀.ne' hc₀.ne' hρ₀.ne' hste.ne'
    ha hp hste_eq hode_dim
  exact ⟨hode, hpde⟩

end ConstantThermalCoeffs

/-! ### 2. Linear Thermal Coefficients -/

section LinearThermalCoeffs

/-- Linear temperature-dependent specific heat capacity
`c(\theta) = c_0 (1 + \alpha (\theta - \theta^*) / (\theta_m - \theta^*))` (`\eqref{e29}`). -/
def linSpecHeat (c₀ θ_star θ_m α θ : ℝ) : ℝ :=
  c₀ * (1 + α * ((θ - θ_star) / (θ_m - θ_star)))

/-- Definitional formula for `linSpecHeat`. -/
theorem linSpecHeat_def (c₀ θ_star θ_m α θ : ℝ) :
    linSpecHeat c₀ θ_star θ_m α θ = c₀ * (1 + α * ((θ - θ_star) / (θ_m - θ_star))) := rfl

@[simp, grind =]
theorem linSpecHeat_ref (c₀ θ_star θ_m α : ℝ) :
    linSpecHeat c₀ θ_star θ_m α θ_star = c₀ := by
  simp [linSpecHeat_def]

/-- Linear temperature-dependent thermal conductivity
`\lambda(\theta) = \lambda_0 (1 + \beta (\theta - \theta^*) / (\theta_m - \theta^*))`
(`\eqref{e29}`). -/
def linThermalCond (lam₀ θ_star θ_m β θ : ℝ) : ℝ :=
  lam₀ * (1 + β * ((θ - θ_star) / (θ_m - θ_star)))

/-- Definitional formula for `linThermalCond`. -/
theorem linThermalCond_def (lam₀ θ_star θ_m β θ : ℝ) :
    linThermalCond lam₀ θ_star θ_m β θ = lam₀ * (1 + β * ((θ - θ_star) / (θ_m - θ_star))) := rfl

@[simp, grind =]
theorem linThermalCond_ref (lam₀ θ_star θ_m β : ℝ) :
    linThermalCond lam₀ θ_star θ_m β θ_star = lam₀ := by
  simp [linThermalCond_def]

/-- Constant mass density `\rho(\theta) = \rho_0` (`\eqref{e29}`). -/
def constDensity (ρ₀ : ℝ) : ℝ → ℝ := fun _ ↦ ρ₀

/-- Definitional formula for `constDensity`. -/
theorem constDensity_def (ρ₀ θ : ℝ) : constDensity ρ₀ θ = ρ₀ := rfl

@[simp, grind =]
theorem constDensity_apply (ρ₀ θ : ℝ) : constDensity ρ₀ θ = ρ₀ := rfl

/-- Dimensionless thermal conductivity associated to `linThermalCond` equals `1 + \beta u`
(`\eqref{NL2}`, Section 4.2). -/
@[simp]
theorem dimlessThermalCond_linThermalCond {lam₀ θ_star θ_m β : ℝ}
    (hlam₀ : lam₀ ≠ 0) (hθ : θ_m ≠ θ_star) (u : ℝ) :
    dimlessThermalCond (linThermalCond lam₀ θ_star θ_m β) lam₀ θ_star (θ_m - θ_star) u =
      1 + β * u := by
  have hΔ : θ_m - θ_star ≠ 0 := sub_ne_zero.mpr hθ
  rw [dimlessThermalCond_def, linThermalCond_def]
  field_simp [hlam₀, hΔ]
  ring

/-- Dimensionless volumetric heat capacity associated to `linSpecHeat` and `constDensity` equals
`1 + \alpha u` (`\eqref{NL2}`, Section 4.2). -/
@[simp]
theorem dimlessHeatCap_linSpecHeat {c₀ ρ₀ θ_star θ_m α : ℝ}
    (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hθ : θ_m ≠ θ_star) (u : ℝ) :
    dimlessHeatCap (linSpecHeat c₀ θ_star θ_m α) (constDensity ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star) u =
      1 + α * u := by
  have hΔ : θ_m - θ_star ≠ 0 := sub_ne_zero.mpr hθ
  rw [dimlessHeatCap_def, linSpecHeat_def, constDensity_def]
  field_simp [hc₀, hρ₀, hΔ]
  ring

/-- Exact Gaussian reduction of `tirskiiE` for linear thermal coefficients in the matched-slope
regime `L^*(y) = N^*(y) = 1 + \alpha y` (`\eqref{e30}` when `\alpha = \beta`). -/
theorem tirskiiE_linear_matched {α a α₀ η : ℝ} {u : ℝ → ℝ}
    (hα : 0 ≤ α) (hu : ∀ s ∈ uIcc α₀ η, 0 ≤ u s) :
    tirskiiE (fun y ↦ 1 + α * y) (fun y ↦ 1 + α * y) a α₀ η u =
      Real.exp (-(1 / a) * (η ^ 2 - α₀ ^ 2)) := by
  rw [tirskiiE_def]
  congr 1
  have hcongr :
      (∫ s in α₀..η, s * ((1 + α * u s) / (1 + α * u s))) = ∫ s in α₀..η, s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hpos : 0 < 1 + α * u s :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα (hu s hs))
    rw [div_self hpos.ne', mul_one]
  rw [hcongr, integral_id]
  ring

/-- Existence of a classical similarity ODE and dimensional Stefan PDE solution for **unclamped**
linear thermal coefficients (`\eqref{e29}`) under the convective boundary condition. Since the
dimensionless similarity profile satisfies `0 < u_2 \le 1` globally, the clamped-linear extension
agrees identically with the genuine linear laws along the solution. -/
theorem exists_convective_linear_stefanSol
    {α β ν α₀ θ_m θ_star l_m γ_m q lam₀ c₀ ρ₀ a ste ξ_max : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hν₀ : 0 ≤ ν) (hν : ν < 1)
    (hα₀ : 0 < α₀) (hθ : θ_m ≠ θ_star)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀) (hq : 0 < q) (hste : 0 < ste)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hste_eq : l_m * γ_m / (lam₀ * (θ_star - θ_m)) = 1 / (a * ste))
    (hξ_max : α₀ < ξ_max)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max,
      epsConvective a ν 1 (1 + β) β (1 + α) α (q / (lam₀ * Real.sqrt Real.pi)) α₀ ξ < 1)
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * (q / (lam₀ * Real.sqrt Real.pi)) * ste / 2)
    (h_high : phiUpper (a * α₀ ^ ν * (q / (lam₀ * Real.sqrt Real.pi)) * ste / 2)
      a 1 (1 + β) α₀ ξ_max < ξ_max ^ (ν + 1)) :
    ∃ ξ_c u₂, α₀ < ξ_c ∧ ξ_c < ξ_max ∧ Continuous u₂ ∧ (∀ s, 0 < u₂ s ∧ u₂ s ≤ 1) ∧
      IsConvectiveODEBVP (fun y ↦ 1 + β * y) (fun y ↦ 1 + α * y)
        a ν α₀ (q / (lam₀ * Real.sqrt Real.pi)) ste ξ_c u₂ ∧
      IsConvectiveStefanSol (linSpecHeat c₀ θ_star θ_m α) (constDensity ρ₀)
        (linThermalCond lam₀ θ_star θ_m β) ν α₀ θ_m θ_star l_m γ_m q
        (fun z t ↦ θ_star + (θ_m - θ_star) * u₂ (similarityVar z t))
        (fun t ↦ 2 * ξ_c * Real.sqrt t) := by
  have ha_pos : 0 < a := by rw [ha]; exact div_pos hlam₀ (mul_pos hc₀ hρ₀)
  let c_clamp : ℝ → ℝ :=
    fun θ ↦ c₀ * (1 + α * min (max ((θ - θ_star) / (θ_m - θ_star)) 0) 1)
  let lam_clamp : ℝ → ℝ :=
    fun θ ↦ lam₀ * (1 + β * min (max ((θ - θ_star) / (θ_m - θ_star)) 0) 1)
  have hΔ : θ_m - θ_star ≠ 0 := sub_ne_zero.mpr hθ
  have hL_clamp :
      dimlessThermalCond lam_clamp lam₀ θ_star (θ_m - θ_star) =
        fun y ↦ 1 + β * min (max y 0) 1 := by
    ext y
    dsimp only [lam_clamp]
    rw [dimlessThermalCond_def,
      show (θ_star + (θ_m - θ_star) * y - θ_star) / (θ_m - θ_star) = y by field_simp [hΔ]; ring,
      mul_div_cancel_left₀ _ hlam₀.ne']
  have hN_clamp :
      dimlessHeatCap c_clamp (constDensity ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star) =
        fun y ↦ 1 + α * min (max y 0) 1 := by
    ext y
    dsimp only [c_clamp]
    rw [dimlessHeatCap_def, constDensity_def,
      show (θ_star + (θ_m - θ_star) * y - θ_star) / (θ_m - θ_star) = y by field_simp [hΔ]; ring]
    field_simp [hc₀.ne', hρ₀.ne']
  have hcoeff :
      IsCoeffBoundedLipschitz
        (dimlessThermalCond lam_clamp lam₀ θ_star (θ_m - θ_star))
        (dimlessHeatCap c_clamp (constDensity ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star))
        1 (1 + β) β 1 (1 + α) α := by
    rw [hL_clamp, hN_clamp]
    exact isCoeffBoundedLipschitz_clampedLinear hα hβ
  obtain ⟨ξ_c, u₂, hξc_lo, hξc_hi, hu_cont, hu_rng, hode_clamp, _⟩ :=
    exists_isConvectiveStefanSol hcoeff hν₀ hν hα₀ hθ hlam₀ hc₀ hρ₀ hq hste ha hste_eq
      hξ_max h_eps h_low h_high
  rw [hL_clamp, hN_clamp] at hode_clamp
  have hclamp_u : ∀ s, min (max (u₂ s) 0) 1 = u₂ s := fun s ↦ by
    rw [max_eq_left (hu_rng s).1.le, min_eq_left (hu_rng s).2]
  have hode_lin :
      IsConvectiveODEBVP (fun y ↦ 1 + β * y) (fun y ↦ 1 + α * y)
        a ν α₀ (q / (lam₀ * Real.sqrt Real.pi)) ste ξ_c u₂ := by
    rw [isConvectiveODEBVP_iff] at hode_clamp ⊢
    simpa only [hclamp_u] using hode_clamp
  have hode_dim :
      IsConvectiveODEBVP
        (dimlessThermalCond (linThermalCond lam₀ θ_star θ_m β) lam₀ θ_star (θ_m - θ_star))
        (dimlessHeatCap (linSpecHeat c₀ θ_star θ_m α) (constDensity ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star))
        a ν α₀ (q / (lam₀ * Real.sqrt Real.pi)) ste ξ_c u₂ := by
    have hL_lin :
        dimlessThermalCond (linThermalCond lam₀ θ_star θ_m β) lam₀ θ_star (θ_m - θ_star) =
          fun y ↦ 1 + β * y :=
      funext (dimlessThermalCond_linThermalCond hlam₀.ne' hθ)
    have hN_lin :
        dimlessHeatCap (linSpecHeat c₀ θ_star θ_m α) (constDensity ρ₀) c₀ ρ₀ θ_star (θ_m - θ_star) =
          fun y ↦ 1 + α * y :=
      funext (dimlessHeatCap_linSpecHeat hc₀.ne' hρ₀.ne' hθ)
    rwa [hL_lin, hN_lin]
  have hpde_lin :=
    isConvectiveStefanSol_of_odeBVP hα₀ ha_pos hθ hlam₀.ne' hc₀.ne' hρ₀.ne' hste.ne'
      ha rfl hste_eq hode_dim
  exact ⟨ξ_c, u₂, hξc_lo, hξc_hi, hu_cont, hu_rng, hode_lin, hpde_lin⟩

end LinearThermalCoeffs

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma sqrt_two_bounds : (7 : ℝ) / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma two_rpow_half_eq_sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 :=
  (Real.sqrt_eq_rpow 2).symm

private lemma two_rpow_five_halves : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 := by
  have hsplit : (5 : ℝ) / 2 = (2 : ℕ) + (1 : ℝ) / 2 := by norm_num
  rw [hsplit, Real.rpow_add zero_lt_two, Real.rpow_natCast, two_rpow_half_eq_sqrt]
  ring

private lemma two_rpow_three_halves : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
  have hsplit : (3 : ℝ) / 2 = (1 : ℕ) + (1 : ℝ) / 2 := by norm_num
  rw [hsplit, Real.rpow_add zero_lt_two, Real.rpow_natCast, pow_one, two_rpow_half_eq_sqrt]

private lemma phiTilde_witness_lt_half :
    phiTilde 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 2 < 1 / 2 := by
  rw [phiTilde_def]
  have hsub1 : (3 : ℝ) - 1 / 2 = 5 / 2 := by norm_num
  have hsub2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub1, hsub2]
  simp only [Real.one_rpow]
  rw [two_rpow_five_halves, two_rpow_half_eq_sqrt]
  linarith [sqrt_two_bounds.2]

private lemma two_lt_exp_three_mul_ratio : (2 : ℝ) < Real.exp (3 * (100 / 101 : ℝ)) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 1 < Real.exp (3 * (100 / 101 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  exact h1.trans_lt h2

private lemma phiUpper_two_lt_two_rpow :
    phiUpper 2 1 1 (101 / 100) 1 2 < (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) := by
  rw [phiUpper_def, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, two_rpow_three_halves]
  have hexp_pos : 0 < Real.exp (3 * (100 / 101 : ℝ)) := Real.exp_pos _
  have h_inv : Real.exp (-(1 / (1 * (101 / 100))) * ((2 : ℝ) ^ 2 - 1 ^ 2)) =
      (Real.exp (3 * (100 / 101 : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    norm_num
  rw [h_inv]
  have h1 : 2 * (Real.exp (3 * (100 / 101 : ℝ)))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hexp_pos]
    exact two_lt_exp_three_mul_ratio
  linarith [sqrt_two_bounds.1]

/-- Joint intended-domain non-vacuity witness for `exists_isHeatFluxStefanSol` on genuinely
non-constant thermal conductivity and heat capacity (`L_{\mathrm{bar}} = N_{\mathrm{bar}} = 1/100`),
exhibiting concrete physical parameters satisfying every contraction and envelope hypothesis. -/
theorem heatFlux_nondegenerate_witness :
    let c : ℝ → ℝ := fun θ ↦ 1 + (1 / 100) * min (max (θ - 1) 0) 1
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ → ℝ := fun θ ↦ 1 + (1 / 100) * min (max (θ - 1) 0) 1
    c 1 ≠ c 2 ∧ lam 1 ≠ lam 2 ∧
    ∃ ξ_star ξ_bar u₂,
      1 < ξ_bar ∧ ξ_bar < ξ_star ∧ Continuous u₂ ∧
      epsHeatFlux 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 1 ξ_star = 1 ∧
      IsHeatFluxODEBVP
        (dimlessThermalCond lam 1 1 1)
        (dimlessHeatCap c ρ 1 1 1 1)
        1 (1 / 2) 1 1 (1 / 2) ξ_bar u₂ ∧
      IsHeatFluxStefanSol c ρ lam (1 / 2) 1 1 (1 / 4) 1 (Real.exp 1 * Real.sqrt Real.pi)
        (fun z t ↦ 1 * (u₂ (similarityVar z t) + 1))
        (fun t ↦ 2 * ξ_bar * Real.sqrt t) := by
  intro c ρ lam
  have hc_nonconst : c 1 ≠ c 2 := by
    dsimp only [c]
    norm_num
  have hlam_nonconst : lam 1 ≠ lam 2 := by
    dsimp only [lam]
    norm_num
  refine ⟨hc_nonconst, hlam_nonconst, ?_⟩
  have hL_eq : dimlessThermalCond lam 1 1 1 = fun y ↦ 1 + (1 / 100) * min (max y 0) 1 := by
    ext y
    dsimp only [lam]
    rw [dimlessThermalCond_def, div_one, show 1 + 1 * y - 1 = y by ring]
  have hN_eq : dimlessHeatCap c ρ 1 1 1 1 = fun y ↦ 1 + (1 / 100) * min (max y 0) 1 := by
    ext y
    dsimp only [c, ρ]
    rw [dimlessHeatCap_def, mul_one, mul_one, div_one, show 1 + 1 * y - 1 = y by ring]
  have hcoeff :
      IsCoeffBoundedLipschitz
        (dimlessThermalCond lam 1 1 1)
        (dimlessHeatCap c ρ 1 1 1 1)
        1 (101 / 100) (1 / 100) 1 (101 / 100) (1 / 100) := by
    rw [hL_eq, hN_eq, show (101 : ℝ) / 100 = 1 + 1 / 100 by norm_num]
    exact isCoeffBoundedLipschitz_clampedLinear (by norm_num) (by norm_num)
  have h_pos : (0 : ℝ) < 1 / 100 ∨ (0 : ℝ) < 1 / 100 := Or.inl (by norm_num)
  obtain ⟨ξ_star, ⟨hξ_star_gt1, hξ_star_eq⟩, _⟩ :=
    existsUnique_xiStar_heatFlux (a := 1) (ν := 1 / 2) (L_m := 1) (L_bar := 1 / 100)
      (N_M := 101 / 100) (N_bar := 1 / 100) (q_star := 1) (α₀ := 1)
      zero_lt_one (by norm_num) zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) h_pos zero_lt_one
  have heps_two : epsHeatFlux 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 1 2 < 1 := by
    rw [epsHeatFlux_def]
    linarith [phiTilde_witness_lt_half]
  have h2_lt_star : 2 < ξ_star := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [hξ_star_eq, heps_two]
    · have hmono := strictMonoOn_epsHeatFlux (a := 1) (ν := 1 / 2) (L_m := 1) (L_bar := 1 / 100)
        (N_M := 101 / 100) (N_bar := 1 / 100) (q_star := 1) (α₀ := 1)
        zero_lt_one (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        (by norm_num) h_pos zero_lt_one hξ_star_gt1.le (by norm_num : (1 : ℝ) ≤ 2) hlt
      linarith [hξ_star_eq, heps_two, hmono]
  have h_high : phiUpper 2 1 1 (101 / 100) 1 ξ_star < ξ_star ^ ((1 : ℝ) / 2 + 1) := by
    have h1 : phiUpper 2 1 1 (101 / 100) 1 ξ_star < phiUpper 2 1 1 (101 / 100) 1 2 :=
      strictAntiOn_phiUpper zero_lt_two zero_lt_one zero_lt_one (by norm_num)
        (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hξ_star_gt1.le) h2_lt_star
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) < ξ_star ^ ((1 : ℝ) / 2 + 1) :=
      Real.rpow_lt_rpow (by norm_num) h2_lt_star (by norm_num)
    exact (h1.trans phiUpper_two_lt_two_rpow).trans h2
  have hP₀ : (0 : ℝ) < Real.exp 1 * Real.sqrt Real.pi :=
    mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr Real.pi_pos)
  have hq : (1 : ℝ) =
      (Real.exp 1 * Real.sqrt Real.pi) * Real.exp (-1 ^ 2) / (1 * 1 * Real.sqrt Real.pi) := by
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp : Real.exp 1 * Real.exp (-1 ^ 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    calc
      (1 : ℝ) = (Real.exp 1 * Real.exp (-1 ^ 2)) * Real.sqrt Real.pi /
          (1 * 1 * Real.sqrt Real.pi) := by
        rw [hexp, one_mul, one_mul, one_mul, div_self hpi]
      _ = (Real.exp 1 * Real.sqrt Real.pi) * Real.exp (-1 ^ 2) /
          (1 * 1 * Real.sqrt Real.pi) := by ring
  have hM : (1 : ℝ) / 2 = 2 * (1 / 4) * 1 / (1 * lam 1) := by
    dsimp only [lam]
    norm_num
  have hC₀ : (2 : ℝ) = 1 * 1 ^ ((1 : ℝ) / 2) / ((1 / 2) * dimlessThermalCond lam 1 1 1 0) := by
    rw [hL_eq]
    norm_num
  have h_low : (1 : ℝ) ^ ((1 : ℝ) / 2 + 1) < 2 := by
    rw [Real.one_rpow]
    norm_num
  obtain ⟨ξ_bar, u₂, hξ_lo, hξ_hi, hu_cont, hode, hpde⟩ :=
    exists_isHeatFluxStefanSol hcoeff (by norm_num) (by norm_num) zero_lt_one zero_lt_one
      (by norm_num) zero_lt_one hP₀ zero_lt_one zero_lt_one zero_lt_one (by norm_num)
      hq hM hC₀ h_pos hξ_star_gt1 hξ_star_eq h_low h_high
  exact ⟨ξ_star, ξ_bar, u₂, hξ_lo, hξ_hi, hu_cont, hξ_star_eq, hode, hpde⟩

/-- Joint intended-domain non-vacuity witness for `exists_convective_linear_stefanSol` on genuinely
non-constant unclamped linear thermal coefficients (`\alpha = \beta = 1/100`), producing an explicit
classical convective Stefan PDE and similarity ODE solution. -/
theorem convective_linear_nondegenerate_witness :
    linSpecHeat 1 5 1 (1 / 100) 5 ≠ linSpecHeat 1 5 1 (1 / 100) 1 ∧
    linThermalCond 1 5 1 (1 / 100) 5 ≠ linThermalCond 1 5 1 (1 / 100) 1 ∧
    ∃ ξ_c u₂,
      1 < ξ_c ∧ ξ_c < 2 ∧ Continuous u₂ ∧ (∀ s, 0 < u₂ s ∧ u₂ s ≤ 1) ∧
      IsConvectiveODEBVP (fun y ↦ 1 + (1 / 100) * y) (fun y ↦ 1 + (1 / 100) * y)
        1 (1 / 2) 1 1 4 ξ_c u₂ ∧
      IsConvectiveStefanSol
        (linSpecHeat 1 5 1 (1 / 100)) (constDensity 1) (linThermalCond 1 5 1 (1 / 100))
        (1 / 2) 1 1 5 1 1 (Real.sqrt Real.pi)
        (fun z t ↦ 5 + (1 - 5) * u₂ (similarityVar z t))
        (fun t ↦ 2 * ξ_c * Real.sqrt t) := by
  have hc_nonconst : linSpecHeat 1 5 1 (1 / 100) 5 ≠ linSpecHeat 1 5 1 (1 / 100) 1 := by
    rw [linSpecHeat_def, linSpecHeat_def]
    norm_num
  have hlam_nonconst : linThermalCond 1 5 1 (1 / 100) 5 ≠ linThermalCond 1 5 1 (1 / 100) 1 := by
    rw [linThermalCond_def, linThermalCond_def]
    norm_num
  refine ⟨hc_nonconst, hlam_nonconst, ?_⟩
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hp_one : Real.sqrt Real.pi / (1 * Real.sqrt Real.pi) = 1 := by
    rw [one_mul, div_self hpi_pos.ne']
  have h_eps : ∀ ξ ∈ Icc (1 : ℝ) 2,
      epsConvective 1 (1 / 2) 1 (1 + 1 / 100) (1 / 100) (1 + 1 / 100) (1 / 100)
        (Real.sqrt Real.pi / (1 * Real.sqrt Real.pi)) 1 ξ < 1 := by
    intro ξ hξ
    rw [hp_one, show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num, epsConvective_def]
    have hphi_mono :
        phiTilde 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 ξ ≤
          phiTilde 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 2 :=
      phiTilde_mono hξ.1 hξ.2 zero_lt_one (by norm_num) zero_lt_one zero_lt_one
        (by norm_num) (by norm_num) (by norm_num)
    have hnum_lt : 2 * 1 * phiTilde 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 ξ < 1 := by
      linarith [hphi_mono, phiTilde_witness_lt_half]
    have hnum_nn : 0 ≤ 2 * 1 * phiTilde 1 (1 / 2) 1 (1 / 100) (101 / 100) (1 / 100) 1 ξ :=
      mul_nonneg (by norm_num)
        (phiTilde_nonneg zero_lt_one (by norm_num) zero_lt_one hξ.1 zero_lt_one
          (by norm_num) (by norm_num) (by norm_num))
    have hden_ge := epsConvective_denom_ge_one (a := 1) (ν := 1 / 2) (L_m := 1)
      (L_M := 101 / 100) (N_M := 101 / 100) (p_star := 1) (α₀ := 1) (z := ξ)
      zero_lt_one zero_lt_one hξ.1 zero_lt_one (by norm_num) (by norm_num) zero_le_one
    exact (div_le_self hnum_nn hden_ge).trans_lt hnum_lt
  have h_low :
      (1 : ℝ) ^ ((1 : ℝ) / 2 + 1) <
        1 * 1 ^ ((1 : ℝ) / 2) * (Real.sqrt Real.pi / (1 * Real.sqrt Real.pi)) * 4 / 2 := by
    rw [hp_one, Real.one_rpow, Real.one_rpow]
    norm_num
  have h_high :
      phiUpper (1 * 1 ^ ((1 : ℝ) / 2) * (Real.sqrt Real.pi / (1 * Real.sqrt Real.pi)) * 4 / 2)
        1 1 (1 + 1 / 100) 1 2 < (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) := by
    rw [hp_one, Real.one_rpow,
      show 1 * 1 * 1 * 4 / (2 : ℝ) = 2 by norm_num,
      show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num]
    exact phiUpper_two_lt_two_rpow
  obtain ⟨ξ_c, u₂, hξ_lo, hξ_hi, hu_cont, hu_rng, hode, hpde⟩ :=
    exists_convective_linear_stefanSol
      (α := 1 / 100) (β := 1 / 100) (ν := 1 / 2) (α₀ := 1) (θ_m := 1) (θ_star := 5)
      (l_m := 1) (γ_m := 1) (q := Real.sqrt Real.pi) (lam₀ := 1) (c₀ := 1) (ρ₀ := 1)
      (a := 1) (ste := 4) (ξ_max := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one (by norm_num)
      zero_lt_one zero_lt_one zero_lt_one hpi_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h_eps h_low h_high
  rw [hp_one] at hode
  exact ⟨ξ_c, u₂, hξ_lo, hξ_hi, hu_cont, hu_rng, hode, hpde⟩

end NonVacuityWitnesses

end Papers.arxiv_2207_09104

end
