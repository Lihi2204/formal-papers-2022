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

public import Papers.arxiv_2207_09104.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nonlinear One-Phase Generalized Stefan Problem: Similarity Reduction and Integral Reformulations

Dimensionless PDE reformulations, similarity-variable bridges to nonlinear ordinary differential
boundary value problems, and integral equation equivalences via the Tirskii kernels `tirskiiE` and
`tirskiiPhi` for T. A. Nauryz, *Nonlinear Stefan Problem for one-phase generalized heat equation
with heat flux and convective boundary condition* (`main.tex`,
`arXiv:2207.09104`).

## Main declarations

- **Dimensionless PDE equivalences**: `Papers.arxiv_2207_09104.isHeatFluxStefanSol_iff_dimless`,
  `Papers.arxiv_2207_09104.isConvectiveStefanSol_iff_dimless`.
- **Similarity PDE to ODE bridges**:
  `Papers.arxiv_2207_09104.isHeatFluxDimlessStefanSol_of_odeBVP`,
  `Papers.arxiv_2207_09104.isHeatFluxODEBVP_of_dimlessStefanSol`,
  `Papers.arxiv_2207_09104.isHeatFluxODEBVP_iff_dimlessStefanSol`,
  `Papers.arxiv_2207_09104.isHeatFluxStefanSol_of_odeBVP`,
  `Papers.arxiv_2207_09104.isConvectiveDimlessStefanSol_of_odeBVP`,
  `Papers.arxiv_2207_09104.isConvectiveODEBVP_of_dimlessStefanSol`,
  `Papers.arxiv_2207_09104.isConvectiveODEBVP_iff_dimlessStefanSol`,
  `Papers.arxiv_2207_09104.isConvectiveStefanSol_of_odeBVP`.
- **ODE BVP and integral equation equivalences**:
  `Papers.arxiv_2207_09104.isHeatFluxODEBVP_iff_integral`,
  `Papers.arxiv_2207_09104.isConvectiveODEBVP_iff_integral`,
  `Papers.arxiv_2207_09104.hasDerivWithinAt_convective_integralSol`.

## Source correspondence

- Section 2.1 (`\eqref{15}`–`\eqref{20}`): `isHeatFluxStefanSol_iff_dimless`.
- Section 2.1 (`\eqref{21}`–`\eqref{26}`): `isHeatFluxDimlessStefanSol_of_odeBVP`,
  `isHeatFluxODEBVP_of_dimlessStefanSol`, `isHeatFluxODEBVP_iff_dimlessStefanSol`,
  `isHeatFluxStefanSol_of_odeBVP`.
- Section 2.1 (`\eqref{27}`–`\eqref{30}`): `isHeatFluxODEBVP_iff_integral`.
- Section 2.2 (`\eqref{e1}`–`\eqref{e6}`): `isConvectiveStefanSol_iff_dimless`.
- Section 2.2 (`\eqref{e6}`–`\eqref{e9}`): `isConvectiveDimlessStefanSol_of_odeBVP`,
  `isConvectiveODEBVP_of_dimlessStefanSol`, `isConvectiveODEBVP_iff_dimlessStefanSol`,
  `isConvectiveStefanSol_of_odeBVP`.
- Section 2.2 (`\eqref{e10}`–`\eqref{e11}`) and Section 3.2 (`\eqref{e15}`):
  `isConvectiveODEBVP_iff_integral`, `hasDerivWithinAt_convective_integralSol`.

## Formalization Notes

- Section 2.1 (`main.tex`, after `\eqref{26}` and `\eqref{30}`): prints
  `q^* = P_0 e^{-\alpha_0^2} / (\alpha_0 \theta_m \sqrt{\pi})` and
  `M = 2 l_m \gamma_m / (\lambda_0 \theta_m \lambda(\theta_m))` and uses `\lambda(\theta_m)` in
  `\eqref{30}`; substituting `\eqref{21}`–`\eqref{22}` into `\eqref{17}` and `\eqref{19}` gives
  `q^* = P_0 e^{-\alpha_0^2} / (\lambda_0 \theta_m \sqrt{\pi})`,
  `M = 2 l_m \gamma_m / (\theta_m \lambda(\theta_m))`, and `M L^*(0)` in the denominator of
  `\eqref{30}` (`isHeatFluxStefanSol_of_odeBVP`, `isHeatFluxODEBVP_iff_integral`).
- Section 2.2 (`\eqref{e10}`, `\eqref{e11}`, `\eqref{e15}`): includes a duplicate `\alpha_0^\nu`
  factor in front of `\Phi` (already inside `tirskiiPhi`), omits `p^*` in the numerator of
  `\eqref{e11}`, and evaluates `\Phi` at `\eta` rather than `\xi` in the denominator of
  `\eqref{e15}` (`isConvectiveODEBVP_iff_integral`, `hasDerivWithinAt_convective_integralSol`).
- Reverse PDE-to-ODE bridges: `IsHeatFluxODEBVP` and `IsConvectiveODEBVP` state the ODE up to
  the closed endpoints `\alpha_0` and `\xi`, whereas the PDE predicates hold on the open interior;
  recovering the ODE at the endpoints uses continuity of `L_bar, N_bar` and nonvanishing of
  `L_bar` along `u_2([\alpha_0, \xi])` (`isHeatFluxODEBVP_of_dimlessStefanSol`,
  `isConvectiveODEBVP_of_dimlessStefanSol`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Dimensionless PDE Equivalences -/

section DimensionlessEquiv

private theorem affine_inv_recover {c d v : ℝ} (hd : d ≠ 0) : c + d * ((v - c) / d) = v := by
  field_simp [hd]; ring

private theorem continuousOn_affine_inv_iff {f : ℝ → ℝ} {c d : ℝ} (hd : d ≠ 0) {s : Set ℝ} :
    ContinuousOn f s ↔ ContinuousOn (fun z ↦ (f z - c) / d) s := by
  refine ⟨fun hf ↦ (hf.sub continuousOn_const).div_const d, fun hdiv ↦ ?_⟩
  have hrec : (fun z ↦ c + d * ((f z - c) / d)) = f := funext fun z ↦ affine_inv_recover hd
  rw [← hrec]; exact continuousOn_const.add (continuousOn_const.mul hdiv)

private theorem differentiableWithinAt_affine_inv_iff {f : ℝ → ℝ} {c d : ℝ} (hd : d ≠ 0)
    {s : Set ℝ} {x : ℝ} :
    DifferentiableWithinAt ℝ f s x ↔ DifferentiableWithinAt ℝ (fun z ↦ (f z - c) / d) s x := by
  refine ⟨fun hf ↦ (hf.sub (differentiableWithinAt_const c)).div_const d, fun hdiv ↦ ?_⟩
  have hrec : (fun z ↦ c + d * ((f z - c) / d)) = f := funext fun z ↦ affine_inv_recover hd
  rw [← hrec]
  exact (differentiableWithinAt_const c).add ((differentiableWithinAt_const d).mul hdiv)

private theorem differentiableAt_affine_inv_iff {f : ℝ → ℝ} {c d x : ℝ} (hd : d ≠ 0) :
    DifferentiableAt ℝ f x ↔ DifferentiableAt ℝ (fun z ↦ (f z - c) / d) x := by
  refine ⟨fun hf ↦ (hf.sub (differentiableAt_const c)).div_const d, fun hdiv ↦ ?_⟩
  have hrec : (fun z ↦ c + d * ((f z - c) / d)) = f := funext fun z ↦ affine_inv_recover hd
  rw [← hrec]; exact (differentiableAt_const c).add ((differentiableAt_const d).mul hdiv)

private theorem deriv_affine_inv {f : ℝ → ℝ} (c d x : ℝ) :
    deriv (fun w ↦ (f w - c) / d) x = deriv f x / d := by
  rw [show (fun w ↦ (f w - c) / d) = fun w ↦ d⁻¹ • (f w + (-c)) by
      ext w; simp [div_eq_mul_inv, sub_eq_add_neg, mul_comm],
    deriv_fun_const_smul_field, deriv_add_const, smul_eq_mul, mul_comm, ← div_eq_mul_inv]

private theorem derivWithin_affine_inv {f : ℝ → ℝ} (c d : ℝ) (s : Set ℝ) (x : ℝ) :
    derivWithin (fun w ↦ (f w - c) / d) s x = derivWithin f s x / d := by
  rw [show (fun w ↦ (f w - c) / d) = fun w ↦ d⁻¹ • (f w + (-c)) by
      ext w; simp [div_eq_mul_inv, sub_eq_add_neg, mul_comm],
    derivWithin_fun_const_smul_field, derivWithin_add_const, smul_eq_mul, mul_comm,
    ← div_eq_mul_inv]

private theorem dimless_pde_iff {c ρ lam : ℝ → ℝ} {ν lam₀ c₀ ρ₀ a θ_ref Δθ : ℝ}
    (hΔ : Δθ ≠ 0) (hlam₀ : lam₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (ha : a = lam₀ / (c₀ * ρ₀))
    {θ₂ : ℝ → ℝ → ℝ} {t z : ℝ} :
    HasDerivAt (fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w)
        (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) z ↔
      HasDerivAt
        (fun w ↦ a * (dimlessThermalCond lam lam₀ θ_ref Δθ ((θ₂ w t - θ_ref) / Δθ) * w ^ ν *
          deriv (fun y ↦ (θ₂ y t - θ_ref) / Δθ) w))
        (dimlessHeatCap c ρ c₀ ρ₀ θ_ref Δθ ((θ₂ z t - θ_ref) / Δθ) * z ^ ν *
          deriv (fun τ ↦ (θ₂ z τ - θ_ref) / Δθ) t) z := by
  have hden : c₀ * ρ₀ * Δθ ≠ 0 := mul_ne_zero (mul_ne_zero hc₀ hρ₀) hΔ
  have hfun :
      (fun w ↦ a * (dimlessThermalCond lam lam₀ θ_ref Δθ ((θ₂ w t - θ_ref) / Δθ) * w ^ ν *
        deriv (fun y ↦ (θ₂ y t - θ_ref) / Δθ) w)) =
      (fun w ↦ (lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w) / (c₀ * ρ₀ * Δθ)) := by
    ext w; rw [dimlessThermalCond_def, affine_inv_recover hΔ, deriv_affine_inv, ha]
    field_simp [hlam₀, hc₀, hρ₀, hΔ]
  have hrhs :
      dimlessHeatCap c ρ c₀ ρ₀ θ_ref Δθ ((θ₂ z t - θ_ref) / Δθ) * z ^ ν *
        deriv (fun τ ↦ (θ₂ z τ - θ_ref) / Δθ) t =
      (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) / (c₀ * ρ₀ * Δθ) := by
    rw [dimlessHeatCap_def, affine_inv_recover hΔ, deriv_affine_inv]
    field_simp [hc₀, hρ₀, hΔ]
  rw [hfun, hrhs]
  refine ⟨fun h ↦ h.div_const (c₀ * ρ₀ * Δθ), fun h ↦ ?_⟩
  have hmul := h.const_mul (c₀ * ρ₀ * Δθ)
  rwa [show (fun w ↦ c₀ * ρ₀ * Δθ * ((lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w) /
      (c₀ * ρ₀ * Δθ))) = fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w by
      ext w; field_simp [hden],
    mul_div_cancel₀ _ hden] at hmul

private theorem dimless_core_iff {c ρ lam : ℝ → ℝ} {ν α₀ lam₀ c₀ ρ₀ a θ_ref Δθ : ℝ}
    (hΔ : Δθ ≠ 0) (hlam₀ : lam₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (ha : a = lam₀ / (c₀ * ρ₀))
    {θ₂ : ℝ → ℝ → ℝ} {β : ℝ → ℝ} {B₁ B₂ : Prop} (hB : B₁ ↔ B₂) :
    (β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
      (∀ t > 0, ContinuousOn (fun z ↦ θ₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
      (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
        DifferentiableWithinAt ℝ (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ θ₂ z τ) t) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        HasDerivAt (fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w)
          (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) z) ∧ B₁) ↔
    (β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
      (∀ t > 0, ContinuousOn (fun z ↦ (θ₂ z t - θ_ref) / Δθ)
        (Icc (vapourBoundary α₀ t) (β t))) ∧
      (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
        DifferentiableWithinAt ℝ (fun w ↦ (θ₂ w t - θ_ref) / Δθ)
          (Icc (vapourBoundary α₀ t) (β t)) z) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        DifferentiableAt ℝ (fun τ ↦ (θ₂ z τ - θ_ref) / Δθ) t) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        HasDerivAt
          (fun w ↦ a * (dimlessThermalCond lam lam₀ θ_ref Δθ ((θ₂ w t - θ_ref) / Δθ) * w ^ ν *
            deriv (fun y ↦ (θ₂ y t - θ_ref) / Δθ) w))
          (dimlessHeatCap c ρ c₀ ρ₀ θ_ref Δθ ((θ₂ z t - θ_ref) / Δθ) * z ^ ν *
            deriv (fun τ ↦ (θ₂ z τ - θ_ref) / Δθ) t) z) ∧ B₂) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall₂_congr fun _ _ ↦ continuousOn_affine_inv_iff hΔ)
      (and_congr (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
        differentiableWithinAt_affine_inv_iff hΔ)
        (and_congr (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
          differentiableAt_affine_inv_iff hΔ)
          (and_congr (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
            dimless_pde_iff hΔ hlam₀ hc₀ hρ₀ ha) hB)))

/-- Equivalence between the dimensional one-phase Stefan problem with prescribed heat flux
(`\eqref{10}`–`\eqref{14}`) and its dimensionless formulation (`\eqref{16}`–`\eqref{20}`). -/
theorem isHeatFluxStefanSol_iff_dimless {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a fluxConst stefanConst : ℝ}
    {θ₂ : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hθm : θ_m ≠ 0) (hlam₀ : lam₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hflux : fluxConst = P₀ * Real.exp (-α₀ ^ 2) / (2 * lam₀ * θ_m * Real.sqrt Real.pi))
    (hstef : stefanConst = l_m * γ_m / (lam₀ * θ_m)) :
    IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀ θ₂ β ↔
      IsHeatFluxDimlessStefanSol
        (dimlessThermalCond lam lam₀ θ_m θ_m)
        (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m)
        a ν α₀ fluxConst stefanConst (dimlessHeatFluxTemp θ_m θ₂) β := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlt : lam₀ * θ_m ≠ 0 := mul_ne_zero hlam₀ hθm
  simp_rw [isHeatFluxStefanSol_iff, isHeatFluxDimlessStefanSol_iff, dimlessHeatFluxTemp_def]
  refine dimless_core_iff hθm hlam₀ hc₀ hρ₀ ha (and_congr (forall₂_congr fun t ht ↦ ?_)
    (and_congr (forall₂_congr fun t _ ↦ ?_) (forall₂_congr fun t _ ↦ ?_)))
  · have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [dimlessThermalCond_def, affine_inv_recover hθm, derivWithin_affine_inv, hflux,
      Real.sqrt_mul Real.pi_pos.le]
    constructor <;> intro h <;> field_simp [hlam₀, hθm, hpi, hsqt] at h ⊢ <;> linarith
  · constructor <;> intro h
    · rw [h, sub_self, zero_div]
    · field_simp [hθm] at h; linarith
  · rw [dimlessThermalCond_def, affine_inv_recover hθm, derivWithin_affine_inv, hstef]
    constructor <;> intro h <;> field_simp [hlt] at h ⊢ <;> linarith

/-- Equivalence between the dimensional one-phase Stefan problem with convective boundary
condition (`\eqref{10}`, `\eqref{11a}`, `\eqref{12}`–`\eqref{14}`) and its dimensionless
formulation (`\eqref{e2}`–`\eqref{e6}`). -/
theorem isConvectiveStefanSol_iff_dimless {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m θ_star l_m γ_m q lam₀ c₀ ρ₀ a q_dim ste : ℝ}
    {θ₂ : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hθ : θ_m ≠ θ_star) (hlam₀ : lam₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hste : ste ≠ 0)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hq : q_dim = q / (2 * lam₀ * Real.sqrt Real.pi))
    (hste_eq : l_m * γ_m / (lam₀ * (θ_star - θ_m)) = 1 / (a * ste)) :
    IsConvectiveStefanSol c ρ lam ν α₀ θ_m θ_star l_m γ_m q θ₂ β ↔
      IsConvectiveDimlessStefanSol
        (dimlessThermalCond lam lam₀ θ_star (θ_m - θ_star))
        (dimlessHeatCap c ρ c₀ ρ₀ θ_star (θ_m - θ_star))
        a ν α₀ q_dim ste (dimlessConvectiveTemp θ_star θ_m θ₂) β := by
  have hΔ : θ_m - θ_star ≠ 0 := sub_ne_zero.mpr hθ
  have hΔ' : θ_star - θ_m ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha_ne : a ≠ 0 := by rw [ha]; exact div_ne_zero hlam₀ (mul_ne_zero hc₀ hρ₀)
  have haste : a * ste ≠ 0 := mul_ne_zero ha_ne hste
  have hcross : l_m * γ_m * (a * ste) = lam₀ * (θ_star - θ_m) := by
    have := hste_eq; field_simp [hlam₀, hΔ', haste] at this; rw [← mul_assoc]; exact this
  simp_rw [isConvectiveStefanSol_iff, isConvectiveDimlessStefanSol_iff, dimlessConvectiveTemp_def]
  refine dimless_core_iff hΔ hlam₀ hc₀ hρ₀ ha (and_congr (forall₂_congr fun t ht ↦ ?_)
    (and_congr (forall₂_congr fun t _ ↦ ?_) (forall₂_congr fun t _ ↦ ?_)))
  · have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [dimlessThermalCond_def, affine_inv_recover hΔ, derivWithin_affine_inv, hq,
      Real.sqrt_mul Real.pi_pos.le]
    constructor <;> intro h <;> field_simp [hlam₀, hΔ, hpi, hsqt] at h ⊢ <;> linarith
  · constructor <;> intro h
    · rw [h]; exact div_self hΔ
    · field_simp [hΔ] at h; linarith
  · rw [dimlessThermalCond_def, affine_inv_recover hΔ, derivWithin_affine_inv]
    conv_rhs => rw [← mul_left_inj' (mul_ne_zero hlam₀ hΔ')]
    rw [show lam (θ₂ (β t) t) / lam₀ * (derivWithin (fun w ↦ θ₂ w t)
          (Icc (vapourBoundary α₀ t) (β t)) (β t) / (θ_m - θ_star)) * (lam₀ * (θ_star - θ_m)) =
        -lam (θ₂ (β t) t) * derivWithin (fun w ↦ θ₂ w t)
          (Icc (vapourBoundary α₀ t) (β t)) (β t) by field_simp [hlam₀, hΔ, hΔ']; ring,
      show deriv β t / (a * ste) * (lam₀ * (θ_star - θ_m)) = l_m * γ_m * deriv β t by
        rw [← hcross]; field_simp [ha_ne, hste]]

end DimensionlessEquiv

/-! ### 2. Similarity PDE to ODE Bridges -/

section SimilarityBridge

private theorem deriv_meltingBoundary {ξ t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ 2 * ξ * Real.sqrt τ) t = ξ / Real.sqrt t := by
  have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * ξ)).deriv]; field_simp [hsqt]

private theorem similarityVar_mem_Icc {α₀ ξ t w : ℝ} (ht : 0 < t)
    (hw : w ∈ Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) :
    similarityVar w t ∈ Icc α₀ ξ := by
  have hsqt := Real.sqrt_pos.mpr ht
  rw [vapourBoundary_def] at hw; rw [similarityVar_def]
  exact ⟨(le_div_iff₀ (mul_pos two_pos hsqt)).mpr (by linarith [hw.1]),
    (div_le_iff₀ (mul_pos two_pos hsqt)).mpr (by linarith [hw.2])⟩

private theorem similarityVar_mem_Ioo {α₀ ξ t w : ℝ} (ht : 0 < t)
    (hw : w ∈ Ioo (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) :
    similarityVar w t ∈ Ioo α₀ ξ := by
  have hsqt := Real.sqrt_pos.mpr ht
  rw [vapourBoundary_def] at hw; rw [similarityVar_def]
  exact ⟨(lt_div_iff₀ (mul_pos two_pos hsqt)).mpr (by linarith [hw.1]),
    (div_lt_iff₀ (mul_pos two_pos hsqt)).mpr (by linarith [hw.2])⟩

private theorem derivWithin_similarity_compose {u₂ : ℝ → ℝ} {α₀ ξ t z : ℝ}
    (hξ : α₀ < ξ) (ht : 0 < t)
    (hu_diff : DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) (similarityVar z t))
    (hz : z ∈ Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) :
    derivWithin (fun w ↦ u₂ (similarityVar w t))
        (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) z =
      (1 / (2 * Real.sqrt t)) * derivWithin u₂ (Icc α₀ ξ) (similarityVar z t) := by
  have hcomp := derivWithin_comp z hu_diff
    (hasDerivAt_similarityVar_z z t).differentiableAt.differentiableWithinAt
    fun _ hw ↦ similarityVar_mem_Icc ht hw
  have hvb : vapourBoundary α₀ t < 2 * ξ * Real.sqrt t := by
    rw [vapourBoundary_def]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hξ zero_lt_two) (Real.sqrt_pos.mpr ht)
  change derivWithin (u₂ ∘ fun w ↦ similarityVar w t)
    (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) z = _
  rw [hcomp, (hasDerivAt_similarityVar_z z t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hvb z hz), mul_comm]

private theorem derivWithin_similarity_left {u₂ : ℝ → ℝ} {α₀ ξ t : ℝ} (hξ : α₀ < ξ)
    (ht : 0 < t) (hdiff : DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) α₀)
    (hbnd : vapourBoundary α₀ t < 2 * ξ * Real.sqrt t) :
    derivWithin (fun w ↦ u₂ (similarityVar w t))
        (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) (vapourBoundary α₀ t) =
      derivWithin u₂ (Icc α₀ ξ) α₀ / (2 * Real.sqrt t) := by
  have hsim := similarityVar_vapourBoundary α₀ ht
  rw [show derivWithin (fun w ↦ u₂ (similarityVar w t))
        (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) (vapourBoundary α₀ t) =
      (1 / (2 * Real.sqrt t)) * derivWithin u₂ (Icc α₀ ξ) (similarityVar (vapourBoundary α₀ t) t)
    from derivWithin_similarity_compose hξ ht (by rw [hsim]; exact hdiff)
      (left_mem_Icc.mpr hbnd.le), hsim]; ring

private theorem derivWithin_similarity_right {u₂ : ℝ → ℝ} {α₀ ξ t : ℝ} (hξ : α₀ < ξ)
    (ht : 0 < t) (hdiff : DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) ξ)
    (hbnd : vapourBoundary α₀ t < 2 * ξ * Real.sqrt t) :
    derivWithin (fun w ↦ u₂ (similarityVar w t))
        (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) (2 * ξ * Real.sqrt t) =
      derivWithin u₂ (Icc α₀ ξ) ξ / (2 * Real.sqrt t) := by
  have hsim := similarityVar_meltingBoundary ξ ht
  rw [show derivWithin (fun w ↦ u₂ (similarityVar w t))
        (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) (2 * ξ * Real.sqrt t) =
      (1 / (2 * Real.sqrt t)) * derivWithin u₂ (Icc α₀ ξ) (similarityVar (2 * ξ * Real.sqrt t) t)
    from derivWithin_similarity_compose hξ ht (by rw [hsim]; exact hdiff)
      (right_mem_Icc.mpr hbnd.le), hsim]; ring

private theorem rpow_eq_sim_rpow {ν w t : ℝ} (ht : 0 < t) (hη : 0 < similarityVar w t) :
    w ^ ν = (2 * Real.sqrt t) ^ ν * (similarityVar w t) ^ ν := by
  have h2sqt : 0 < 2 * Real.sqrt t := mul_pos two_pos (Real.sqrt_pos.mpr ht)
  conv_lhs => rw [show w = (2 * Real.sqrt t) * similarityVar w t by
    rw [similarityVar_def]; field_simp [h2sqt.ne']]
  exact Real.mul_rpow h2sqt.le hη.le

private theorem hasDerivWithinAt_integral_Icc {f : ℝ → ℝ} {α₀ ξ η : ℝ}
    (hξ : α₀ ≤ ξ) (hf : ContinuousOn f (Icc α₀ ξ)) (hη : η ∈ Icc α₀ ξ) :
    HasDerivWithinAt (fun s ↦ ∫ τ in α₀..s, f τ) (f η) (Icc α₀ ξ) η := by
  have hfact : Fact (η ∈ Icc α₀ ξ) := ⟨hη⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc α₀ ξ)
    ((hf.intervalIntegrable_of_Icc hξ : IntervalIntegrable f volume α₀ ξ).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hξ]; exact hη)))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc η) (hf η hη)

private theorem hasDerivWithinAt_tirskiiE_of_cont {L_bar N_bar : ℝ → ℝ} {a α₀ ξ : ℝ}
    {u₂ : ℝ → ℝ} (hξ : α₀ ≤ ξ) (hu : ContinuousOn u₂ (Icc α₀ ξ))
    (hL_cont : ContinuousOn L_bar (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_bar (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_bar (u₂ η) ≠ 0) :
    ∀ η ∈ Icc α₀ ξ,
      HasDerivWithinAt (fun s ↦ tirskiiE L_bar N_bar a α₀ s u₂)
        (-(2 / a) * (η * (N_bar (u₂ η) / L_bar (u₂ η))) *
          tirskiiE L_bar N_bar a α₀ η u₂) (Icc α₀ ξ) η := by
  intro η hη
  have hmaps := mapsTo_image u₂ (Icc α₀ ξ)
  have hcont : ContinuousOn (fun s ↦ s * (N_bar (u₂ s) / L_bar (u₂ s))) (Icc α₀ ξ) :=
    continuousOn_id.mul ((hN_cont.comp hu hmaps).div (hL_cont.comp hu hmaps) hL_ne)
  refine ((hasDerivWithinAt_integral_Icc hξ hcont hη).const_mul (-(2 / a))).exp.congr_deriv ?_
  rw [tirskiiE_def, mul_comm]

private theorem ode_first_integral_of_cont {L_star N_star : ℝ → ℝ} {a ν α₀ ξ : ℝ}
    {u₂ : ℝ → ℝ} (hα₀ : 0 < α₀) (hξ : α₀ < ξ) (ha : 0 < a)
    (hu : ContinuousOn u₂ (Icc α₀ ξ))
    (hL_cont : ContinuousOn L_star (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_star (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_star (u₂ η) ≠ 0)
    (hode : ∀ η ∈ Icc α₀ ξ,
      HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
        (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η) :
    ∀ η ∈ Icc α₀ ξ,
      L_star (u₂ η) * η ^ ν * derivWithin u₂ (Icc α₀ ξ) η =
        L_star (u₂ α₀) * α₀ ^ ν * derivWithin u₂ (Icc α₀ ξ) α₀ *
          tirskiiE L_star N_star a α₀ η u₂ := by
  let F : ℝ → ℝ := fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s
  let G : ℝ → ℝ := fun s ↦ F s / tirskiiE L_star N_star a α₀ s u₂
  have hE := hasDerivWithinAt_tirskiiE_of_cont hξ.le hu hL_cont hN_cont hL_ne (a := a)
  have hG : ∀ η ∈ Icc α₀ ξ, HasDerivWithinAt G 0 (Icc α₀ ξ) η := fun η hη ↦ by
    have hE_ne : tirskiiE L_star N_star a α₀ η u₂ ≠ 0 := (tirskiiE_pos _ _ _ _ _ _).ne'
    refine ((hode η hη).fun_div (hE η hη) hE_ne).congr_deriv ?_
    change ((-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) *
        tirskiiE L_star N_star a α₀ η u₂ - F η * (-(2 / a) * (η * (N_star (u₂ η) /
        L_star (u₂ η))) * tirskiiE L_star N_star a α₀ η u₂)) /
        tirskiiE L_star N_star a α₀ η u₂ ^ 2 = 0
    dsimp only [F]; rw [Real.rpow_add_one (hα₀.trans_le hη.1).ne' ν]
    field_simp [ha.ne', hE_ne, hL_ne η hη]; ring
  have hconst := constant_of_derivWithin_zero (fun η hη ↦ (hG η hη).differentiableWithinAt)
    fun η hη ↦ (hG η (Ico_subset_Icc_self hη)).derivWithin
      (uniqueDiffOn_Icc hξ η (Ico_subset_Icc_self hη))
  intro η hη; have hEq : G η = G α₀ := hconst η hη; dsimp only [G, F] at hEq
  rw [tirskiiE_self, div_one] at hEq
  exact (div_eq_iff (tirskiiE_pos _ _ _ _ _ _).ne').mp hEq

private theorem sim_pde_core_of_ode {L_bar N_bar : ℝ → ℝ} {a ν α₀ ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a) (hξ : α₀ < ξ)
    (hdiff : ∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η)
    (hode : ∀ η ∈ Icc α₀ ξ,
      HasDerivWithinAt (fun s ↦ L_bar (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
        (-(2 / a) * η ^ (ν + 1) * N_bar (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η) :
    let T₂ : ℝ → ℝ → ℝ := fun z t ↦ u₂ (similarityVar z t)
    let β : ℝ → ℝ := fun t ↦ 2 * ξ * Real.sqrt t
    β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
    (∀ t > 0, ContinuousOn (fun z ↦ T₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
    (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
      DifferentiableWithinAt ℝ (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
    (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ T₂ z τ) t) ∧
    (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
      HasDerivAt (fun w ↦ a * (L_bar (T₂ w t) * w ^ ν * deriv (fun y ↦ T₂ y t) w))
        (N_bar (T₂ z t) * z ^ ν * deriv (fun τ ↦ T₂ z τ) t) z) := by
  intro T₂ β
  have hu_diff_Ioo : ∀ η ∈ Ioo α₀ ξ, DifferentiableAt ℝ u₂ η := fun η hη ↦
    (hdiff η (Ioo_subset_Icc_self hη)).differentiableAt (Icc_mem_nhds hη.1 hη.2)
  have hu_deriv_Ioo : ∀ η ∈ Ioo α₀ ξ, derivWithin u₂ (Icc α₀ ξ) η = deriv u₂ η := fun η hη ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hη.1 hη.2)
  have hdiff_T₂ : ∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
      DifferentiableWithinAt ℝ (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z :=
    fun t ht z hz ↦ (hdiff _ (similarityVar_mem_Icc ht hz)).comp z
      (hasDerivAt_similarityVar_z z t).differentiableAt.differentiableWithinAt
      fun w hw ↦ similarityVar_mem_Icc ht hw
  refine ⟨by simp [β], fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht z hz ↦ (hdiff_T₂ t ht z hz).continuousWithinAt, hdiff_T₂,
    fun t ht z hz ↦ (hu_diff_Ioo _ (similarityVar_mem_Ioo ht hz)).comp t
      (hasDerivAt_similarityVar_t z ht).differentiableAt, fun t ht z hz ↦ ?_⟩
  · rw [vapourBoundary_def]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hξ zero_lt_two) (Real.sqrt_pos.mpr ht)
  · exact ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * ξ)).differentiableAt
  · have hη_mem := similarityVar_mem_Ioo ht hz
    have hη_pos : 0 < similarityVar z t := hα₀.trans hη_mem.1
    have hderiv_t : deriv (fun τ ↦ T₂ z τ) t =
        (-z / (4 * t * Real.sqrt t)) * deriv u₂ (similarityVar z t) := by
      have hcd := ((hu_diff_Ioo _ hη_mem).hasDerivAt.comp t (hasDerivAt_similarityVar_t z ht)).deriv
      change deriv (fun τ ↦ T₂ z τ) t = _ at hcd; rw [hcd, mul_comm]
    have heq_nhds :
        (fun w ↦ a * (L_bar (T₂ w t) * w ^ ν * deriv (fun y ↦ T₂ y t) w)) =ᶠ[𝓝 z]
        (fun w ↦ a * (2 * Real.sqrt t) ^ ν / (2 * Real.sqrt t) *
          (L_bar (u₂ (similarityVar w t)) * (similarityVar w t) ^ ν *
            derivWithin u₂ (Icc α₀ ξ) (similarityVar w t))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      have hw_η := similarityVar_mem_Ioo ht hw
      have hdw : deriv (fun y ↦ T₂ y t) w =
          derivWithin u₂ (Icc α₀ ξ) (similarityVar w t) / (2 * Real.sqrt t) := by
        have hdc := ((hu_diff_Ioo _ hw_η).hasDerivAt.comp w (hasDerivAt_similarityVar_z w t)).deriv
        change deriv (fun y ↦ T₂ y t) w = _ at hdc; rw [hdc, hu_deriv_Ioo _ hw_η]; ring
      rw [hdw, rpow_eq_sim_rpow ht (hα₀.trans hw_η.1)]; dsimp only [T₂]; ring
    refine (((((hode _ (Ioo_subset_Icc_self hη_mem)).hasDerivAt
      (Icc_mem_nhds hη_mem.1 hη_mem.2)).comp z (hasDerivAt_similarityVar_z z t)).const_mul
      (a * (2 * Real.sqrt t) ^ ν / (2 * Real.sqrt t))).congr_of_eventuallyEq
      heq_nhds).congr_deriv ?_
    rw [hderiv_t, hu_deriv_Ioo _ hη_mem, rpow_eq_sim_rpow ht hη_pos,
      Real.rpow_add_one hη_pos.ne' ν]
    dsimp only [T₂]; rw [similarityVar_def]
    field_simp [ha.ne', (Real.sqrt_pos.mpr ht).ne', ht.ne']; rw [Real.sq_sqrt ht.le]; ring

private theorem sim_ode_core_of_pde {L_bar N_bar : ℝ → ℝ} {a ν α₀ ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a)
    (hL_cont : ContinuousOn L_bar (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_bar (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_bar (u₂ η) ≠ 0)
    (hbnd : ∀ t > 0, vapourBoundary α₀ t < 2 * ξ * Real.sqrt t)
    (hdiff_T : ∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t),
      DifferentiableWithinAt ℝ (fun w ↦ u₂ (similarityVar w t))
        (Icc (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t)) z)
    (hpde : ∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (2 * ξ * Real.sqrt t),
      HasDerivAt
        (fun w ↦ a * (L_bar (u₂ (similarityVar w t)) * w ^ ν *
          deriv (fun y ↦ u₂ (similarityVar y t)) w))
        (N_bar (u₂ (similarityVar z t)) * z ^ ν *
          deriv (fun τ ↦ u₂ (similarityVar z τ)) t) z) :
    α₀ < ξ ∧ (∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η) ∧
    (∀ η ∈ Icc α₀ ξ,
      HasDerivWithinAt (fun s ↦ L_bar (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
        (-(2 / a) * η ^ (ν + 1) * N_bar (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η) := by
  have hξ : α₀ < ξ := by
    have h1 := hbnd 1 zero_lt_one
    rw [vapourBoundary_def, Real.sqrt_one, mul_one, mul_one] at h1; linarith
  have hdiff_u : ∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η := fun η hη ↦ by
    have hmaps : MapsTo (fun s : ℝ ↦ 2 * s) (Icc α₀ ξ)
        (Icc (vapourBoundary α₀ 1) (2 * ξ * Real.sqrt 1)) := fun s hs ↦ by
      dsimp only; rw [vapourBoundary_def, Real.sqrt_one, mul_one]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := (hdiff_T 1 zero_lt_one (2 * η) (hmaps hη)).comp η
      ((hasDerivAt_id η).const_mul 2).differentiableAt.differentiableWithinAt hmaps
    rwa [show (fun w ↦ u₂ (similarityVar w 1)) ∘ (fun s : ℝ ↦ 2 * s) = u₂ by
      ext s; simp only [Function.comp_apply, similarityVar_def, Real.sqrt_one, mul_one]; congr 1
      ring] at hcomp
  have hu_cont : ContinuousOn u₂ (Icc α₀ ξ) := fun η hη ↦ (hdiff_u η hη).continuousWithinAt
  have hu_diff_Ioo : ∀ η ∈ Ioo α₀ ξ, DifferentiableAt ℝ u₂ η := fun η hη ↦
    (hdiff_u η (Ioo_subset_Icc_self hη)).differentiableAt (Icc_mem_nhds hη.1 hη.2)
  have hu_deriv_Ioo : ∀ η ∈ Ioo α₀ ξ, derivWithin u₂ (Icc α₀ ξ) η = deriv u₂ η := fun η hη ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hη.1 hη.2)
  let F : ℝ → ℝ := fun s ↦ L_bar (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s
  have hF_Ioo : ∀ η ∈ Ioo α₀ ξ,
      HasDerivAt F (-(2 / a) * η ^ (ν + 1) * N_bar (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) η :=
    fun η hη ↦ by
      have hdiv := ((hpde 1 zero_lt_one (2 * η) (by
        rw [vapourBoundary_def, Real.sqrt_one, mul_one]
        exact ⟨by linarith [hη.1], by linarith [hη.2]⟩)).comp η
        ((hasDerivAt_id η).const_mul 2)).div_const (a * (2 : ℝ) ^ ν / 2)
      have hsim1 : ∀ s : ℝ, similarityVar (2 * s) 1 = s := fun s ↦ by
        rw [similarityVar_def, Real.sqrt_one, mul_one]; ring
      have heq_nhds : F =ᶠ[𝓝 η] fun x ↦ ((fun w ↦ a * (L_bar (u₂ (similarityVar w 1)) * w ^ ν *
          deriv (fun y ↦ u₂ (similarityVar y 1)) w)) ∘ HMul.hMul 2) x /
          (a * (2 : ℝ) ^ ν / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hη] with s hs
        have hds : deriv (fun y ↦ u₂ (similarityVar y 1)) (2 * s) = deriv u₂ s / 2 := by
          have hdc := ((hu_diff_Ioo s hs).hasDerivAt.comp_of_eq (2 * s)
            (hasDerivAt_similarityVar_z (2 * s) 1) (hsim1 s).symm).deriv
          change deriv (fun y ↦ u₂ (similarityVar y 1)) (2 * s) = _ at hdc
          rw [hdc, Real.sqrt_one, mul_one]; ring
        dsimp only [F, Function.comp_apply]
        rw [hsim1 s, hds, Real.mul_rpow zero_le_two (hα₀.trans hs.1).le, hu_deriv_Ioo s hs]
        field_simp [ha.ne', (Real.rpow_pos_of_pos zero_lt_two ν).ne']
      refine (hdiv.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
      have hdt : deriv (fun τ ↦ u₂ (similarityVar (2 * η) τ)) 1 = -(η / 2) * deriv u₂ η := by
        have hdc := ((hu_diff_Ioo η hη).hasDerivAt.comp_of_eq 1
          (hasDerivAt_similarityVar_t (2 * η) zero_lt_one) (hsim1 η).symm).deriv
        change deriv (fun τ ↦ u₂ (similarityVar (2 * η) τ)) 1 = _ at hdc
        rw [hdc, Real.sqrt_one, mul_one, mul_one]; ring
      rw [hsim1 η, hdt, Real.mul_rpow zero_le_two (hα₀.trans hη.1).le,
        Real.rpow_add_one (hα₀.trans hη.1).ne' ν, hu_deriv_Ioo η hη]
      field_simp [ha.ne', (Real.rpow_pos_of_pos zero_lt_two ν).ne']
  have hE_all := hasDerivWithinAt_tirskiiE_of_cont hξ.le hu_cont hL_cont hN_cont hL_ne (a := a)
  let G : ℝ → ℝ := fun s ↦ F s / tirskiiE L_bar N_bar a α₀ s u₂
  have hG_Ioo : ∀ η ∈ Ioo α₀ ξ, HasDerivAt G 0 η := fun η hη ↦ by
    have hη_cc := Ioo_subset_Icc_self hη
    have hE_ne : tirskiiE L_bar N_bar a α₀ η u₂ ≠ 0 := (tirskiiE_pos _ _ _ _ _ _).ne'
    refine ((hF_Ioo η hη).fun_div ((hE_all η hη_cc).hasDerivAt (Icc_mem_nhds hη.1 hη.2))
      hE_ne).congr_deriv ?_
    dsimp only [F]; rw [Real.rpow_add_one (hα₀.trans hη.1).ne' ν]
    field_simp [ha.ne', hE_ne, hL_ne η hη_cc]; ring
  let η₀ : ℝ := (α₀ + ξ) / 2
  have hη₀ : η₀ ∈ Ioo α₀ ξ := ⟨by dsimp [η₀]; linarith, by dsimp [η₀]; linarith⟩
  let C : ℝ := G η₀
  have hG_const : ∀ η ∈ Ioo α₀ ξ, G η = C := fun η hη ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hG_Ioo s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hG_Ioo s hs).deriv) hη hη₀
  let g : ℝ → ℝ := fun s ↦ C * tirskiiE L_bar N_bar a α₀ s u₂ / (s ^ ν * L_bar (u₂ s))
  have hg_cont : ContinuousOn g (Icc α₀ ξ) :=
    (continuousOn_const.mul (fun s hs ↦ (hE_all s hs).continuousWithinAt :
      ContinuousOn (fun s ↦ tirskiiE L_bar N_bar a α₀ s u₂) (Icc α₀ ξ))).div
    ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne' :
      ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ ξ)).mul
      (hL_cont.comp hu_cont (mapsTo_image u₂ (Icc α₀ ξ))))
    fun s hs ↦ mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' (hL_ne s hs)
  let v : ℝ → ℝ := fun s ↦ u₂ α₀ + ∫ τ in α₀..s, g τ
  have hv_deriv : ∀ η ∈ Icc α₀ ξ, HasDerivWithinAt v (g η) (Icc α₀ ξ) η := fun η hη ↦
    (hasDerivWithinAt_integral_Icc hξ.le hg_cont hη).const_add (u₂ α₀)
  have huv_Ioo : ∀ η ∈ Ioo α₀ ξ, HasDerivAt (fun s ↦ u₂ s - v s) 0 η := fun η hη ↦ by
    have hη_cc := Ioo_subset_Icc_self hη
    have hdu : deriv u₂ η = g η := by
      have hGη := hG_const η hη; dsimp only [G, F] at hGη
      rw [← hu_deriv_Ioo η hη]; dsimp only [g]; rw [← hGη]
      field_simp [(tirskiiE_pos _ _ _ _ _ _).ne',
        (Real.rpow_pos_of_pos (hα₀.trans hη.1) ν).ne', hL_ne η hη_cc]
    exact ((hdu ▸ (hu_diff_Ioo η hη).hasDerivAt).fun_sub
      ((hv_deriv η hη_cc).hasDerivAt (Icc_mem_nhds hη.1 hη.2))).congr_deriv (sub_self _)
  have huv_eq : EqOn u₂ v (Icc α₀ ξ) := by
    have hclosed : IsClosed (Icc α₀ ξ ∩ (fun s ↦ u₂ s - v s) ⁻¹' {u₂ η₀ - v η₀}) :=
      (hu_cont.sub fun η hη ↦ (hv_deriv η hη).continuousWithinAt).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hcl : Icc α₀ ξ ⊆ Icc α₀ ξ ∩ (fun s ↦ u₂ s - v s) ⁻¹' {u₂ η₀ - v η₀} := by
      conv_lhs => rw [← closure_Ioo hξ.ne]
      exact hclosed.closure_subset_iff.mpr fun s hs ↦
        ⟨Ioo_subset_Icc_self hs, isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun y hy ↦ (huv_Ioo y hy).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ (huv_Ioo y hy).deriv) hs hη₀⟩
    exact fun s hs ↦ sub_eq_zero.mp (by rw [show u₂ s - v s = u₂ η₀ - v η₀ from (hcl hs).2,
      show u₂ η₀ - v η₀ = 0 by
        have ha0 : u₂ η₀ - v η₀ = u₂ α₀ - v α₀ := (hcl (left_mem_Icc.mpr hξ.le)).2.symm
        rw [show v α₀ = u₂ α₀ by simp [v], sub_self] at ha0; exact ha0])
  have hdu_all : ∀ s ∈ Icc α₀ ξ, derivWithin u₂ (Icc α₀ ξ) s = g s := fun s hs ↦
    ((hv_deriv s hs).congr (fun y hy ↦ huv_eq hy) (huv_eq hs)).derivWithin
      (uniqueDiffOn_Icc hξ s hs)
  have hF_all : EqOn F (fun s ↦ C * tirskiiE L_bar N_bar a α₀ s u₂) (Icc α₀ ξ) := fun s hs ↦ by
    dsimp only [F]; rw [hdu_all s hs]; dsimp only [g]
    field_simp [(Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne', hL_ne s hs]
  refine ⟨hξ, hdiff_u, fun η hη ↦ (((hE_all η hη).const_mul C).congr (fun s hs ↦ hF_all hs)
    (hF_all hη)).congr_deriv ?_⟩
  rw [hdu_all η hη, Real.rpow_add_one (hα₀.trans_le hη.1).ne' ν]; dsimp only [g]
  field_simp [ha.ne', (Real.rpow_pos_of_pos (hα₀.trans_le hη.1) ν).ne', hL_ne η hη]

/-- Constructs a dimensionless heat-flux Stefan PDE solution from a similarity ODE BVP solution
(`\eqref{21}`–`\eqref{26}`). -/
theorem isHeatFluxDimlessStefanSol_of_odeBVP {L_bar N_bar : ℝ → ℝ}
    {a ν α₀ fluxConst stefanConst q_star M ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a) (hL0 : L_bar 0 ≠ 0)
    (hq : q_star = 2 * fluxConst) (hM : M = 2 * stefanConst / L_bar 0)
    (hode : IsHeatFluxODEBVP L_bar N_bar a ν α₀ q_star M ξ u₂) :
    IsHeatFluxDimlessStefanSol L_bar N_bar a ν α₀ fluxConst stefanConst
      (fun z t ↦ u₂ (similarityVar z t)) (fun t ↦ 2 * ξ * Real.sqrt t) := by
  rw [isHeatFluxODEBVP_iff] at hode
  rcases hode with ⟨hξ, hdiff, hode_eq, hbc0, hbc1, hbc2⟩
  have hcore := sim_pde_core_of_ode hα₀ ha hξ hdiff hode_eq
  rw [isHeatFluxDimlessStefanSol_iff]
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
    hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [similarityVar_vapourBoundary α₀ ht,
      derivWithin_similarity_left hξ ht (hdiff α₀ (left_mem_Icc.mpr hξ.le)) (hcore.2.1 t ht),
      show L_bar (u₂ α₀) * (derivWithin u₂ (Icc α₀ ξ) α₀ / (2 * Real.sqrt t)) =
        L_bar (u₂ α₀) * derivWithin u₂ (Icc α₀ ξ) α₀ / (2 * Real.sqrt t) by ring, hbc0, hq]
    field_simp [(Real.sqrt_pos.mpr ht).ne']
  · rw [similarityVar_meltingBoundary ξ ht, hbc1]
  · rw [similarityVar_meltingBoundary ξ ht,
      derivWithin_similarity_right hξ ht (hdiff ξ (right_mem_Icc.mpr hξ.le)) (hcore.2.1 t ht),
      hbc1, hbc2, deriv_meltingBoundary ht, hM]
    field_simp [hL0, (Real.sqrt_pos.mpr ht).ne']

/-- Recovers a similarity ODE BVP solution from a dimensionless heat-flux Stefan PDE solution
in similarity coordinates (`\eqref{21}`–`\eqref{26}`). -/
theorem isHeatFluxODEBVP_of_dimlessStefanSol {L_bar N_bar : ℝ → ℝ}
    {a ν α₀ fluxConst stefanConst q_star M ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a)
    (hL_cont : ContinuousOn L_bar (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_bar (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_bar (u₂ η) ≠ 0)
    (hq : q_star = 2 * fluxConst) (hM : M = 2 * stefanConst / L_bar 0)
    (hsol : IsHeatFluxDimlessStefanSol L_bar N_bar a ν α₀ fluxConst stefanConst
      (fun z t ↦ u₂ (similarityVar z t)) (fun t ↦ 2 * ξ * Real.sqrt t)) :
    IsHeatFluxODEBVP L_bar N_bar a ν α₀ q_star M ξ u₂ := by
  rw [isHeatFluxDimlessStefanSol_iff] at hsol
  rcases hsol with ⟨_, hbnd, _, _, hdiff_T, _, hpde, hbc0_T, hbc1_T, hbc2_T⟩
  rcases sim_ode_core_of_pde hα₀ ha hL_cont hN_cont hL_ne hbnd hdiff_T hpde with
    ⟨hξ, hdiff_u, hode_eq⟩
  have hbc1 : u₂ ξ = 0 := similarityVar_meltingBoundary ξ zero_lt_one ▸ hbc1_T 1 zero_lt_one
  have hL0 : L_bar 0 ≠ 0 := hbc1 ▸ hL_ne ξ (right_mem_Icc.mpr hξ.le)
  rw [isHeatFluxODEBVP_iff]
  refine ⟨hξ, hdiff_u, hode_eq, ?_, hbc1, ?_⟩
  · have h0 := hbc0_T 1 zero_lt_one
    rw [similarityVar_vapourBoundary α₀ zero_lt_one, derivWithin_similarity_left hξ zero_lt_one
      (hdiff_u α₀ (left_mem_Icc.mpr hξ.le)) (hbnd 1 zero_lt_one), Real.sqrt_one] at h0
    rw [hq]; linarith
  · have h2 := hbc2_T 1 zero_lt_one
    rw [similarityVar_meltingBoundary ξ zero_lt_one, derivWithin_similarity_right hξ zero_lt_one
      (hdiff_u ξ (right_mem_Icc.mpr hξ.le)) (hbnd 1 zero_lt_one), hbc1,
      deriv_meltingBoundary zero_lt_one, Real.sqrt_one, div_one] at h2
    rw [hM]; field_simp [hL0] at h2 ⊢; linarith

/-- Equivalence between the heat-flux similarity ODE BVP and the dimensionless Stefan PDE in
similarity coordinates (`\eqref{21}`–`\eqref{26}`). -/
theorem isHeatFluxODEBVP_iff_dimlessStefanSol {L_bar N_bar : ℝ → ℝ}
    {a ν α₀ fluxConst stefanConst q_star M ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a) (hL0 : L_bar 0 ≠ 0)
    (hL_cont : ContinuousOn L_bar (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_bar (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_bar (u₂ η) ≠ 0)
    (hq : q_star = 2 * fluxConst) (hM : M = 2 * stefanConst / L_bar 0) :
    IsHeatFluxODEBVP L_bar N_bar a ν α₀ q_star M ξ u₂ ↔
      IsHeatFluxDimlessStefanSol L_bar N_bar a ν α₀ fluxConst stefanConst
        (fun z t ↦ u₂ (similarityVar z t)) (fun t ↦ 2 * ξ * Real.sqrt t) :=
  ⟨isHeatFluxDimlessStefanSol_of_odeBVP hα₀ ha hL0 hq hM,
   isHeatFluxODEBVP_of_dimlessStefanSol hα₀ ha hL_cont hN_cont hL_ne hq hM⟩

/-- Composed similarity bridge directly yielding a dimensional heat-flux Stefan PDE solution from
an ODE BVP solution (`\eqref{10}`–`\eqref{14}`, `\eqref{21}`–`\eqref{26}`, with repaired `q^*`
and `M`). -/
theorem isHeatFluxStefanSol_of_odeBVP {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a q_star M ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha_pos : 0 < a) (hθm : θ_m ≠ 0) (hlam₀ : lam₀ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hρ₀ : ρ₀ ≠ 0) (ha : a = lam₀ / (c₀ * ρ₀)) (hlam : lam θ_m ≠ 0)
    (hq : q_star = P₀ * Real.exp (-α₀ ^ 2) / (lam₀ * θ_m * Real.sqrt Real.pi))
    (hM : M = 2 * l_m * γ_m / (θ_m * lam θ_m))
    (hode : IsHeatFluxODEBVP (dimlessThermalCond lam lam₀ θ_m θ_m)
      (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) a ν α₀ q_star M ξ u₂) :
    IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀
      (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1)) (fun t ↦ 2 * ξ * Real.sqrt t) := by
  have hL0 : dimlessThermalCond lam lam₀ θ_m θ_m 0 ≠ 0 := by
    rw [dimlessThermalCond_def, mul_zero, add_zero]; exact div_ne_zero hlam hlam₀
  have hdim := isHeatFluxDimlessStefanSol_of_odeBVP
    (fluxConst := P₀ * Real.exp (-α₀ ^ 2) / (2 * lam₀ * θ_m * Real.sqrt Real.pi))
    (stefanConst := l_m * γ_m / (lam₀ * θ_m)) hα₀ ha_pos hL0 (by rw [hq]; ring)
    (by rw [dimlessThermalCond_def, mul_zero, add_zero, hM]; field_simp [hθm, hlam₀, hlam]) hode
  have hT_eq : dimlessHeatFluxTemp θ_m (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1)) =
      fun z t ↦ u₂ (similarityVar z t) := by
    ext z t; rw [dimlessHeatFluxTemp_def]; field_simp [hθm]; ring
  rw [← hT_eq] at hdim
  exact (isHeatFluxStefanSol_iff_dimless hθm hlam₀ hc₀ hρ₀ ha rfl rfl).mpr hdim

/-- Constructs a dimensionless convective Stefan PDE solution from a similarity ODE BVP solution
(`\eqref{e6}`–`\eqref{e9}`). -/
theorem isConvectiveDimlessStefanSol_of_odeBVP {L_bar N_bar : ℝ → ℝ}
    {a ν α₀ q_dim ste p_star ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a) (hste : ste ≠ 0) (hp : p_star = 2 * q_dim)
    (hode : IsConvectiveODEBVP L_bar N_bar a ν α₀ p_star ste ξ u₂) :
    IsConvectiveDimlessStefanSol L_bar N_bar a ν α₀ q_dim ste
      (fun z t ↦ u₂ (similarityVar z t)) (fun t ↦ 2 * ξ * Real.sqrt t) := by
  rw [isConvectiveODEBVP_iff] at hode
  rcases hode with ⟨hξ, hdiff, hode_eq, hbc0, hbc1, hbc2⟩
  have hcore := sim_pde_core_of_ode hα₀ ha hξ hdiff hode_eq
  rw [isConvectiveDimlessStefanSol_iff]
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
    hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [similarityVar_vapourBoundary α₀ ht,
      derivWithin_similarity_left hξ ht (hdiff α₀ (left_mem_Icc.mpr hξ.le)) (hcore.2.1 t ht),
      show L_bar (u₂ α₀) * (derivWithin u₂ (Icc α₀ ξ) α₀ / (2 * Real.sqrt t)) =
        L_bar (u₂ α₀) * derivWithin u₂ (Icc α₀ ξ) α₀ / (2 * Real.sqrt t) by ring, hbc0, hp]
    field_simp [(Real.sqrt_pos.mpr ht).ne']
  · rw [similarityVar_meltingBoundary ξ ht, hbc1]
  · have haste : a * ste ≠ 0 := mul_ne_zero ha.ne' hste
    rw [eq_div_iff haste, similarityVar_meltingBoundary ξ ht,
      derivWithin_similarity_right hξ ht (hdiff ξ (right_mem_Icc.mpr hξ.le)) (hcore.2.1 t ht),
      deriv_meltingBoundary ht,
      show L_bar (u₂ ξ) * (derivWithin u₂ (Icc α₀ ξ) ξ / (2 * Real.sqrt t)) * (a * ste) =
        L_bar (u₂ ξ) * derivWithin u₂ (Icc α₀ ξ) ξ * (a * ste) / (2 * Real.sqrt t) by ring, hbc2]
    field_simp [haste, (Real.sqrt_pos.mpr ht).ne']

/-- Recovers a similarity ODE BVP solution from a dimensionless convective Stefan PDE solution in
similarity coordinates (`\eqref{e6}`–`\eqref{e9}`). -/
theorem isConvectiveODEBVP_of_dimlessStefanSol {L_bar N_bar : ℝ → ℝ}
    {a ν α₀ q_dim ste p_star ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a) (hste : ste ≠ 0)
    (hL_cont : ContinuousOn L_bar (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_bar (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_bar (u₂ η) ≠ 0)
    (hp : p_star = 2 * q_dim)
    (hsol : IsConvectiveDimlessStefanSol L_bar N_bar a ν α₀ q_dim ste
      (fun z t ↦ u₂ (similarityVar z t)) (fun t ↦ 2 * ξ * Real.sqrt t)) :
    IsConvectiveODEBVP L_bar N_bar a ν α₀ p_star ste ξ u₂ := by
  rw [isConvectiveDimlessStefanSol_iff] at hsol
  rcases hsol with ⟨_, hbnd, _, _, hdiff_T, _, hpde, hbc0_T, hbc1_T, hbc2_T⟩
  rcases sim_ode_core_of_pde hα₀ ha hL_cont hN_cont hL_ne hbnd hdiff_T hpde with
    ⟨hξ, hdiff_u, hode_eq⟩
  have hbc1 : u₂ ξ = 1 := similarityVar_meltingBoundary ξ zero_lt_one ▸ hbc1_T 1 zero_lt_one
  rw [isConvectiveODEBVP_iff]
  refine ⟨hξ, hdiff_u, hode_eq, ?_, hbc1, ?_⟩
  · have h0 := hbc0_T 1 zero_lt_one
    rw [similarityVar_vapourBoundary α₀ zero_lt_one, derivWithin_similarity_left hξ zero_lt_one
      (hdiff_u α₀ (left_mem_Icc.mpr hξ.le)) (hbnd 1 zero_lt_one), Real.sqrt_one, div_one] at h0
    rw [hp]; linarith
  · have h2 := hbc2_T 1 zero_lt_one
    rw [similarityVar_meltingBoundary ξ zero_lt_one, derivWithin_similarity_right hξ zero_lt_one
      (hdiff_u ξ (right_mem_Icc.mpr hξ.le)) (hbnd 1 zero_lt_one),
      deriv_meltingBoundary zero_lt_one, Real.sqrt_one, div_one] at h2
    rw [eq_div_iff (mul_ne_zero ha.ne' hste)] at h2 ⊢; linarith

/-- Equivalence between the convective similarity ODE BVP and the dimensionless Stefan PDE in
similarity coordinates (`\eqref{e6}`–`\eqref{e9}`). -/
theorem isConvectiveODEBVP_iff_dimlessStefanSol {L_bar N_bar : ℝ → ℝ}
    {a ν α₀ q_dim ste p_star ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha : 0 < a) (hste : ste ≠ 0)
    (hL_cont : ContinuousOn L_bar (u₂ '' Icc α₀ ξ))
    (hN_cont : ContinuousOn N_bar (u₂ '' Icc α₀ ξ))
    (hL_ne : ∀ η ∈ Icc α₀ ξ, L_bar (u₂ η) ≠ 0)
    (hp : p_star = 2 * q_dim) :
    IsConvectiveODEBVP L_bar N_bar a ν α₀ p_star ste ξ u₂ ↔
      IsConvectiveDimlessStefanSol L_bar N_bar a ν α₀ q_dim ste
        (fun z t ↦ u₂ (similarityVar z t)) (fun t ↦ 2 * ξ * Real.sqrt t) :=
  ⟨isConvectiveDimlessStefanSol_of_odeBVP hα₀ ha hste hp,
   isConvectiveODEBVP_of_dimlessStefanSol hα₀ ha hste hL_cont hN_cont hL_ne hp⟩

/-- Composed similarity bridge directly yielding a dimensional convective Stefan PDE solution from
an ODE BVP solution (`\eqref{10}`, `\eqref{11a}`, `\eqref{12}`–`\eqref{14}`,
`\eqref{e6}`–`\eqref{e9}`). -/
theorem isConvectiveStefanSol_of_odeBVP {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m θ_star l_m γ_m q lam₀ c₀ ρ₀ a p_star ste ξ : ℝ} {u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (ha_pos : 0 < a) (hθ : θ_m ≠ θ_star) (hlam₀ : lam₀ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hρ₀ : ρ₀ ≠ 0) (hste : ste ≠ 0) (ha : a = lam₀ / (c₀ * ρ₀))
    (hp : p_star = q / (lam₀ * Real.sqrt Real.pi))
    (hste_eq : l_m * γ_m / (lam₀ * (θ_star - θ_m)) = 1 / (a * ste))
    (hode : IsConvectiveODEBVP
      (dimlessThermalCond lam lam₀ θ_star (θ_m - θ_star))
      (dimlessHeatCap c ρ c₀ ρ₀ θ_star (θ_m - θ_star))
      a ν α₀ p_star ste ξ u₂) :
    IsConvectiveStefanSol c ρ lam ν α₀ θ_m θ_star l_m γ_m q
      (fun z t ↦ θ_star + (θ_m - θ_star) * u₂ (similarityVar z t))
      (fun t ↦ 2 * ξ * Real.sqrt t) := by
  have hdim := isConvectiveDimlessStefanSol_of_odeBVP (q_dim := q / (2 * lam₀ * Real.sqrt Real.pi))
    hα₀ ha_pos hste (by rw [hp]; ring) hode
  have hΔ : θ_m - θ_star ≠ 0 := sub_ne_zero.mpr hθ
  have hT_eq : dimlessConvectiveTemp θ_star θ_m
      (fun z t ↦ θ_star + (θ_m - θ_star) * u₂ (similarityVar z t)) =
      fun z t ↦ u₂ (similarityVar z t) := by
    ext z t; rw [dimlessConvectiveTemp_def]; field_simp [hΔ]; ring
  rw [← hT_eq] at hdim
  exact (isConvectiveStefanSol_iff_dimless hθ hlam₀ hc₀ hρ₀ hste ha rfl hste_eq).mpr hdim

end SimilarityBridge

/-! ### 3. ODE BVP and Integral Equation Equivalences -/

section IntegralEquiv

private theorem ode_of_derivWithin_eq_tirskiiE {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ ξ C : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ < ξ) (ha : 0 < a) (hu : ContinuousOn u₂ (Icc α₀ ξ))
    (hdu : ∀ s ∈ Icc α₀ ξ,
      derivWithin u₂ (Icc α₀ ξ) s =
        C * tirskiiE L_star N_star a α₀ s u₂ / (s ^ ν * L_star (u₂ s))) :
    ∀ η ∈ Icc α₀ ξ,
      HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
        (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η := by
  intro η hη
  have hFeq : EqOn (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
      (fun s ↦ C * tirskiiE L_star N_star a α₀ s u₂) (Icc α₀ ξ) := by
    intro s hs; dsimp only; rw [hdu s hs]
    field_simp [(Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne', (hcoeff.L_pos _).ne']
  have hE := (hasDerivWithinAt_tirskiiE hcoeff hξ.le hu hη (a := a)).const_mul C
  refine (hE.congr (fun s hs ↦ hFeq hs) (hFeq hη)).congr_deriv ?_
  have hη_pos : 0 < η := hα₀.trans_le hη.1
  rw [hdu η hη, Real.rpow_add_one hη_pos.ne' ν]
  field_simp [ha.ne', (hcoeff.L_pos _).ne', (Real.rpow_pos_of_pos hη_pos ν).ne']

private theorem ode_first_integral_lip {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ ξ : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ < ξ) (ha : 0 < a) (hu : ContinuousOn u₂ (Icc α₀ ξ))
    (hode : ∀ η ∈ Icc α₀ ξ,
      HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
        (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η) :
    ∀ η ∈ Icc α₀ ξ,
      L_star (u₂ η) * η ^ ν * derivWithin u₂ (Icc α₀ ξ) η =
        L_star (u₂ α₀) * α₀ ^ ν * derivWithin u₂ (Icc α₀ ξ) α₀ *
          tirskiiE L_star N_star a α₀ η u₂ :=
  ode_first_integral_of_cont hα₀ hξ ha hu hcoeff.continuous_L.continuousOn
    hcoeff.continuous_N.continuousOn (fun _ _ ↦ (hcoeff.L_pos _).ne') hode

private theorem derivWithin_eq_of_first_integral {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ ξ C : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (hα₀ : 0 < α₀)
    (hfirst : ∀ η ∈ Icc α₀ ξ, L_star (u₂ η) * η ^ ν * derivWithin u₂ (Icc α₀ ξ) η =
      C * α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂) :
    ∀ η ∈ Icc α₀ ξ, derivWithin u₂ (Icc α₀ ξ) η =
      C * (α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ / (η ^ ν * L_star (u₂ η))) := by
  intro η hη; have := hfirst η hη
  field_simp [(Real.rpow_pos_of_pos (hα₀.trans_le hη.1) ν).ne', (hcoeff.L_pos _).ne']
  linarith [this]

/-- Equivalence between the heat-flux similarity ODE BVP (`\eqref{23}`–`\eqref{26}`) and the
Tirskii integral equation (`\eqref{27}`, `\eqref{30}`). -/
theorem isHeatFluxODEBVP_iff_integral {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ q_star M ξ : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ < ξ) (ha : 0 < a) (hM : M ≠ 0)
    (hu : ContinuousOn u₂ (Icc α₀ ξ)) :
    IsHeatFluxODEBVP L_star N_star a ν α₀ q_star M ξ u₂ ↔
      (∀ η ∈ Icc α₀ ξ,
        u₂ η = q_star * (tirskiiPhi L_star N_star a ν α₀ ξ u₂ -
          tirskiiPhi L_star N_star a ν α₀ η u₂)) ∧
      q_star * α₀ ^ ν * tirskiiE L_star N_star a α₀ ξ u₂ / (M * L_star 0) = ξ ^ (ν + 1) := by
  have hξ_pos : 0 < ξ := hα₀.trans hξ
  have hL0 : L_star 0 ≠ 0 := (hcoeff.L_pos 0).ne'
  let v : ℝ → ℝ :=
    fun s ↦ q_star * (tirskiiPhi L_star N_star a ν α₀ ξ u₂ - tirskiiPhi L_star N_star a ν α₀ s u₂)
  have hv_deriv : ∀ η ∈ Icc α₀ ξ, HasDerivWithinAt v
      (-q_star * (α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ / (η ^ ν * L_star (u₂ η))))
      (Icc α₀ ξ) η := fun η hη ↦ by
    have hphi := hasDerivWithinAt_tirskiiPhi hcoeff hα₀ hξ.le hu hη (a := a) (ν := ν)
    refine (((hasDerivWithinAt_const η (Icc α₀ ξ)
      (tirskiiPhi L_star N_star a ν α₀ ξ u₂)).sub hphi).const_mul q_star).congr_deriv ?_; ring
  constructor
  · intro hode
    rw [isHeatFluxODEBVP_iff] at hode
    rcases hode with ⟨_, hdiff, hode_eq, hbc0, hbc1, hbc2⟩
    have hfirst := ode_first_integral_lip hcoeff hα₀ hξ ha hu hode_eq
    have hfirst_q : ∀ η ∈ Icc α₀ ξ, L_star (u₂ η) * η ^ ν * derivWithin u₂ (Icc α₀ ξ) η =
        -q_star * α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ := fun η hη ↦ by
      rw [hfirst η hη, mul_assoc (L_star (u₂ α₀)), mul_comm (α₀ ^ ν), ← mul_assoc, hbc0]
    have hdu := derivWithin_eq_of_first_integral hcoeff hα₀ hfirst_q
    have hconst : ∀ η ∈ Icc α₀ ξ, u₂ η - v η = u₂ α₀ - v α₀ := constant_of_derivWithin_zero
      (fun η hη ↦ (hdiff η hη).sub (hv_deriv η hη).differentiableWithinAt) fun η hη ↦ by
        have hη_cc := Ico_subset_Icc_self hη
        rw [derivWithin_fun_sub (hdiff η hη_cc) (hv_deriv η hη_cc).differentiableWithinAt,
          (hv_deriv η hη_cc).derivWithin (uniqueDiffOn_Icc hξ η hη_cc), hdu η hη_cc, sub_self]
    refine ⟨fun η hη ↦ sub_eq_zero.mp (by rw [hconst η hη, show u₂ α₀ - v α₀ = 0 by
      have h0 := (hconst ξ (right_mem_Icc.mpr hξ.le)).symm
      rw [hbc1, show v ξ = 0 by simp [v], sub_self] at h0; exact h0]), ?_⟩
    have hξ_eq := hfirst_q ξ (right_mem_Icc.mpr hξ.le)
    rw [hbc1, hbc2] at hξ_eq; rw [Real.rpow_add_one hξ_pos.ne' ν]
    field_simp [hM, hL0]; linarith [hξ_eq]
  · rintro ⟨hint, hxi_eq⟩
    have hu_deriv : ∀ η ∈ Icc α₀ ξ, HasDerivWithinAt u₂
        (-q_star * (α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ / (η ^ ν * L_star (u₂ η))))
        (Icc α₀ ξ) η := fun η hη ↦ (hv_deriv η hη).congr (fun s hs ↦ hint s hs) (hint η hη)
    have hdu : ∀ η ∈ Icc α₀ ξ, derivWithin u₂ (Icc α₀ ξ) η =
        -q_star * α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ / (η ^ ν * L_star (u₂ η)) :=
      fun η hη ↦ by rw [(hu_deriv η hη).derivWithin (uniqueDiffOn_Icc hξ η hη)]; ring
    have hbc1 : u₂ ξ = 0 := by
      have h := hint ξ (right_mem_Icc.mpr hξ.le); rwa [sub_self, mul_zero] at h
    rw [isHeatFluxODEBVP_iff]
    refine ⟨hξ, fun η hη ↦ (hu_deriv η hη).differentiableWithinAt,
      ode_of_derivWithin_eq_tirskiiE hcoeff hα₀ hξ ha hu hdu, ?_, hbc1, ?_⟩
    · rw [hdu α₀ (left_mem_Icc.mpr hξ.le), tirskiiE_self]
      field_simp [(Real.rpow_pos_of_pos hα₀ ν).ne', (hcoeff.L_pos _).ne']
    · rw [hdu ξ (right_mem_Icc.mpr hξ.le), hbc1, neg_mul, neg_mul,
        show q_star * α₀ ^ ν * tirskiiE L_star N_star a α₀ ξ u₂ = M * L_star 0 * (ξ ^ ν * ξ) by
          rw [← Real.rpow_add_one hξ_pos.ne' ν, ← hxi_eq]; field_simp [hM, hL0]]
      field_simp [(Real.rpow_pos_of_pos hξ_pos ν).ne', hL0]

/-- Explicit derivative formula within `[\alpha_0, \xi]` for any continuous solution of the
convective integral equation (`\eqref{e15}`, repaired to keep `\Phi(\xi, u_2)` in the
denominator and omit the duplicate `\alpha_0^\nu`). -/
theorem hasDerivWithinAt_convective_integralSol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hp : 0 ≤ p_star) (hu : ContinuousOn u₂ (Icc α₀ ξ))
    (hint : ∀ s ∈ Icc α₀ ξ,
      u₂ s = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ s u₂) /
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂))
    (hη : η ∈ Icc α₀ ξ) :
    HasDerivWithinAt u₂
      (α₀ ^ ν * p_star * tirskiiE L_star N_star a α₀ η u₂ /
        ((1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂) * η ^ ν * L_star (u₂ η)))
      (Icc α₀ ξ) η := by
  have hξ : α₀ ≤ ξ := hη.1.trans hη.2
  let D : ℝ := 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le hξ (a := a) (ν := ν) (u := u₂)))
  have hphi := hasDerivWithinAt_tirskiiPhi hcoeff hα₀ hξ hu hη (a := a) (ν := ν)
  refine (((((hphi.const_mul p_star).const_add 1).div_const D).congr
    (fun s hs ↦ by dsimp only [D]; exact hint s hs)
    (by dsimp only [D]; exact hint η hη))).congr_deriv ?_
  dsimp only [D] at hD_pos ⊢
  field_simp [(Real.rpow_pos_of_pos (hα₀.trans_le hη.1) ν).ne', (hcoeff.L_pos _).ne', hD_pos.ne']

/-- Equivalence between the convective similarity ODE BVP (`\eqref{e6}`–`\eqref{e9}`) and the
Tirskii integral equation (`\eqref{e10}`–`\eqref{e11}`, repaired). -/
theorem isConvectiveODEBVP_iff_integral {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ < ξ) (ha : 0 < a) (hp : 0 ≤ p_star) (hste : ste ≠ 0)
    (hu : ContinuousOn u₂ (Icc α₀ ξ)) :
    IsConvectiveODEBVP L_star N_star a ν α₀ p_star ste ξ u₂ ↔
      (∀ η ∈ Icc α₀ ξ,
        u₂ η = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) ∧
      a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u₂ /
        (2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) = ξ ^ (ν + 1) := by
  have hξ_pos : 0 < ξ := hα₀.trans hξ
  let D : ℝ := 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le hξ.le (a := a) (ν := ν) (u := u₂)))
  constructor
  · intro hode
    rw [isConvectiveODEBVP_iff] at hode
    rcases hode with ⟨_, hdiff, hode_eq, hbc0, hbc1, hbc2⟩
    have hfirst := ode_first_integral_lip hcoeff hα₀ hξ ha hu hode_eq
    have hfirst_p : ∀ η ∈ Icc α₀ ξ, L_star (u₂ η) * η ^ ν * derivWithin u₂ (Icc α₀ ξ) η =
        p_star * u₂ α₀ * α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ := fun η hη ↦ by
      rw [hfirst η hη, mul_assoc (L_star (u₂ α₀)), mul_comm (α₀ ^ ν), ← mul_assoc, hbc0]
    let v : ℝ → ℝ := fun s ↦ u₂ α₀ * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ s u₂)
    have hv_deriv : ∀ η ∈ Icc α₀ ξ, HasDerivWithinAt v
        (p_star * u₂ α₀ * (α₀ ^ ν * tirskiiE L_star N_star a α₀ η u₂ / (η ^ ν * L_star (u₂ η))))
        (Icc α₀ ξ) η := fun η hη ↦ by
      have hphi := hasDerivWithinAt_tirskiiPhi hcoeff hα₀ hξ.le hu hη (a := a) (ν := ν)
      refine (((hphi.const_mul p_star).const_add 1).const_mul (u₂ α₀)).congr_deriv ?_; ring
    have hdu := derivWithin_eq_of_first_integral hcoeff hα₀ hfirst_p
    have hu_eq_v : ∀ η ∈ Icc α₀ ξ, u₂ η = v η := eq_of_derivWithin_eq hdiff
      (fun η hη ↦ (hv_deriv η hη).differentiableWithinAt) (fun η hη ↦ by
        rw [(hv_deriv η (Ico_subset_Icc_self hη)).derivWithin
          (uniqueDiffOn_Icc hξ η (Ico_subset_Icc_self hη)), hdu η (Ico_subset_Icc_self hη)])
      (by simp [v])
    have huα₀ : u₂ α₀ = 1 / D := by
      have h1 := hu_eq_v ξ (right_mem_Icc.mpr hξ.le); rw [hbc1] at h1; dsimp only [v] at h1
      exact (eq_div_iff hD_pos.ne').mpr h1.symm
    refine ⟨fun η hη ↦ by
      rw [hu_eq_v η hη]; dsimp only [v]; rw [huα₀]
      change 1 / D * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) =
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) / D; ring, ?_⟩
    · have hξ_eq := hfirst_p ξ (right_mem_Icc.mpr hξ.le)
      rw [show L_star (u₂ ξ) * ξ ^ ν * derivWithin u₂ (Icc α₀ ξ) ξ =
        (2 * ξ / (a * ste)) * ξ ^ ν by rw [mul_right_comm, hbc2], huα₀] at hξ_eq
      rw [Real.rpow_add_one hξ_pos.ne' ν]
      change a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u₂ / (2 * D) = ξ ^ ν * ξ
      field_simp [ha.ne', hste, hD_pos.ne'] at hξ_eq ⊢; linarith [hξ_eq]
  · rintro ⟨hint, hxi_eq⟩
    have hu_deriv : ∀ η ∈ Icc α₀ ξ, HasDerivWithinAt u₂ (α₀ ^ ν * p_star * tirskiiE L_star N_star
        a α₀ η u₂ / (D * η ^ ν * L_star (u₂ η))) (Icc α₀ ξ) η :=
      fun η hη ↦ hasDerivWithinAt_convective_integralSol hcoeff hα₀ hp hu hint hη
    have hdu : ∀ η ∈ Icc α₀ ξ, derivWithin u₂ (Icc α₀ ξ) η =
        (α₀ ^ ν * p_star / D) * tirskiiE L_star N_star a α₀ η u₂ / (η ^ ν * L_star (u₂ η)) :=
      fun η hη ↦ by rw [(hu_deriv η hη).derivWithin (uniqueDiffOn_Icc hξ η hη)]; ring
    rw [isConvectiveODEBVP_iff]
    refine ⟨hξ, fun η hη ↦ (hu_deriv η hη).differentiableWithinAt,
      ode_of_derivWithin_eq_tirskiiE hcoeff hα₀ hξ ha hu hdu, ?_,
      (hint ξ (right_mem_Icc.mpr hξ.le)).trans (div_self hD_pos.ne'), ?_⟩
    · have huα₀ : u₂ α₀ = 1 / D := by
        have h := hint α₀ (left_mem_Icc.mpr hξ.le); rwa [tirskiiPhi_self, mul_zero, add_zero] at h
      have hL_α : L_star (u₂ α₀) ≠ 0 := (hcoeff.L_pos _).ne'
      rw [hdu α₀ (left_mem_Icc.mpr hξ.le), huα₀, tirskiiE_self]; rw [huα₀] at hL_α
      field_simp [hD_pos.ne', (Real.rpow_pos_of_pos hα₀ ν).ne', hL_α]
    · rw [hdu ξ (right_mem_Icc.mpr hξ.le)]
      have hrp_ξ : ξ ^ ν ≠ 0 := (Real.rpow_pos_of_pos hξ_pos ν).ne'
      refine (eq_div_iff (mul_ne_zero ha.ne' hste)).mpr ?_
      rw [show L_star (u₂ ξ) * ((α₀ ^ ν * p_star / D) * tirskiiE L_star N_star a α₀ ξ u₂ /
          (ξ ^ ν * L_star (u₂ ξ))) * (a * ste) =
        (a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u₂) / (D * ξ ^ ν) by
        field_simp [hD_pos.ne', hrp_ξ, (hcoeff.L_pos _).ne'],
        show a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u₂ = 2 * D * (ξ ^ ν * ξ) by
          have hq : _ / (2 * D) = ξ ^ (ν + 1) := hxi_eq
          rw [← Real.rpow_add_one hξ_pos.ne' ν, ← hq]; field_simp [hD_pos.ne']]
      field_simp [hD_pos.ne', hrp_ξ]

end IntegralEquiv

end Papers.arxiv_2207_09104

end
