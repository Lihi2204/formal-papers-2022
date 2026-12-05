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

public import Papers.arxiv_2207_09104.HeatFluxExistence
public import Papers.arxiv_2207_09104.ConvectiveExistence

/-!
# Nonlinear One-Phase Generalized Stefan Problem: Core Counterexamples and Discrepancy Witnesses

Explicit counterexamples on genuine carriers satisfying all standing assumptions of T. A. Nauryz,
*Nonlinear Stefan Problem for one-phase generalized heat equation with heat flux and convective
boundary condition* (`main.tex`, `arXiv:2207.09104`), covering the
vapour-zone, similarity-constant, convective-equation, kernel-bound, and contraction-factor
discrepancies in Sections 1–3.

## Main declarations

- **Vapour-zone quadratic (`\eqref{9}`)**:
  `Papers.arxiv_2207_09104.not_vapourTemp_flux_balance_of_paper_eq9`,
  `Papers.arxiv_2207_09104.vapourTemp_flux_balance_repaired_witness`.
- **Heat-flux similarity constants (`q^*`, `M`, `\eqref{30}`)**:
  `Papers.arxiv_2207_09104.not_heatFlux_paper_qStar_M_matches_pde`,
  `Papers.arxiv_2207_09104.exists_heatFlux_paper_qStar_M_ode_not_pde`,
  `Papers.arxiv_2207_09104.not_heatFlux_paper_eq30_with_lam_theta_m`.
- **Convective integral and boundary formulas (`\eqref{e5}`, `\eqref{e10}`, `\eqref{e11}`)**:
  `Papers.arxiv_2207_09104.not_convective_paper_eq_e10_solves_odeBVP`,
  `Papers.arxiv_2207_09104.exists_convective_paper_eq_e10_not_odeBVP`,
  `Papers.arxiv_2207_09104.not_convective_paper_eq_e11_matches_odeBVP`,
  `Papers.arxiv_2207_09104.exists_convective_paper_eq_e11_ode_not_matches`,
  `Papers.arxiv_2207_09104.convective_paper_ste_neg_of_theta_star_gt`.
- **Kernel upper bound**:
  `Papers.arxiv_2207_09104.not_paper_lem2_upper_bound`,
  `Papers.arxiv_2207_09104.not_paper_lem2_a_exponent`.
- **Convective contraction factor (`\eqref{e14}`)**:
  `Papers.arxiv_2207_09104.not_paper_epsHat_lt_one_implies_contraction`.

## Source correspondence

- Section 1 (`\eqref{5}`, `\eqref{9}`): `not_vapourTemp_flux_balance_of_paper_eq9`,
  `vapourTemp_flux_balance_repaired_witness`.
- Section 2.1 (`\eqref{11}`, `\eqref{26}`, `\eqref{30}`):
  `not_heatFlux_paper_qStar_M_matches_pde`, `exists_heatFlux_paper_qStar_M_ode_not_pde`,
  `not_heatFlux_paper_eq30_with_lam_theta_m`.
- Section 2.2 (`\eqref{e5}`, `\eqref{e7}`, `\eqref{e10}`, `\eqref{e11}`):
  `not_convective_paper_eq_e10_solves_odeBVP`,
  `exists_convective_paper_eq_e10_not_odeBVP`,
  `not_convective_paper_eq_e11_matches_odeBVP`,
  `exists_convective_paper_eq_e11_ode_not_matches`,
  `convective_paper_ste_neg_of_theta_star_gt`.
- Section 3.1: `not_paper_lem2_upper_bound`, `not_paper_lem2_a_exponent`.
- Section 3.2 (`\label{th4}`, `\eqref{e14}`): `not_paper_epsHat_lt_one_implies_contraction`.

## Formalization Notes

- Each theorem above exhibits an explicit counterexample or discrepancy witness showing the precise
  difference between printed formulas and the repaired equations in `arXiv:2207.09104`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Vapour-Zone Quadratic `\eqref{9}` -/

section VapourZoneCounterexamples

/-- Counterexample showing that a positive root `\alpha_0 = \sqrt{2} - 1` of the printed
quadratic `\alpha_0^2 + D\alpha_0 + E = 0` (`\eqref{9}`) fails the heat-flux balance `\eqref{5}`
at `z = \alpha(t)`. -/
theorem not_vapourTemp_flux_balance_of_paper_eq9 :
    let lam_vap : ℝ := 1
    let θ_im : ℝ := 2
    let θ_b : ℝ := 1
    let P₀ : ℝ := 4 * Real.sqrt Real.pi
    let l_b : ℝ := 1
    let γ_b : ℝ := 1
    let D : ℝ := P₀ / (2 * l_b * γ_b * Real.sqrt Real.pi)
    let E : ℝ := lam_vap * (θ_b - θ_im) / (l_b * γ_b)
    let α₀ : ℝ := Real.sqrt 2 - 1
    0 < α₀ ∧ α₀ ^ 2 + D * α₀ + E = 0 ∧
      ¬ (∀ t > 0,
        -lam_vap * deriv (fun z ↦ vapourTemp θ_im θ_b α₀ z t) (vapourBoundary α₀ t) =
          P₀ / (2 * Real.sqrt (Real.pi * t)) - l_b * γ_b * deriv (vapourBoundary α₀) t) := by
  dsimp only
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hα₀_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hD : 4 * Real.sqrt Real.pi / (2 * 1 * 1 * Real.sqrt Real.pi) = 2 := by
    field_simp [hpi]; norm_num
  have hE : (1 : ℝ) * (1 - 2) / (1 * 1) = -1 := by norm_num
  refine ⟨hα₀_pos, ?_, ?_⟩
  · rw [hD, hE]
    linarith [show (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) + (-1) =
      Real.sqrt 2 ^ 2 - 2 by ring]
  · intro hbal
    have hrep := (vapourTemp_flux_balance_iff hα₀_pos zero_lt_one zero_lt_one).mp hbal
    rw [hD, hE] at hrep
    have hsqrt_eq : Real.sqrt 2 = 3 / 2 := by
      have hsub : (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) - 1 = 0 := by
        linarith [show (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) + (-1) =
          Real.sqrt 2 ^ 2 - 2 by ring]
      linarith
    have hcontra : Real.sqrt 2 ^ 2 = (3 / 2) ^ 2 := by rw [hsqrt_eq]
    linarith

/-- Witness showing that `\alpha_0 = 1` satisfies the repaired quadratic
`\alpha_0^2 - D\alpha_0 - E = 0` and fulfills the vapour-zone flux balance `\eqref{5}` for all
`t > 0`. -/
theorem vapourTemp_flux_balance_repaired_witness :
    let lam_vap : ℝ := 1
    let θ_im : ℝ := 2
    let θ_b : ℝ := 1
    let P₀ : ℝ := 4 * Real.sqrt Real.pi
    let l_b : ℝ := 1
    let γ_b : ℝ := 1
    let D : ℝ := P₀ / (2 * l_b * γ_b * Real.sqrt Real.pi)
    let E : ℝ := lam_vap * (θ_b - θ_im) / (l_b * γ_b)
    let α₀ : ℝ := 1
    0 < α₀ ∧ α₀ ^ 2 - D * α₀ - E = 0 ∧
      (∀ t > 0,
        -lam_vap * deriv (fun z ↦ vapourTemp θ_im θ_b α₀ z t) (vapourBoundary α₀ t) =
          P₀ / (2 * Real.sqrt (Real.pi * t)) - l_b * γ_b * deriv (vapourBoundary α₀) t) := by
  dsimp only
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hD : 4 * Real.sqrt Real.pi / (2 * 1 * 1 * Real.sqrt Real.pi) = 2 := by
    field_simp [hpi]; norm_num
  have hE : (1 : ℝ) * (1 - 2) / (1 * 1) = -1 := by norm_num
  have hquad : (1 : ℝ) ^ 2 -
      4 * Real.sqrt Real.pi / (2 * 1 * 1 * Real.sqrt Real.pi) * 1 -
      1 * (1 - 2) / (1 * 1) = 0 := by rw [hD, hE]; norm_num
  exact ⟨zero_lt_one, hquad,
    (vapourTemp_flux_balance_iff zero_lt_one zero_lt_one zero_lt_one).mpr hquad⟩

end VapourZoneCounterexamples

/-! ### 2. Heat-Flux Similarity Constants `q^*`, `M`, `\eqref{30}` -/

section HeatFluxConstantCounterexamples

private lemma not_heatFlux_paper_qStar_M_matches_pde_aux {ξ : ℝ} (hξ : 1 < ξ)
    {u₂ : ℝ → ℝ}
    (hode : IsHeatFluxODEBVP
      (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
      (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1)
      2 (1 / 2) 1
      (Real.exp 1 * Real.sqrt Real.pi * Real.exp (-(1 : ℝ) ^ 2) / (1 * 1 * Real.sqrt Real.pi))
      (2 * 1 * 1 / (2 * 1 * (fun _ : ℝ ↦ (2 : ℝ)) 1))
      ξ u₂) :
    ¬ IsHeatFluxStefanSol (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) (1 / 2) 1 1 1 1
      (Real.exp 1 * Real.sqrt Real.pi)
      (fun z t ↦ 1 * (u₂ (similarityVar z t) + 1)) (fun t ↦ 2 * ξ * Real.sqrt t) := by
  intro hpde
  rw [isHeatFluxODEBVP_iff] at hode
  rw [isHeatFluxStefanSol_iff] at hpde
  rcases hode with ⟨_, hdiff_u, _, hbc0_u, _, _⟩
  rcases hpde with ⟨_, _, _, _, _, _, _, hbc0_pde, _, _⟩
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : Real.exp 1 * Real.sqrt Real.pi * Real.exp (-(1 : ℝ) ^ 2) /
      (1 * 1 * Real.sqrt Real.pi) = 1 := by
    rw [one_pow, Real.exp_neg, mul_comm (Real.exp 1) (Real.sqrt Real.pi)]
    field_simp [hpi, (Real.exp_pos 1).ne']
  rw [dimlessThermalCond_def, hq] at hbc0_u
  have hL : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hL, one_mul] at hbc0_u
  have h1 := hbc0_pde 1 zero_lt_one
  have hvb : vapourBoundary 1 1 < 2 * ξ * Real.sqrt 1 := by
    rw [vapourBoundary_def, Real.sqrt_one, mul_one, mul_one]
    linarith
  have hmaps : MapsTo (fun w : ℝ ↦ similarityVar w 1)
      (Icc (vapourBoundary 1 1) (2 * ξ * Real.sqrt 1)) (Icc 1 ξ) := fun w hw ↦ by
    rw [vapourBoundary_def, Real.sqrt_one, mul_one] at hw
    dsimp only
    rw [similarityVar_def, Real.sqrt_one, mul_one]
    exact ⟨(le_div_iff₀ zero_lt_two).mpr (by linarith [hw.1]),
      (div_le_iff₀ zero_lt_two).mpr (by linarith [hw.2])⟩
  have hcomp_deriv : HasDerivWithinAt (fun w ↦ 1 * (u₂ (similarityVar w 1) + 1))
      (derivWithin u₂ (Icc 1 ξ) 1 * (1 / 2))
      (Icc (vapourBoundary 1 1) (2 * ξ * Real.sqrt 1)) (vapourBoundary 1 1) := by
    have hu_diff := hdiff_u 1 (left_mem_Icc.mpr hξ.le)
    have hu_has : HasDerivWithinAt (fun s ↦ 1 * (u₂ s + 1)) (derivWithin u₂ (Icc 1 ξ) 1)
        (Icc 1 ξ) 1 := by
      simpa only [one_mul] using (hu_diff.hasDerivWithinAt.add_const 1).const_mul 1
    have hsim : HasDerivWithinAt (fun w ↦ similarityVar w 1) (1 / 2)
        (Icc (vapourBoundary 1 1) (2 * ξ * Real.sqrt 1)) (vapourBoundary 1 1) := by
      simpa only [Real.sqrt_one, mul_one] using
        (hasDerivAt_similarityVar_z (vapourBoundary 1 1) 1).hasDerivWithinAt
    exact hu_has.comp_of_eq (vapourBoundary 1 1) hsim hmaps
      (similarityVar_vapourBoundary 1 zero_lt_one).symm
  have hd_eq : derivWithin (fun w ↦ 1 * (u₂ (similarityVar w 1) + 1))
      (Icc (vapourBoundary 1 1) (2 * ξ * Real.sqrt 1)) (vapourBoundary 1 1) =
      derivWithin u₂ (Icc 1 ξ) 1 * (1 / 2) :=
    hcomp_deriv.derivWithin (uniqueDiffOn_Icc hvb _ (left_mem_Icc.mpr hvb.le))
  rw [hd_eq, hbc0_u] at h1
  have hrhs : Real.exp 1 * Real.sqrt Real.pi * Real.exp (-(1 : ℝ) ^ 2) /
      (2 * Real.sqrt (Real.pi * 1)) = 1 / 2 := by
    rw [one_pow, Real.exp_neg, mul_one]
    field_simp [hpi, (Real.exp_pos 1).ne']
  rw [hrhs] at h1
  norm_num at h1

/-- Counterexample showing that the printed formulas `q^* = P_0 e^{-\alpha_0^2} / (\alpha_0
\theta_m \sqrt{\pi})` and `M = 2 l_m \gamma_m / (\lambda_0 \theta_m \lambda(\theta_m))` from
Section 2.1 yield an ODE BVP whose similarity lift violates the PDE boundary flux `\eqref{11}` at
`t = 1` when `\lambda_0 = 2`. -/
theorem not_heatFlux_paper_qStar_M_matches_pde :
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 1
    let θ_m : ℝ := 1
    let l_m : ℝ := 1
    let γ_m : ℝ := 1
    let P₀ : ℝ := Real.exp 1 * Real.sqrt Real.pi
    let lam₀ : ℝ := 2
    let c₀ : ℝ := 1
    let ρ₀ : ℝ := 1
    let c : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ → ℝ := fun _ ↦ 2
    let q_paper : ℝ := P₀ * Real.exp (-α₀ ^ 2) / (α₀ * θ_m * Real.sqrt Real.pi)
    let M_paper : ℝ := 2 * l_m * γ_m / (lam₀ * θ_m * lam θ_m)
    let ξ : ℝ := 1 + 1 / 2
    ∀ u₂ : ℝ → ℝ,
      IsHeatFluxODEBVP (dimlessThermalCond lam lam₀ θ_m θ_m)
          (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) 2 ν α₀ q_paper M_paper ξ u₂ →
        ¬ IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀
          (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1)) (fun t ↦ 2 * ξ * Real.sqrt t) := by
  intro ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ c ρ lam q_paper M_paper ξ u₂ hode
  exact not_heatFlux_paper_qStar_M_matches_pde_aux (by norm_num : (1 : ℝ) < 1 + 1 / 2) hode

/-- Inhabited witness confirming non-vacuity of the `q_paper, M_paper` discrepancy: there exists
an actual ODE BVP solution `(ξ, u_2)` with the printed constants `q_paper, M_paper` whose
similarity lift fails `IsHeatFluxStefanSol`. -/
theorem exists_heatFlux_paper_qStar_M_ode_not_pde :
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 1
    let θ_m : ℝ := 1
    let l_m : ℝ := 1
    let γ_m : ℝ := 1
    let P₀ : ℝ := Real.exp 1 * Real.sqrt Real.pi
    let lam₀ : ℝ := 2
    let c₀ : ℝ := 1
    let ρ₀ : ℝ := 1
    let c : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ → ℝ := fun _ ↦ 2
    let q_paper : ℝ := P₀ * Real.exp (-α₀ ^ 2) / (α₀ * θ_m * Real.sqrt Real.pi)
    let M_paper : ℝ := 2 * l_m * γ_m / (lam₀ * θ_m * lam θ_m)
    ∃ ξ u₂, α₀ < ξ ∧
      IsHeatFluxODEBVP (dimlessThermalCond lam lam₀ θ_m θ_m)
        (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) 2 ν α₀ q_paper M_paper ξ u₂ ∧
      ¬ IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀
        (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1)) (fun t ↦ 2 * ξ * Real.sqrt t) := by
  dsimp only
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hL_eq : dimlessThermalCond (fun _ ↦ 2) 2 1 1 = fun _ ↦ 1 := by
    ext y; rw [dimlessThermalCond_def]; norm_num
  have hN_eq : dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 = fun _ ↦ 1 := by
    ext y; rw [dimlessHeatCap_def]; norm_num
  have hcoeff : IsCoeffBoundedLipschitz
      (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
      (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1) 1 1 0 1 1 0 := by
    rw [hL_eq, hN_eq]
    exact isCoeffBoundedLipschitz_const zero_lt_one zero_lt_one
  let q_paper : ℝ :=
    Real.exp 1 * Real.sqrt Real.pi * Real.exp (-(1 : ℝ) ^ 2) / (1 * 1 * Real.sqrt Real.pi)
  let M_paper : ℝ := 2 * 1 * 1 / (2 * 1 * (fun _ : ℝ ↦ (2 : ℝ)) 1)
  have hq : q_paper = 1 := by
    dsimp only [q_paper]
    rw [one_pow, Real.exp_neg, mul_comm (Real.exp 1) (Real.sqrt Real.pi)]
    field_simp [hpi, (Real.exp_pos 1).ne']
  have hM : M_paper = 1 / 2 := by dsimp only [M_paper]; norm_num
  have hq_pos : 0 < q_paper := by rw [hq]; exact zero_lt_one
  have hM_pos : 0 < M_paper := by rw [hM]; norm_num
  let C₀ : ℝ := q_paper * (1 : ℝ) ^ (1 / 2 : ℝ) /
    (M_paper * dimlessThermalCond (fun _ ↦ 2) 2 1 1 0)
  have hC₀_eq : C₀ = 2 := by
    dsimp only [C₀]
    rw [hq, hM, hL_eq]
    norm_num
  have heps : epsHeatFlux 2 (1 / 2) 1 0 1 0 q_paper 1 2 < 1 := by
    rw [epsHeatFlux_eq_zero_of_const]
    exact zero_lt_one
  have h_low : (1 : ℝ) ^ (1 / 2 + 1 : ℝ) < C₀ := by
    rw [hC₀_eq]
    norm_num
  have h_high : phiUpper C₀ 2 1 1 1 2 < (2 : ℝ) ^ (1 / 2 + 1 : ℝ) := by
    rw [phiUpper_def, hC₀_eq]
    have hrpow : (2 : ℝ) < (2 : ℝ) ^ (1 / 2 + 1 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 : ℝ) < 1 / 2 + 1)
    have hexp_lt : Real.exp (-(1 / (2 * 1)) * (2 ^ 2 - 1 ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    nlinarith
  obtain ⟨ξ₁, _, ξ_bar, h1_lo, hbar₁, _, _, _, _, hξ_bar, heps_bar, hroot⟩ :=
    exists_heatFlux_meltingRoot_of_contraction hcoeff (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one
      hq_pos hM_pos rfl (by norm_num : (1 : ℝ) < 2) heps h_low h_high
  have hξ_gt : 1 < ξ_bar := h1_lo.trans_le hbar₁
  let u_sol := heatFluxSol 2 (1 / 2) 1 q_paper ξ_bar hcoeff (by norm_num) (by norm_num)
    zero_lt_one hξ_bar hq_pos.le heps_bar
  let u₂ : ℝ → ℝ := clampExtend hξ_bar u_sol
  have hu_int : ∀ η ∈ Icc 1 ξ_bar,
      u₂ η = q_paper * (tirskiiPhi (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
          (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1) 2 (1 / 2) 1 ξ_bar u₂ -
        tirskiiPhi (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
          (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1) 2 (1 / 2) 1 η u₂) := fun η hη ↦ by
    dsimp only [u₂]
    rw [clampExtend_apply_mem hξ_bar u_sol hη]
    exact heatFluxSol_spec hcoeff (by norm_num) (by norm_num) zero_lt_one hξ_bar
      hq_pos.le heps_bar hη
  rw [heatFluxPhiMap_def] at hroot
  have hE_eq : tirskiiE (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
      (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1) 2 1 ξ_bar
      (clampExtend hξ_bar u_sol) =
      tirskiiE (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
        (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1) 2 1 ξ_bar u₂ := rfl
  rw [hE_eq] at hroot
  have hode : IsHeatFluxODEBVP (dimlessThermalCond (fun _ ↦ 2) 2 1 1)
      (dimlessHeatCap (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1) 2 (1 / 2) 1 q_paper M_paper ξ_bar u₂ :=
    (isHeatFluxODEBVP_iff_integral hcoeff zero_lt_one hξ_gt (by norm_num)
      hM_pos.ne' (continuous_clampExtend hξ_bar u_sol).continuousOn).mpr
      ⟨hu_int, hroot⟩
  exact ⟨ξ_bar, u₂, hξ_gt, hode, not_heatFlux_paper_qStar_M_matches_pde_aux hξ_gt hode⟩

/-- Discrepancy in `\eqref{30}` (`main.tex`, line 213): the printed denominator uses
`M \lambda(\theta_m)` rather than `M L^*(0) = M \lambda(\theta_m) / \lambda_0`, which differs
whenever `\lambda_0 \neq 1`. -/
theorem not_heatFlux_paper_eq30_with_lam_theta_m :
    let lam₀ : ℝ := 2
    let lam : ℝ → ℝ := fun _ ↦ 2
    let θ_m : ℝ := 1
    let M : ℝ := 1
    M * lam θ_m ≠ M * dimlessThermalCond lam lam₀ θ_m θ_m 0 := by
  dsimp only
  rw [dimlessThermalCond_def]
  norm_num

end HeatFluxConstantCounterexamples

/-! ### 3. Convective Integral Equation and Boundary Discrepancies -/

section ConvectiveCounterexamples

private lemma tirskiiPhi_const_one_pos {a ν α₀ ξ : ℝ} (hα₀ : 0 < α₀) (hξ : α₀ < ξ)
    (u : ℝ → ℝ) :
    0 < tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u := by
  have hindep : tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ u =
      tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) a ν α₀ ξ (fun _ ↦ 0) := by
    simp only [tirskiiPhi_def, tirskiiE_def]
  rw [hindep, tirskiiPhi_def]
  refine mul_pos (Real.rpow_pos_of_pos hα₀ ν) ?_
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have hE : ContinuousOn (fun s ↦ tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) a α₀ s (fun _ ↦ 0))
      (Icc α₀ ξ) :=
    continuousOn_tirskiiE hcoeff hξ.le continuousOn_const
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ ξ) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
  have hg : ContinuousOn
      (fun s ↦ tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) a α₀ s (fun _ ↦ 0) / (s ^ ν * 1))
      (Icc α₀ ξ) :=
    hE.div (hrpow.mul continuousOn_const) fun s hs ↦
      mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' one_ne_zero
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hg.intervalIntegrable_of_Icc hξ.le) (fun s hs ↦ ?_) hξ
  exact div_pos (tirskiiE_pos _ _ _ _ _ _)
    (mul_pos (Real.rpow_pos_of_pos (hα₀.trans hs.1) ν) zero_lt_one)

/-- Counterexample showing that the printed integral equation `\eqref{e10}` (with duplicate
`\alpha_0^\nu` in front of `\Phi`) fails `IsConvectiveODEBVP` when `\alpha_0^\nu \neq 1`. -/
theorem not_convective_paper_eq_e10_solves_odeBVP :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 2
    let ξ : ℝ := 3
    let p_star : ℝ := 1
    let ste : ℝ := 1
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    ∀ u₂ : ℝ → ℝ,
      ContinuousOn u₂ (Icc α₀ ξ) →
      (∀ η ∈ Icc α₀ ξ,
        u₂ η = (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
          (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) →
      ¬ IsConvectiveODEBVP L_star N_star a ν α₀ p_star ste ξ u₂ := by
  intro a ν α₀ ξ p_star ste L_star N_star u₂ hu_cont he10 hode
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have hrep := (isConvectiveODEBVP_iff_integral hcoeff (by norm_num : (0 : ℝ) < α₀)
    (by norm_num : α₀ < ξ) (by norm_num : (0 : ℝ) < a) (by norm_num : (0 : ℝ) ≤ p_star)
    (by norm_num : ste ≠ 0) hu_cont).mp hode
  have h1 := hrep.1 α₀ (left_mem_Icc.mpr (by norm_num : α₀ ≤ ξ))
  have h2 := he10 α₀ (left_mem_Icc.mpr (by norm_num : α₀ ≤ ξ))
  rw [tirskiiPhi_self, mul_zero, add_zero] at h1 h2
  have hphi_pos : 0 < tirskiiPhi L_star N_star a ν α₀ ξ u₂ :=
    tirskiiPhi_const_one_pos (by norm_num) (by norm_num) u₂
  have hden_pos : 0 < 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂ := by
    dsimp only [p_star]
    linarith
  have hden_paper_pos : 0 < 1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂ := by
    have hpow_pos : 0 < α₀ ^ ν := Real.rpow_pos_of_pos (by norm_num) ν
    dsimp only [p_star]
    nlinarith
  have hrec : 1 / (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂) =
      1 / (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂) := h1.symm.trans h2
  rw [one_div, one_div, inv_inj] at hrec
  have hpow_eq : α₀ ^ ν = 1 := by
    dsimp only [p_star] at hrec
    nlinarith
  have hpow_gt : (1 : ℝ) < α₀ ^ ν := by
    dsimp only [α₀, ν]
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  linarith

/-- Inhabited witness showing that the printed `\eqref{e10}` actually possesses a continuous
solution on `[2, 3]` which fails `IsConvectiveODEBVP`. -/
theorem exists_convective_paper_eq_e10_not_odeBVP :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 2
    let ξ : ℝ := 3
    let p_star : ℝ := 1
    let ste : ℝ := 1
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    ∃ u₂ : ℝ → ℝ,
      ContinuousOn u₂ (Icc α₀ ξ) ∧
      (∀ η ∈ Icc α₀ ξ,
        u₂ η = (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
          (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) ∧
      ¬ IsConvectiveODEBVP L_star N_star a ν α₀ p_star ste ξ u₂ := by
  dsimp only
  let L_star : ℝ → ℝ := fun _ ↦ 1
  let N_star : ℝ → ℝ := fun _ ↦ 1
  let u₂ : ℝ → ℝ := fun η ↦
    (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 η (fun _ ↦ 0)) /
      (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 3 (fun _ ↦ 0))
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have hu_cont : ContinuousOn u₂ (Icc 2 3) := by
    have hphi_cont := continuousOn_tirskiiPhi (a := 1) (ν := 1 / 2) (α₀ := 2) (b := 3)
      (u := fun _ ↦ 0) hcoeff (by norm_num) (by norm_num) continuousOn_const
    exact (continuousOn_const.add (continuousOn_const.mul hphi_cont)).div_const _
  have hphi_indep : ∀ η, tirskiiPhi L_star N_star 1 (1 / 2) 2 η (fun _ ↦ 0) =
      tirskiiPhi L_star N_star 1 (1 / 2) 2 η u₂ := fun η ↦ by
    dsimp only [L_star, N_star]
    simp only [tirskiiPhi_def, tirskiiE_def]
  have he10 : ∀ η ∈ Icc (2 : ℝ) 3,
      u₂ η = (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 η u₂) /
        (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 3 u₂) := fun η _ ↦ by
    change (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 η (fun _ ↦ 0)) /
        (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 3 (fun _ ↦ 0)) =
      (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 η u₂) /
        (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * tirskiiPhi L_star N_star 1 (1 / 2) 2 3 u₂)
    rw [hphi_indep η, hphi_indep 3]
  exact ⟨u₂, hu_cont, he10, not_convective_paper_eq_e10_solves_odeBVP u₂ hu_cont he10⟩

private lemma not_convective_paper_eq_e11_matches_odeBVP_aux {ste ξ : ℝ} (hste : ste ≠ 0)
    (hξ : 2 < ξ) {u₂ : ℝ → ℝ}
    (hode : IsConvectiveODEBVP (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 2 ste ξ u₂) :
    1 * (2 : ℝ) ^ (1 / 2 : ℝ) * ste * tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂ /
        (2 * (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 2 *
          tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂)) ≠
      ξ ^ (1 / 2 + 1 : ℝ) := by
  intro heq
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have hu_cont : ContinuousOn u₂ (Icc 2 ξ) := fun η hη ↦
    ((isConvectiveODEBVP_iff _ _ _ _ _ _ _ _ _).mp hode).2.1 η hη |>.continuousWithinAt
  have hrep := (isConvectiveODEBVP_iff_integral hcoeff (by norm_num : (0 : ℝ) < 2) hξ
    zero_lt_one (by norm_num : (0 : ℝ) ≤ 2) hste hu_cont).mp hode
  have htrue := hrep.2
  have hE_pos : 0 < tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂ := tirskiiE_pos _ _ _ _ _ _
  have hpow_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hphi_nn : 0 ≤ tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂ :=
    tirskiiPhi_nonneg hcoeff zero_le_two hξ.le
  have hd1_pos : 0 < 2 * (1 + 2 * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂) := by
    linarith
  have hd2_pos : 0 < 2 * (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 2 *
      tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂) := by
    nlinarith
  have hcomb : 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 * ste *
      tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂ /
      (2 * (1 + 2 * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂)) =
      1 * (2 : ℝ) ^ (1 / 2 : ℝ) * ste * tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂ /
      (2 * (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 2 *
        tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂)) := htrue.trans heq.symm
  have hC_ne : 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * ste *
      tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hpow_pos.ne') hste) hE_pos.ne'
  rw [div_eq_div_iff hd1_pos.ne' hd2_pos.ne'] at hcomb
  have hlin : 2 * (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 2 *
        tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂) =
      1 + 2 * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂ := by
    have hmul : (1 * (2 : ℝ) ^ (1 / 2 : ℝ) * ste *
        tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂) *
        (2 * (2 * (1 + (2 : ℝ) ^ (1 / 2 : ℝ) * 2 *
          tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂))) =
        (1 * (2 : ℝ) ^ (1 / 2 : ℝ) * ste *
        tirskiiE (fun _ ↦ 1) (fun _ ↦ 1) 1 2 ξ u₂) *
        (2 * (1 + 2 * tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 2 ξ u₂)) := by
      linarith
    have hcan := mul_left_cancel₀ hC_ne hmul
    linarith
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one one_lt_two (by norm_num)
  nlinarith

/-- Counterexample showing that solutions to `IsConvectiveODEBVP` fail the printed melting-front
equation `\eqref{e11}` (`main.tex`, line 266), which omits `p^*` in the numerator and duplicates
`\alpha_0^\nu` in the denominator. -/
theorem not_convective_paper_eq_e11_matches_odeBVP :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 2
    let ξ : ℝ := 3
    let p_star : ℝ := 2
    let ste : ℝ := 1
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    ∀ u₂ : ℝ → ℝ,
      IsConvectiveODEBVP L_star N_star a ν α₀ p_star ste ξ u₂ →
      a * α₀ ^ ν * ste * tirskiiE L_star N_star a α₀ ξ u₂ /
          (2 * (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) ≠
        ξ ^ (ν + 1) := by
  intro a ν α₀ ξ p_star ste L_star N_star u₂ hode
  exact not_convective_paper_eq_e11_matches_odeBVP_aux one_ne_zero (by norm_num) hode

/-- Inhabited witness confirming non-vacuity of the `\eqref{e11}` discrepancy: there exists an
actual solution `(ξ, u_2)` of `IsConvectiveODEBVP` (at `ste = 4`) failing printed `\eqref{e11}`. -/
theorem exists_convective_paper_eq_e11_ode_not_matches :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 2
    let p_star : ℝ := 2
    let ste : ℝ := 4
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    ∃ ξ u₂, α₀ < ξ ∧
      IsConvectiveODEBVP L_star N_star a ν α₀ p_star ste ξ u₂ ∧
      a * α₀ ^ ν * ste * tirskiiE L_star N_star a α₀ ξ u₂ /
          (2 * (1 + α₀ ^ ν * p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) ≠
        ξ ^ (ν + 1) := by
  dsimp only
  let L_star : ℝ → ℝ := fun _ ↦ 1
  let N_star : ℝ → ℝ := fun _ ↦ 1
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have h_eps : ∀ ξ ∈ Icc (2 : ℝ) 4,
      epsConvective 1 (1 / 2) 1 1 0 1 0 2 2 ξ < 1 := fun ξ _ ↦ by
    rw [epsConvective_eq_zero_of_const]
    exact zero_lt_one
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have h_low : (2 : ℝ) ^ (1 / 2 + 1 : ℝ) < 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 * 4 / 2 := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    linarith
  have h_high : phiUpper (1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 * 4 / 2) 1 1 1 2 4 <
      (4 : ℝ) ^ (1 / 2 + 1 : ℝ) := by
    rw [phiUpper_def]
    have h4_val : (4 : ℝ) ^ (1 / 2 + 1 : ℝ) = 8 := by
      have hsq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [hsq, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two]
      norm_num
    have hexp_lt : Real.exp (-(1 / (1 * 1)) * (4 ^ 2 - 2 ^ 2)) < 1 / 4 := by
      have h12 : Real.exp (-12) < 1 / 4 := by
        rw [Real.exp_neg]
        have hgt : (4 : ℝ) < Real.exp 12 := by
          have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
          have h12_eq : Real.exp 12 = (Real.exp 1) ^ 12 := by
            rw [← Real.exp_nat_mul]
            norm_num
          rw [h12_eq]
          have hp2 : (2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
            pow_lt_pow_left₀ h1 zero_le_two (by norm_num)
          linarith [show (4 : ℝ) < 2 ^ 12 by norm_num]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hgt)
      simpa only [div_one, neg_mul, one_mul] using h12.trans_eq' (by norm_num)
    have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
      have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 / 2 : ℝ) < 1)
      simpa only [Real.rpow_one] using h
    rw [h4_val]
    nlinarith [show 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 * 4 / 2 = 4 * (2 : ℝ) ^ (1 / 2 : ℝ) by ring]
  obtain ⟨ξ_c, u₂, hξc_lo, _, _, hu_cont, _, hu_int, hroot⟩ :=
    exists_convective_meltingRoot hcoeff zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) < 4) h_eps h_low h_high
  rw [convectivePhiMap_def] at hroot
  have hode : IsConvectiveODEBVP L_star N_star 1 (1 / 2) 2 2 4 ξ_c u₂ :=
    (isConvectiveODEBVP_iff_integral hcoeff (by norm_num) hξc_lo zero_lt_one (by norm_num)
      (by norm_num) hu_cont.continuousOn).mpr ⟨hu_int, hroot⟩
  exact ⟨ξ_c, u₂, hξc_lo, hode, not_convective_paper_eq_e11_matches_odeBVP_aux (by norm_num)
    hξc_lo hode⟩

/-- Sign discrepancy in Section 2.2 (`main.tex`, line 243 vs. line 137): when
`\theta^* > \theta_m` (consistent with `\theta^* > \theta_2(\alpha(t), t)`), the formula
`\mathrm{Ste} = (\theta_m - \theta^*) c_0 / l_m` is strictly negative rather than positive. -/
theorem convective_paper_ste_neg_of_theta_star_gt {θ_star θ_m c₀ l_m : ℝ}
    (hθ : θ_m < θ_star) (hc₀ : 0 < c₀) (hl_m : 0 < l_m) :
    (θ_m - θ_star) * c₀ / l_m < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hθ) hc₀) hl_m

end ConvectiveCounterexamples

/-! ### 4. Kernel Upper Bound Discrepancies -/

section KernelBoundCounterexamples

private lemma lowerIncompleteGamma_quarter_diff_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    0 < TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) y -
      TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) x :=
  sub_pos.mpr (TauCeti.strictMonoOn_lowerIncompleteGamma (by norm_num) hx (hx.trans hxy.le) hxy)

/-- Counterexample showing that the upper bound in Lemma `\ref{lem2}` (`main.tex`, lines 322–323)
omits the `\alpha_0^\nu` prefactor: for `\alpha_0 = 4, \nu = 1/2`, the true `tirskiiPhi` is
strictly larger than the printed upper bound. -/
theorem not_paper_lem2_upper_bound :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 4
    let η : ℝ := 5
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    IsCoeffBoundedLipschitz L_star N_star 1 1 0 1 1 0 ∧
      (1 / (2 * 1)) * Real.exp (1 / (a * 1) * α₀ ^ 2) *
          Real.sqrt ((1 : ℝ) ^ (ν - 1) / (a * (1 : ℝ) ^ (ν - 1))) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * 1 / (a * 1)) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * 1 / (a * 1))) <
        tirskiiPhi L_star N_star a ν α₀ η (fun _ ↦ 0) := by
  dsimp only
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  refine ⟨hcoeff, ?_⟩
  let γdiff : ℝ :=
    TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (5 ^ 2 * 1 / (1 * 1)) -
      TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (4 ^ 2 * 1 / (1 * 1))
  have hle : (4 : ℝ) ^ (1 / 2 : ℝ) / (2 * 1) * Real.exp (4 ^ 2 * 1 / (1 * 1)) *
      (1 / (1 * 1)) ^ ((1 / 2 - 1 : ℝ) / 2) * γdiff ≤
      tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) 4 5 (fun _ ↦ 0) :=
    le_tirskiiPhi hcoeff zero_lt_one (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 5)
      (u := fun _ ↦ 0) continuousOn_const
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have hdiff : 0 < γdiff := lowerIncompleteGamma_quarter_diff_pos (by norm_num) (by norm_num)
  have hexp : 0 < Real.exp (1 / (1 * 1) * 4 ^ 2) := Real.exp_pos _
  have hrhs_simpl :
      (1 / (2 * 1)) * Real.exp (1 / (1 * 1) * 4 ^ 2) *
          Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (1 * (1 : ℝ) ^ (1 / 2 - 1 : ℝ))) * γdiff =
        (1 / 2) * Real.exp (1 / (1 * 1) * 4 ^ 2) * γdiff := by
    simp [Real.one_rpow, Real.sqrt_one]
  have hlhs_simpl :
      (4 : ℝ) ^ (1 / 2 : ℝ) / (2 * 1) * Real.exp (4 ^ 2 * 1 / (1 * 1)) *
          (1 / (1 * 1)) ^ ((1 / 2 - 1 : ℝ) / 2) * γdiff =
        Real.exp (1 / (1 * 1) * 4 ^ 2) * γdiff := by
    simp only [h4, div_one, mul_one, Real.one_rpow, one_mul,
      show (2 : ℝ) / 2 = 1 by norm_num]
  rw [hlhs_simpl] at hle
  change (1 / (2 * 1)) * Real.exp (1 / (1 * 1) * 4 ^ 2) *
      Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (1 * (1 : ℝ) ^ (1 / 2 - 1 : ℝ))) * γdiff < _
  rw [hrhs_simpl]
  nlinarith [mul_pos hexp hdiff]

/-- Counterexample showing that Lemma `\ref{lem2}` also misprints the `a`-exponent inside the
square root (`\sqrt{N_m^{\nu - 1} / (a L_M^{\nu - 1})}` giving `a^{-1/2}` instead of
`a^{(\nu - 1)/2}`): for `a = 4, \nu = 1/2, \alpha_0 = 1, \eta = 2`, the printed upper bound is
strictly smaller than `tirskiiPhi` even with `\alpha_0^\nu = 1`. -/
theorem not_paper_lem2_a_exponent :
    let a : ℝ := 4
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 1
    let η : ℝ := 2
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    a ^ ((1 - ν) / 2) ≠ Real.sqrt (1 / a) ∧
      (1 / (2 * 1)) * Real.exp (1 / (a * 1) * α₀ ^ 2) *
          Real.sqrt ((1 : ℝ) ^ (ν - 1) / (a * (1 : ℝ) ^ (ν - 1))) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * 1 / (a * 1)) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * 1 / (a * 1))) <
        tirskiiPhi L_star N_star a ν α₀ η (fun _ ↦ 0) := by
  dsimp only
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have ha_pow : (4 : ℝ) ^ ((1 - 1 / 2 : ℝ) / 2) = Real.sqrt 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two,
      Real.sqrt_eq_rpow]
    congr 1; norm_num
  have ha_sqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : (4 : ℝ) ^ ((1 - 1 / 2 : ℝ) / 2) ≠ Real.sqrt (1 / 4) := by
    rw [ha_pow, ha_sqrt]
    intro heq
    have hsq : Real.sqrt 2 ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [heq]
    rw [Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  refine ⟨hne, ?_⟩
  let γdiff : ℝ :=
    TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (2 ^ 2 * 1 / (4 * 1)) -
      TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (1 ^ 2 * 1 / (4 * 1))
  have hle : (1 : ℝ) ^ (1 / 2 : ℝ) / (2 * 1) * Real.exp (1 ^ 2 * 1 / (4 * 1)) *
      (1 / (4 * 1)) ^ ((1 / 2 - 1 : ℝ) / 2) * γdiff ≤
      tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 4 (1 / 2) 1 2 (fun _ ↦ 0) :=
    le_tirskiiPhi hcoeff (by norm_num : (0 : ℝ) < 4) (by norm_num : (1 / 2 : ℝ) < 1)
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (u := fun _ ↦ 0) continuousOn_const
  have h_inv_pow : (1 / (4 * 1) : ℝ) ^ ((1 / 2 - 1 : ℝ) / 2) = Real.sqrt 2 := by
    rw [show (1 / (4 * 1) : ℝ) = 4⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    simpa only [show -((1 / 2 - 1 : ℝ) / 2) = (1 - 1 / 2 : ℝ) / 2 by norm_num] using ha_pow
  have hdiff : 0 < γdiff := lowerIncompleteGamma_quarter_diff_pos (by norm_num) (by norm_num)
  have hexp : 0 < Real.exp (1 / (4 * 1) * 1 ^ 2) := Real.exp_pos _
  have hlt_sqrt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlhs_simpl :
      (1 : ℝ) ^ (1 / 2 : ℝ) / (2 * 1) * Real.exp (1 ^ 2 * 1 / (4 * 1)) *
          (1 / (4 * 1)) ^ ((1 / 2 - 1 : ℝ) / 2) * γdiff =
        (1 / 2) * Real.exp (1 / (4 * 1) * 1 ^ 2) * Real.sqrt 2 * γdiff := by
    rw [Real.one_rpow, h_inv_pow, show (1 : ℝ) ^ 2 * 1 / (4 * 1) = 1 / (4 * 1) * 1 ^ 2 by ring,
      show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num]
  have hrhs_simpl :
      (1 / (2 * 1)) * Real.exp (1 / (4 * 1) * 1 ^ 2) *
          Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (4 * (1 : ℝ) ^ (1 / 2 - 1 : ℝ))) * γdiff =
        (1 / 2) * Real.exp (1 / (4 * 1) * 1 ^ 2) * (1 / 2) * γdiff := by
    rw [Real.one_rpow, mul_one, show (4 : ℝ) * 1 = 4 by norm_num, ha_sqrt]
  rw [hlhs_simpl] at hle
  change (1 / (2 * 1)) * Real.exp (1 / (4 * 1) * 1 ^ 2) *
      Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (4 * (1 : ℝ) ^ (1 / 2 - 1 : ℝ))) * γdiff < _
  rw [hrhs_simpl]
  have hprod : 0 < (1 / 2 : ℝ) * Real.exp (1 / (4 * 1) * 1 ^ 2) * γdiff :=
    mul_pos (mul_pos (by norm_num) hexp) hdiff
  calc
    (1 / 2 : ℝ) * Real.exp (1 / (4 * 1) * 1 ^ 2) * (1 / 2) * γdiff
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (1 / (4 * 1) * 1 ^ 2) * γdiff) := by ring
    _ < Real.sqrt 2 * ((1 / 2 : ℝ) * Real.exp (1 / (4 * 1) * 1 ^ 2) * γdiff) :=
          mul_lt_mul_of_pos_right hlt_sqrt hprod
    _ = (1 / 2 : ℝ) * Real.exp (1 / (4 * 1) * 1 ^ 2) * Real.sqrt 2 * γdiff := by ring
    _ ≤ tirskiiPhi (fun _ ↦ 1) (fun _ ↦ 1) 4 (1 / 2) 1 2 (fun _ ↦ 0) := hle

end KernelBoundCounterexamples

/-! ### 5. Contraction Factor `\eqref{e14}` in Theorem `\ref{th4}` -/

section ContractionFactorCounterexample

private lemma epsHat_paper_lt_one_aux :
    let ξ : ℝ := (101 / 100) ^ 2
    phiTilde 1 (1 / 2) 1 10 1 0 1 ξ /
      (1 + (1 : ℝ) ^ (1 / 2 : ℝ) * 50 / (2 * 1) * Real.exp ((1 : ℝ) ^ 2 * 1 / (1 * 11)) *
        Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (1 * (11 : ℝ) ^ (1 / 2 - 1 : ℝ))) *
        (TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (ξ ^ 2 * 1 / (1 * 11)) -
          TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2)
            ((1 : ℝ) ^ 2 * 1 / (1 * 11)))) < 1 := by
  intro ξ
  have hξ_eq : ξ = 10201 / 10000 := by dsimp [ξ]; norm_num
  have hξ_le : (1 : ℝ) ≤ ξ := by rw [hξ_eq]; norm_num
  have hξ_rpow1 : ξ ^ (1 - 1 / 2 : ℝ) = 101 / 100 := by
    dsimp [ξ]; rw [← Real.rpow_natCast (101 / 100 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hξ_rpow3 : ξ ^ (3 - 1 / 2 : ℝ) = (101 / 100 : ℝ) ^ 5 := by
    dsimp [ξ]
    rw [← Real.rpow_natCast (101 / 100 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (3 - 1 / 2) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  have hphiTilde_val : phiTilde 1 (1 / 2) 1 10 1 0 1 ξ < 1 / 4 := by
    rw [phiTilde_def, hξ_rpow1, hξ_rpow3]
    simp only [Real.one_rpow]; norm_num
  have hden_paper_ge : 1 ≤
      1 + (1 : ℝ) ^ (1 / 2 : ℝ) * 50 / (2 * 1) * Real.exp ((1 : ℝ) ^ 2 * 1 / (1 * 11)) *
        Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (1 * (11 : ℝ) ^ (1 / 2 - 1 : ℝ))) *
        (TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (ξ ^ 2 * 1 / (1 * 11)) -
          TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) ((1 : ℝ) ^ 2 * 1 / (1 * 11))) := by
    have hgam_mono :
        TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) ((1 : ℝ) ^ 2 * 1 / (1 * 11)) ≤
          TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2) (ξ ^ 2 * 1 / (1 * 11)) := by
      refine TauCeti.lowerIncompleteGamma_monotone _ ?_
      rw [hξ_eq]; norm_num
    have hpref : 0 ≤ (1 : ℝ) ^ (1 / 2 : ℝ) * 50 / (2 * 1) *
        Real.exp ((1 : ℝ) ^ 2 * 1 / (1 * 11)) *
        Real.sqrt ((1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (1 * (11 : ℝ) ^ (1 / 2 - 1 : ℝ))) := by
      refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (Real.sqrt_nonneg _)
      rw [Real.one_rpow]; norm_num
    exact le_add_of_nonneg_right (mul_nonneg hpref (sub_nonneg.mpr hgam_mono))
  have hphi_nn : 0 ≤ phiTilde 1 (1 / 2) 1 10 1 0 1 ξ :=
    phiTilde_nonneg zero_lt_one (by norm_num) zero_lt_one hξ_le zero_lt_one (by norm_num)
      zero_le_one le_rfl
  exact (div_le_div_of_nonneg_left hphi_nn zero_lt_one hden_paper_ge).trans_lt
    (by rw [div_one]; exact hphiTilde_val.trans (by norm_num))

private lemma tirskiiPhi_zero_const_bounds :
    let ξ : ℝ := (101 / 100) ^ 2
    let L_star : ℝ → ℝ := fun y ↦ 1 + 10 * min (max y 0) 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    9 / 500 ≤ tirskiiPhi L_star N_star 1 (1 / 2) 1 ξ (fun _ ↦ 0) ∧
      tirskiiPhi L_star N_star 1 (1 / 2) 1 ξ (fun _ ↦ 0) ≤ 201 / 10000 := by
  intro ξ L_star N_star
  have hξ_eq : ξ = 10201 / 10000 := by dsimp [ξ]; norm_num
  have hξ_le : (1 : ℝ) ≤ ξ := by rw [hξ_eq]; norm_num
  have hξ_half : ξ ^ (1 / 2 : ℝ) = 101 / 100 := by
    dsimp [ξ]; rw [← Real.rpow_natCast (101 / 100 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hcoeff : IsCoeffBoundedLipschitz L_star N_star 1 11 10 1 1 0 := by
    simpa only [zero_mul, add_zero, show (1 : ℝ) + 10 = 11 by norm_num] using
      isCoeffBoundedLipschitz_clampedLinear (α := 0) (β := 10) le_rfl (by norm_num)
  have hL_u : L_star 0 = 1 := by dsimp [L_star]; norm_num
  have hE_u : ∀ s ∈ Icc (1 : ℝ) ξ, tirskiiE L_star N_star 1 1 s (fun _ ↦ 0) =
      Real.exp (-(s ^ 2 - 1)) := fun s _ ↦ by
    rw [tirskiiE_def]
    have h0 : N_star 0 / L_star 0 = 1 := by rw [hL_u]; dsimp [N_star]; norm_num
    simp only [h0, mul_one, integral_id]; congr 1; ring
  rw [tirskiiPhi_def, Real.one_rpow, one_mul]
  have hcont_g : ContinuousOn
      (fun s ↦ tirskiiE L_star N_star 1 1 s (fun _ ↦ 0) / (s ^ (1 / 2 : ℝ) * L_star 0))
      (Icc 1 ξ) := by
    have hE := continuousOn_tirskiiE (a := 1) hcoeff hξ_le (u := fun _ ↦ 0) continuousOn_const
    have hr : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * L_star 0) (Icc 1 ξ) :=
      (continuousOn_id.rpow_const fun s (hs : s ∈ Icc 1 ξ) ↦
        Or.inl (zero_lt_one.trans_le hs.1).ne').mul continuousOn_const
    exact hE.div hr fun s hs ↦
      mul_ne_zero (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs.1) _).ne'
        (by rw [hL_u]; exact one_ne_zero)
  have hint_g : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star 1 1 s (fun _ ↦ 0) / (s ^ (1 / 2 : ℝ) * L_star 0))
      volume 1 ξ :=
    hcont_g.intervalIntegrable_of_Icc hξ_le
  constructor
  · have hlo_int : IntervalIntegrable (fun _ : ℝ ↦ (9 / 10 : ℝ)) volume 1 ξ :=
      continuousOn_const.intervalIntegrable_of_Icc hξ_le
    have hle_int : ∫ _ in (1 : ℝ)..ξ, (9 / 10 : ℝ) ≤
        ∫ s in (1 : ℝ)..ξ, tirskiiE L_star N_star 1 1 s (fun _ ↦ 0) /
          (s ^ (1 / 2 : ℝ) * L_star 0) := by
      refine intervalIntegral.integral_mono_on hξ_le hlo_int hint_g fun s hs ↦ ?_
      rw [hE_u s hs, hL_u, mul_one]
      have hs_hi : s ≤ 10201 / 10000 := by rw [← hξ_eq]; exact hs.2
      have hs_lo : 1 ≤ s := hs.1
      have hexp_ge : (19 / 20 : ℝ) ≤ Real.exp (-(s ^ 2 - 1)) := by
        have h1 := Real.add_one_le_exp (-(s ^ 2 - 1)); nlinarith
      have hrpow_le : s ^ (1 / 2 : ℝ) ≤ 101 / 100 := by
        simpa only [hξ_half] using
          Real.rpow_le_rpow (by linarith) hs.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    have hval : ∫ _ in (1 : ℝ)..ξ, (9 / 10 : ℝ) = 1809 / 100000 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hξ_eq]; norm_num
    linarith
  · have hhi_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 1 ξ :=
      continuousOn_const.intervalIntegrable_of_Icc hξ_le
    have hge_int : ∫ s in (1 : ℝ)..ξ,
        tirskiiE L_star N_star 1 1 s (fun _ ↦ 0) / (s ^ (1 / 2 : ℝ) * L_star 0) ≤
        ∫ _ in (1 : ℝ)..ξ, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hξ_le hint_g hhi_int fun s hs ↦ ?_
      rw [hE_u s hs, hL_u, mul_one]
      have hexp_le1 : Real.exp (-(s ^ 2 - 1)) ≤ 1 :=
        (tirskiiE_le_one hcoeff zero_lt_one zero_le_one hs.1 (u := fun _ ↦ 0)).trans_eq'
          (hE_u s hs)
      have hrpow_ge1 : 1 ≤ s ^ (1 / 2 : ℝ) := Real.one_le_rpow hs.1 (by norm_num)
      exact div_le_one_of_le₀ (hexp_le1.trans hrpow_ge1) (by linarith)
    have hval : ∫ _ in (1 : ℝ)..ξ, (1 : ℝ) = 201 / 10000 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hξ_eq]; norm_num
    linarith

private lemma tirskiiPhi_tenth_const_upper :
    let ξ : ℝ := (101 / 100) ^ 2
    let L_star : ℝ → ℝ := fun y ↦ 1 + 10 * min (max y 0) 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    tirskiiPhi L_star N_star 1 (1 / 2) 1 ξ (fun _ ↦ 1 / 10) ≤ 201 / 20000 := by
  intro ξ L_star N_star
  have hξ_eq : ξ = 10201 / 10000 := by dsimp [ξ]; norm_num
  have hξ_le : (1 : ℝ) ≤ ξ := by rw [hξ_eq]; norm_num
  have hcoeff : IsCoeffBoundedLipschitz L_star N_star 1 11 10 1 1 0 := by
    simpa only [zero_mul, add_zero, show (1 : ℝ) + 10 = 11 by norm_num] using
      isCoeffBoundedLipschitz_clampedLinear (α := 0) (β := 10) le_rfl (by norm_num)
  have hL_v : L_star (1 / 10) = 2 := by
    dsimp [L_star]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 10), min_eq_left (by norm_num : (1 / 10 : ℝ) ≤ 1)]
    norm_num
  rw [tirskiiPhi_def, Real.one_rpow, one_mul]
  have hcont_v : ContinuousOn
      (fun s ↦ tirskiiE L_star N_star 1 1 s (fun _ ↦ 1 / 10) /
        (s ^ (1 / 2 : ℝ) * L_star (1 / 10))) (Icc 1 ξ) := by
    have hE := continuousOn_tirskiiE (a := 1) hcoeff hξ_le (u := fun _ ↦ 1 / 10) continuousOn_const
    have hr : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * L_star (1 / 10)) (Icc 1 ξ) :=
      (continuousOn_id.rpow_const fun s (hs : s ∈ Icc 1 ξ) ↦
        Or.inl (zero_lt_one.trans_le hs.1).ne').mul continuousOn_const
    exact hE.div hr fun s hs ↦
      mul_ne_zero (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs.1) _).ne'
        (by rw [hL_v]; norm_num)
  have hhi_int : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 1 ξ :=
    continuousOn_const.intervalIntegrable_of_Icc hξ_le
  have hle_int : ∫ s in (1 : ℝ)..ξ,
      tirskiiE L_star N_star 1 1 s (fun _ ↦ 1 / 10) / (s ^ (1 / 2 : ℝ) * L_star (1 / 10)) ≤
      ∫ _ in (1 : ℝ)..ξ, (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on hξ_le
      (hcont_v.intervalIntegrable_of_Icc hξ_le) hhi_int fun s hs ↦ ?_
    rw [hL_v]
    have hE_le1 := tirskiiE_le_one hcoeff zero_lt_one zero_le_one hs.1 (u := fun _ ↦ 1 / 10)
    have hrpow_ge1 : 1 ≤ s ^ (1 / 2 : ℝ) := Real.one_le_rpow hs.1 (by norm_num)
    calc
      tirskiiE L_star N_star 1 1 s (fun _ ↦ 1 / 10) / (s ^ (1 / 2 : ℝ) * 2)
          ≤ 1 / (1 * 2) := div_le_div₀ zero_le_one hE_le1 (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hval : ∫ _ in (1 : ℝ)..ξ, (1 / 2 : ℝ) = 201 / 20000 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hξ_eq]; norm_num
  linarith

/-- Counterexample showing that the printed contraction factor `\widehat{\varepsilon}` in
`\eqref{e14}` (`main.tex`, line 482, omitting `2 p^*` in the numerator) can satisfy
`\widehat{\varepsilon}(\alpha_0, \xi) < 1` while `convectiveOp` fails even `1`-Lipschitz
contraction (`dist (V u) (V v) > dist u v > \widehat{\varepsilon} \cdot dist u v`). -/
theorem not_paper_epsHat_lt_one_implies_contraction :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 1
    let ξ : ℝ := (101 / 100) ^ 2
    let p_star : ℝ := 50
    let L_star : ℝ → ℝ := fun y ↦ 1 + 10 * min (max y 0) 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    let L_m : ℝ := 1
    let L_M : ℝ := 11
    let L_bar : ℝ := 10
    let N_m : ℝ := 1
    let N_M : ℝ := 1
    let N_bar : ℝ := 0
    let hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar := by
      simpa only [zero_mul, add_zero, show (1 : ℝ) + 10 = 11 by norm_num] using
        isCoeffBoundedLipschitz_clampedLinear (α := 0) (β := 10) le_rfl (by norm_num)
    let epsHat_paper : ℝ :=
      phiTilde a ν L_m L_bar N_M N_bar α₀ ξ /
        (1 + α₀ ^ ν * p_star / (2 * L_m) * Real.exp (α₀ ^ 2 * N_m / (a * L_M)) *
          Real.sqrt (N_m ^ (ν - 1) / (a * L_M ^ (ν - 1))) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 * N_m / (a * L_M)) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_m / (a * L_M))))
    epsHat_paper < 1 ∧
      ∃ u v : C(Icc α₀ ξ, ℝ),
        u ≠ v ∧
        dist u v <
          dist (convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff zero_lt_one
              (by norm_num : α₀ ≤ ξ) (by norm_num : 0 ≤ p_star) u)
            (convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff zero_lt_one
              (by norm_num : α₀ ≤ ξ) (by norm_num : 0 ≤ p_star) v) := by
  intro a ν α₀ ξ p_star L_star N_star L_m L_M L_bar N_m N_M N_bar hcoeff epsHat_paper
  refine ⟨epsHat_paper_lt_one_aux, ?_⟩
  have hξ_le : α₀ ≤ ξ := by dsimp [α₀, ξ]; norm_num
  let u : C(Icc α₀ ξ, ℝ) := ContinuousMap.const _ 0
  let v : C(Icc α₀ ξ, ℝ) := ContinuousMap.const _ (1 / 10)
  have huv_ne : u ≠ v := fun heq ↦ by
    have hpt := DFunLike.congr_fun heq ⟨α₀, left_mem_Icc.mpr hξ_le⟩
    dsimp [u, v] at hpt; norm_num at hpt
  have hdist_uv : dist u v = 1 / 10 := by
    rw [dist_eq_norm]
    refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ by
      dsimp [u, v]; norm_num) ?_
    have hpt := (u - v).norm_coe_le_norm ⟨α₀, left_mem_Icc.mpr hξ_le⟩
    have hval : ‖(u - v) ⟨α₀, left_mem_Icc.mpr hξ_le⟩‖ = 1 / 10 := by dsimp [u, v]; norm_num
    linarith
  have hclamp_u : clampExtend hξ_le u = fun _ ↦ 0 := by ext x; rw [clampExtend_def]; rfl
  have hclamp_v : clampExtend hξ_le v = fun _ ↦ 1 / 10 := by ext x; rw [clampExtend_def]; rfl
  let Φu : ℝ := tirskiiPhi L_star N_star a ν α₀ ξ (fun _ ↦ 0)
  let Φv : ℝ := tirskiiPhi L_star N_star a ν α₀ ξ (fun _ ↦ 1 / 10)
  have hΦv_nn : 0 ≤ Φv := tirskiiPhi_nonneg hcoeff (by dsimp [α₀]; norm_num) hξ_le
  have hΦu_bounds : 9 / 500 ≤ Φu ∧ Φu ≤ 201 / 10000 := tirskiiPhi_zero_const_bounds
  have hΦv_hi : Φv ≤ 201 / 20000 := tirskiiPhi_tenth_const_upper
  refine ⟨u, v, huv_ne, ?_⟩
  rw [hdist_uv, dist_eq_norm]
  let Vu := convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff zero_lt_one hξ_le (by norm_num) u
  let Vv := convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff zero_lt_one hξ_le (by norm_num) v
  let pt0 : Icc α₀ ξ := ⟨α₀, left_mem_Icc.mpr hξ_le⟩
  have hpt_le : |(Vu - Vv) pt0| ≤ ‖Vu - Vv‖ := by
    simpa only [Real.norm_eq_abs] using (Vu - Vv).norm_coe_le_norm pt0
  refine lt_of_lt_of_le ?_ hpt_le
  change 1 / 10 < |Vu pt0 - Vv pt0|
  dsimp only [Vu, Vv, pt0]
  rw [convectiveOp_apply, convectiveOp_apply, tirskiiPhi_self, tirskiiPhi_self,
    mul_zero, add_zero, hclamp_u, hclamp_v]
  change 1 / 10 < |1 / (1 + p_star * Φu) - 1 / (1 + p_star * Φv)|
  have hdu_pos : 0 < 1 + p_star * Φu := by dsimp [p_star]; linarith [hΦu_bounds.1]
  have hdv_pos : 0 < 1 + p_star * Φv := by dsimp [p_star]; linarith [hΦv_nn]
  have hdiff_eq : 1 / (1 + p_star * Φv) - 1 / (1 + p_star * Φu) =
      p_star * (Φu - Φv) / ((1 + p_star * Φu) * (1 + p_star * Φv)) := by
    field_simp [hdu_pos.ne', hdv_pos.ne']; ring
  have hdiff_pos : 0 < 1 / (1 + p_star * Φv) - 1 / (1 + p_star * Φu) := by
    rw [hdiff_eq]
    refine div_pos ?_ (mul_pos hdu_pos hdv_pos)
    dsimp [p_star]; linarith [hΦu_bounds.1, hΦv_hi]
  rw [abs_sub_comm, abs_of_pos hdiff_pos, hdiff_eq, lt_div_iff₀ (mul_pos hdu_pos hdv_pos)]
  dsimp [p_star]
  nlinarith [hΦu_bounds.1, hΦu_bounds.2, hΦv_nn, hΦv_hi]

end ContractionFactorCounterexample

end Papers.arxiv_2207_09104

end
