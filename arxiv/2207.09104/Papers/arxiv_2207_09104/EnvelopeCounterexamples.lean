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
# Nonlinear One-Phase Generalized Stefan Problem: Envelope and Particular-Case Counterexamples

Explicit counterexamples on genuine carriers satisfying all standing assumptions of T. A. Nauryz,
*Nonlinear Stefan Problem for one-phase generalized heat equation with heat flux and convective
boundary condition* (`main.tex`, `arXiv:2207.09104`), covering the
envelope, root-existence, constant-coefficient, and linear-coefficient discrepancies in Sections 3
and 4.

## Main declarations

- **Envelope and root discrepancies (`\eqref{41}`, `\eqref{42}`, `\eqref{eq1}`, `\eqref{e17}`)**:
  `Papers.arxiv_2207_09104.not_paper_phi2_at_alpha0`,
  `Papers.arxiv_2207_09104.not_paper_phi_le_phi2_and_phi1_le_phi`,
  `Papers.arxiv_2207_09104.not_paper_lem6_without_rpow`,
  `Papers.arxiv_2207_09104.not_paper_lem6_without_lower_bound`,
  `Papers.arxiv_2207_09104.not_paper_lem7_heatFlux_envelope`.
- **Constant-coefficient endpoint condition (Section 4.1)**:
  `Papers.arxiv_2207_09104.no_root_gt_alpha0_heatFlux_const_when_small`,
  `Papers.arxiv_2207_09104.no_root_gt_alpha0_convective_const_when_small`.
- **Linear thermal coefficients (`\eqref{e30}`–`\eqref{e32}`)**:
  `Papers.arxiv_2207_09104.not_paper_e30_eq_tirskiiE`,
  `Papers.arxiv_2207_09104.not_paper_e32_solves_integral`.

## Source correspondence

- Section 3.1 (`\label{lem5}`, `\eqref{41}`, `\eqref{42}`, `\eqref{eq1}`):
  `not_paper_phi2_at_alpha0`, `not_paper_phi_le_phi2_and_phi1_le_phi`,
  `not_paper_lem6_without_rpow`, `not_paper_lem6_without_lower_bound`.
- Section 3.2 (`\label{lem7}`, `\eqref{e17}`): `not_paper_lem7_heatFlux_envelope`.
- Section 4.1 (`\eqref{e24}`–`\eqref{e28}`): `no_root_gt_alpha0_heatFlux_const_when_small`,
  `no_root_gt_alpha0_convective_const_when_small`.
- Section 4.2 (`\eqref{e30}`–`\eqref{e32}`): `not_paper_e30_eq_tirskiiE`,
  `not_paper_e32_solves_integral`.

## Formalization Notes

- Each theorem exhibits an explicit counterexample or non-existence witness showing the precise
  statement discrepancy in the printed equation or lemma of `arXiv:2207.09104`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Envelope and Root Discrepancies (`\eqref{41}`, `\eqref{42}`, `\eqref{eq1}`,
`\eqref{e17}`) -/

section EnvelopeCounterexamples

/-- Discrepancy in `\eqref{42}` (`main.tex`, line 417): the printed formula `\phi_2(\xi)` in
`\eqref{41}` includes an extra shift `(N_m / (a L_M)) (\xi^* - \alpha_0)`, so `\phi_2(\alpha_0) =
C_0 \exp((N_m / (a L_M)) (\xi^* - \alpha_0)) \neq C_0`. -/
theorem not_paper_phi2_at_alpha0 :
    let C₀ : ℝ := 1
    let a : ℝ := 1
    let N_m : ℝ := 1
    let L_M : ℝ := 1
    let α₀ : ℝ := 1
    let ξ_star : ℝ := 2
    C₀ * Real.exp ((N_m / (a * L_M)) * (ξ_star - α₀)) ≠ C₀ := by
  dsimp only
  intro heq
  have hexp : (1 : ℝ) < Real.exp ((1 / (1 * 1)) * (2 - 1)) := by
    rw [Real.one_lt_exp_iff]
    norm_num
  linarith

/-- Counterexamples refuting both printed linear-exponent envelope bounds `\phi(\xi) \le
\phi_2^{\mathrm{paper}}(\xi)` and `\phi_1^{\mathrm{paper}}(\xi) \le \phi(\xi)` in Lemma
`\ref{lem5}` (`\eqref{40}`–`\eqref{41}`, `main.tex`, lines 404–411) on genuine
`IsCoeffBoundedLipschitz` parameter tuples. -/
theorem not_paper_phi_le_phi2_and_phi1_le_phi :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 1
    let ξ : ℝ := 3
    let ξ_star : ℝ := 4
    let q_star : ℝ := 1
    let M : ℝ := 1
    let L_m : ℝ := 1
    let L_M : ℝ := 3
    let N_m : ℝ := 1
    let N_M : ℝ := 2
    let phi1_paper (C₀ : ℝ) : ℝ := C₀ * Real.exp (-(N_M / (a * L_M)) * (ξ - α₀))
    let phi2_paper (C₀ : ℝ) : ℝ :=
      C₀ * Real.exp ((N_m / (a * L_M)) * (ξ_star - α₀) - (N_M / (a * L_m)) * (ξ - α₀))
    (∃ (L_star N_star : ℝ → ℝ) (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M 0 N_m N_M 0)
        (heps : epsHeatFlux a ν L_m 0 N_M 0 q_star α₀ ξ < 1),
      phi2_paper (q_star * α₀ ^ ν / (M * L_star 0)) <
        heatFluxPhiMap a ν α₀ q_star M hcoeff zero_lt_one (by norm_num) zero_lt_one zero_le_one ξ
          (by norm_num) heps) ∧
    (∃ (L_star N_star : ℝ → ℝ) (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M 0 N_m N_M 0)
        (heps : epsHeatFlux a ν L_m 0 N_M 0 q_star α₀ ξ < 1),
      heatFluxPhiMap a ν α₀ q_star M hcoeff zero_lt_one (by norm_num) zero_lt_one zero_le_one ξ
          (by norm_num) heps <
        phi1_paper (q_star * α₀ ^ ν / (M * L_star 0))) := by
  dsimp only
  have heps : epsHeatFlux 1 (1 / 2) 1 0 2 0 1 1 3 < 1 := by
    rw [epsHeatFlux_eq_zero_of_const]
    exact zero_lt_one
  have hcoeff₁ : IsCoeffBoundedLipschitz (fun _ : ℝ ↦ (3 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      1 3 0 1 2 0 :=
    ⟨zero_lt_one, by norm_num, le_rfl, zero_lt_one, by norm_num, le_rfl,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hcoeff₂ : IsCoeffBoundedLipschitz (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (2 : ℝ))
      1 3 0 1 2 0 :=
    ⟨zero_lt_one, by norm_num, le_rfl, zero_lt_one, by norm_num, le_rfl,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  constructor
  · refine ⟨fun _ ↦ 3, fun _ ↦ 1, hcoeff₁, heps, ?_⟩
    rw [heatFluxPhiMap_def, tirskiiE_def]
    have hint : (∫ s in (1 : ℝ)..3, s * ((1 : ℝ) / 3)) = 4 / 3 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    rw [hint, Real.one_rpow]
    have hexp : Real.exp ((1 / (1 * 3)) * (4 - 1) - (2 / (1 * 1)) * (3 - 1)) <
        Real.exp (-(2 / 1) * (4 / 3)) := by
      rw [Real.exp_lt_exp]
      norm_num
    have hpos : (0 : ℝ) < 1 * 1 / (1 * 3) := by norm_num
    calc
      (1 * 1 / (1 * (fun _ : ℝ ↦ (3 : ℝ)) 0)) *
          Real.exp ((1 / (1 * 3)) * (4 - 1) - (2 / (1 * 1)) * (3 - 1))
          < (1 * 1 / (1 * 3)) * Real.exp (-(2 / 1) * (4 / 3)) :=
            mul_lt_mul_of_pos_left hexp hpos
      _ = 1 * 1 * Real.exp (-(2 / 1) * (4 / 3)) / (1 * 3) := by ring
  · refine ⟨fun _ ↦ 1, fun _ ↦ 2, hcoeff₂, heps, ?_⟩
    rw [heatFluxPhiMap_def, tirskiiE_def]
    have hint : (∫ s in (1 : ℝ)..3, s * ((2 : ℝ) / 1)) = 8 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    rw [hint, Real.one_rpow]
    have hexp : Real.exp (-(2 / 1) * 8) < Real.exp (-(2 / (1 * 3)) * (3 - 1)) := by
      rw [Real.exp_lt_exp]
      norm_num
    linarith

/-- Counterexample showing that `\eqref{eq1}` in Lemma `\ref{lem6}` (`main.tex`, line 428, printing
`\phi_2(\xi^*) < \xi^*` instead of `\phi_2(\xi^*) < (\xi^*)^{\nu + 1}`) is insufficient when
`\xi^* < 1`: for `\xi^* = 1/2, \alpha_0 = 1/4, \nu = 1/2, C_0 = 1/2`, `phiUpper < \xi^*` holds,
yet `phiUpper ... \xi > \xi^{\nu + 1}` for every `\xi \in (\alpha_0, \xi^*)`. -/
theorem not_paper_lem6_without_rpow :
    let C₀ : ℝ := 1 / 2
    let a : ℝ := 1
    let N_m : ℝ := 1
    let L_M : ℝ := 1
    let α₀ : ℝ := 1 / 4
    let ν : ℝ := 1 / 2
    let ξ_star : ℝ := 1 / 2
    α₀ ^ (ν + 1) < C₀ ∧
      phiUpper C₀ a N_m L_M α₀ ξ_star < ξ_star ∧
      ¬ ∃ ξ ∈ Ioo α₀ ξ_star, phiUpper C₀ a N_m L_M α₀ ξ = ξ ^ (ν + 1) := by
  dsimp only
  have h14 : (1 / 4 : ℝ) ^ (1 / 2 + 1 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 2) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_low : (1 / 4 : ℝ) ^ (1 / 2 + 1 : ℝ) < 1 / 2 := by rw [h14]; norm_num
  have h_paper_high : phiUpper (1 / 2) 1 1 1 (1 / 4) (1 / 2) < 1 / 2 := by
    rw [phiUpper_def]
    have hexp : Real.exp (-(1 / (1 * 1)) * ((1 / 2) ^ 2 - (1 / 4) ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith
  refine ⟨h_low, h_paper_high, ?_⟩
  rintro ⟨ξ, hξ, hroot⟩
  have hanti : phiUpper (1 / 2) 1 1 1 (1 / 4) (1 / 2) < phiUpper (1 / 2) 1 1 1 (1 / 4) ξ :=
    strictAntiOn_phiUpper (by norm_num) zero_lt_one zero_lt_one zero_lt_one
      (by linarith [hξ.1] : (0 : ℝ) ≤ ξ) (by norm_num : (0 : ℝ) ≤ 1 / 2) hξ.2
  have hrpow_lt : ξ ^ (1 / 2 + 1 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 + 1 : ℝ) :=
    Real.rpow_lt_rpow (by linarith [hξ.1]) hξ.2 (by norm_num)
  have hhalf_ge : (1 / 2 : ℝ) ^ (1 / 2 + 1 : ℝ) ≤ phiUpper (1 / 2) 1 1 1 (1 / 4) (1 / 2) := by
    rw [phiUpper_def]
    have hexp_ge : 13 / 16 ≤ Real.exp (-(1 / (1 * 1)) * ((1 / 2) ^ 2 - (1 / 4) ^ 2)) := by
      have h1 := Real.add_one_le_exp (-(1 / (1 * 1)) * ((1 / 2 : ℝ) ^ 2 - (1 / 4) ^ 2))
      linarith
    have hrpow_le : (1 / 2 : ℝ) ^ (1 / 2 + 1 : ℝ) ≤ 13 / 32 := by
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ (1 / 2 + 1 : ℝ) := Real.rpow_nonneg (by norm_num) _
      have hsq : ((1 / 2 : ℝ) ^ (1 / 2 + 1 : ℝ)) ^ 2 = 1 / 8 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith
    linarith
  linarith

/-- Counterexample showing that Lemma `\ref{lem6}` also requires the lower-endpoint hypothesis
`\alpha_0^{\nu + 1} < C_0`: when `C_0 \le \alpha_0^{\nu + 1}`, `phiLower ... \xi < \xi^{\nu + 1}`
for all `\xi > \alpha_0`, so `\eqref{43}` has no root on `(\alpha_0, \infty)`. -/
theorem not_paper_lem6_without_lower_bound :
    let C₀ : ℝ := 1 / 2
    let a : ℝ := 1
    let N_M : ℝ := 1
    let L_m : ℝ := 1
    let α₀ : ℝ := 1
    let ν : ℝ := 1 / 2
    let ξ_star : ℝ := 2
    phiLower C₀ a N_M L_m α₀ ξ_star < ξ_star ^ (ν + 1) ∧
      ∀ ξ > α₀, phiLower C₀ a N_M L_m α₀ ξ < ξ ^ (ν + 1) := by
  dsimp only
  have hall : ∀ ξ > (1 : ℝ), phiLower (1 / 2) 1 1 1 1 ξ < ξ ^ (1 / 2 + 1 : ℝ) := fun ξ hξ ↦ by
    have hphi_lt : phiLower (1 / 2) 1 1 1 1 ξ < phiLower (1 / 2) 1 1 1 1 1 :=
      strictAntiOn_phiLower (by norm_num) zero_lt_one zero_lt_one zero_lt_one
        zero_le_one (zero_le_one.trans hξ.le) hξ
    rw [phiLower_self] at hphi_lt
    have hrpow_gt : (1 : ℝ) < ξ ^ (1 / 2 + 1 : ℝ) := by
      simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hξ (by norm_num)
    linarith
  exact ⟨hall 2 one_lt_two, hall⟩

/-- Counterexample for Lemma `\ref{lem7}` (`\eqref{e17}`, `main.tex`, line 512): comparing
`\phi^c(\xi)` against the heat-flux upper envelope `phiUpper` with heat-flux `C_{hf}` instead of
convective `C_c = a \alpha_0^\nu p^* \mathrm{Ste} / 2` fails whenever `C_c > C_{hf}` near
`\alpha_0`. -/
theorem not_paper_lem7_heatFlux_envelope :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 1
    let p_star : ℝ := 4
    let ste : ℝ := 5
    let C_hf : ℝ := 1
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    phiUpper C_hf a 1 1 α₀ α₀ <
      convectivePhiMap L_star N_star a ν α₀ p_star ste α₀ (fun _ ↦ 0) := by
  dsimp only
  rw [phiUpper_self, convectivePhiMap_self]
  norm_num

end EnvelopeCounterexamples

/-! ### 2. Constant-Coefficient Missing Endpoint Condition (Section 4.1) -/

section ConstantCoeffCounterexamples

/-- Counterexample for Section 4.1 (`main.tex`, line 567): for constant thermal coefficients, if
the initial heat-flux value satisfies `\phi(\alpha_0) \le \alpha_0^{\nu + 1}`, then `\phi(\xi) =
\xi^{\nu + 1}` has no solution `\xi > \alpha_0`. -/
theorem no_root_gt_alpha0_heatFlux_const_when_small :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 2
    let q_star : ℝ := 1
    let lam₀ : ℝ := 1
    let θ_m : ℝ := 1
    let l_m : ℝ := 1
    let γ_m : ℝ := 1
    ∀ ξ > α₀,
      q_star * α₀ ^ ν * lam₀ * θ_m * Real.exp (-(1 / a) * (ξ ^ 2 - α₀ ^ 2)) / (2 * l_m * γ_m) ≠
        ξ ^ (ν + 1) := by
  dsimp only
  intro ξ hξ
  have hexp_lt : Real.exp (-(1 / 1) * (ξ ^ 2 - 2 ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hpow2_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hlhs_lt : 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * 1 *
      Real.exp (-(1 / 1) * (ξ ^ 2 - 2 ^ 2)) / (2 * 1 * 1) < (2 : ℝ) ^ (1 / 2 : ℝ) / 2 := by
    have hnum : (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 1) * (ξ ^ 2 - 2 ^ 2)) <
        (2 : ℝ) ^ (1 / 2 : ℝ) * 1 := mul_lt_mul_of_pos_left hexp_lt hpow2_pos
    linarith
  have hrhs_gt : 2 * (2 : ℝ) ^ (1 / 2 : ℝ) < ξ ^ (1 / 2 + 1 : ℝ) := by
    have h2_eq : (2 : ℝ) ^ (1 / 2 + 1 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      ring
    rw [← h2_eq]
    exact Real.rpow_lt_rpow zero_le_two hξ (by norm_num)
  linarith

/-- Counterexample for Section 4.1 (`main.tex`, line 583): for constant thermal coefficients with
convective boundary condition, if `a \alpha_0^\nu p^* \mathrm{Ste} / 2 \le \alpha_0^{\nu + 1}`,
then `\phi_c(\xi) = \xi^{\nu + 1}` has no solution `\xi > \alpha_0`. -/
theorem no_root_gt_alpha0_convective_const_when_small :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α₀ : ℝ := 2
    let p_star : ℝ := 1
    let ste : ℝ := 1
    let L_star : ℝ → ℝ := fun _ ↦ 1
    let N_star : ℝ → ℝ := fun _ ↦ 1
    ∀ ξ > α₀,
      convectivePhiMap L_star N_star a ν α₀ p_star ste ξ (fun _ ↦ 0) ≠ ξ ^ (ν + 1) := by
  dsimp only
  intro ξ hξ
  have hcoeff := isCoeffBoundedLipschitz_const (L₀ := 1) (N₀ := 1) zero_lt_one zero_lt_one
  have hlt_up := convectivePhiMap_lt_phiUpper (ν := 1 / 2) hcoeff zero_lt_one zero_lt_two hξ
    zero_lt_one zero_lt_one (u := fun _ ↦ 0) continuousOn_const
  have hup_lt : phiUpper (1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * 1 / 2) 1 1 1 2 ξ <
      (2 : ℝ) ^ (1 / 2 : ℝ) / 2 := by
    have hC_pos : 0 < 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * 1 / 2 := by
      have hp := Real.rpow_pos_of_pos zero_lt_two (1 / 2 : ℝ)
      linarith
    have hanti := strictAntiOn_phiUpper (α₀ := 2) hC_pos zero_lt_one zero_lt_one zero_lt_one
      zero_le_two (zero_le_two.trans hξ.le) hξ
    rw [phiUpper_self] at hanti
    linarith
  have hrhs_gt : 2 * (2 : ℝ) ^ (1 / 2 : ℝ) < ξ ^ (1 / 2 + 1 : ℝ) := by
    have h2_eq : (2 : ℝ) ^ (1 / 2 + 1 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      ring
    rw [← h2_eq]
    exact Real.rpow_lt_rpow zero_le_two hξ (by norm_num)
  have hpow2_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  linarith

end ConstantCoeffCounterexamples

/-! ### 3. Linear Thermal Coefficients (`\eqref{e30}`–`\eqref{e32}`) -/

section LinearCoeffCounterexamples

/-- Incomplete gamma difference `w(\alpha_0, \eta)` from `\eqref{e32}` (`main.tex`, line 613). -/
def paperLinearW (a ν α β α₀ η : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * (1 + α) / (a * (1 + 2 * β))) -
    TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β)))

/-- Definitional formula for `paperLinearW`. -/
theorem paperLinearW_def (a ν α β α₀ η : ℝ) :
    paperLinearW a ν α β α₀ η =
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * (1 + α) / (a * (1 + 2 * β))) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) := rfl

/-- Closed-form printed linear-coefficient profile `u_2(\eta)` from `\eqref{e32}` (`main.tex`,
line 610). -/
def paperLinearSol (a ν α β p_star α₀ ξ η : ℝ) : ℝ :=
  (1 + α₀ ^ ν * p_star / (2 * (1 + β)) *
      Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
      Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1))) *
      paperLinearW a ν α β α₀ η) /
    (1 + α₀ ^ ν * p_star / (2 * (1 + β)) *
      Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
      Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1))) *
      paperLinearW a ν α β α₀ ξ)

/-- Definitional formula for `paperLinearSol`. -/
theorem paperLinearSol_def (a ν α β p_star α₀ ξ η : ℝ) :
    paperLinearSol a ν α β p_star α₀ ξ η =
      (1 + α₀ ^ ν * p_star / (2 * (1 + β)) *
          Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
          Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1))) *
          paperLinearW a ν α β α₀ η) /
        (1 + α₀ ^ ν * p_star / (2 * (1 + β)) *
          Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
          Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1))) *
          paperLinearW a ν α β α₀ ξ) := rfl

private lemma continuous_paperLinearW (a ν α β α₀ : ℝ) :
    Continuous (paperLinearW a ν α β α₀) := by
  rw [show paperLinearW a ν α β α₀ = fun η ↦
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * (1 + α) / (a * (1 + 2 * β))) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) from
    funext (paperLinearW_def a ν α β α₀)]
  exact ((TauCeti.continuous_lowerIncompleteGamma _).comp
    (((continuous_pow 2).mul continuous_const).div_const _)).sub continuous_const

private lemma continuous_paperLinearSol (a ν α β p_star α₀ ξ : ℝ) :
    Continuous (paperLinearSol a ν α β p_star α₀ ξ) := by
  rw [show paperLinearSol a ν α β p_star α₀ ξ = fun η ↦
      (1 + α₀ ^ ν * p_star / (2 * (1 + β)) *
          Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
          Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1))) *
          paperLinearW a ν α β α₀ η) /
        (1 + α₀ ^ ν * p_star / (2 * (1 + β)) *
          Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
          Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1))) *
          paperLinearW a ν α β α₀ ξ) from
    funext (paperLinearSol_def a ν α β p_star α₀ ξ)]
  exact (continuous_const.add (continuous_const.mul (continuous_paperLinearW a ν α β α₀))).div_const
    _

/-- Counterexample for Section 4.2 (`\eqref{e30}`, `main.tex`, line 600): for linear thermal
coefficients `L^*(y) = 1 + \beta y` and `N^*(y) = 1 + \alpha y` with `\alpha = 1, \beta = 2`,
replacing `N^*(u_2)/L^*(u_2)` by the constant `(1 + \alpha)/(1 + \beta) = 2/3` does not match
`tirskiiE`: along the printed profile `u_{\mathrm{paper}}` (`\eqref{e32}`), `0 < u_{\mathrm{paper}}
< 1` on `[1, 2)`, so `(1 + u_{\mathrm{paper}})/(1 + 2 u_{\mathrm{paper}}) > 2/3` and `tirskiiE` is
strictly smaller than `\eqref{e30}`. -/
theorem not_paper_e30_eq_tirskiiE :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α : ℝ := 1
    let β : ℝ := 2
    let p_star : ℝ := 1
    let α₀ : ℝ := 1
    let ξ : ℝ := 2
    let L_star : ℝ → ℝ := fun y ↦ 1 + β * y
    let N_star : ℝ → ℝ := fun y ↦ 1 + α * y
    let u_paper : ℝ → ℝ := paperLinearSol a ν α β p_star α₀ ξ
    (∀ s ∈ Icc α₀ ξ, 0 < u_paper s ∧ u_paper s ≤ 1) ∧
      tirskiiE L_star N_star a α₀ ξ u_paper <
        Real.exp (-((1 + α) / (a * (1 + β))) * (ξ ^ 2 - α₀ ^ 2)) := by
  intro a ν α β p_star α₀ ξ L_star N_star u_paper
  let K : ℝ := α₀ ^ ν * p_star / (2 * (1 + β)) *
    Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
    Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1)))
  have hK_pos : 0 < K := by
    dsimp [K, a, ν, α, β, p_star, α₀]
    refine mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.sqrt_pos.mpr ?_)
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _))
  have hw_mono : ∀ s ∈ Icc α₀ ξ, 0 ≤ paperLinearW a ν α β α₀ s ∧
      paperLinearW a ν α β α₀ s ≤ paperLinearW a ν α β α₀ ξ := fun s hs ↦ by
    rw [paperLinearW_def, paperLinearW_def]
    dsimp only [a, α, β, α₀, ξ] at hs ⊢
    have h1 : (1 : ℝ) ^ 2 * (1 + 1) / (1 * (1 + 2 * 2)) ≤ s ^ 2 * (1 + 1) / (1 * (1 + 2 * 2)) := by
      have hsq : (1 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith [hs.1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by norm_num)) (by norm_num)
    have h2 : s ^ 2 * (1 + 1) / (1 * (1 + 2 * 2)) ≤ (2 : ℝ) ^ 2 * (1 + 1) / (1 * (1 + 2 * 2)) := by
      have hsq : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : s ^ 2 ≤ 2 ^ 2) (by norm_num)) (by norm_num)
    exact ⟨sub_nonneg.mpr (TauCeti.lowerIncompleteGamma_monotone _ h1),
      sub_le_sub_right (TauCeti.lowerIncompleteGamma_monotone _ h2) _⟩
  have hw_lt : ∀ s ∈ Ico α₀ ξ, paperLinearW a ν α β α₀ s < paperLinearW a ν α β α₀ ξ :=
    fun s hs ↦ by
      rw [paperLinearW_def, paperLinearW_def]
      dsimp only [a, ν, α, β, α₀, ξ] at hs ⊢
      refine sub_lt_sub_right (TauCeti.strictMonoOn_lowerIncompleteGamma (by norm_num) ?_ ?_ ?_) _
      · exact div_nonneg (mul_nonneg (sq_nonneg s) (by norm_num)) (by norm_num)
      · norm_num
      · have hsq : s ^ 2 < 4 := by nlinarith [hs.1, hs.2]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by norm_num))
          (by norm_num)
  have hden_pos : 0 < 1 + K * paperLinearW a ν α β α₀ ξ := by
    have hw_ξ := (hw_mono ξ (right_mem_Icc.mpr (by dsimp [α₀, ξ]; norm_num))).1
    nlinarith
  have hu_eq : ∀ s, u_paper s = (1 + K * paperLinearW a ν α β α₀ s) /
      (1 + K * paperLinearW a ν α β α₀ ξ) := fun s ↦
    paperLinearSol_def a ν α β p_star α₀ ξ s
  have hu_bounds : ∀ s ∈ Icc α₀ ξ, 0 < u_paper s ∧ u_paper s ≤ 1 := fun s hs ↦ by
    rw [hu_eq]
    have hws := hw_mono s hs
    exact ⟨div_pos (by nlinarith) hden_pos, (div_le_one hden_pos).mpr (by nlinarith)⟩
  have hu_lt_one : ∀ s ∈ Ico α₀ ξ, u_paper s < 1 := fun s hs ↦ by
    rw [hu_eq, div_lt_one hden_pos]
    nlinarith [hw_lt s hs]
  have hu_cont : Continuous u_paper := continuous_paperLinearSol a ν α β p_star α₀ ξ
  refine ⟨hu_bounds, ?_⟩
  rw [tirskiiE_def, Real.exp_lt_exp]
  have hcont_int : ContinuousOn (fun s ↦ s * (N_star (u_paper s) / L_star (u_paper s)))
      (Icc α₀ ξ) := by
    refine continuousOn_id.mul
      ((continuous_const.add (continuous_const.mul hu_cont)).continuousOn.div
        (continuous_const.add (continuous_const.mul hu_cont)).continuousOn fun s hs ↦ ?_)
    have hb := (hu_bounds s hs).1
    dsimp [L_star, β]
    linarith
  have hlo_int : IntervalIntegrable (fun s : ℝ ↦ s * (2 / 3 : ℝ)) volume α₀ ξ :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc (by dsimp [α₀, ξ]; norm_num)
  have hmid : (3 / 2 : ℝ) ∈ Ioo α₀ ξ := by dsimp [α₀, ξ]; constructor <;> norm_num
  have hstrict_int : ∫ s in α₀..ξ, s * (2 / 3 : ℝ) <
      ∫ s in α₀..ξ, s * (N_star (u_paper s) / L_star (u_paper s)) := by
    have hsub_pos : 0 < ∫ s in α₀..ξ,
        (s * (N_star (u_paper s) / L_star (u_paper s)) - s * (2 / 3 : ℝ)) := by
      have hdiff_cont : ContinuousOn
          (fun s ↦ s * (N_star (u_paper s) / L_star (u_paper s)) - s * (2 / 3 : ℝ))
          (Icc α₀ ξ) := hcont_int.sub (continuousOn_id.mul continuousOn_const)
      refine intervalIntegral.integral_pos (by dsimp [α₀, ξ]; norm_num) hdiff_cont (fun s hs ↦ ?_)
        ⟨3 / 2, Ioo_subset_Icc_self hmid, ?_⟩
      · have hs_cc : s ∈ Icc α₀ ξ := Ioc_subset_Icc_self hs
        have hub := hu_bounds s hs_cc
        have hL_pos : 0 < 1 + 2 * u_paper s := by linarith [hub.1]
        have hrat : (2 / 3 : ℝ) ≤ N_star (u_paper s) / L_star (u_paper s) := by
          dsimp [N_star, L_star, α, β]
          rw [le_div_iff₀ hL_pos]
          linarith [hub.2]
        have hs0 : 0 ≤ s := by dsimp [α₀] at hs_cc; linarith [hs_cc.1]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hrat hs0)
      · have hlt_mid := hu_lt_one (3 / 2) (Ioo_subset_Ico_self hmid)
        have hpos_mid := (hu_bounds (3 / 2) (Ioo_subset_Icc_self hmid)).1
        have hL_pos : 0 < 1 + 2 * u_paper (3 / 2) := by linarith
        have hrat : (2 / 3 : ℝ) < N_star (u_paper (3 / 2)) / L_star (u_paper (3 / 2)) := by
          dsimp [N_star, L_star, α, β]
          rw [lt_div_iff₀ hL_pos]
          linarith
        exact sub_pos.mpr (mul_lt_mul_of_pos_left hrat (by norm_num))
    rwa [intervalIntegral.integral_sub
      (hcont_int.intervalIntegrable_of_Icc (by dsimp [α₀, ξ]; norm_num)) hlo_int,
      sub_pos] at hsub_pos
  have hval : ∫ s in α₀..ξ, s * (2 / 3 : ℝ) = 1 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    dsimp [α₀, ξ]
    norm_num
  rw [hval] at hstrict_int
  dsimp [a, α, β, α₀, ξ]
  linarith

private lemma paperLinear_deriv_at_one :
    let K : ℝ := (1 : ℝ) ^ (1 / 2 : ℝ) * 1 / (2 * (1 + 2)) *
      Real.exp ((1 : ℝ) ^ 2 * (1 + 1) / (1 * (1 + 2 * 2))) *
      Real.sqrt ((1 + 1 : ℝ) ^ (1 / 2 - 1 : ℝ) / (1 * (1 + 2 * 2 : ℝ) ^ (1 / 2 - 1 : ℝ)))
    let den : ℝ := 1 + K * paperLinearW 1 (1 / 2) 1 2 1 2
    HasDerivAt (paperLinearSol 1 (1 / 2) 1 2 1 1 2) ((1 / 3 : ℝ) / den) 1 := by
  intro K den
  let c : ℝ := (1 + 1 : ℝ) / (1 * (1 + 2 * 2))
  have hc : c = 2 / 5 := by dsimp [c]; norm_num
  have hshape : (0 : ℝ) < (1 - 1 / 2) / 2 := by norm_num
  have hx_pos : (0 : ℝ) < 1 ^ 2 * (1 + 1) / (1 * (1 + 2 * 2)) := by norm_num
  have houter := TauCeti.hasDerivAt_lowerIncompleteGamma hshape hx_pos
  have hinner : HasDerivAt (fun η : ℝ ↦ η ^ 2 * (1 + 1 : ℝ) / (1 * (1 + 2 * 2)))
      (2 * 1 * (1 + 1) / (1 * (1 + 2 * 2))) 1 := by
    have hp := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 + 1 : ℝ)).div_const (1 * (1 + 2 * 2 : ℝ))
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hp
  have hcomp := (houter.comp (1 : ℝ) hinner).sub_const
    (TauCeti.lowerIncompleteGamma ((1 - 1 / 2 : ℝ) / 2)
      ((1 : ℝ) ^ 2 * (1 + 1) / (1 * (1 + 2 * 2))))
  have hgamma_deriv : HasDerivAt (paperLinearW 1 (1 / 2) 1 2 1)
      ((c : ℝ) ^ ((1 - 1 / 2 : ℝ) / 2 - 1) * Real.exp (-c) * (2 * c)) 1 := by
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun η ↦
      (paperLinearW_def 1 (1 / 2) 1 2 1 η).symm)).congr_deriv ?_
    dsimp [c]; simp only [one_pow, one_mul, mul_one]; ring
  have hc_pos : 0 < c := by rw [hc]; norm_num
  have hsqrt_c : Real.sqrt ((1 + 1 : ℝ) ^ ((1 / 2 : ℝ) - 1) /
      (1 * (1 + 2 * 2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) = c ^ (-(1 / 4 : ℝ)) := by
    rw [one_mul, ← Real.div_rpow (by norm_num) (by norm_num),
      show (1 + 1 : ℝ) / (1 + 2 * 2) = c by rw [hc]; norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hc_pos.le]
    congr 1; norm_num
  have hexp_can : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc_can : c ^ (-(1 / 4 : ℝ)) * c ^ ((1 - 1 / 2 : ℝ) / 2 - 1) * c = 1 := by
    nth_rw 3 [← Real.rpow_one c]
    rw [← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos,
      show -(1 / 4 : ℝ) + ((1 - 1 / 2) / 2 - 1) + 1 = 0 by norm_num, Real.rpow_zero]
  have hlhs_num : K * ((c : ℝ) ^ ((1 - 1 / 2 : ℝ) / 2 - 1) * Real.exp (-c) * (2 * c)) = 1 / 3 := by
    dsimp [K]
    rw [Real.one_rpow, hsqrt_c,
      show (1 : ℝ) ^ 2 * (1 + 1) / (1 * (1 + 2 * 2)) = c by rw [hc]; norm_num]
    calc
      1 * 1 / (2 * (1 + 2)) * Real.exp c * c ^ (-(1 / 4 : ℝ)) *
          (c ^ ((1 - 1 / 2 : ℝ) / 2 - 1) * Real.exp (-c) * (2 * c))
          = (1 / 3 : ℝ) * (Real.exp c * Real.exp (-c)) *
              (c ^ (-(1 / 4 : ℝ)) * c ^ ((1 - 1 / 2 : ℝ) / 2 - 1) * c) := by ring
      _ = 1 / 3 := by rw [hexp_can, hc_can]; ring
  have hcongr : (fun η ↦ (1 + K * paperLinearW 1 (1 / 2) 1 2 1 η) / den) =
      paperLinearSol 1 (1 / 2) 1 2 1 1 2 := by
    ext η; exact (paperLinearSol_def 1 (1 / 2) 1 2 1 1 2 η).symm
  rw [← hcongr, ← hlhs_num]
  exact ((hgamma_deriv.const_mul K).const_add 1).div_const den

/-- Counterexample for Section 4.2 (`\eqref{e32}`, `main.tex`, line 610): the closed-form function
`u_{\mathrm{paper}}` in `\eqref{e32}` fails the convective Tirskii integral equation on `[1, 2]`
(both the repaired integral equation and the printed `\eqref{e10}`, which coincide at `\alpha_0 =
1`). -/
theorem not_paper_e32_solves_integral :
    let a : ℝ := 1
    let ν : ℝ := 1 / 2
    let α : ℝ := 1
    let β : ℝ := 2
    let p_star : ℝ := 1
    let α₀ : ℝ := 1
    let ξ : ℝ := 2
    let L_star : ℝ → ℝ := fun y ↦ 1 + β * y
    let N_star : ℝ → ℝ := fun y ↦ 1 + α * y
    let u_paper : ℝ → ℝ := paperLinearSol a ν α β p_star α₀ ξ
    ¬ (∀ η ∈ Icc α₀ ξ,
      u_paper η = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u_paper) /
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u_paper)) := by
  intro a ν α β p_star α₀ ξ L_star N_star u_paper hint
  let L_clamp : ℝ → ℝ := fun y ↦ 1 + β * min (max y 0) 1
  let N_clamp : ℝ → ℝ := fun y ↦ 1 + α * min (max y 0) 1
  have hcoeff : IsCoeffBoundedLipschitz L_clamp N_clamp 1 (1 + β) β 1 (1 + α) α :=
    isCoeffBoundedLipschitz_clampedLinear (by dsimp [α]; norm_num) (by dsimp [β]; norm_num)
  have hu_rng := (not_paper_e30_eq_tirskiiE).1
  have hclamp_eq : ∀ s ∈ Icc α₀ ξ,
      L_clamp (u_paper s) = L_star (u_paper s) ∧ N_clamp (u_paper s) = N_star (u_paper s) :=
    fun s hs ↦ by
      have hb := hu_rng s hs
      have hm : min (max (u_paper s) 0) 1 = u_paper s := by
        rw [max_eq_left hb.1.le, min_eq_left hb.2]
      exact ⟨by dsimp [L_clamp, L_star]; rw [hm], by dsimp [N_clamp, N_star]; rw [hm]⟩
  have hphi_clamp : ∀ η ∈ Icc α₀ ξ,
      tirskiiPhi L_clamp N_clamp a ν α₀ η u_paper =
        tirskiiPhi L_star N_star a ν α₀ η u_paper := fun η hη ↦ by
    rw [tirskiiPhi_def, tirskiiPhi_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hη.1] at hs
    have hs_cc : s ∈ Icc α₀ ξ := ⟨hs.1, hs.2.trans hη.2⟩
    have hE_eq : tirskiiE L_clamp N_clamp a α₀ s u_paper =
        tirskiiE L_star N_star a α₀ s u_paper := by
      rw [tirskiiE_def, tirskiiE_def]
      congr 2
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hs.1] at ht
      have ht_cc : t ∈ Icc α₀ ξ := ⟨ht.1, ht.2.trans hs_cc.2⟩
      rw [(hclamp_eq t ht_cc).1, (hclamp_eq t ht_cc).2]
    rw [hE_eq, (hclamp_eq s hs_cc).1]
  have hint_clamp : ∀ s ∈ Icc α₀ ξ,
      u_paper s = (1 + p_star * tirskiiPhi L_clamp N_clamp a ν α₀ s u_paper) /
        (1 + p_star * tirskiiPhi L_clamp N_clamp a ν α₀ ξ u_paper) := fun s hs ↦ by
    rw [hphi_clamp s hs, hphi_clamp ξ (right_mem_Icc.mpr (by dsimp [α₀, ξ]; norm_num))]
    exact hint s hs
  have hu_cont : Continuous u_paper := continuous_paperLinearSol a ν α β p_star α₀ ξ
  have hderiv_int := hasDerivWithinAt_convective_integralSol hcoeff
    (by dsimp [α₀]; norm_num) (by dsimp [p_star]; norm_num) hu_cont.continuousOn hint_clamp
    (left_mem_Icc.mpr (by dsimp [α₀, ξ]; norm_num))
  let pref : ℝ := α₀ ^ ν * p_star / (2 * (1 + β)) *
    Real.exp (α₀ ^ 2 * (1 + α) / (a * (1 + 2 * β))) *
    Real.sqrt ((1 + α) ^ (ν - 1) / (a * (1 + 2 * β) ^ (ν - 1)))
  let den_paper : ℝ := 1 + pref * paperLinearW a ν α β α₀ ξ
  have hup_deriv : HasDerivWithinAt u_paper ((1 / 3 : ℝ) / den_paper) (Icc α₀ ξ) α₀ := by
    simpa only [u_paper, pref, den_paper] using paperLinear_deriv_at_one.hasDerivWithinAt
  have hudiff := uniqueDiffOn_Icc (by dsimp [α₀, ξ]; norm_num : α₀ < ξ) α₀
    (left_mem_Icc.mpr (by dsimp [α₀, ξ]; norm_num))
  have hderiv_eq : (1 / 3 : ℝ) / den_paper =
      α₀ ^ ν * p_star * tirskiiE L_clamp N_clamp a α₀ α₀ u_paper /
        ((1 + p_star * tirskiiPhi L_clamp N_clamp a ν α₀ ξ u_paper) *
          α₀ ^ ν * L_clamp (u_paper α₀)) :=
    (hup_deriv.derivWithin hudiff).symm.trans (hderiv_int.derivWithin hudiff)
  have hu1_paper : u_paper α₀ = 1 / den_paper := by
    dsimp only [u_paper, pref, den_paper]
    rw [paperLinearSol_def]
    have hw0 : paperLinearW a ν α β α₀ α₀ = 0 := by rw [paperLinearW_def]; ring
    rw [hw0, mul_zero, add_zero]
  have hu1_int : u_paper α₀ = 1 / (1 + p_star * tirskiiPhi L_clamp N_clamp a ν α₀ ξ u_paper) := by
    have h1 := hint_clamp α₀ (left_mem_Icc.mpr (by dsimp [α₀, ξ]; norm_num))
    rwa [tirskiiPhi_self, mul_zero, add_zero] at h1
  have hu1_pos : 0 < u_paper α₀ := (hu_rng α₀ (left_mem_Icc.mpr (by norm_num))).1
  have hu1_lt_one : u_paper α₀ < 1 := by
    rw [hu1_paper, div_lt_one]
    · have hw2_pos : 0 < paperLinearW a ν α β α₀ ξ := by
        rw [paperLinearW_def]; dsimp [a, ν, α, β, α₀, ξ]
        exact sub_pos.mpr
          (TauCeti.strictMonoOn_lowerIncompleteGamma (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      have hpref_pos : 0 < pref := by
        dsimp [pref, a, ν, α, β, p_star, α₀]
        refine mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.sqrt_pos.mpr ?_)
        exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (mul_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _))
      dsimp [den_paper]; nlinarith
    · by_contra! hle
      have : u_paper α₀ ≤ 0 := by
        rw [hu1_paper]; exact div_nonpos_of_nonneg_of_nonpos zero_le_one hle
      linarith
  rw [tirskiiE_self, (hclamp_eq α₀ (left_mem_Icc.mpr (by dsimp [α₀, ξ]; norm_num))).1]
    at hderiv_eq
  have hlhs_u1 : (1 / 3 : ℝ) / den_paper = u_paper α₀ / 3 := by rw [hu1_paper]; ring
  have hrhs_u1 : α₀ ^ ν * p_star * 1 /
      ((1 + p_star * tirskiiPhi L_clamp N_clamp a ν α₀ ξ u_paper) * α₀ ^ ν *
        L_star (u_paper α₀)) = u_paper α₀ / (1 + 2 * u_paper α₀) := by
    dsimp [α₀, ν, p_star, L_star, β]
    rw [Real.one_rpow]
    have hd : 1 + 1 * tirskiiPhi L_clamp N_clamp a (1 / 2) 1 ξ u_paper ≠ 0 := by
      intro hz
      rw [show p_star = 1 from rfl, show α₀ = 1 from rfl, hz, div_zero] at hu1_int
      linarith
    have hL_ne : 1 + 2 * u_paper 1 ≠ 0 := by have hp : 0 < u_paper 1 := hu1_pos; linarith
    rw [show u_paper 1 = 1 / (1 + 1 * tirskiiPhi L_clamp N_clamp a (1 / 2) 1 ξ u_paper) from
      hu1_int]
    field_simp [hd, hL_ne]
  rw [hlhs_u1, hrhs_u1] at hderiv_eq
  have hL_pos : 0 < 1 + 2 * u_paper α₀ := by linarith
  rw [div_eq_div_iff (by norm_num) hL_pos.ne'] at hderiv_eq
  nlinarith

end LinearCoeffCounterexamples

end Papers.arxiv_2207_09104

end
