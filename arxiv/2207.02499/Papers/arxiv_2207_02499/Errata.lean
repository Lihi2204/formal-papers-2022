module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2207_02499.Defs
public import Papers.arxiv_2207_02499.EllipticSolutions
public import Papers.arxiv_2207_02499.SolitonAndRational
public import Papers.arxiv_2207_02499.SymmetriesAndLax
public import Papers.arxiv_2207_02499.TravellingWaveODE
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Counterexamples for Locally Repairable Source Discrepancies in `arXiv:2207.02499v1`

Under standard Lean axioms only, proves concrete counterexamples to the locally repairable formula
and sketch discrepancies in `YON_fluids_arXiv.tex` (`arXiv:2207.02499v1`), complementing the
repaired theorems in the main formalization modules.

## Source correspondence (`YON_fluids_arXiv.tex`, `arXiv:2207.02499v1`)

- `:175`: `erratum_line175_scaling_old_time_fails`.
- `:408, :423`: `erratum_line408_mu0_typo_fails`, `erratum_line423_c3_typo_fails`.
- `:505`: `erratum_line505_sn_const_term_real_omega`.
- `:533, :554, :574`: `erratum_line533_cn_phase_typo_fails`, `erratum_line554_cn_boundary_fails`,
  `erratum_line574_ellipticK_mismatch`.
- `:602, :627-668`: `erratum_line602_dn_ode_fails`, `erratum_line627_dn_pde_fails`,
  `erratum_line651_dn_period_mismatch`, `erratum_line651_dn_phase_nonperiodic`,
  `erratum_line657_661_668_dn_amplitude_mismatch`.
- `:706, :714, :720`: `erratum_line706_soliton_boundary_fails`,
  `erratum_line720_soliton_bg_mismatch`.
- `:769, :785, :814, :829`: `erratum_line769_missing_s_sq`,
  `erratum_line785_rational1_cusp_fails`, `erratum_line814_rational1Newell_cusp_fails`,
  `erratum_line829_rational2_omega_c_sq_fails`.
- `:1043`: `erratum_line1043_euler_term_nonzero`.
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology TauCeti.Real

/-! ### Private cusp-slope contradiction helper -/

private lemma not_differentiableAt_of_right_left_limits {f : ℝ → ℂ} {L₁ L₂ : ℂ}
    (hR : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0) (𝓝 L₁))
    (hL : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0) (𝓝 L₂)) (hne : L₁ ≠ L₂) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro hd
  have hs := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hsR : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0) (𝓝 (deriv f 0)) := by
    refine (hs.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope, vsub_eq_sub, sub_zero]
  have hsL : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0) (𝓝 (deriv f 0)) := by
    refine (hs.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope, vsub_eq_sub, sub_zero]
  exact hne ((tendsto_nhds_unique hR hsR).trans (tendsto_nhds_unique hL hsL).symm)

/-! ### Section 1 scaling transformation (`:175`) -/

/-- Literal scaling formula with old time `t = ε² t̄` in the exponential phase
`S̄(x, t) = ε exp(i (ε² - 1) β² (ε² t) / (4 α²)) S(ε x, ε² t)`. -/
noncomputable def yonScaleSLiteralOldTime (α β ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (ε : ℂ) * Complex.exp (Complex.I * (((ε ^ 2 - 1) * β ^ 2 * (ε ^ 2 * t) / (4 * α ^ 2) : ℝ) :
    ℂ)) * S (ε * x) (ε ^ 2 * t)

/-- At `α = 1`, `β = 1`, `ε = 2` applied to the constant YON solution `(1, 2)`, using old time
`t = ε² t̄` in the exponential phase fails `IsYONSolveAt`, whereas `yonScaleS` succeeds. -/
theorem erratum_line175_scaling_old_time_fails :
    IsYONSolve 1 1 (fun _ _ ↦ (1 : ℂ)) (fun _ _ ↦ (2 : ℝ)) ∧
      IsYONSolve 1 1 (yonScaleS 1 1 2 (fun _ _ ↦ 1)) (yonScaleL 1 1 2 (fun _ _ ↦ 2)) ∧
      ¬ IsYONSolveAt 1 1 (yonScaleSLiteralOldTime 1 1 2 (fun _ _ ↦ 1))
        (yonScaleL 1 1 2 (fun _ _ ↦ 2)) 0 0 := by
  have hconst : IsYONSolve 1 1 (fun _ _ ↦ (1 : ℂ)) (fun _ _ ↦ (2 : ℝ)) :=
    isYONSolve_const_of_dispersion (by norm_num)
  refine ⟨hconst, hconst.yonScale one_ne_zero two_ne_zero, fun hbad ↦ ?_⟩
  have hdt : HasDerivAt (fun τ ↦ yonScaleSLiteralOldTime 1 1 2 (fun _ _ ↦ 1) 0 τ)
      (6 * Complex.I) 0 := by
    have harg : HasDerivAt (fun τ : ℝ ↦ (3 : ℝ) * τ) 3 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)
    refine (((harg.ofReal_comp.const_mul Complex.I).cexp.const_mul (2 : ℂ)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_))
      |>.congr_deriv (by simp; ring))
    dsimp only [yonScaleSLiteralOldTime]
    rw [mul_one, show ((2 : ℝ) ^ 2 - 1) * 1 ^ 2 * (2 ^ 2 * τ) / (4 * 1 ^ 2) = 3 * τ by ring]
    norm_cast
  have heq := (isYONSolveAt_iff.mp hbad).2.2.2.2.2.1
  rw [yonEq1_apply, dt_eq_of_hasDerivAt hdt, dxx_apply] at heq
  have hS_const : ∀ ξ : ℝ, yonScaleSLiteralOldTime 1 1 2 (fun _ _ ↦ (1 : ℂ)) ξ 0 = 2 := fun ξ ↦ by
    simp [yonScaleSLiteralOldTime]
  have hdxS_const : (fun ξ ↦ dx (yonScaleSLiteralOldTime 1 1 2 (fun _ _ ↦ (1 : ℂ))) ξ 0) =
      fun _ ↦ (0 : ℂ) := funext fun ξ ↦ by
    rw [dx_apply, show (fun u ↦ yonScaleSLiteralOldTime 1 1 2 (fun _ _ ↦ (1 : ℂ)) u 0) =
      fun _ ↦ (2 : ℂ) from funext hS_const, deriv_const']
  have hL_const : (fun ξ ↦ yonScaleL 1 1 2 (fun _ _ ↦ (2 : ℝ)) ξ 0) = fun _ ↦ (7 / 2 : ℝ) :=
    funext fun ξ ↦ by simp [yonScaleL_apply]; norm_num
  rw [hdxS_const, deriv_const', dx_apply, hL_const, deriv_const', congrFun hL_const 0,
    hS_const 0, show ‖(2 : ℂ)‖ = 2 by norm_num] at heq
  have hre := congrArg Complex.re heq
  norm_num [Complex.I_sq] at hre

/-! ### Section 2 ODE parameter typos (`:408`, `:423`) -/

/-- Literal printed formula for `μ₀` from `YON_fluids_arXiv.tex:408` (`2 α V² (μ₂ + 6 ω)`). -/
noncomputable def yonMu0Printed (α β V ω c μ₁ μ₂ : ℝ) : ℝ :=
  -(V / (2 * α ^ 3)) * c ^ 3 + (4 * α ^ 2 * ω - 8 * α ^ 2 * V ^ 2 - β ^ 2) / (4 * α ^ 4) *
      c ^ 2 +
    (α ^ 2 * μ₁ + 2 * α * V ^ 2 * (μ₂ + 6 * ω) - α ^ 2 * V ^ 3 - 3 * β ^ 2 * V) /
      (2 * α ^ 3) * c +
    1 / 4 * (2 * μ₁ * V + V ^ 2 * (4 * ω - β ^ 2 / α ^ 2) -
      (β ^ 2 - α ^ 2 * (μ₂ + 4 * ω)) ^ 2 / α ^ 4)

/-- Literal printed formula for `c₃` from `YON_fluids_arXiv.tex:423` (`V³ [-...]`). -/
noncomputable def yonC3Printed (α V c μ₁ μ₂ : ℝ) : ℝ :=
  V ^ 3 * (-2 * α ^ 3 * μ₁ + 2 * α ^ 2 * μ₂ * (c + α * V) - (c + α * V) ^ 3) / (32 * α ^ 4)

/-- The printed `μ₀` (`:408`) differs from repaired `yonMu0` and breaks `four_sq_mul_sQuad_eq`. -/
theorem erratum_line408_mu0_typo_fails :
    yonMu0Printed 1 0 2 0 1 0 1 ≠ yonMu0 1 0 2 0 1 0 1 ∧
      let u : ℝ := (1 ^ 2 - yonU0 1 0 2 (yonC1 0 1 1)) / (2 / (2 * 1))
      4 * (1 : ℝ) ^ 2 * yonQuad11 1 0 2 0 (yonC1 0 1 1) (yonC2 1 0 2 0 1 1) (yonC3 1 2 1 0 1) 1 ≠
        (2 / (2 * 1)) ^ 2 * (-u ^ 4 + 1 * u ^ 2 + 0 * u + yonMu0Printed 1 0 2 0 1 0 1) := by
  have heq := four_sq_mul_sQuad_eq (α := 1) (β := 0) (V := 2) (ω := 0) (c := 1) (μ₁ := 0)
    (μ₂ := 1) (s := 1) (u := (1 ^ 2 - yonU0 1 0 2 (yonC1 0 1 1)) / (2 / (2 * 1)))
    one_ne_zero two_ne_zero one_ne_zero (by ring)
  simp only [yonMu0Printed, yonMu0_apply, yonQuad11_apply, yonC1_apply, yonC2_apply, yonC3_apply,
    yonU0_apply] at heq ⊢
  constructor <;> norm_num at heq ⊢

/-- The printed `c₃` (`:423`) differs from repaired `yonC3` and breaks `four_sq_mul_sQuad_eq`. -/
theorem erratum_line423_c3_typo_fails :
    yonC3Printed 1 2 1 0 1 ≠ yonC3 1 2 1 0 1 ∧
      let u : ℝ := (1 ^ 2 - yonU0 1 0 2 (yonC1 0 1 1)) / (2 / (2 * 1))
      4 * (1 : ℝ) ^ 2 * yonQuad11 1 0 2 0 (yonC1 0 1 1) (yonC2 1 0 2 0 1 1)
          (yonC3Printed 1 2 1 0 1) 1 ≠
        (2 / (2 * 1)) ^ 2 * (-u ^ 4 + 1 * u ^ 2 + 0 * u + yonMu0 1 0 2 0 1 0 1) := by
  have heq := four_sq_mul_sQuad_eq (α := 1) (β := 0) (V := 2) (ω := 0) (c := 1) (μ₁ := 0)
    (μ₂ := 1) (s := 1) (u := (1 ^ 2 - yonU0 1 0 2 (yonC1 0 1 1)) / (2 / (2 * 1)))
    one_ne_zero two_ne_zero one_ne_zero (by ring)
  simp only [yonC3Printed, yonC3_apply, yonQuad11_apply, yonC1_apply, yonC2_apply, yonU0_apply,
    yonMu0_apply] at heq ⊢
  constructor <;> norm_num at heq ⊢

/-! ### Section 2.1 `sn` constant-term remark (`:505`) -/

/-- Constant coefficient of the degree-4 polynomial in `sn(a(z - z₀), m)` from Section 2.1. -/
noncomputable def snPolyConstCoeff (α β V ω c μ₂ a γ₀ γ₁ : ℝ) : ℝ :=
  a ^ 2 * γ₁ ^ 2 + γ₀ ^ 4 - γ₀ ^ 2 * μ₂ - yonMu0 α β V ω c 0 μ₂

/-- Setting the `sn`-polynomial constant term to zero can admit real `ω` (here `ω = 1 / 2` for
`α = 1, β = 0, V = 2, c = 0, μ₂ = 0, γ₀ = 0, γ₁ = 1, a = 1`), contradicting `:505`. -/
theorem erratum_line505_sn_const_term_real_omega :
    snPolyConstCoeff 1 0 2 (1 / 2) 0 0 1 0 1 = 0 := by
  simp only [snPolyConstCoeff, yonMu0_apply]; norm_num

/-! ### Section 2.2 `cn` typos (`:533`, `:574`) -/

/-- Literal printed `cn` short-wave field (`:533`) placing `- ω t` inside `φ(z - ω t)`. -/
noncomputable def ellipticCnSFieldPrintedPhase (σ α β V a b z₀ m φ₀ x t : ℝ) : ℂ :=
  ((ellipticCnS α V a b z₀ m (x - V * t) : ℝ) : ℂ) * Complex.exp (Complex.I *
    (((ellipticCnPhi σ α V a b z₀ m φ₀ ((x - V * t) -
      ellipticCnOmega σ α β V a b m * t) : ℝ) : ℂ)))

/-- Evaluating `φ` at `z - ω t` instead of `φ(z) - ω t` (`:533`) fails `IsYONSolveAt` on the
Figure 1 parameters (`σ = 1, α = 1, β = 2, V = 6/5, a = 13/10, b = 5, z₀ = 0, m = 1/2`). -/
theorem erratum_line533_cn_phase_typo_fails :
    ¬ IsYONSolveAt 1 2 (ellipticCnSFieldPrintedPhase 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0)
      (ellipticCnL 1 2 (6 / 5) (13 / 10) 0 (1 / 2)) 0 0 := by
  intro hbad
  have hok : IsYONSolveAt 1 2 (ellipticCnSField 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0)
      (ellipticCnL 1 2 (6 / 5) (13 / 10) 0 (1 / 2)) 0 0 :=
    isYONSolve_iff.mp (fig1_ellipticCn_isYONSolve (σ := 1) (φ₀ := 0) (one_pow 2)) 0 0
  set ω := ellipticCnOmega 1 1 2 (6 / 5) (13 / 10) 5 (1 / 2)
  set φ₀' := ellipticCnPhiDeriv 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0
  set s₀ := ellipticCnS 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0
  have hs_d : HasDerivAt (ellipticCnS 1 (6 / 5) (13 / 10) 5 0 (1 / 2)) 0 0 := by
    have hq_pos : 0 < (6 / 5 : ℝ) * (5 + 2 * (1 / 2) * 1 * (13 / 10) *
        jacobiCnExt (1 / 2) ((13 / 10) * (0 - 0))) / 1 ^ 2 := by
      rw [sub_zero, mul_zero, jacobiCnExt_zero]; norm_num
    have hcn_d : HasDerivAt (fun ζ ↦ jacobiCnExt (1 / 2) ((13 / 10) * (ζ - 0))) 0 0 := by
      have hlin : HasDerivAt (fun ζ : ℝ ↦ (13 / 10 : ℝ) * (ζ - 0)) (13 / 10) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).sub_const 0).const_mul (13 / 10 : ℝ)
      refine ((hasDerivAt_jacobiCnExt (1 / 2) ((13 / 10) * (0 - 0))).comp 0 hlin
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [jacobiSnExt_zero]
    have hrad_d : HasDerivAt (fun ζ ↦ (6 / 5 : ℝ) * (5 + 2 * (1 / 2) * 1 * (13 / 10) *
        jacobiCnExt (1 / 2) ((13 / 10) * (ζ - 0))) / 1 ^ 2) 0 0 :=
      ((((hcn_d.const_mul (2 * (1 / 2) * 1 * (13 / 10))).const_add 5).const_mul
        (6 / 5 : ℝ)).div_const (1 ^ 2 : ℝ)).congr_deriv (by ring)
    exact ((hrad_d.sqrt hq_pos.ne').const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (ellipticCnS_apply ..))).congr_deriv (by ring)
  have hphi_d : HasDerivAt (ellipticCnPhi 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0) φ₀' 0 :=
    hasDerivAt_ellipticCnPhi (V := 6 / 5) (z₀ := 0) one_ne_zero (by norm_num) (by norm_num)
      (by norm_num) 0
  have hphi_0 : ellipticCnPhi 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 0 = 0 := by
    simp [ellipticCnPhi_apply]
  have hphi_d0 :
      HasDerivAt (ellipticCnPhi 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0) φ₀' (0 - 6 / 5 * 0) := by
    simpa using hphi_d
  have hs_d0 : HasDerivAt (ellipticCnS 1 (6 / 5) (13 / 10) 5 0 (1 / 2)) 0 (0 - 6 / 5 * 0) :=
    by simpa using hs_d
  have hs_t : HasDerivAt (fun τ ↦ ellipticCnS 1 (6 / 5) (13 / 10) 5 0 (1 / 2) (0 - 6 / 5 * τ))
      0 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 0 - 6 / 5 * τ) (-(6 / 5)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (6 / 5 : ℝ)).const_sub 0
    exact ((hs_d0.comp 0 hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdt_ok : HasDerivAt
      (fun τ ↦ ellipticCnSField 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 0 τ)
      ((s₀ : ℂ) * (Complex.I * ((-((6 / 5) * φ₀') - ω : ℝ) : ℂ))) 0 := by
    have harg : HasDerivAt
        (fun τ ↦ ellipticCnPhi 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 (0 - 6 / 5 * τ) - ω * τ)
        (-((6 / 5) * φ₀') - ω) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 0 - 6 / 5 * τ) (-(6 / 5)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (6 / 5 : ℝ)).const_sub 0
      exact (((hphi_d0.comp 0 hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).sub
        (by simpa using (hasDerivAt_id 0).const_mul ω)).congr_deriv (by ring)
    have hexp := (harg.ofReal_comp.const_mul Complex.I).cexp
    refine ((hs_t.ofReal_comp.mul hexp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_))
      |>.congr_deriv ?_
    · simp only [Pi.mul_apply, ellipticCnSField_apply]; rfl
    · rw [show (0 : ℝ) - 6 / 5 * 0 = 0 by ring, hphi_0]
      simp only [mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one,
        zero_add]; rfl
  have hdt_bad : HasDerivAt
      (fun τ ↦ ellipticCnSFieldPrintedPhase 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 0 τ)
      ((s₀ : ℂ) * (Complex.I * ((-((6 / 5 + ω) * φ₀') : ℝ) : ℂ))) 0 := by
    have hphi_d0b : HasDerivAt (ellipticCnPhi 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0) φ₀'
        (0 - 6 / 5 * 0 - ω * 0) := by simpa using hphi_d
    have harg : HasDerivAt
        (fun τ ↦ ellipticCnPhi 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 (0 - 6 / 5 * τ - ω * τ))
        (-((6 / 5 + ω) * φ₀')) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 0 - 6 / 5 * τ - ω * τ) (-(6 / 5 + ω)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_mul (6 / 5 : ℝ)).const_sub 0).sub
          ((hasDerivAt_id 0).const_mul ω)).congr_deriv (by ring)
      exact ((hphi_d0b.comp 0 hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hexp := (harg.ofReal_comp.const_mul Complex.I).cexp
    refine ((hs_t.ofReal_comp.mul hexp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_))
      |>.congr_deriv ?_
    · simp only [Pi.mul_apply, ellipticCnSFieldPrintedPhase]; rfl
    · rw [show (0 : ℝ) - 6 / 5 * 0 - ω * 0 = 0 by ring, show (0 : ℝ) - 6 / 5 * 0 = 0 by ring,
        hphi_0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one, zero_add]; rfl
  have hS_x : (fun ξ ↦ ellipticCnSFieldPrintedPhase 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 ξ 0) =
      fun ξ ↦ ellipticCnSField 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 ξ 0 := by
    ext ξ; simp [ellipticCnSFieldPrintedPhase, ellipticCnSField_apply]
  have h1_ok := (isYONSolveAt_iff.mp hok).2.2.2.2.2.1
  have h1_bad := (isYONSolveAt_iff.mp hbad).2.2.2.2.2.1
  have hdiff : Complex.I * dt (ellipticCnSFieldPrintedPhase 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0)
      0 0 = Complex.I * dt (ellipticCnSField 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0) 0 0 := by
    have heq : yonEq1 1 2 (ellipticCnSFieldPrintedPhase 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0)
        (ellipticCnL 1 2 (6 / 5) (13 / 10) 0 (1 / 2)) 0 0 =
        yonEq1 1 2 (ellipticCnSField 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0)
          (ellipticCnL 1 2 (6 / 5) (13 / 10) 0 (1 / 2)) 0 0 := h1_bad.trans h1_ok.symm
    simp only [yonEq1_apply, dxx_apply, dx_apply, hS_x] at heq
    have h00 : ellipticCnSFieldPrintedPhase 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 0 0 =
        ellipticCnSField 1 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 0 0 := congrFun hS_x 0
    rw [h00] at heq; exact add_right_cancel (add_right_cancel heq)
  rw [dt_eq_of_hasDerivAt hdt_bad, dt_eq_of_hasDerivAt hdt_ok] at hdiff
  have hs0_pos : 0 < s₀ := by
    rw [show s₀ = ellipticCnS 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 from rfl, ellipticCnS_apply,
      sub_zero, mul_zero, jacobiCnExt_zero]; positivity
  have hdisc_nn : 0 ≤ Real.sqrt (ellipticCnDisc 1 5 (13 / 10) (1 / 2)) := Real.sqrt_nonneg _
  have hω_gt : 6 < ω := by
    rw [show ω = ellipticCnOmega 1 1 2 (6 / 5) (13 / 10) 5 (1 / 2) from rfl,
      ellipticCnOmega_apply]; linarith
  have hφ_gt : 2 < φ₀' := by
    rw [show φ₀' = ellipticCnPhiDeriv 1 1 (6 / 5) (13 / 10) 5 0 (1 / 2) 0 from rfl,
      ellipticCnPhiDeriv_apply, sub_zero, mul_zero, jacobiCnExt_zero]
    have hq_nn : 0 ≤ 1 * Real.sqrt (ellipticCnDisc 1 5 (13 / 10) (1 / 2)) /
        (2 * (1 / 2) * 1 * (13 / 10) * 1 + 5) := div_nonneg (by linarith) (by norm_num)
    linarith
  have hre := congrArg Complex.re hdiff
  simp only [← mul_assoc, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, mul_one, sub_zero, add_zero,
    zero_sub] at hre
  have hpos : 0 < ω * (φ₀' - 1) := by nlinarith
  have hprod : s₀ * (ω * (φ₀' - 1)) = 0 := by linarith
  nlinarith

/-- On the equality boundary `2 m = |b / (α a)|` of `\eqref{constraints_CN}` (`:554`) with
`0 < m < 1` and `0 < V b` (`α = 1, β = 0, V = -1, a = 1, b = -1, z₀ = 0, m = 1/2`),
`ellipticCnSField` has a non-differentiable cusp at `x - V t = z₀` and fails `IsYONSolveAt`. -/
theorem erratum_line554_cn_boundary_fails :
    |((-1 : ℝ) / (1 * 1))| = 2 * (1 / 2) ∧
      0 < (-1 : ℝ) * (-1) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ellipticCnDisc 1 (-1) 1 (1 / 2) = 0 ∧
      ¬ DifferentiableAt ℝ (fun ξ ↦ ellipticCnSField 1 1 0 (-1) 1 (-1) 0 (1 / 2) 0 ξ 0) 0 ∧
      ¬ IsYONSolveAt 1 0 (ellipticCnSField 1 1 0 (-1) 1 (-1) 0 (1 / 2) 0)
        (ellipticCnL 1 0 (-1) 1 0 (1 / 2)) 0 0 := by
  have hnot :
      ¬ DifferentiableAt ℝ (fun ξ ↦ ellipticCnSField 1 1 0 (-1) 1 (-1) 0 (1 / 2) 0 ξ 0) 0 := by
    set f : ℝ → ℂ := fun ξ ↦ ellipticCnSField 1 1 0 (-1) 1 (-1) 0 (1 / 2) 0 ξ 0
    set φ : ℝ → ℝ := ellipticCnPhi 1 1 (-1) 1 (-1) 0 (1 / 2) 0
    have hm2 : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
    have hf0 : f 0 = 0 := by
      simp [f, ellipticCnSField_apply, ellipticCnS_apply, jacobiCnExt_zero]
    have hs_eq : ∀ h : ℝ, ellipticCnS 1 (-1) 1 (-1) 0 (1 / 2) h =
        (√2 / 2) * |Real.sin (jacobiAm (1 / 2) h / 2)| := fun h ↦ by
      rw [ellipticCnS_apply, sub_zero, one_mul, one_pow, div_one, jacobiCnExt_of_sq_lt_one hm2,
        jacobiCn_def]
      have hcos := Real.cos_two_mul (jacobiAm (1 / 2) h / 2)
      have hpy := Real.sin_sq_add_cos_sq (jacobiAm (1 / 2) h / 2)
      rw [show 2 * (jacobiAm (1 / 2) h / 2) = jacobiAm (1 / 2) h by ring] at hcos
      have hrad : (-1 : ℝ) * (-1 + 2 * (1 / 2) * 1 * 1 * Real.cos (jacobiAm (1 / 2) h)) =
          2 * Real.sin (jacobiAm (1 / 2) h / 2) ^ 2 := by linarith
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]; ring
    have hsin_deriv : HasDerivAt (fun h : ℝ ↦ Real.sin (jacobiAm (1 / 2) h / 2)) (1 / 2) 0 := by
      have ham : HasDerivAt (fun h : ℝ ↦ jacobiAm (1 / 2) h / 2) (1 / 2) 0 := by
        simpa [jacobiDn_zero] using (hasDerivAt_jacobiAm hm2 0).div_const 2
      simpa [jacobiAm_zero, Real.cos_zero] using ham.sin
    have hsin_lim :
        Tendsto (fun h : ℝ ↦ Real.sin (jacobiAm (1 / 2) h / 2) / h) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hsin_deriv).congr' (Eventually.of_forall fun h ↦ ?_)
      simp [slope_def_field, jacobiAm_zero, Real.sin_zero]
    have hφ_at : HasDerivAt φ (ellipticCnPhiDeriv 1 1 (-1) 1 (-1) 0 (1 / 2) 0) 0 :=
      hasDerivAt_ellipticCnPhi one_ne_zero one_ne_zero (by norm_num) (by norm_num) 0
    have hφ0 : φ 0 = 0 := by simp [φ, ellipticCnPhi_apply]
    have hexp_lim :
        Tendsto (fun h : ℝ ↦ Complex.exp (Complex.I * ((φ h : ℝ) : ℂ))) (𝓝 0) (𝓝 1) := by
      have hcont := (Complex.continuous_ofReal.const_mul Complex.I).cexp.continuousAt.comp
        hφ_at.continuousAt
      exact (hcont.tendsto.congr fun _ ↦ rfl).trans_eq (by simp [hφ0])
    have hR : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0) (𝓝 ((√2 / 4 : ℝ) : ℂ)) := by
      have hlt : ∀ᶠ h in 𝓝 0, jacobiAm (1 / 2) h < 2 * Real.pi :=
        (continuous_jacobiAm (1 / 2)).continuousAt.eventually
          (gt_mem_nhds (by rw [jacobiAm_zero]; positivity))
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[>] 0] fun h ↦
          (((√2 / 2 * (Real.sin (jacobiAm (1 / 2) h / 2) / h) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ h : ℝ) : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with h
          (hh : 0 < h) hlt_h
        have h0 : 0 ≤ jacobiAm (1 / 2) h := by
          simpa [jacobiAm_zero] using (strictMono_jacobiAm (1 / 2) hh).le
        have hsin_nn : 0 ≤ Real.sin (jacobiAm (1 / 2) h / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, ellipticCnSField_apply, mul_zero, sub_zero, hs_eq h, abs_of_nonneg hsin_nn]
        rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
      refine Tendsto.congr' hev.symm ?_
      have hr : Tendsto (fun h : ℝ ↦ √2 / 2 * (Real.sin (jacobiAm (1 / 2) h / 2) / h))
          (𝓝[>] 0) (𝓝 (√2 / 4)) := by
        have h1 := hsin_lim.mono_left (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
        exact (h1.const_mul (√2 / 2 : ℝ)).trans_eq (congrArg 𝓝 (by ring))
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul
        (hexp_lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    have hL : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0) (𝓝 (-((√2 / 4 : ℝ) : ℂ))) := by
      have hgt : ∀ᶠ h in 𝓝 0, -(2 * Real.pi) < jacobiAm (1 / 2) h :=
        (continuous_jacobiAm (1 / 2)).continuousAt.eventually
          (lt_mem_nhds (by rw [jacobiAm_zero]; linarith [Real.pi_pos]))
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[<] 0] fun h ↦
          (((-(√2 / 2 * (Real.sin (jacobiAm (1 / 2) h / 2) / h)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ h : ℝ) : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin, hgt.filter_mono nhdsWithin_le_nhds] with h
          (hh : h < 0) hgt_h
        have h0 : jacobiAm (1 / 2) h ≤ 0 := by
          simpa [jacobiAm_zero] using (strictMono_jacobiAm (1 / 2) hh).le
        have hsin_np : Real.sin (jacobiAm (1 / 2) h / 2) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, ellipticCnSField_apply, mul_zero, sub_zero, hs_eq h, abs_of_nonpos hsin_np]
        rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
      refine Tendsto.congr' hev.symm ?_
      have hr : Tendsto (fun h : ℝ ↦ -(√2 / 2 * (Real.sin (jacobiAm (1 / 2) h / 2) / h)))
          (𝓝[<] 0) (𝓝 (-(√2 / 4))) := by
        have h1 := hsin_lim.mono_left (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
        exact ((h1.const_mul (√2 / 2 : ℝ)).neg).trans_eq (congrArg 𝓝 (by ring))
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul
        (hexp_lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
    have hne : ((√2 / 4 : ℝ) : ℂ) ≠ -((√2 / 4 : ℝ) : ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.neg_re] at hre
      have hs2 : 0 < √(2 : ℝ) := by positivity
      linarith
    exact not_differentiableAt_of_right_left_limits hR hL hne
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, hnot,
    fun hsol ↦ hnot (isYONSolveAt_iff.mp hsol).2.1⟩
  rw [ellipticCnDisc_apply]; norm_num

/-- Line 574 defines `K(m)` via parameter `m` (`ellipticKParam m`), which differs from the modulus
`m` complete elliptic integral `legendreK m` used in the period formulas (`:572`, `:651`). -/
theorem erratum_line574_ellipticK_mismatch :
    TauCeti.Real.ellipticKParam (1 / 2) ≠ TauCeti.Real.legendreK (1 / 2) := by
  have hlt : TauCeti.Real.ellipticKParam (1 / 4) < TauCeti.Real.ellipticKParam (1 / 2) :=
    TauCeti.Real.strictMonoOn_ellipticKParam (by norm_num : (1 / 4 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num)
  have heq : TauCeti.Real.ellipticKParam (1 / 4) = TauCeti.Real.legendreK (1 / 2) := by
    rw [TauCeti.Real.ellipticKParam_eq_legendreK (by norm_num)]
    congr 1; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (heq ▸ hlt).ne'

/-! ### Section 2.3 unrescaled `dn` typos (`:602`, `:627-668`) -/

/-- Literal printed `dn` quartic-ODE profile `(a / m) dn(a (z - z₀), m)` (`:602`). -/
noncomputable def ellipticDnUBad (a z₀ m z : ℝ) : ℝ :=
  a / m * TauCeti.Real.jacobiDn m (a * (z - z₀))

/-- Literal printed `dn` short-wave amplitude `(1/2) √(V (m b + 2 α a dn(a(z-z₀), m)) / (m α²))`
(`:627`). -/
noncomputable def ellipticDnSBad (α V a b z₀ m z : ℝ) : ℝ :=
  (1 / 2) * √(V * (m * b + 2 * α * a * TauCeti.Real.jacobiDn m (a * (z - z₀))) / (m * α ^ 2))

/-- Literal printed `dn` long-wave field (`:628`). -/
noncomputable def ellipticDnLBad (α β V a z₀ m x t : ℝ) : ℝ :=
  (m * (β - α * V) - 2 * α * a * TauCeti.Real.jacobiDn m (a * (x - V * t - z₀))) /
    (2 * m * α ^ 2)

/-- Literal printed `dn` phase derivative (`:635`). -/
noncomputable def ellipticDnPhiDerivBad (σ α V a b z₀ m z : ℝ) : ℝ :=
  1 / (4 * m * α) * (2 * V * m * α + m * b + 2 * α * a * TauCeti.Real.jacobiDn m (a * (z - z₀)) +
    σ * √(ellipticDnDisc α b a m) / (2 * α * a * TauCeti.Real.jacobiDn m (a * (z - z₀)) + m * b))

/-- Literal printed `dn` phase antiderivative (`:635`). -/
noncomputable def ellipticDnPhiBad (σ α V a b z₀ m φ₀ z : ℝ) : ℝ :=
  φ₀ + ∫ ζ in (0 : ℝ)..z, ellipticDnPhiDerivBad σ α V a b z₀ m ζ

/-- Literal printed `dn` short-wave field (`:627`). -/
noncomputable def ellipticDnSFieldBad (σ α β V a b z₀ m φ₀ x t : ℝ) : ℂ :=
  travellingS (ellipticDnSBad α V a b z₀ m) (ellipticDnPhiBad σ α V a b z₀ m φ₀)
    (ellipticDnOmega σ α β V a b m) V x t

/-- On Figure 2 parameters (`a = 3, z₀ = -2, m = 1/2`), unrescaled `dn(a(z - z₀), m)` (`:602`)
fails `\eqref{diffellip}` (`μ₁ = 0`) at `z = -2 + 1/3`. -/
theorem erratum_line602_dn_ode_fails :
    let u := ellipticDnUBad 3 (-2) (1 / 2)
    let μ₂ := (2 / (1 / 2 : ℝ) ^ 2 - 1) * 3 ^ 2
    let μ₀ := yonMu0 1 1 2 (ellipticDnOmega 1 1 1 2 3 9 (1 / 2)) (9 - 1 * 2) 0 μ₂
    deriv u (-2 + 1 / 3) ^ 2 ≠ -u (-2 + 1 / 3) ^ 4 + μ₂ * u (-2 + 1 / 3) ^ 2 + μ₀ := by
  intro u μ₂ μ₀
  have hμ₀ : μ₀ = ((1 / 2 : ℝ) ^ 2 - 1) / (1 / 2 : ℝ) ^ 4 * 3 ^ 4 :=
    yonMu0_ellipticDnOmega (σ := 1) (α := 1) (β := 1) (V := 2) (a := 3) (b := 9) (m := 1 / 2)
      (one_pow 2) one_ne_zero (by norm_num) (by rw [ellipticDnDisc_apply]; norm_num)
  have hm2 : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hlin : HasDerivAt (fun ζ : ℝ ↦ (3 : ℝ) * (ζ - (-2))) 3 (-2 + 1 / 3) := by
    simpa using ((hasDerivAt_id (-2 + 1 / 3 : ℝ)).sub_const (-2 : ℝ)).const_mul (3 : ℝ)
  have hdu : HasDerivAt u
      ((3 / (1 / 2)) * (-(1 / 2) ^ 2 * jacobiSn (1 / 2) 1 * jacobiCn (1 / 2) 1) * 3)
      (-2 + 1 / 3) := by
    have hcomp := (hasDerivAt_jacobiDn hm2 (3 * (-2 + 1 / 3 - (-2)))).comp (-2 + 1 / 3) hlin
    rw [show (3 : ℝ) * (-2 + 1 / 3 - -2) = 1 by norm_num] at hcomp
    exact ((hcomp.const_mul (3 / (1 / 2) : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hK : 1 < legendreK (1 / 2) := by
    have h1 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact h1.trans_le (by rw [legendreK_def]; exact self_le_legendreF hm2 (by positivity))
  have h0 : 0 < jacobiAm (1 / 2) 1 := by
    simpa [jacobiAm_zero] using strictMono_jacobiAm (1 / 2) zero_lt_one
  have hpi : jacobiAm (1 / 2) 1 < Real.pi / 2 := by
    rw [← jacobiAm_legendreK hm2]; exact strictMono_jacobiAm (1 / 2) hK
  have hsn_pos : 0 < jacobiSn (1 / 2) 1 := by
    rw [jacobiSn_def]; exact Real.sin_pos_of_pos_of_lt_pi h0 (hpi.trans (by linarith [Real.pi_pos]))
  have hcn_pos : 0 < jacobiCn (1 / 2) 1 := by
    rw [jacobiCn_def]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hdn_sq : jacobiDn (1 / 2) 1 ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 * jacobiSn (1 / 2) 1 ^ 2 :=
    jacobiDn_sq hm2.le 1
  have hcn_sq : jacobiCn (1 / 2) 1 ^ 2 = 1 - jacobiSn (1 / 2) 1 ^ 2 :=
    eq_sub_of_add_eq' (jacobiSn_sq_add_jacobiCn_sq (1 / 2) 1)
  rw [hdu.deriv, hμ₀]
  simp only [u, ellipticDnUBad, μ₂, show (3 : ℝ) * (-2 + 1 / 3 - -2) = 1 by norm_num]
  rw [mul_pow, show (3 / (1 / 2) * jacobiDn (1 / 2) 1) ^ 4 =
    (3 / (1 / 2)) ^ 4 * (jacobiDn (1 / 2) 1 ^ 2) ^ 2 by ring,
    show (3 / (1 / 2) * jacobiDn (1 / 2) 1) ^ 2 =
    (3 / (1 / 2)) ^ 2 * jacobiDn (1 / 2) 1 ^ 2 by ring, hdn_sq]
  intro hbad
  have hdiff : (81 : ℝ) * ((1 / 2 : ℝ) ^ 2 - 1) * jacobiSn (1 / 2) 1 ^ 2 *
      jacobiCn (1 / 2) 1 ^ 2 = 0 := by
    linear_combination hbad - 81 * jacobiSn (1 / 2) 1 ^ 2 * hcn_sq
  have : (81 : ℝ) * ((1 / 2 : ℝ) ^ 2 - 1) * jacobiSn (1 / 2) 1 ^ 2 *
      jacobiCn (1 / 2) 1 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsn_pos.ne')) (pow_ne_zero 2 hcn_pos.ne')
  exact this hdiff

/-- On Figure 2 parameters (`α = 1, β = 1, V = 2, a = 3, b = 9, z₀ = -2, m = 1/2`), the literal
unrescaled `dn` formula (`:627-638`) fails `IsYONSolveAt` at `(-2, 0)`. -/
theorem erratum_line627_dn_pde_fails :
    ¬ IsYONSolveAt 1 1 (ellipticDnSFieldBad 1 1 1 2 3 9 (-2) (1 / 2) 0)
      (ellipticDnLBad 1 1 2 3 (-2) (1 / 2)) (-2) 0 := by
  intro hbad
  have hm2 : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hlin : ∀ ζ : ℝ, HasDerivAt (fun ξ : ℝ ↦ (3 : ℝ) * (ξ - (-2))) 3 ζ := fun ζ ↦ by
    simpa using ((hasDerivAt_id ζ).sub_const (-2 : ℝ)).const_mul (3 : ℝ)
  set ω := ellipticDnOmega 1 1 1 2 3 9 (1 / 2)
  set c₁ := yonC1 1 (9 - 1 * 2) 1
  let s := ellipticDnSBad 1 2 3 9 (-2) (1 / 2)
  let s' : ℝ → ℝ := fun ζ ↦
    2 * (2 * 1 * 3 * (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (3 * (ζ + 2)) *
      jacobiCn (1 / 2) (3 * (ζ + 2)) * 3)) / (1 / 2 * 1 ^ 2) / (8 * s ζ)
  have hpos_all : ∀ ζ : ℝ, 0 < 2 * ((1 / 2 : ℝ) * 9 +
      2 * 1 * 3 * jacobiDn (1 / 2) (3 * (ζ + 2))) / ((1 / 2 : ℝ) * 1 ^ 2) := fun ζ ↦ by
    have hnn := jacobiDn_nonneg (1 / 2) (3 * (ζ + 2)); positivity
  have hs_d : ∀ ζ : ℝ, HasDerivAt s (s' ζ) ζ := fun ζ ↦ by
    have hd_comp : HasDerivAt (fun ξ ↦ jacobiDn (1 / 2) (3 * (ξ + 2)))
        (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (3 * (ζ + 2)) * jacobiCn (1 / 2) (3 * (ζ + 2)) * 3) ζ :=
      (hasDerivAt_jacobiDn hm2 (3 * (ζ + 2))).comp ζ (by simpa [sub_neg_eq_add] using hlin ζ)
    have hrad : HasDerivAt (fun ξ ↦ 2 * ((1 / 2 : ℝ) * 9 + 2 * 1 * 3 *
        jacobiDn (1 / 2) (3 * (ξ + 2))) / ((1 / 2 : ℝ) * 1 ^ 2))
        (2 * (2 * 1 * 3 * (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (3 * (ζ + 2)) *
          jacobiCn (1 / 2) (3 * (ζ + 2)) * 3)) / ((1 / 2 : ℝ) * 1 ^ 2)) ζ :=
      (((hd_comp.const_mul (2 * 1 * 3)).const_add ((1 / 2 : ℝ) * 9)).const_mul 2).div_const
        ((1 / 2 : ℝ) * 1 ^ 2)
    refine ((hrad.sqrt (hpos_all ζ).ne').const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by simp only [s, ellipticDnSBad, sub_neg_eq_add])).congr_deriv
      ?_
    dsimp only [s']
    rw [show s ζ = (1 / 2) * √(2 * (1 / 2 * 9 + 2 * 1 * 3 *
      jacobiDn (1 / 2) (3 * (ζ + 2))) / (1 / 2 * 1 ^ 2)) from by
      simp only [s, ellipticDnSBad, sub_neg_eq_add]]
    have hr_pos : 0 < √(2 * (1 / 2 * 9 + 2 * 1 * 3 *
        jacobiDn (1 / 2) (3 * (ζ + 2))) / (1 / 2 * 1 ^ 2)) := Real.sqrt_pos.mpr (hpos_all ζ)
    field_simp [hr_pos.ne']; ring
  have hs'_0 : HasDerivAt s' (-(27 / 2 : ℝ) / (2 * s (-2))) (-2) := by
    have hlin0 : HasDerivAt (fun ξ : ℝ ↦ (3 : ℝ) * (ξ + 2)) 3 (-2) := by
      simpa [sub_neg_eq_add] using hlin (-2)
    have hsn_d : HasDerivAt (fun ξ ↦ jacobiSn (1 / 2) (3 * (ξ + 2))) 3 (-2) := by
      refine (((hasDerivAt_jacobiSn hm2 (3 * (-2 + 2))).comp (-2) hlin0).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [jacobiCn_zero, jacobiDn_zero]
    have hcn_d : HasDerivAt (fun ξ ↦ jacobiCn (1 / 2) (3 * (ξ + 2))) 0 (-2) := by
      refine (((hasDerivAt_jacobiCn hm2 (3 * (-2 + 2))).comp (-2) hlin0).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [jacobiSn_zero]
    have hs0_d : HasDerivAt s 0 (-2) := (hs_d (-2)).congr_deriv (by simp [s', jacobiSn_zero])
    have hnum_d : HasDerivAt (fun ξ ↦ 2 * (2 * 1 * 3 * (-(1 / 2) ^ 2 *
        jacobiSn (1 / 2) (3 * (ξ + 2)) * jacobiCn (1 / 2) (3 * (ξ + 2)) * 3)) /
        (1 / 2 * 1 ^ 2)) (-54) (-2) := by
      have hm := (hsn_d.mul hcn_d).const_mul (2 * (2 * 1 * 3 * -(1 / 2) ^ 2 * 3) / (1 / 2 * 1 ^ 2) :
        ℝ)
      refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_deriv ?_
      simp [jacobiCn_zero]; norm_num
    have h8s0 : 8 * s (-2) ≠ 0 := by
      have hs0 : s (-2) = (1 / 2) * √(2 * (1 / 2 * 9 + 2 * 1 * 3 * 1) / (1 / 2 * 1 ^ 2)) := by
        simp only [s, ellipticDnSBad, sub_self, mul_zero, jacobiDn_zero]
      rw [hs0]; positivity
    exact ((hnum_d.div (hs0_d.const_mul 8) h8s0).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
        simp [jacobiSn_zero]; field_simp [h8s0]; ring)
  have hphi_cont : Continuous (ellipticDnPhiDerivBad 1 1 2 3 9 (-2) (1 / 2)) := by
    have hdn_cont : Continuous (fun ζ ↦ jacobiDn (1 / 2) (3 * (ζ - (-2)))) :=
      (continuous_jacobiDn (1 / 2)).comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hden : ∀ ζ : ℝ, 2 * 1 * 3 * jacobiDn (1 / 2) (3 * (ζ - (-2))) + 1 / 2 * 9 ≠ 0 :=
      fun ζ ↦ (by have := jacobiDn_nonneg (1 / 2) (3 * (ζ - (-2))); linarith :
        0 < 2 * 1 * 3 * jacobiDn (1 / 2) (3 * (ζ - (-2))) + 1 / 2 * 9).ne'
    exact continuous_const.mul ((continuous_const.add (continuous_const.mul hdn_cont)).add
      (continuous_const.div ((continuous_const.mul hdn_cont).add continuous_const) hden))
  have hphi_d : ∀ ζ : ℝ, HasDerivAt (ellipticDnPhiBad 1 1 2 3 9 (-2) (1 / 2) 0)
      (ellipticDnPhiDerivBad 1 1 2 3 9 (-2) (1 / 2) ζ) ζ := fun ζ ↦
    (hphi_cont.integral_hasStrictDerivAt 0 ζ).hasDerivAt.const_add 0
  have hphi'_d : HasDerivAt (ellipticDnPhiDerivBad 1 1 2 3 9 (-2) (1 / 2)) 0 (-2) := by
    have hd_d : HasDerivAt (fun ξ ↦ jacobiDn (1 / 2) (3 * (ξ - (-2)))) 0 (-2) := by
      refine (((hasDerivAt_jacobiDn hm2 (3 * (-2 - (-2)))).comp (-2) (hlin (-2)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [jacobiSn_zero]
    have hden0 : 2 * 1 * 3 * jacobiDn (1 / 2) (3 * (-2 - (-2))) + 1 / 2 * 9 ≠ 0 := by
      rw [sub_self, mul_zero, jacobiDn_zero]; norm_num
    have hquot := (hasDerivAt_const (-2) (1 * √(ellipticDnDisc 1 9 3 (1 / 2)))).div
      ((hd_d.const_mul (2 * 1 * 3)).add_const (1 / 2 * 9)) hden0
    exact (((((hd_d.const_mul (2 * 1 * 3)).const_add (2 * 2 * (1 / 2) * 1 + 1 / 2 * 9)).add
      hquot).const_mul (1 / (4 * (1 / 2) * 1))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        by dsimp [ellipticDnPhiDerivBad])).congr_deriv (by simp)
  have hL_ev : ∀ᶠ ζ in 𝓝 (-2 - 2 * 0 : ℝ),
      (fun w ↦ ellipticDnLBad 1 1 2 3 (-2) (1 / 2) w 0) ζ = -(2 / 2) * s ζ ^ 2 + c₁ :=
    Eventually.of_forall fun ζ ↦ by
      simp only [ellipticDnLBad, mul_zero, sub_zero, s, ellipticDnSBad, c₁, yonC1_apply,
        sub_neg_eq_add]
      rw [mul_pow, Real.sq_sqrt (hpos_all ζ).le]; norm_num; ring
  have hS_eq : travellingS s (ellipticDnPhiBad 1 1 2 3 9 (-2) (1 / 2) 0) ω 2 =
      ellipticDnSFieldBad 1 1 1 2 3 9 (-2) (1 / 2) 0 := rfl
  have hL_eq : travellingL (fun w ↦ ellipticDnLBad 1 1 2 3 (-2) (1 / 2) w 0) 2 =
      ellipticDnLBad 1 1 2 3 (-2) (1 / 2) := by
    ext ξ τ; simp only [travellingL_apply, ellipticDnLBad, mul_zero, sub_zero]
  have heq_iff := (isYONSolveAt_travelling_iff (α := 1) (β := 1) (ω := ω) (V := 2) (c₁ := c₁)
    (s := s) (s' := s') (φ := ellipticDnPhiBad 1 1 2 3 9 (-2) (1 / 2) 0)
    (φ' := ellipticDnPhiDerivBad 1 1 2 3 9 (-2) (1 / 2))
    (ℓ := fun w ↦ ellipticDnLBad 1 1 2 3 (-2) (1 / 2) w 0) (x := -2) (t := 0)
    two_ne_zero (Eventually.of_forall hs_d) (by rw [mul_zero, sub_zero]; exact hs'_0)
    (Eventually.of_forall hphi_d) (by rw [mul_zero, sub_zero]; exact hphi'_d) hL_ev).mp
    (by rw [hS_eq, hL_eq]; exact hbad)
  have h2_bad := heq_iff.2
  rw [yonTravelEq2_apply, show (-2 : ℝ) - 2 * 0 = -2 by norm_num] at h2_bad
  have hs0_ne : s (-2) ≠ 0 := by
    have hs0 : s (-2) = (1 / 2) * √(2 * (1 / 2 * 9 + 2 * 1 * 3 * 1) / (1 / 2 * 1 ^ 2)) := by
      simp only [s, ellipticDnSBad, sub_self, mul_zero, jacobiDn_zero]
    rw [hs0]; positivity
  have hs0_pow : s (-2) ^ 2 = 21 / 2 := by
    rw [show s (-2) = ellipticDnSBad 1 2 3 9 (-2) (1 / 2) (-2) from rfl, ellipticDnSBad,
      sub_self, mul_zero, jacobiDn_zero, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hR_eq : √(ellipticDnDisc 1 9 3 (1 / 2)) ^ 2 = 1701 / 16 := by
    rw [Real.sq_sqrt (by rw [ellipticDnDisc_apply]; norm_num), ellipticDnDisc_apply]; norm_num
  simp only [c₁, yonC1_apply, ω, ellipticDnOmega_apply, ellipticDnPhiDerivBad, sub_self, mul_zero,
    jacobiDn_zero] at h2_bad
  field_simp [hs0_ne] at h2_bad
  ring_nf at h2_bad
  rw [show s (-2) ^ 4 = (s (-2) ^ 2) ^ 2 by ring, show s (-2) ^ 6 = (s (-2) ^ 2) ^ 3 by ring,
    hs0_pow] at h2_bad
  ring_nf at h2_bad
  rw [hR_eq] at h2_bad
  norm_num at h2_bad

/-- Printed `dn` period `|2 K(m) / a|` (`:651`) differs from repaired `|2 m K(m) / a|`. -/
theorem erratum_line651_dn_period_mismatch :
    |2 * legendreK (1 / 2) / 3| ≠ |2 * (1 / 2) * legendreK (1 / 2) / 3| := by
  have hK : 0 < legendreK (1 / 2) := legendreK_pos (by norm_num)
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  linarith

/-- On Figure 2 parameters (`σ = 1, α = 1, β = 1, V = 2, a = 3, b = 9, z₀ = -2, m = 1/2`),
`ellipticDnPhi` is strictly monotone, so neither `φ`, nor `e^{i φ}`, nor `x ↦ S(x, 0)` has
period `|4 m K(m) / a|` or `|4 K(m) / a|`; moreover, at `m = 4/5` (`b / (α a) = 2 / m`), even
`ellipticDnPhiDeriv` fails period `|4 K(m) / a|` (`:651`). -/
theorem erratum_line651_dn_phase_nonperiodic :
    let φ := ellipticDnPhi 1 1 2 3 9 (-2) (1 / 2) 0
    let p₁ := |4 * (1 / 2 : ℝ) * legendreK (1 / 2) / 3|
    let p₂ := |4 * legendreK (1 / 2) / 3|
    StrictMono φ ∧
      ¬ Function.Periodic φ p₁ ∧ ¬ Function.Periodic φ p₂ ∧
      ¬ Function.Periodic (fun z ↦ Complex.exp (Complex.I * ((φ z : ℝ) : ℂ))) p₁ ∧
      ¬ Function.Periodic (fun z ↦ Complex.exp (Complex.I * ((φ z : ℝ) : ℂ))) p₂ ∧
      ¬ Function.Periodic (fun x ↦ ellipticDnSField 1 1 1 2 3 9 (-2) (1 / 2) 0 x 0) p₁ ∧
      ¬ Function.Periodic (fun x ↦ ellipticDnSField 1 1 1 2 3 9 (-2) (1 / 2) 0 x 0) p₂ ∧
      IsYONSolve 1 1 (ellipticDnSField 1 1 1 2 1 (5 / 2) 0 (4 / 5) 0)
        (ellipticDnL 1 1 2 1 0 (4 / 5)) ∧
      ¬ Function.Periodic (ellipticDnPhiDeriv 1 1 2 1 (5 / 2) 0 (4 / 5))
        |4 * legendreK (4 / 5) / 1| := by
  dsimp only
  set φ := ellipticDnPhi 1 1 2 3 9 (-2) (1 / 2) 0
  set φ' := ellipticDnPhiDeriv 1 1 2 3 9 (-2) (1 / 2)
  set p₁ := |4 * (1 / 2 : ℝ) * legendreK (1 / 2) / 3|
  set p₂ := |4 * legendreK (1 / 2) / 3|
  have hm2 : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsq34 : √(1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 3 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hnn34 := Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2)
  have hdom : |(9 : ℝ) / (1 * 3)| ≤ 2 * √(1 - (1 / 2 : ℝ) ^ 2) / (1 / 2) ∨
      2 / (1 / 2 : ℝ) ≤ |(9 : ℝ) / (1 * 3)| := by
    left; rw [show (9 : ℝ) / (1 * 3) = 3 by norm_num, abs_of_pos (by norm_num)]; nlinarith
  have hphi : ∀ z : ℝ, HasDerivAt φ (φ' z) z :=
    hasDerivAt_ellipticDnPhi one_ne_zero (by norm_num) (by norm_num) (by norm_num) hdom
  have hphi0 : φ 0 = 0 := by simp [φ, ellipticDnPhi_apply]
  have hR_lo : 10 < √(ellipticDnDisc 1 9 3 (1 / 2)) := by
    rw [ellipticDnDisc_apply, Real.lt_sqrt (by positivity)]; norm_num
  have hR_hi : √(ellipticDnDisc 1 9 3 (1 / 2)) < 21 / 2 := by
    rw [ellipticDnDisc_apply, Real.sqrt_lt' (by positivity)]; norm_num
  have h56 : 5 / 6 < √(1 - (1 / 2 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]; norm_num
  have hφ'_bds : ∀ z : ℝ, 61 / 10 < φ' z ∧ φ' z < 7 := fun z ↦ by
    set d := jacobiDnExt (1 / 2) (3 / (1 / 2) * (z - (-2)))
    have hd_eq : d = jacobiDn (1 / 2) (3 / (1 / 2) * (z - (-2))) :=
      jacobiDnExt_of_sq_lt_one hm2 _
    have hd_le : d ≤ 1 := hd_eq ▸ jacobiDn_le_one (1 / 2) _
    have hd_sqrt : √(1 - (1 / 2 : ℝ) ^ 2) ≤ d := by
      rw [hd_eq, jacobiDn_def]
      exact Real.sqrt_le_sqrt
        (by nlinarith [jacobiSn_sq_add_jacobiCn_sq (1 / 2) (3 / (1 / 2) * (z - (-2))),
          sq_nonneg (jacobiSn (1 / 2) (3 / (1 / 2) * (z - (-2))))])
    have hd_lo : 5 / 6 < d := h56.trans_le hd_sqrt
    have hden_pos : 0 < 2 * 1 * 3 * d + 1 / 2 * 9 := by linarith
    have hq_lo : 20 / 21 < (1 : ℝ) * √(ellipticDnDisc 1 9 3 (1 / 2)) /
        (2 * 1 * 3 * d + 1 / 2 * 9) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    have hq_hi : (1 : ℝ) * √(ellipticDnDisc 1 9 3 (1 / 2)) /
        (2 * 1 * 3 * d + 1 / 2 * 9) < 21 / 19 := by
      rw [div_lt_iff₀ hden_pos]; nlinarith
    rw [show φ' z = 1 / (4 * (1 / 2) * 1) * (2 * 2 * (1 / 2) * 1 + 1 / 2 * 9 +
      2 * 1 * 3 * d + 1 * √(ellipticDnDisc 1 9 3 (1 / 2)) / (2 * 1 * 3 * d + 1 / 2 * 9)) by
      simp only [φ', ellipticDnPhiDeriv_apply]; rfl]
    constructor <;> linarith
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun z ↦ by
    rw [(hphi z).deriv]; exact (by norm_num : (0 : ℝ) < 61 / 10).trans (hφ'_bds z).1
  have hmvt : ∀ {p : ℝ}, 0 < p → 61 / 10 * p < φ p ∧ φ p < 7 * p := fun {p} hp ↦ by
    have hcont : ContinuousOn φ (Set.Icc 0 p) := fun z _ ↦ (hphi z).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Ioo 0 p, HasDerivAt φ (φ' z) z := fun z _ ↦ hphi z
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hp hcont hd
    rw [hphi0, sub_zero, sub_zero, eq_div_iff hp.ne'] at hc
    obtain ⟨hlo, hhi⟩ := hφ'_bds c
    exact ⟨by nlinarith, by nlinarith⟩
  have hK_pos : 0 < legendreK (1 / 2) := legendreK_pos hm2
  have hK_lo : Real.pi / 2 ≤ legendreK (1 / 2) := by
    rw [legendreK_def]; exact self_le_legendreF hm2 (by positivity)
  have hK_hi : legendreK (1 / 2) < 3 / 5 * Real.pi := by
    have h1 := legendreK_le_pi_div_two_div_sqrt hm2
    have h2 : Real.pi / 2 / √(1 - (1 / 2 : ℝ) ^ 2) < Real.pi / 2 / (5 / 6) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) h56
    linarith [h1.trans_lt h2]
  have hp₁_eq : p₁ = 2 / 3 * legendreK (1 / 2) := by
    simp only [p₁]; rw [abs_of_pos (by positivity)]; ring
  have hp₂_eq : p₂ = 4 / 3 * legendreK (1 / 2) := by
    simp only [p₂]; rw [abs_of_pos (by positivity)]; ring
  have hp₁_pos : 0 < p₁ := by rw [hp₁_eq]; positivity
  have hp₂_pos : 0 < p₂ := by rw [hp₂_eq]; positivity
  have hp₁_lo : Real.pi / 3 ≤ p₁ := by linarith
  have hp₁_hi : p₁ < 2 / 5 * Real.pi := by linarith
  have hp₂_lo : 2 / 3 * Real.pi ≤ p₂ := by linarith
  have hp₂_hi : p₂ < 4 / 5 * Real.pi := by linarith
  have hφp₁ : 2 * Real.pi < φ p₁ ∧ φ p₁ < 4 * Real.pi := by
    obtain ⟨hlo, hhi⟩ := hmvt hp₁_pos
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hφp₂ : 4 * Real.pi < φ p₂ ∧ φ p₂ < 6 * Real.pi := by
    obtain ⟨hlo, hhi⟩ := hmvt hp₂_pos
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hexp₁ : Complex.exp (Complex.I * ((φ p₁ : ℝ) : ℂ)) ≠
      Complex.exp (Complex.I * ((φ 0 : ℝ) : ℂ)) := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
    have h1 : Complex.I * ((φ p₁ : ℝ) : ℂ) =
        Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hn, hphi0]; push_cast; ring
    have h2 : φ p₁ = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero h1)
    have hn1 : (1 : ℝ) < n := by nlinarith [Real.pi_pos, hφp₁.1]
    have hn2 : (n : ℝ) < 2 := by nlinarith [Real.pi_pos, hφp₁.2]
    have hlt1 : (1 : ℤ) < n := by exact_mod_cast hn1
    have hlt2 : n < (2 : ℤ) := by exact_mod_cast hn2
    omega
  have hexp₂ : Complex.exp (Complex.I * ((φ p₂ : ℝ) : ℂ)) ≠
      Complex.exp (Complex.I * ((φ 0 : ℝ) : ℂ)) := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
    have h1 : Complex.I * ((φ p₂ : ℝ) : ℂ) =
        Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hn, hphi0]; push_cast; ring
    have h2 : φ p₂ = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero h1)
    have hn1 : (2 : ℝ) < n := by nlinarith [Real.pi_pos, hφp₂.1]
    have hn2 : (n : ℝ) < 3 := by nlinarith [Real.pi_pos, hφp₂.2]
    have hlt1 : (2 : ℤ) < n := by exact_mod_cast hn1
    have hlt2 : n < (3 : ℤ) := by exact_mod_cast hn2
    omega
  set q := |2 * (1 / 2 : ℝ) * legendreK (1 / 2) / 3|
  have hq_eq : q = 1 / 3 * legendreK (1 / 2) := by
    simp only [q]; rw [abs_of_pos (by positivity)]; ring
  have hper_norm :
      Function.Periodic (fun x ↦ ‖ellipticDnSField 1 1 1 2 3 9 (-2) (1 / 2) 0 x 0‖) q :=
    periodic_norm_ellipticDnSField_x (by norm_num) (by norm_num) (by norm_num)
  have hs_per1 : ellipticDnS 1 2 3 9 (-2) (1 / 2) p₁ = ellipticDnS 1 2 3 9 (-2) (1 / 2) 0 := by
    have h1 := hper_norm 0
    have h2 := hper_norm q
    have hp1q : p₁ = q + q := by linarith [hp₁_eq, hq_eq]
    rw [zero_add] at h1
    simp only [norm_ellipticDnSField_eq, mul_zero, sub_zero] at h1 h2
    rw [hp1q, h2, h1]
  have hs_per2 : ellipticDnS 1 2 3 9 (-2) (1 / 2) p₂ = ellipticDnS 1 2 3 9 (-2) (1 / 2) 0 := by
    have h1 := hper_norm 0
    have h2 := hper_norm q
    have h3 := hper_norm (q + q)
    have h4 := hper_norm (q + q + q)
    have hp2q : p₂ = q + q + q + q := by linarith [hp₂_eq, hq_eq]
    rw [zero_add] at h1
    simp only [norm_ellipticDnSField_eq, mul_zero, sub_zero] at h1 h2 h3 h4
    rw [hp2q, h4, h3, h2, h1]
  have hs0_pos : 0 < ellipticDnS 1 2 3 9 (-2) (1 / 2) 0 := by
    rw [ellipticDnS_apply]
    have hdn := jacobiDnExt_pos_of_sq_le_one (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1)
      (3 / (1 / 2) * (0 - (-2)))
    positivity
  have hsol45 : IsYONSolve 1 1 (ellipticDnSField 1 1 1 2 1 (5 / 2) 0 (4 / 5) 0)
      (ellipticDnL 1 1 2 1 0 (4 / 5)) :=
    isYONSolve_ellipticDn (one_pow 2) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
  have hderiv45 : ¬ Function.Periodic (ellipticDnPhiDeriv 1 1 2 1 (5 / 2) 0 (4 / 5))
      |4 * legendreK (4 / 5) / 1| := by
    intro hper
    have h0 := hper 0
    have hm45 : (4 / 5 : ℝ) ^ 2 < 1 := by norm_num
    have hK45 : 0 < legendreK (4 / 5) := legendreK_pos hm45
    rw [zero_add, div_one, abs_of_pos (by positivity)] at h0
    have hdn0 : jacobiDnExt (4 / 5) (1 / (4 / 5) * (0 - 0)) = 1 := by
      simp [jacobiDnExt_zero]
    have hdn4K : jacobiDnExt (4 / 5) (1 / (4 / 5) * (4 * legendreK (4 / 5) - 0)) = 3 / 5 := by
      rw [show (1 : ℝ) / (4 / 5) * (4 * legendreK (4 / 5) - 0) =
        legendreK (4 / 5) + 2 * legendreK (4 / 5) + 2 * legendreK (4 / 5) by ring,
        jacobiDnExt_of_sq_lt_one hm45, (jacobiDn_periodic hm45) _, (jacobiDn_periodic hm45) _,
        jacobiDn_legendreK hm45, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hdisc0 : ellipticDnDisc 1 (5 / 2) 1 (4 / 5) = 0 := by
      rw [ellipticDnDisc_apply]; norm_num
    simp only [ellipticDnPhiDeriv_apply, hdn4K, hdn0, hdisc0, Real.sqrt_zero, mul_zero,
      zero_div, add_zero] at h0
    norm_num at h0
  refine ⟨hmono, ?_, ?_, fun h ↦ hexp₁ ?_, fun h ↦ hexp₂ ?_, ?_, ?_, hsol45, hderiv45⟩
  · intro h; have h0 := h 0; rw [zero_add] at h0; linarith [hphi0, hφp₁.1, Real.pi_pos]
  · intro h; have h0 := h 0; rw [zero_add] at h0; linarith [hphi0, hφp₂.1, Real.pi_pos]
  · simpa using h 0
  · simpa using h 0
  · intro h
    have h0 := h 0
    simp only [zero_add, ellipticDnSField_apply, mul_zero, sub_zero, hs_per1] at h0
    exact hexp₁ (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs0_pos.ne') h0)
  · intro h
    have h0 := h 0
    simp only [zero_add, ellipticDnSField_apply, mul_zero, sub_zero, hs_per2] at h0
    exact hexp₂ (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs0_pos.ne') h0)

/-- Printed `dn` oscillation radicals/amplitudes (`:657, :661, :666, :668`) use `(1 - m)^(1/2)`
and omit `m` in denominators, differing from the repaired `(1 - m²)^(1/2)` expressions. -/
theorem erratum_line657_661_668_dn_amplitude_mismatch :
    √(1 - (1 / 2 : ℝ)) ≠ √(1 - (1 / 2 : ℝ) ^ 2) ∧
      |(2 : ℝ) * 3 * (1 - √(1 - (1 / 2 : ℝ))) / (2 * 1)| ≠
        |(2 : ℝ) * 3 * (1 - √(1 - (1 / 2 : ℝ) ^ 2)) / (2 * (1 / 2) * 1)| ∧
      |(3 : ℝ) * (1 - √(1 - (1 / 2 : ℝ))) / 1| ≠
        |(3 : ℝ) * (1 - √(1 - (1 / 2 : ℝ) ^ 2)) / ((1 / 2) * 1)| := by
  have h1 : √(1 - (1 / 2 : ℝ)) < √(1 - (1 / 2 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt1 : √(1 - (1 / 2 : ℝ) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have h3 : 1 - √(1 - (1 / 2 : ℝ) ^ 2) < (1 / 2 : ℝ) * (1 - √(1 - (1 / 2 : ℝ))) := by
    have ha : √(1 - (1 / 2 : ℝ)) < 5 / 7 := by
      rw [Real.sqrt_lt' (by positivity)]; norm_num
    have hb : 6 / 7 < √(1 - (1 / 2 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]; norm_num
    linarith
  refine ⟨h1.ne, ?_, ?_⟩
  · rw [abs_of_pos (div_pos (by linarith) (by norm_num)),
      abs_of_pos (div_pos (by linarith) (by norm_num))]
    intro heq; ring_nf at heq; linarith
  · rw [abs_of_pos (div_pos (by linarith) (by norm_num)),
      abs_of_pos (div_pos (by linarith) (by norm_num))]
    intro heq; ring_nf at heq; linarith

/-! ### Section 2.4 `sech` soliton boundary and background typos (`:706`, `:714`, `:720`) -/

/-- At `|b / (α a)| = 2` (`b = -2 α a`, allowed by `:714`), the radical `√(b² - 4 α² a²)` in the
denominator of `:706` vanishes and literal `solitonSField` has a non-differentiable cusp at
`x - V t = z₀`. -/
theorem erratum_line706_soliton_boundary_fails :
    |((-2 : ℝ) / (1 * 1))| = 2 ∧
      0 < (-1 : ℝ) * (-2) ∧
      √((-2 : ℝ) ^ 2 - 4 * 1 ^ 2 * 1 ^ 2) = 0 ∧
      ¬ DifferentiableAt ℝ (fun ξ ↦ solitonSField 1 1 0 (-1) 1 (-2) 0 0 ξ 0) 0 ∧
      ¬ IsYONSolveAt 1 0 (solitonSField 1 1 0 (-1) 1 (-2) 0 0) (solitonL 1 0 (-1) 1 0) 0 0 := by
  have hnot : ¬ DifferentiableAt ℝ (fun ξ ↦ solitonSField 1 1 0 (-1) 1 (-2) 0 0 ξ 0) 0 := by
    set f : ℝ → ℂ := fun ξ ↦ solitonSField 1 1 0 (-1) 1 (-2) 0 0 ξ 0
    set φ : ℝ → ℝ := solitonPhi 1 1 (-1) 1 (-2) 0 0
    have hf0 : f 0 = 0 := by simp [f, solitonSField_apply, travellingS_apply, solitonS_apply]
    have hφ_cont : Continuous φ := by
      have heq : φ = fun z ↦ z / 4 * (-2 - 2) + Real.arctan (Real.tanh (1 / 2 * (z - 0))) := by
        ext z; simp only [φ, solitonPhi_apply]
        rw [Real.sign_of_neg (by norm_num)]; norm_num
      rw [heq]; fun_prop
    have hφ0 : φ 0 = 0 := by simp [φ, solitonPhi_apply]
    have hs_eq : ∀ h : ℝ, solitonS 1 (-1) 1 (-2) 0 h = |Real.sinh (h / 2)| / √(Real.cosh h) := by
      intro h
      rw [solitonS_apply, sub_zero, one_mul, one_pow, div_one]
      have hcosh : Real.cosh h - 1 = 2 * Real.sinh (h / 2) ^ 2 := by
        have h2 := Real.cosh_two_mul (h / 2)
        have h1 := Real.cosh_sq_sub_sinh_sq (h / 2)
        rw [show 2 * (h / 2) = h by ring] at h2; linarith
      have hrad : (-1 : ℝ) * (-2 + 2 * 1 * 1 * (Real.cosh h)⁻¹) =
          4 * Real.sinh (h / 2) ^ 2 / Real.cosh h := by
        have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
        field_simp [hc]; linarith
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq_eq_abs]
      ring
    have hsinh_lim : Tendsto (fun h : ℝ ↦ Real.sinh (h / 2) / (h / 2)) (𝓝[≠] 0) (𝓝 1) := by
      have hd : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_sinh 0)
        refine hs.congr' (Eventually.of_forall fun u ↦ ?_)
        simp [slope_def_field, Real.sinh_zero]
      have hhalf : Tendsto (fun h : ℝ ↦ h / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.div_const 2).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq (by simp),
          Eventually.mono self_mem_nhdsWithin fun h hh ↦ div_ne_zero hh two_ne_zero⟩
      exact hd.comp hhalf
    have hcosh_lim : Tendsto (fun h : ℝ ↦ √(Real.cosh h)) (𝓝 0) (𝓝 1) := by
      simpa [Real.cosh_zero] using (ContinuousAt.tendsto (x := (0 : ℝ))
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ √(Real.cosh x)) 0))
    have hexp_lim :
        Tendsto (fun h : ℝ ↦ Complex.exp (Complex.I * ((φ h : ℝ) : ℂ))) (𝓝 0) (𝓝 1) := by
      simpa [hφ0] using (ContinuousAt.tendsto (x := (0 : ℝ))
        (by fun_prop : ContinuousAt (fun z ↦ Complex.exp (Complex.I * ((φ z : ℝ) : ℂ))) 0))
    have hR : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[>] 0] fun h ↦
          (((Real.sinh (h / 2) / (h / 2) / (2 * √(Real.cosh h)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ h : ℝ) : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        have hspos : 0 ≤ Real.sinh (h / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, solitonSField_apply, travellingS_apply, mul_zero, sub_zero, hs_eq h,
          abs_of_nonneg hspos]
        rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; field_simp [hh.ne']
      refine Tendsto.congr' hev.symm ?_
      have hr : Tendsto (fun h : ℝ ↦ Real.sinh (h / 2) / (h / 2) / (2 * √(Real.cosh h)))
          (𝓝[>] 0) (𝓝 (1 / 2)) := by
        have h1 := hsinh_lim.mono_left (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
        have h2 := (hcosh_lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (2 : ℝ)
        exact (h1.div h2 (by norm_num)).trans_eq (congrArg 𝓝 (by norm_num))
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul
        (hexp_lim.mono_left nhdsWithin_le_nhds)
    have hL : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) : ℂ)) := by
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[<] 0] fun h ↦
          (((-(Real.sinh (h / 2) / (h / 2) / (2 * √(Real.cosh h))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ h : ℝ) : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
        have hsneg : Real.sinh (h / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, solitonSField_apply, travellingS_apply, mul_zero, sub_zero, hs_eq h,
          abs_of_nonpos hsneg]
        rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; field_simp [hh.ne]
      refine Tendsto.congr' hev.symm ?_
      have hr : Tendsto (fun h : ℝ ↦ -(Real.sinh (h / 2) / (h / 2) / (2 * √(Real.cosh h))))
          (𝓝[<] 0) (𝓝 (-(1 / 2))) := by
        have h1 := hsinh_lim.mono_left (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
        have h2 := (hcosh_lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))).const_mul (2 : ℝ)
        exact ((h1.div h2 (by norm_num)).neg).trans_eq (congrArg 𝓝 (by norm_num))
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul
        (hexp_lim.mono_left nhdsWithin_le_nhds)
    exact not_differentiableAt_of_right_left_limits hR hL (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, hnot,
    fun hsol ↦ hnot (isYONSolveAt_iff.mp hsol).2.1⟩

/-- Line 720 prints the `|S|²` soliton background as `|V b / (4 α)|` instead of `|V b / (4 α²)|`. -/
theorem erratum_line720_soliton_bg_mismatch :
    |(1 : ℝ) * 4 / (4 * 2)| ≠ |(1 : ℝ) * 4 / (4 * 2 ^ 2)| := by norm_num

/-! ### Section 2.5 rational solution typos (`:769`, `:785`, `:814`, `:829`) -/

/-- Line 769 omits `s(z)²` from `-(V / α²)(α V - β) s(z)²` in `\eqref{eq:sprime2_2}`. -/
theorem erratum_line769_missing_s_sq :
    -((2 : ℝ) ^ 2 / 1 ^ 2) * (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 4 - 1 / 2 ^ 2 * (2 * 1 - 1) +
        1 ^ 2 / (3 * 2 ^ 4) * (2 * 1 - 1) ^ 2) ≠
      yonQuad11 2 1 1 (rational1Omega 2 1 1) 0 0 0 2 := by
  rw [yonQuad11_rational1Omega (by norm_num) (by norm_num) 2]; norm_num

/-- Literal `\eqref{eq:rationalsol}` (`:785-788`) has a `π` phase jump at `x = V t` (`z = 0`),
giving opposite directional limits at `(0, 0)` on Figure 4 parameters (`α = 2, β = 1, V = 1`). -/
theorem erratum_line785_rational1_cusp_fails :
    ¬ DifferentiableAt ℝ (fun ξ ↦ rational1SField 2 1 1 0 ξ 0) 0 ∧
      ¬ IsYONSolveAt 2 1 (rational1SField 2 1 1 0) (rational1L 2 1 1) 0 0 := by
  have hnot : ¬ DifferentiableAt ℝ (fun ξ ↦ rational1SField 2 1 1 0 ξ 0) 0 := by
    set f : ℝ → ℂ := fun ξ ↦ rational1SField 2 1 1 0 ξ 0
    have hf0 : f 0 = 0 := by
      simp [f, rational1SField_apply, travellingS_apply, rational1SProfile_apply]
    have hrad : Tendsto (fun h : ℝ ↦ (1 / (2 * √3) : ℝ) * √(1 / (36 + h ^ 2)))
        (𝓝 0) (𝓝 (1 / (12 * √3))) := by
      have h := (ContinuousAt.tendsto (x := (0 : ℝ))
        (by fun_prop (disch := positivity) :
          ContinuousAt (fun h : ℝ ↦ (1 / (2 * √3) : ℝ) * √(1 / (36 + h ^ 2))) 0))
      refine h.trans_eq (congrArg 𝓝 ?_)
      have h36 : √(1 / (36 : ℝ)) = 1 / 6 := by
        rw [one_div, Real.sqrt_inv, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [zero_pow two_ne_zero, add_zero, h36]; ring
    have hphi_pos : ∀ h > (0 : ℝ), rational1Phi 2 1 1 0 h =
        Real.pi / 2 - Real.arctan (h / 6) + (2 / 3) * h := fun h hh ↦ by
      rw [rational1Phi_apply,
        show (3 * 2 / ((2 * 1 - 1) * h)) = (h / 6)⁻¹ by field_simp [hh.ne']; ring,
        Real.arctan_inv_of_pos (div_pos hh (by norm_num))]; norm_num
    have hphi_neg : ∀ h < (0 : ℝ), rational1Phi 2 1 1 0 h =
        -(Real.pi / 2) - Real.arctan (h / 6) + (2 / 3) * h := fun h hh ↦ by
      rw [rational1Phi_apply,
        show (3 * 2 / ((2 * 1 - 1) * h)) = (h / 6)⁻¹ by field_simp [hh.ne']; ring,
        Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hh (by norm_num))]; norm_num
    have hps_lim : Tendsto (fun h : ℝ ↦ -Real.arctan (h / 6) + (2 / 3) * h) (𝓝 0) (𝓝 0) := by
      simpa using (ContinuousAt.tendsto (x := (0 : ℝ))
        (by fun_prop : ContinuousAt (fun h : ℝ ↦ -Real.arctan (h / 6) + (2 / 3) * h) 0))
    have hR : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0)
        (𝓝 (((1 / (12 * √3) : ℝ) : ℂ) * Complex.I)) := by
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[>] 0] fun h ↦
          (((1 / (2 * √3) * √(1 / (36 + h ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((Real.pi / 2 - Real.arctan (h / 6) +
              (2 / 3) * h : ℝ) : ℂ)))) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, rational1SField_apply, travellingS_apply, mul_zero, sub_zero,
          rational1SProfile_apply, hphi_pos h hh]
        rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 1
        · congr 1; norm_num; field_simp [hh.ne']
      refine Tendsto.congr' hev.symm ?_
      have hexp : Tendsto (fun h : ℝ ↦ Complex.exp (Complex.I * (((Real.pi / 2 -
          Real.arctan (h / 6) + (2 / 3) * h : ℝ) : ℂ)))) (𝓝 0) (𝓝 Complex.I) := by
        have h1 : Tendsto (fun h : ℝ ↦ Real.pi / 2 + (-Real.arctan (h / 6) + (2 / 3) * h))
            (𝓝 0) (𝓝 (Real.pi / 2)) := by simpa using tendsto_const_nhds.add hps_lim
        have h2 := ((Complex.continuous_ofReal.const_mul Complex.I).cexp.continuousAt.tendsto).comp
          h1
        have hpi : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat,
            Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
        exact (h2.congr' (Eventually.of_forall fun h ↦ by dsimp [Function.comp_apply]; congr 3; ring
          )).trans_eq (congrArg 𝓝 hpi)
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hrad.mono_left nhdsWithin_le_nhds)).mul (hexp.mono_left nhdsWithin_le_nhds)
    have hL : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0)
        (𝓝 (-(((1 / (12 * √3) : ℝ) : ℂ) * Complex.I))) := by
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[<] 0] fun h ↦
          (((1 / (2 * √3) * √(1 / (36 + h ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((-(Real.pi / 2) - Real.arctan (h / 6) +
              (2 / 3) * h : ℝ) : ℂ)))) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, rational1SField_apply, travellingS_apply, mul_zero, sub_zero,
          rational1SProfile_apply, hphi_neg h hh]
        rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 1
        · congr 1; norm_num; field_simp [hh.ne]
      refine Tendsto.congr' hev.symm ?_
      have hexp : Tendsto (fun h : ℝ ↦ Complex.exp (Complex.I * (((-(Real.pi / 2) -
          Real.arctan (h / 6) + (2 / 3) * h : ℝ) : ℂ)))) (𝓝 0) (𝓝 (-Complex.I)) := by
        have h1 : Tendsto (fun h : ℝ ↦ -(Real.pi / 2) + (-Real.arctan (h / 6) + (2 / 3) * h))
            (𝓝 0) (𝓝 (-(Real.pi / 2))) := by simpa using tendsto_const_nhds.add hps_lim
        have h2 := ((Complex.continuous_ofReal.const_mul Complex.I).cexp.continuousAt.tendsto).comp
          h1
        have hpi : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
          rw [mul_comm, Complex.exp_mul_I]; push_cast
          rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
          simp
        exact (h2.congr' (Eventually.of_forall fun h ↦ by dsimp [Function.comp_apply]; congr 3; ring
          )).trans_eq (congrArg 𝓝 hpi)
      simpa [mul_neg] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hrad.mono_left nhdsWithin_le_nhds)).mul (hexp.mono_left nhdsWithin_le_nhds)
    have hne : ((1 / (12 * √3) : ℝ) : ℂ) * Complex.I ≠
        -(((1 / (12 * √3) : ℝ) : ℂ) * Complex.I) := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_im] at him
      have hs3 : 0 < √(3 : ℝ) := by positivity
      linarith [show (0 : ℝ) < 1 / (12 * √3) by positivity]
    exact not_differentiableAt_of_right_left_limits hR hL hne
  exact ⟨hnot, fun hsol ↦ hnot (isYONSolveAt_iff.mp hsol).2.1⟩

/-- Literal Newell specialization `\eqref{eq:rationalsolN}` (`:814-818`) also fails
differentiability at `x = V t = 0` (`α = 1, V = 1`). -/
theorem erratum_line814_rational1Newell_cusp_fails :
    ¬ DifferentiableAt ℝ (fun ξ ↦ rational1NewellSField 1 1 0 ξ 0) 0 ∧
      ¬ IsNewellSolveAt 1 (rational1NewellSField 1 1 0) (rational1NewellL 1 1) 0 0 := by
  have hnot : ¬ DifferentiableAt ℝ (fun ξ ↦ rational1NewellSField 1 1 0 ξ 0) 0 := by
    set f : ℝ → ℂ := fun ξ ↦ rational1NewellSField 1 1 0 ξ 0
    have hf0 : f 0 = 0 := by simp [f, rational1NewellSField_apply, travellingS_apply]
    have hrad : Tendsto (fun h : ℝ ↦ (1 / √3 : ℝ) * √(1 / (9 + h ^ 2)))
        (𝓝 0) (𝓝 (1 / (3 * √3))) := by
      have h := (ContinuousAt.tendsto (x := (0 : ℝ))
        (by fun_prop (disch := positivity) :
          ContinuousAt (fun h : ℝ ↦ (1 / √3 : ℝ) * √(1 / (9 + h ^ 2))) 0))
      refine h.trans_eq (congrArg 𝓝 ?_)
      have h9 : √(1 / (9 : ℝ)) = 1 / 3 := by
        rw [one_div, Real.sqrt_inv, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [zero_pow two_ne_zero, add_zero, h9]; ring
    have hps_lim : Tendsto (fun h : ℝ ↦ -Real.arctan (h / 3) + (1 / 2 + 1 / 3) * h)
        (𝓝 0) (𝓝 0) := by
      simpa using (ContinuousAt.tendsto (x := (0 : ℝ))
        (by fun_prop : ContinuousAt (fun h : ℝ ↦ -Real.arctan (h / 3) + (1 / 2 + 1 / 3) * h) 0))
    have hR : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0)
        (𝓝 (((1 / (3 * √3) : ℝ) : ℂ) * Complex.I)) := by
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[>] 0] fun h ↦
          (((1 / √3 * √(1 / (9 + h ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((Real.pi / 2 - Real.arctan (h / 3) +
              (1 / 2 + 1 / 3) * h : ℝ) : ℂ)))) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, rational1NewellSField_apply, travellingS_apply, mul_zero, sub_zero]
        rw [show 3 / (1 * h) = (h / 3)⁻¹ by field_simp [hh.ne'],
          Real.arctan_inv_of_pos (div_pos hh (by norm_num)),
          ← mul_assoc, ← Complex.ofReal_mul]
        congr 1
        · congr 1; simp only [one_mul, one_pow]; field_simp [hh.ne']
        · congr 3; ring
      refine Tendsto.congr' hev.symm ?_
      have hexp : Tendsto (fun h : ℝ ↦ Complex.exp (Complex.I * (((Real.pi / 2 -
          Real.arctan (h / 3) + (1 / 2 + 1 / 3) * h : ℝ) : ℂ)))) (𝓝 0) (𝓝 Complex.I) := by
        have h1 : Tendsto (fun h : ℝ ↦ Real.pi / 2 + (-Real.arctan (h / 3) + (1 / 2 + 1 / 3) * h))
            (𝓝 0) (𝓝 (Real.pi / 2)) := by simpa using tendsto_const_nhds.add hps_lim
        have h2 := ((Complex.continuous_ofReal.const_mul Complex.I).cexp.continuousAt.tendsto).comp
          h1
        have hpi : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat,
            Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
        exact (h2.congr' (Eventually.of_forall fun h ↦ by dsimp [Function.comp_apply]; congr 3; ring
          )).trans_eq (congrArg 𝓝 hpi)
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hrad.mono_left nhdsWithin_le_nhds)).mul (hexp.mono_left nhdsWithin_le_nhds)
    have hL : Tendsto (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0)
        (𝓝 (-(((1 / (3 * √3) : ℝ) : ℂ) * Complex.I))) := by
      have hev : (fun h : ℝ ↦ h⁻¹ • (f h - f 0)) =ᶠ[𝓝[<] 0] fun h ↦
          (((1 / √3 * √(1 / (9 + h ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((-(Real.pi / 2) - Real.arctan (h / 3) +
              (1 / 2 + 1 / 3) * h : ℝ) : ℂ)))) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
        rw [hf0, sub_zero, Complex.real_smul]
        simp only [f, rational1NewellSField_apply, travellingS_apply, mul_zero, sub_zero]
        rw [show 3 / (1 * h) = (h / 3)⁻¹ by field_simp [hh.ne],
          Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hh (by norm_num)),
          ← mul_assoc, ← Complex.ofReal_mul]
        congr 1
        · congr 1; simp only [one_mul, one_pow]; field_simp [hh.ne]
        · congr 3; ring
      refine Tendsto.congr' hev.symm ?_
      have hexp : Tendsto (fun h : ℝ ↦ Complex.exp (Complex.I * (((-(Real.pi / 2) -
          Real.arctan (h / 3) + (1 / 2 + 1 / 3) * h : ℝ) : ℂ)))) (𝓝 0) (𝓝 (-Complex.I)) := by
        have h1 : Tendsto (fun h : ℝ ↦ -(Real.pi / 2) +
            (-Real.arctan (h / 3) + (1 / 2 + 1 / 3) * h)) (𝓝 0) (𝓝 (-(Real.pi / 2))) := by
          simpa using tendsto_const_nhds.add hps_lim
        have h2 := ((Complex.continuous_ofReal.const_mul Complex.I).cexp.continuousAt.tendsto).comp
          h1
        have hpi : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
          rw [mul_comm, Complex.exp_mul_I]; push_cast
          rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
          simp
        exact (h2.congr' (Eventually.of_forall fun h ↦ by dsimp [Function.comp_apply]; congr 3; ring
          )).trans_eq (congrArg 𝓝 hpi)
      simpa [mul_neg] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hrad.mono_left nhdsWithin_le_nhds)).mul (hexp.mono_left nhdsWithin_le_nhds)
    have hne : ((1 / (3 * √3) : ℝ) : ℂ) * Complex.I ≠
        -(((1 / (3 * √3) : ℝ) : ℂ) * Complex.I) := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_im] at him
      have hs3 : 0 < √(3 : ℝ) := by positivity
      linarith [show (0 : ℝ) < 1 / (3 * √3) by positivity]
    exact not_differentiableAt_of_right_left_limits hR hL hne
  exact ⟨hnot, fun hsol ↦ hnot (isNewellSolveAt_iff.mp hsol).2.1⟩

/-- Literal printed second rational field with `ω = -c² / 4` (`:821, :829`). -/
noncomputable def rational2SFieldPrintedOmega (α β V c φ₀ x t : ℝ) : ℂ :=
  travellingS (rational2SProfile α β V) (rational2Phi α β V φ₀) (-(c ^ 2) / 4) V x t

/-- With `c₁ = 0 ⇒ c = -β`, printed `ω = -c² / 4 = -β² / 4` (`:821, :829`) fails `IsYONSolveAt`
at `(0, 0)` for `α = 2, β = 1, V = 2` (`V (α V - β) = 6 > 0`, `V² = 4 ≠ 1 = β²`). -/
theorem erratum_line829_rational2_omega_c_sq_fails :
    ¬ IsYONSolveAt 2 1 (rational2SFieldPrintedOmega 2 1 2 (-1) 0) (rational2L 2 1 2) 0 0 := by
  intro hbad
  have hok : IsYONSolveAt 2 1 (rational2SField 2 1 2 0) (rational2L 2 1 2) 0 0 :=
    isYONSolve_iff.mp (isYONSolve_rational2 two_ne_zero two_ne_zero (by norm_num)) 0 0
  have hS_x : (fun ξ ↦ rational2SFieldPrintedOmega 2 1 2 (-1) 0 ξ 0) =
      fun ξ ↦ rational2SField 2 1 2 0 ξ 0 := by
    ext ξ; simp [rational2SFieldPrintedOmega, rational2SField_apply, travellingS_apply]
  set s₀ := rational2SProfile 2 1 2 0
  have hs_d : HasDerivAt (rational2SProfile 2 1 2) 0 0 := by
    have hden : HasDerivAt (fun ζ : ℝ ↦ (4 : ℝ) + 9 * ζ ^ 2) 0 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (9 : ℝ)).const_add 4)
    have hrad : HasDerivAt (fun ζ : ℝ ↦ (6 : ℝ) / (4 + 9 * ζ ^ 2)) 0 0 :=
      (((hden.inv (by norm_num)).const_mul (6 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv ..).symm)).congr_deriv (by ring)
    refine ((hrad.sqrt (by norm_num)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ?_)).congr_deriv (by ring)
    rw [rational2SProfile_apply]; norm_num
  have hphi_d : HasDerivAt (rational2Phi 2 1 2 0) (5 / 2) 0 := by
    have ha : HasDerivAt (fun ζ : ℝ ↦ Real.arctan ((2 * 2 - 1 : ℝ) * ζ / 2)) (3 / 2) 0 := by
      have hlin : HasDerivAt (fun ζ : ℝ ↦ (3 : ℝ) * ζ / 2) (3 / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).div_const 2
      exact (hlin.arctan.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        dsimp; ring_nf)).congr_deriv (by norm_num)
    refine ((((hasDerivAt_id (0 : ℝ)).add ha).add_const 0)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv (by norm_num)
    dsimp only [Pi.add_apply, id_eq]; rw [rational2Phi_apply]; ring_nf
  have hs_d0 : HasDerivAt (rational2SProfile 2 1 2) 0 (0 - 2 * 0) := by simpa using hs_d
  have hphi_d0 : HasDerivAt (rational2Phi 2 1 2 0) (5 / 2) (0 - 2 * 0) := by simpa using hphi_d
  have hs_t : HasDerivAt (fun τ ↦ rational2SProfile 2 1 2 (0 - 2 * τ)) 0 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 0 - 2 * τ) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub 0
    exact ((hs_d0.comp 0 hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hphi_0 : rational2Phi 2 1 2 0 0 = 0 := by simp [rational2Phi_apply]
  have hdt_of : ∀ ω : ℝ, HasDerivAt (fun τ ↦ travellingS (rational2SProfile 2 1 2)
      (rational2Phi 2 1 2 0) ω 2 0 τ) ((s₀ : ℂ) * (Complex.I * ((-5 - ω : ℝ) : ℂ))) 0 := by
    intro ω
    have harg : HasDerivAt (fun τ ↦ rational2Phi 2 1 2 0 (0 - 2 * τ) - ω * τ) (-5 - ω) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 0 - 2 * τ) (-2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub 0
      exact (((hphi_d0.comp 0 hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).sub
        (by simpa using (hasDerivAt_id 0).const_mul ω)).congr_deriv (by ring)
    have hexp := (harg.ofReal_comp.const_mul Complex.I).cexp
    refine ((hs_t.ofReal_comp.mul hexp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_))
      |>.congr_deriv ?_
    · simp only [Pi.mul_apply, travellingS_apply]
    · rw [show (0 : ℝ) - 2 * 0 = 0 by ring, hphi_0]
      simp only [mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one,
        zero_add]; rfl
  have h1_ok := (isYONSolveAt_iff.mp hok).2.2.2.2.2.1
  have h1_bad := (isYONSolveAt_iff.mp hbad).2.2.2.2.2.1
  have hdiff : Complex.I * dt (rational2SFieldPrintedOmega 2 1 2 (-1) 0) 0 0 =
      Complex.I * dt (rational2SField 2 1 2 0) 0 0 := by
    have heq : yonEq1 2 1 (rational2SFieldPrintedOmega 2 1 2 (-1) 0) (rational2L 2 1 2) 0 0 =
        yonEq1 2 1 (rational2SField 2 1 2 0) (rational2L 2 1 2) 0 0 := h1_bad.trans h1_ok.symm
    simp only [yonEq1_apply, dxx_apply, dx_apply, hS_x] at heq
    have h00 : rational2SFieldPrintedOmega 2 1 2 (-1) 0 0 0 = rational2SField 2 1 2 0 0 0 :=
      congrFun hS_x 0
    rw [h00] at heq; exact add_right_cancel (add_right_cancel heq)
  have hdt1 := hdt_of (-((-1 : ℝ) ^ 2) / 4)
  have hdt2 := hdt_of (rational2Omega 2)
  have h1def : rational2SFieldPrintedOmega 2 1 2 (-1) 0 =
      travellingS (rational2SProfile 2 1 2) (rational2Phi 2 1 2 0) (-((-1 : ℝ) ^ 2) / 4) 2 := rfl
  rw [h1def, rational2SField_def] at hdiff
  rw [dt_eq_of_hasDerivAt hdt1, dt_eq_of_hasDerivAt hdt2, rational2Omega_apply] at hdiff
  have hs0_pos : 0 < s₀ := by
    rw [show s₀ = rational2SProfile 2 1 2 0 from rfl, rational2SProfile_apply]; positivity
  have hre := congrArg Complex.re hdiff
  simp only [← mul_assoc, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, mul_one, sub_zero, add_zero,
    zero_sub] at hre
  nlinarith

/-! ### Section 3 variational derivative remark (`:1043`) -/

/-- The `L`-Euler-Lagrange derivative of the third multiplier term `g₃ F₃ = α L (L_t - 2(|S|²)_x)`
alone is `-2 α (|S|²)_x`, which is nonzero even on the genuine YON solution `rational2` at `(1, 0)`
(`α = 2, β = 1, V = 2`), showing `:1043` applies `δ/δu` to the sum `∑ gᵢ Fᵢ`. -/
theorem erratum_line1043_euler_term_nonzero :
    let S := rational2SField 2 1 2 0
    let L := rational2L 2 1 2
    IsYONSolve 2 1 S L ∧
      (2 : ℝ) * yonEq2 S L 1 0 - 2 * dt L 1 0 =
        -(2 * (2 : ℝ) * deriv (fun ξ ↦ ‖S ξ 0‖ ^ 2) 1) ∧
      -(2 * (2 : ℝ) * deriv (fun ξ ↦ ‖S ξ 0‖ ^ 2) 1) ≠ 0 := by
  intro S L
  have hsol : IsYONSolve 2 1 S L := isYONSolve_rational2 two_ne_zero two_ne_zero (by norm_num)
  have hy2 : yonEq2 S L 1 0 = 0 := (isYONSolveAt_iff.mp (isYONSolve_iff.mp hsol 1 0)).2.2.2.2.2.2
  have hdt : dt L 1 0 = 2 * deriv (fun ξ ↦ ‖S ξ 0‖ ^ 2) 1 := by
    have h := hy2; rw [yonEq2_apply] at h; linarith
  have hnorm : (fun ξ ↦ ‖S ξ 0‖ ^ 2) = fun ξ ↦ 6 / (4 + 9 * ξ ^ 2) := funext fun ξ ↦ by
    rw [show S ξ 0 = rational2SField 2 1 2 0 ξ 0 from rfl, rational2SField_apply,
      norm_travellingS_sq, mul_zero, sub_zero, rational2SProfile_apply,
      Real.sq_sqrt (by positivity)]; norm_num
  have hderiv : HasDerivAt (fun ξ : ℝ ↦ (6 : ℝ) / (4 + 9 * ξ ^ 2)) (-(108 : ℝ) / 169) 1 := by
    have hden : HasDerivAt (fun ξ : ℝ ↦ (4 : ℝ) + 9 * ξ ^ 2) 18 1 :=
      ((((hasDerivAt_id (1 : ℝ)).pow 2).const_mul (9 : ℝ)).const_add 4).congr_deriv (by norm_num)
    exact (((hden.inv (by norm_num)).const_mul (6 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv ..).symm)).congr_deriv (by norm_num)
  refine ⟨hsol, by rw [hy2, hdt]; ring, ?_⟩
  rw [hnorm, hderiv.deriv]; norm_num

end Papers.arxiv_2207_02499
