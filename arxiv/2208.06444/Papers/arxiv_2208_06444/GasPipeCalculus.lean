module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v2), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-Gas Pipe Thermodynamics, Implicit Pressure Function, and First-Order Calculus

This module formalizes under standard Lean axioms the stationary isothermal real-gas pipe
physics, the implicit subsonic pressure law $p(x, p_u, \chi)$, joint strict Fréchet
differentiability via the Banach-space inverse function theorem, and first-order partial
derivatives and sign laws of `arXiv:2208.06444v2` (second-order derivatives are continued in
`Papers.arxiv_2208_06444.GasPipeSecondOrder`).

## Main declarations

- `Papers.arxiv_2208_06444.PipeParams`, `Papers.arxiv_2208_06444.IsPhysicalPipe`:
  pure-data physical pipe parameters $(R_{\mathrm{s}}, T, \alpha, \lambda, D, L)$ and positivity /
  negativity invariant ($R_{\mathrm{s}}, T, \lambda, D, L > 0$, $\alpha < 0$).
- `Papers.arxiv_2208_06444.agaFormula`, `Papers.arxiv_2208_06444.compFactor`,
  `Papers.arxiv_2208_06444.eosDensity`, `Papers.arxiv_2208_06444.eosPressure`,
  `Papers.arxiv_2208_06444.soundSpeedSq`, `Papers.arxiv_2208_06444.machSq_eq`,
  `Papers.arxiv_2208_06444.subsonicInterval`:
  AGA compressibility factor $z = 1 + \alpha p$, real-gas equation of state $p = R_{\mathrm{s}} T z
  \rho$ and its bijection between $p \in (0, 1 / |\alpha|)$ and $\rho \in (0, \infty)$, acoustic
  sound speed $c^2 = \partial p / \partial \rho$ ($1 / c^2 = \partial \rho / \partial p$), the
  exact squared Mach number identity $\eta = R_{\mathrm{s}} T \chi^2 / p^2$, and the subsonic
  pressure domain $(|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$.
- `Papers.arxiv_2208_06444.pipeAuxF`, `Papers.arxiv_2208_06444.pipeAuxFDeriv`,
  `Papers.arxiv_2208_06444.pipeAuxFDeriv2`, `Papers.arxiv_2208_06444.stationaryMomentumODE_iff`:
  auxiliary potential $F(p; \chi)$, positivity of $F'$ and $F''$, strict monotonicity of $F$ and
  $F'$ on the subsonic interval, and equivalence with the stationary momentum ODE.
- `Papers.arxiv_2208_06444.HasSubsonicOutlet`, `Papers.arxiv_2208_06444.pipePressure`,
  `Papers.arxiv_2208_06444.hasStrictFDerivAt_pipePressure`:
  well-posedness, intermediate-value monotonicity along $x \in [0, L]$, automatic existence for
  nonpositive mass flux $\chi \le 0$, pipe flow-reversal symmetry, and joint strict Fréchet
  differentiability (including across $\chi = 0$).
- `Papers.arxiv_2208_06444.pipePressureDerivPu`,
  `Papers.arxiv_2208_06444.pipePressureDerivFlux`,
  `Papers.arxiv_2208_06444.pipePressureDerivX`:
  closed-form first partial derivatives of $p(x, p_u, \chi)$ and their strict sign laws.

## Source correspondence

- `case-study-gas.tex` (Section 5.2, lines 180–345):
  `\eqref{eq:state}`, `\eqref{eq:press_upper_bound}`, Lemma 5.1, `\eqref{eq:press_lower_bound}`,
  `\eqref{eq:pressure_function}`, `\eqref{eq:pressure_function_F}`, Lemma 5.2,
  `\eqref{eq:pressure_function_F_deriv_p}`, `\eqref{eq:pressure_equation}`.
- `appendix.tex` (Appendix A, lines 19–60):
  Lemma A.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

private theorem hasDerivAt_congr {f : ℝ → ℝ} {a d₁ d₂ : ℝ} (h : HasDerivAt f d₁ a)
    (hd : d₁ = d₂) : HasDerivAt f d₂ a :=
  hd ▸ h

private theorem hasStrictFDerivAt_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E} {L₁ L₂ : E →L[ℝ] F}
    (h : HasStrictFDerivAt f L₁ a) (hL : ∀ v, L₁ v = L₂ v) : HasStrictFDerivAt f L₂ a :=
  ContinuousLinearMap.ext hL ▸ h

/-! ### Physical pipe parameters, AGA compressibility, real-gas EOS, and Mach number -/

/-- Pure-data physical parameters of a cylindrical isothermal gas pipe: specific gas constant
$R_{\mathrm{s}}$, temperature $T$, AGA slope $\alpha$, friction factor $\lambda$, inner diameter
$D$, and length $L$. -/
@[ext]
structure PipeParams where
  /-- Specific gas constant $R_{\mathrm{s}}$. -/
  gasConst : ℝ
  /-- Constant gas temperature $T$. -/
  temp : ℝ
  /-- Linear AGA compressibility slope $\alpha$. -/
  agaAlpha : ℝ
  /-- Darcy-Weisbach pipe friction coefficient $\lambda$. -/
  friction : ℝ
  /-- Pipe inner diameter $D$. -/
  diameter : ℝ
  /-- Pipe length $L$. -/
  length : ℝ

/-- Product $R_{\mathrm{s}} T$ of specific gas constant and temperature. -/
def PipeParams.rsT (P : PipeParams) : ℝ := P.gasConst * P.temp

theorem PipeParams.rsT_def (P : PipeParams) : P.rsT = P.gasConst * P.temp := rfl

/-- Pipe cross-sectional area $A = \pi D^2 / 4$. -/
noncomputable def PipeParams.crossArea (P : PipeParams) : ℝ := Real.pi * P.diameter ^ 2 / 4

theorem PipeParams.crossArea_def (P : PipeParams) :
    P.crossArea = Real.pi * P.diameter ^ 2 / 4 := rfl

/-- Scaled friction coefficient $\theta = \lambda / D$. -/
noncomputable def PipeParams.scaledFriction (P : PipeParams) : ℝ := P.friction / P.diameter

theorem PipeParams.scaledFriction_def (P : PipeParams) :
    P.scaledFriction = P.friction / P.diameter := rfl

/-- Physical sign conditions on pipe parameters: $R_{\mathrm{s}} > 0$, $T > 0$, $\alpha < 0$,
$\lambda > 0$, $D > 0$, and $L > 0$. -/
def IsPhysicalPipe (P : PipeParams) : Prop :=
  0 < P.gasConst ∧ 0 < P.temp ∧ P.agaAlpha < 0 ∧
    0 < P.friction ∧ 0 < P.diameter ∧ 0 < P.length

theorem isPhysicalPipe_def (P : PipeParams) :
    IsPhysicalPipe P = (0 < P.gasConst ∧ 0 < P.temp ∧ P.agaAlpha < 0 ∧
      0 < P.friction ∧ 0 < P.diameter ∧ 0 < P.length) := rfl

@[simp, grind =]
theorem isPhysicalPipe_iff (P : PipeParams) :
    IsPhysicalPipe P ↔ 0 < P.gasConst ∧ 0 < P.temp ∧ P.agaAlpha < 0 ∧
      0 < P.friction ∧ 0 < P.diameter ∧ 0 < P.length := Iff.rfl

theorem IsPhysicalPipe.gasConst_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.gasConst :=
  hP.1
theorem IsPhysicalPipe.temp_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.temp := hP.2.1
theorem IsPhysicalPipe.agaAlpha_neg {P : PipeParams} (hP : IsPhysicalPipe P) : P.agaAlpha < 0 :=
  hP.2.2.1
theorem IsPhysicalPipe.friction_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.friction :=
  hP.2.2.2.1
theorem IsPhysicalPipe.diameter_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.diameter :=
  hP.2.2.2.2.1
theorem IsPhysicalPipe.length_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.length :=
  hP.2.2.2.2.2

theorem IsPhysicalPipe.rsT_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.rsT :=
  mul_pos hP.gasConst_pos hP.temp_pos

theorem IsPhysicalPipe.crossArea_pos {P : PipeParams} (hP : IsPhysicalPipe P) : 0 < P.crossArea :=
  div_pos (mul_pos Real.pi_pos (sq_pos_of_pos hP.diameter_pos)) (by norm_num)

theorem IsPhysicalPipe.scaledFriction_pos {P : PipeParams} (hP : IsPhysicalPipe P) :
    0 < P.scaledFriction := div_pos hP.friction_pos hP.diameter_pos

theorem IsPhysicalPipe.abs_agaAlpha {P : PipeParams} (hP : IsPhysicalPipe P) :
    |P.agaAlpha| = -P.agaAlpha := abs_of_neg hP.agaAlpha_neg

theorem IsPhysicalPipe.inv_abs_agaAlpha_pos {P : PipeParams} (hP : IsPhysicalPipe P) :
    0 < 1 / |P.agaAlpha| := one_div_pos.mpr (abs_pos.mpr hP.agaAlpha_neg.ne)

/-- Explicit AGA slope formula $\alpha = 0.257 / p_{\mathrm{c}} - 0.533 T_{\mathrm{c}} /
(p_{\mathrm{c}} T)$ in terms of pseudocritical pressure $p_{\mathrm{c}}$, pseudocritical
temperature $T_{\mathrm{c}}$, and gas temperature $T$. -/
noncomputable def agaFormula (α_pc T_pc T : ℝ) : ℝ :=
  0.257 / α_pc - 0.533 * T_pc / (α_pc * T)

theorem agaFormula_def (α_pc T_pc T : ℝ) :
    agaFormula α_pc T_pc T = 0.257 / α_pc - 0.533 * T_pc / (α_pc * T) := rfl

/-- When $p_{\mathrm{c}} > 0$, $T > 0$, and $0.257 T < 0.533 T_{\mathrm{c}}$, the AGA slope
$\alpha$ is strictly negative. -/
theorem agaFormula_neg {α_pc T_pc T : ℝ} (hpc : 0 < α_pc) (hT : 0 < T)
    (hTc : 0.257 * T < 0.533 * T_pc) : agaFormula α_pc T_pc T < 0 := by
  have hden : 0 < α_pc * T := mul_pos hpc hT
  have h1 : agaFormula α_pc T_pc T = (0.257 * T - 0.533 * T_pc) / (α_pc * T) := by
    rw [agaFormula_def]; field_simp
  rw [h1]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hTc) hden

/-- Linear AGA compressibility factor $z(p) = 1 + \alpha p$. -/
def compFactor (α p : ℝ) : ℝ := 1 + α * p

theorem compFactor_def (α p : ℝ) : compFactor α p = 1 + α * p := rfl

/-- For $\alpha < 0$, the compressibility factor $1 + \alpha p$ is strictly positive if and only if
$p < 1 / |\alpha|$. -/
theorem compFactor_pos_iff {α : ℝ} (hα : α < 0) (p : ℝ) :
    0 < compFactor α p ↔ p < 1 / |α| := by
  rw [compFactor_def, abs_of_neg hα, lt_div_iff₀ (neg_pos.mpr hα)]
  constructor <;> intro h <;> linarith

/-- Real-gas density $\rho(p) = p / (R_{\mathrm{s}} T (1 + \alpha p))$ solved from the isothermal
equation of state $p = R_{\mathrm{s}} T z(p) \rho$. -/
noncomputable def eosDensity (P : PipeParams) (p : ℝ) : ℝ :=
  p / (P.rsT * compFactor P.agaAlpha p)

theorem eosDensity_def (P : PipeParams) (p : ℝ) :
    eosDensity P p = p / (P.rsT * compFactor P.agaAlpha p) := rfl

/-- Inverse real-gas pressure $p(\rho) = R_{\mathrm{s}} T \rho / (1 - \alpha R_{\mathrm{s}} T \rho)$
as a function of gas density $\rho$. -/
noncomputable def eosPressure (P : PipeParams) (ρ : ℝ) : ℝ :=
  P.rsT * ρ / (1 - P.agaAlpha * P.rsT * ρ)

theorem eosPressure_def (P : PipeParams) (ρ : ℝ) :
    eosPressure P ρ = P.rsT * ρ / (1 - P.agaAlpha * P.rsT * ρ) := rfl

/-- On $p \in (0, 1 / |\alpha|)$, the real-gas density $\rho(p)$ is strictly positive. -/
theorem eosDensity_mem_Ioi {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) : eosDensity P p ∈ Set.Ioi 0 :=
  div_pos hp.1 (mul_pos hP.rsT_pos ((compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2))

/-- On $\rho \in (0, \infty)$, the real-gas pressure $p(\rho)$ lies in $(0, 1 / |\alpha|)$. -/
theorem eosPressure_mem_Ioo {P : PipeParams} (hP : IsPhysicalPipe P) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioi 0) : eosPressure P ρ ∈ Set.Ioo 0 (1 / |P.agaAlpha|) := by
  have hprod : P.agaAlpha * P.rsT * ρ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hP.agaAlpha_neg hP.rsT_pos) hρ
  have hden : 0 < 1 - P.agaAlpha * P.rsT * ρ := by linarith
  refine ⟨div_pos (mul_pos hP.rsT_pos hρ) hden, (compFactor_pos_iff hP.agaAlpha_neg _).mp ?_⟩
  have hcf : compFactor P.agaAlpha (eosPressure P ρ) = 1 / (1 - P.agaAlpha * P.rsT * ρ) := by
    rw [compFactor_def, eosPressure_def]; field_simp [hden.ne']; ring
  rw [hcf]; exact one_div_pos.mpr hden

/-- Left-inverse identity $p(\rho(p)) = p$ on $p \in (0, 1 / |\alpha|)$. -/
theorem eosPressure_eosDensity {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) : eosPressure P (eosDensity P p) = p := by
  have hcomp : 0 < compFactor P.agaAlpha p := (compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2
  have hrsT : P.rsT ≠ 0 := hP.rsT_pos.ne'
  have hcne : 1 + P.agaAlpha * p ≠ 0 := by have hc := hcomp.ne'; rwa [compFactor_def] at hc
  have hcne' : 1 + p * P.agaAlpha ≠ 0 := by rwa [mul_comm] at hcne
  rw [eosPressure_def, eosDensity_def, compFactor_def]
  have hden : 1 - P.agaAlpha * P.rsT * (p / (P.rsT * (1 + P.agaAlpha * p))) =
      1 / (1 + P.agaAlpha * p) := by field_simp; ring
  rw [hden]; field_simp [hcne, hcne']

/-- Right-inverse identity $\rho(p(\rho)) = \rho$ on $\rho > 0$. -/
theorem eosDensity_eosPressure {P : PipeParams} (hP : IsPhysicalPipe P) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioi 0) : eosDensity P (eosPressure P ρ) = ρ := by
  have hprod : P.agaAlpha * P.rsT * ρ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hP.agaAlpha_neg hP.rsT_pos) hρ
  have hden : 1 - P.agaAlpha * P.rsT * ρ ≠ 0 := by linarith
  have hden' : 1 - P.rsT * ρ * P.agaAlpha ≠ 0 := by
    have : 1 - P.rsT * ρ * P.agaAlpha = 1 - P.agaAlpha * P.rsT * ρ := by ring
    rwa [this]
  have hrsT : P.rsT ≠ 0 := hP.rsT_pos.ne'
  rw [eosDensity_def, compFactor_def, eosPressure_def]
  have hcf : 1 + P.agaAlpha * (P.rsT * ρ / (1 - P.agaAlpha * P.rsT * ρ)) =
      1 / (1 - P.agaAlpha * P.rsT * ρ) := by field_simp; ring
  rw [hcf]; field_simp [hden, hden']

/-- The equation-of-state density map $\rho(p)$ is a bijection from $(0, 1 / |\alpha|)$ onto
$(0, \infty)$. -/
theorem eosDensity_bijOn {P : PipeParams} (hP : IsPhysicalPipe P) :
    Set.BijOn (eosDensity P) (Set.Ioo 0 (1 / |P.agaAlpha|)) (Set.Ioi 0) :=
  ⟨fun _ hp ↦ eosDensity_mem_Ioi hP hp,
    fun _ hp₁ _ hp₂ heq ↦ by
      rw [← eosPressure_eosDensity hP hp₁, heq, eosPressure_eosDensity hP hp₂],
    fun ρ hρ ↦ ⟨eosPressure P ρ, eosPressure_mem_Ioo hP hρ, eosDensity_eosPressure hP hρ⟩⟩

/-- Derivative of real-gas density with respect to pressure:
$\partial \rho / \partial p = 1 / (R_{\mathrm{s}} T z(p)^2)$. -/
theorem hasDerivAt_eosDensity {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) :
    HasDerivAt (eosDensity P) (1 / (P.rsT * compFactor P.agaAlpha p ^ 2)) p := by
  have hcomp : 0 < compFactor P.agaAlpha p := (compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2
  have hrsT : P.rsT ≠ 0 := hP.rsT_pos.ne'
  have hcne : compFactor P.agaAlpha p ≠ 0 := hcomp.ne'
  have hcf : HasDerivAt (fun q ↦ compFactor P.agaAlpha q) P.agaAlpha p :=
    hasDerivAt_congr (((hasDerivAt_id p).const_mul P.agaAlpha).const_add 1) (by ring)
  refine hasDerivAt_congr ((hasDerivAt_id p).div (hcf.const_mul P.rsT) (mul_ne_zero hrsT hcne)) ?_
  rw [compFactor_def] at hcne ⊢
  change (1 * (P.rsT * (1 + P.agaAlpha * p)) - p * (P.rsT * P.agaAlpha)) /
      (P.rsT * (1 + P.agaAlpha * p)) ^ 2 = 1 / (P.rsT * (1 + P.agaAlpha * p) ^ 2)
  field_simp; ring

/-- Derivative of real-gas pressure with respect to density:
$\partial p / \partial \rho = R_{\mathrm{s}} T z(p(\rho))^2$. -/
theorem hasDerivAt_eosPressure {P : PipeParams} (hP : IsPhysicalPipe P) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioi 0) :
    HasDerivAt (eosPressure P) (P.rsT * compFactor P.agaAlpha (eosPressure P ρ) ^ 2) ρ := by
  have hprod : P.agaAlpha * P.rsT * ρ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hP.agaAlpha_neg hP.rsT_pos) hρ
  have hden_ne : 1 - P.agaAlpha * P.rsT * ρ ≠ 0 := by linarith
  have hnum : HasDerivAt (fun r ↦ P.rsT * r) P.rsT ρ :=
    hasDerivAt_congr ((hasDerivAt_id ρ).const_mul P.rsT) (mul_one _)
  have hden : HasDerivAt (fun r ↦ 1 - P.agaAlpha * P.rsT * r) (-(P.agaAlpha * P.rsT)) ρ :=
    hasDerivAt_congr (((hasDerivAt_id ρ).const_mul (P.agaAlpha * P.rsT)).const_sub 1) (by ring)
  refine hasDerivAt_congr (hnum.div hden hden_ne) ?_
  have hcf : compFactor P.agaAlpha (eosPressure P ρ) = 1 / (1 - P.agaAlpha * P.rsT * ρ) := by
    rw [compFactor_def, eosPressure_def]; field_simp; ring
  rw [hcf]
  change (P.rsT * (1 - P.agaAlpha * P.rsT * ρ) - P.rsT * ρ * -(P.agaAlpha * P.rsT)) /
      (1 - P.agaAlpha * P.rsT * ρ) ^ 2 = P.rsT * (1 / (1 - P.agaAlpha * P.rsT * ρ)) ^ 2
  field_simp [hden_ne]; ring

/-- Squared isothermal speed of sound $c^2(p) = (\partial p / \partial \rho)(\rho(p))$. -/
noncomputable def soundSpeedSq (P : PipeParams) (p : ℝ) : ℝ :=
  deriv (eosPressure P) (eosDensity P p)

theorem soundSpeedSq_def (P : PipeParams) (p : ℝ) :
    soundSpeedSq P p = deriv (eosPressure P) (eosDensity P p) := rfl

/-- Closed-form expression $c^2(p) = R_{\mathrm{s}} T z(p)^2$ on $(0, 1 / |\alpha|)$. -/
theorem soundSpeedSq_eq {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) :
    soundSpeedSq P p = P.rsT * compFactor P.agaAlpha p ^ 2 := by
  rw [soundSpeedSq_def, (hasDerivAt_eosPressure hP (eosDensity_mem_Ioi hP hp)).deriv,
    eosPressure_eosDensity hP hp]

/-- Positivity of $c^2(p)$ on $(0, 1 / |\alpha|)$. -/
theorem soundSpeedSq_pos {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) : 0 < soundSpeedSq P p := by
  rw [soundSpeedSq_eq hP hp]
  exact mul_pos hP.rsT_pos (sq_pos_of_pos ((compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2))

/-- Reciprocal acoustic relation $1 / c^2(p) = \partial \rho / \partial p$ on
$(0, 1 / |\alpha|)$. -/
theorem inv_soundSpeedSq_eq_deriv_eosDensity {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) :
    1 / soundSpeedSq P p = deriv (eosDensity P) p := by
  rw [soundSpeedSq_eq hP hp, (hasDerivAt_eosDensity hP hp).deriv]

/-- Squared Mach number identity $\eta = v^2 / c^2 = R_{\mathrm{s}} T \chi^2 / p^2$ for velocity
$v = \chi / \rho(p)$ on $p \in (0, 1 / |\alpha|)$. -/
theorem machSq_eq {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) (χ : ℝ) :
    (χ / eosDensity P p) ^ 2 / soundSpeedSq P p = P.rsT * χ ^ 2 / p ^ 2 := by
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hrsT : P.rsT ≠ 0 := hP.rsT_pos.ne'
  have hcne : compFactor P.agaAlpha p ≠ 0 :=
    ((compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2).ne'
  rw [soundSpeedSq_eq hP hp, eosDensity_def]; field_simp

/-- Subsonic pressure interval $(|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$. -/
noncomputable def subsonicInterval (P : PipeParams) (χ : ℝ) : Set ℝ :=
  Set.Ioo (|χ| * Real.sqrt P.rsT) (1 / |P.agaAlpha|)

theorem subsonicInterval_def (P : PipeParams) (χ : ℝ) :
    subsonicInterval P χ = Set.Ioo (|χ| * Real.sqrt P.rsT) (1 / |P.agaAlpha|) := rfl

@[simp, grind =]
theorem mem_subsonicInterval_iff (P : PipeParams) (χ p : ℝ) :
    p ∈ subsonicInterval P χ ↔ |χ| * Real.sqrt P.rsT < p ∧ p < 1 / |P.agaAlpha| := Iff.rfl

@[simp]
theorem subsonicInterval_neg (P : PipeParams) (χ : ℝ) :
    subsonicInterval P (-χ) = subsonicInterval P χ := by simp [subsonicInterval_def]

/-- Characterization of the subsonic condition $\eta = R_{\mathrm{s}} T \chi^2 / p^2 < 1$ for
positive pressure $p > 0$. -/
theorem machSq_lt_one_iff {P : PipeParams} (hP : IsPhysicalPipe P) {p : ℝ} (hp : 0 < p)
    (χ : ℝ) : P.rsT * χ ^ 2 / p ^ 2 < 1 ↔ |χ| * Real.sqrt P.rsT < p := by
  rw [div_lt_one (sq_pos_of_pos hp)]
  have hsq : (|χ| * Real.sqrt P.rsT) ^ 2 = P.rsT * χ ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hP.rsT_pos.le, mul_comm]
  rw [← hsq]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hp.le h,
    fun h ↦ pow_lt_pow_left₀ h (by positivity) (by norm_num)⟩

/-- Every pressure in the subsonic interval satisfies $p^2 - \chi^2 R_{\mathrm{s}} T > 0$,
$1 + \alpha p > 0$, and $p > 0$. -/
theorem subsonicInterval_bounds {P : PipeParams} (hP : IsPhysicalPipe P) {χ p : ℝ}
    (hp : p ∈ subsonicInterval P χ) :
    0 < p ^ 2 - χ ^ 2 * P.rsT ∧ 0 < 1 + P.agaAlpha * p ∧ 0 < p := by
  rcases hp with ⟨hlb, hub⟩
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hlb
  have hmach := (div_lt_one (sq_pos_of_pos hp_pos)).mp ((machSq_lt_one_iff hP hp_pos χ).mpr hlb)
  have hcf : 0 < 1 + P.agaAlpha * p := by
    simpa [compFactor_def] using (compFactor_pos_iff hP.agaAlpha_neg p).mpr hub
  exact ⟨by linarith, hcf, hp_pos⟩

theorem subsonicInterval_subset_Ioo {P : PipeParams} (hP : IsPhysicalPipe P) (χ : ℝ) :
    subsonicInterval P χ ⊆ Set.Ioo 0 (1 / |P.agaAlpha|) :=
  fun _ hp ↦ ⟨(subsonicInterval_bounds hP hp).2.2, hp.2⟩

/-- Concrete physical pipe instance $(R_{\mathrm{s}}, T, \alpha, \lambda, D, L) =
(1, 2, -1/10, 1, 1, 1)$ used for benchmark verification. -/
noncomputable def examplePhysicalPipe : PipeParams := ⟨1, 2, -1 / 10, 1, 1, 1⟩

theorem isPhysicalPipe_examplePhysicalPipe : IsPhysicalPipe examplePhysicalPipe := by
  rw [isPhysicalPipe_iff]; simp only [examplePhysicalPipe]; norm_num

theorem two_mem_subsonicInterval_examplePhysicalPipe :
    (2 : ℝ) ∈ subsonicInterval examplePhysicalPipe (1 / 2) := by
  rw [mem_subsonicInterval_iff]
  have hsqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  simp only [examplePhysicalPipe, PipeParams.rsT]; norm_num; linarith

/-! ### Auxiliary potential $F(p; \chi)$, derivatives, and stationary momentum ODE -/

/-- Auxiliary potential $F(p; \chi) = \frac{1}{\alpha} p + (\chi^2 R_{\mathrm{s}} T -
\frac{1}{\alpha^2}) \ln |1 + \alpha p| - \chi^2 R_{\mathrm{s}} T \ln p$. -/
noncomputable def pipeAuxF (P : PipeParams) (χ p : ℝ) : ℝ :=
  (1 / P.agaAlpha) * p +
    (χ ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2) * Real.log |1 + P.agaAlpha * p| -
    χ ^ 2 * P.rsT * Real.log p

theorem pipeAuxF_def (P : PipeParams) (χ p : ℝ) :
    pipeAuxF P χ p = (1 / P.agaAlpha) * p +
      (χ ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2) * Real.log |1 + P.agaAlpha * p| -
      χ ^ 2 * P.rsT * Real.log p := rfl

/-- First derivative $F'(p; \chi) = \frac{p^2 - \chi^2 R_{\mathrm{s}} T}{p (1 + \alpha p)}$. -/
noncomputable def pipeAuxFDeriv (P : PipeParams) (χ p : ℝ) : ℝ :=
  (p ^ 2 - χ ^ 2 * P.rsT) / (p * (1 + P.agaAlpha * p))

theorem pipeAuxFDeriv_def (P : PipeParams) (χ p : ℝ) :
    pipeAuxFDeriv P χ p = (p ^ 2 - χ ^ 2 * P.rsT) / (p * (1 + P.agaAlpha * p)) := rfl

/-- Second derivative $F''(p; \chi) = \frac{p^2 + \chi^2 R_{\mathrm{s}} T (1 + 2 \alpha p)}{p^2
(1 + \alpha p)^2}$. -/
noncomputable def pipeAuxFDeriv2 (P : PipeParams) (χ p : ℝ) : ℝ :=
  (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) / (p ^ 2 * (1 + P.agaAlpha * p) ^ 2)

theorem pipeAuxFDeriv2_def (P : PipeParams) (χ p : ℝ) :
    pipeAuxFDeriv2 P χ p = (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) /
      (p ^ 2 * (1 + P.agaAlpha * p) ^ 2) := rfl

@[simp] theorem pipeAuxF_neg_flux (P : PipeParams) (χ p : ℝ) :
    pipeAuxF P (-χ) p = pipeAuxF P χ p := by simp [pipeAuxF_def]

@[simp] theorem pipeAuxFDeriv_neg_flux (P : PipeParams) (χ p : ℝ) :
    pipeAuxFDeriv P (-χ) p = pipeAuxFDeriv P χ p := by simp [pipeAuxFDeriv_def]

@[simp] theorem pipeAuxFDeriv2_neg_flux (P : PipeParams) (χ p : ℝ) :
    pipeAuxFDeriv2 P (-χ) p = pipeAuxFDeriv2 P χ p := by simp [pipeAuxFDeriv2_def]

/-- Positivity of $p^2 + \chi^2 R_{\mathrm{s}} T (1 + 2 \alpha p)$ on the subsonic pressure
interval. -/
theorem two_alpha_press_pos {P : PipeParams} (hP : IsPhysicalPipe P) {χ p : ℝ}
    (hp : p ∈ subsonicInterval P χ) :
    0 < p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p) := by
  rcases subsonicInterval_bounds hP hp with ⟨hsub, hcf, -⟩
  have hprod : 0 ≤ 2 * (χ ^ 2 * P.rsT) * (1 + P.agaAlpha * p) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg χ) hP.rsT_pos.le)) hcf.le
  linarith

/-- Derivative of $F(p; \chi)$ with respect to $p$ on $(0, 1 / |\alpha|)$. -/
theorem hasDerivAt_pipeAuxF_of_mem_Ioo {P : PipeParams} (hP : IsPhysicalPipe P) (χ : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) :
    HasDerivAt (pipeAuxF P χ) (pipeAuxFDeriv P χ p) p := by
  have hcf_pos : 0 < 1 + P.agaAlpha * p := by
    simpa [compFactor_def] using (compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2
  have hα_ne : P.agaAlpha ≠ 0 := hP.agaAlpha_neg.ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hcf_ne : 1 + P.agaAlpha * p ≠ 0 := hcf_pos.ne'
  have h1 : HasDerivAt (fun q ↦ (1 / P.agaAlpha) * q) (1 / P.agaAlpha) p :=
    hasDerivAt_congr ((hasDerivAt_id p).const_mul (1 / P.agaAlpha)) (mul_one _)
  have hlin : HasDerivAt (fun q ↦ 1 + P.agaAlpha * q) P.agaAlpha p :=
    hasDerivAt_congr (((hasDerivAt_id p).const_mul P.agaAlpha).const_add 1) (by ring)
  have hlog_abs : HasDerivAt (fun q ↦ Real.log |1 + P.agaAlpha * q|)
      (P.agaAlpha / (1 + P.agaAlpha * p)) p := by
    refine (hlin.log hcf_ne).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    have hq_cf : 0 < 1 + P.agaAlpha * q := by
      simpa [compFactor_def] using (compFactor_pos_iff hP.agaAlpha_neg q).mpr hq.2
    change Real.log |1 + P.agaAlpha * q| = Real.log (1 + P.agaAlpha * q)
    rw [abs_of_pos hq_cf]
  refine hasDerivAt_congr
    ((h1.add (hlog_abs.const_mul (χ ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2))).sub
      ((Real.hasDerivAt_log hp_ne).const_mul (χ ^ 2 * P.rsT))) ?_
  rw [pipeAuxFDeriv_def]; field_simp; ring

/-- Derivative of $F(p; \chi)$ on the subsonic pressure interval. -/
theorem hasDerivAt_pipeAuxF {P : PipeParams} (hP : IsPhysicalPipe P) {χ p : ℝ}
    (hp : p ∈ subsonicInterval P χ) : HasDerivAt (pipeAuxF P χ) (pipeAuxFDeriv P χ p) p :=
  hasDerivAt_pipeAuxF_of_mem_Ioo hP χ (subsonicInterval_subset_Ioo hP χ hp)

/-- Strict positivity $F'(p; \chi) > 0$ on the subsonic pressure interval. -/
theorem pipeAuxFDeriv_pos {P : PipeParams} (hP : IsPhysicalPipe P) {χ p : ℝ}
    (hp : p ∈ subsonicInterval P χ) : 0 < pipeAuxFDeriv P χ p := by
  rcases subsonicInterval_bounds hP hp with ⟨hsub, hcf, hp_pos⟩
  rw [pipeAuxFDeriv_def]; exact div_pos hsub (mul_pos hp_pos hcf)

/-- Derivative of $F'(p; \chi)$ with respect to $p$ on $(0, 1 / |\alpha|)$. -/
theorem hasDerivAt_pipeAuxFDeriv_of_mem_Ioo {P : PipeParams} (hP : IsPhysicalPipe P) (χ : ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) :
    HasDerivAt (pipeAuxFDeriv P χ) (pipeAuxFDeriv2 P χ p) p := by
  have hcf_pos : 0 < 1 + P.agaAlpha * p := by
    simpa [compFactor_def] using (compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hcf_ne : 1 + P.agaAlpha * p ≠ 0 := hcf_pos.ne'
  have hnum : HasDerivAt (fun q ↦ q ^ 2 - χ ^ 2 * P.rsT) (2 * p) p :=
    hasDerivAt_congr ((hasDerivAt_pow 2 p).sub_const (χ ^ 2 * P.rsT)) (by ring)
  have hlin : HasDerivAt (fun q ↦ 1 + P.agaAlpha * q) P.agaAlpha p :=
    hasDerivAt_congr (((hasDerivAt_id p).const_mul P.agaAlpha).const_add 1) (by ring)
  refine hasDerivAt_congr (hnum.div ((hasDerivAt_id p).mul hlin) (mul_ne_zero hp_ne hcf_ne)) ?_
  rw [pipeAuxFDeriv2_def]
  change (2 * p * (p * (1 + P.agaAlpha * p)) -
      (p ^ 2 - χ ^ 2 * P.rsT) * (1 * (1 + P.agaAlpha * p) + p * P.agaAlpha)) /
      (p * (1 + P.agaAlpha * p)) ^ 2 =
    (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) / (p ^ 2 * (1 + P.agaAlpha * p) ^ 2)
  field_simp; ring

/-- Derivative of $F'(p; \chi)$ on the subsonic pressure interval. -/
theorem hasDerivAt_pipeAuxFDeriv {P : PipeParams} (hP : IsPhysicalPipe P) {χ p : ℝ}
    (hp : p ∈ subsonicInterval P χ) :
    HasDerivAt (pipeAuxFDeriv P χ) (pipeAuxFDeriv2 P χ p) p :=
  hasDerivAt_pipeAuxFDeriv_of_mem_Ioo hP χ (subsonicInterval_subset_Ioo hP χ hp)

/-- Strict positivity $F''(p; \chi) > 0$ on the subsonic pressure interval. -/
theorem pipeAuxFDeriv2_pos {P : PipeParams} (hP : IsPhysicalPipe P) {χ p : ℝ}
    (hp : p ∈ subsonicInterval P χ) : 0 < pipeAuxFDeriv2 P χ p := by
  rcases subsonicInterval_bounds hP hp with ⟨-, hcf, hp_pos⟩
  rw [pipeAuxFDeriv2_def]
  exact div_pos (two_alpha_press_pos hP hp) (mul_pos (sq_pos_of_pos hp_pos) (sq_pos_of_pos hcf))

/-- Strict monotonicity of $F(\cdot; \chi)$ on the subsonic pressure interval. -/
theorem strictMonoOn_pipeAuxF {P : PipeParams} (hP : IsPhysicalPipe P) (χ : ℝ) :
    StrictMonoOn (pipeAuxF P χ) (subsonicInterval P χ) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hp ↦ (hasDerivAt_pipeAuxF hP hp).continuousAt.continuousWithinAt)
    (fun _ hp ↦ by
      rw [interior_Ioo] at hp; rw [(hasDerivAt_pipeAuxF hP hp).deriv]
      exact pipeAuxFDeriv_pos hP hp)

/-- Strict monotonicity of $F'(\cdot; \chi)$ on the subsonic pressure interval. -/
theorem strictMonoOn_pipeAuxFDeriv {P : PipeParams} (hP : IsPhysicalPipe P) (χ : ℝ) :
    StrictMonoOn (pipeAuxFDeriv P χ) (subsonicInterval P χ) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hp ↦ (hasDerivAt_pipeAuxFDeriv hP hp).continuousAt.continuousWithinAt)
    (fun _ hp ↦ by
      rw [interior_Ioo] at hp; rw [(hasDerivAt_pipeAuxFDeriv hP hp).deriv]
      exact pipeAuxFDeriv2_pos hP hp)

/-- Equivalence between the stationary isothermal momentum ODE
$\partial_x (p + \chi^2 / \rho(p)) = -\frac{1}{2} \theta \chi |\chi| / \rho(p)$ and the linear
potential ODE $\partial_x (F(p(x); \chi)) = -\frac{1}{2} R_{\mathrm{s}} T \chi |\chi| \theta$ for
any differentiable subsonic pressure profile $p(x)$. -/
theorem stationaryMomentumODE_iff {P : PipeParams} (hP : IsPhysicalPipe P) {χ x p' : ℝ}
    {p : ℝ → ℝ} (hp_sub : p x ∈ subsonicInterval P χ) (hp_deriv : HasDerivAt p p' x) :
    HasDerivAt (fun y ↦ p y + χ ^ 2 / eosDensity P (p y))
        (-(1 / 2 : ℝ) * P.scaledFriction * (χ * |χ|) / eosDensity P (p x)) x ↔
      HasDerivAt (fun y ↦ pipeAuxF P χ (p y))
        (-(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction) x := by
  have hIoo := subsonicInterval_subset_Ioo hP χ hp_sub
  rcases subsonicInterval_bounds hP hp_sub with ⟨-, hcf, hp_pos⟩
  have hρ_ne : eosDensity P (p x) ≠ 0 := (eosDensity_mem_Ioi hP hIoo).ne'
  have hp_ne : p x ≠ 0 := hp_pos.ne'
  have hcf_ne : 1 + P.agaAlpha * p x ≠ 0 := hcf.ne'
  have hcf_ne' : 1 + p x * P.agaAlpha ≠ 0 := by rwa [mul_comm] at hcf_ne
  have hrsT_ne : P.rsT ≠ 0 := hP.rsT_pos.ne'
  have hmom_q : HasDerivAt (fun q ↦ q + χ ^ 2 / eosDensity P q)
      ((p x ^ 2 - χ ^ 2 * P.rsT) / p x ^ 2) (p x) := by
    have hdiv := (hasDerivAt_const (p x) (χ ^ 2)).div (hasDerivAt_eosDensity hP hIoo) hρ_ne
    refine hasDerivAt_congr ((hasDerivAt_id (p x)).add hdiv) ?_
    rw [eosDensity_def, compFactor_def]
    have h1 : 1 / (P.rsT * (1 + P.agaAlpha * p x) ^ 2) /
        (p x / (P.rsT * (1 + P.agaAlpha * p x))) ^ 2 = P.rsT / p x ^ 2 := by
      field_simp [hcf_ne, hp_ne, hrsT_ne]
    change 1 + (0 * (p x / (P.rsT * (1 + P.agaAlpha * p x))) -
        χ ^ 2 * (1 / (P.rsT * (1 + P.agaAlpha * p x) ^ 2))) /
        (p x / (P.rsT * (1 + P.agaAlpha * p x))) ^ 2 = (p x ^ 2 - χ ^ 2 * P.rsT) / p x ^ 2
    rw [zero_mul, zero_sub, neg_div, mul_div_assoc, h1]; field_simp [hp_ne]; ring
  have hmom := hmom_q.comp x hp_deriv
  have hF := (hasDerivAt_pipeAuxF hP hp_sub).comp x hp_deriv
  constructor
  · intro h1
    have heq := hmom.unique h1
    refine hasDerivAt_congr hF ?_
    rw [pipeAuxFDeriv_def]; rw [eosDensity_def, compFactor_def] at heq
    calc
      (p x ^ 2 - χ ^ 2 * P.rsT) / (p x * (1 + P.agaAlpha * p x)) * p'
        = (((p x ^ 2 - χ ^ 2 * P.rsT) / p x ^ 2) * p') * (p x / (1 + P.agaAlpha * p x)) := by
          field_simp [hp_ne, hcf_ne, hcf_ne']
      _ = (-(1 / 2 : ℝ) * P.scaledFriction * (χ * |χ|) /
            (p x / (P.rsT * (1 + P.agaAlpha * p x)))) * (p x / (1 + P.agaAlpha * p x)) := by
          rw [heq]
      _ = -(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction := by
          field_simp [hp_ne, hcf_ne, hcf_ne', hrsT_ne]
  · intro h2
    have heq := hF.unique h2
    refine hasDerivAt_congr hmom ?_
    rw [eosDensity_def, compFactor_def]; rw [pipeAuxFDeriv_def] at heq
    calc
      ((p x ^ 2 - χ ^ 2 * P.rsT) / p x ^ 2) * p'
        = ((p x ^ 2 - χ ^ 2 * P.rsT) / (p x * (1 + P.agaAlpha * p x)) * p') *
            ((1 + P.agaAlpha * p x) / p x) := by field_simp [hp_ne, hcf_ne, hcf_ne']
      _ = (-(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction) *
            ((1 + P.agaAlpha * p x) / p x) := by rw [heq]
      _ = -(1 / 2 : ℝ) * P.scaledFriction * (χ * |χ|) /
            (p x / (P.rsT * (1 + P.agaAlpha * p x))) := by
          field_simp [hp_ne, hcf_ne, hcf_ne', hrsT_ne]

/-! ### Implicit pipe pressure $p(x, p_u, \chi)$ and joint strict Fréchet differentiability -/

/-- Existence of a subsonic outlet pressure $p \in (|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$
at position $x$ given subsonic inlet pressure $p_u$ and mass flux $\chi$. -/
def HasSubsonicOutlet (P : PipeParams) (x p_u χ : ℝ) : Prop :=
  p_u ∈ subsonicInterval P χ ∧
    ∃ p ∈ subsonicInterval P χ,
      pipeAuxF P χ p = pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x

theorem hasSubsonicOutlet_def (P : PipeParams) (x p_u χ : ℝ) :
    HasSubsonicOutlet P x p_u χ = (p_u ∈ subsonicInterval P χ ∧
      ∃ p ∈ subsonicInterval P χ,
        pipeAuxF P χ p =
          pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x) := rfl

@[simp, grind =]
theorem hasSubsonicOutlet_iff (P : PipeParams) (x p_u χ : ℝ) :
    HasSubsonicOutlet P x p_u χ ↔ p_u ∈ subsonicInterval P χ ∧
      ∃ p ∈ subsonicInterval P χ,
        pipeAuxF P χ p =
          pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x := Iff.rfl

/-- Uniqueness of the subsonic solution to the pressure potential equation. -/
theorem existsUnique_of_hasSubsonicOutlet {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    ∃! p, p ∈ subsonicInterval P χ ∧
      pipeAuxF P χ p =
        pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x := by
  rcases hOut.2 with ⟨p, hp_mem, hp_eq⟩
  exact ⟨p, ⟨hp_mem, hp_eq⟩, fun q ⟨hq_mem, hq_eq⟩ ↦
    (strictMonoOn_pipeAuxF hP χ).injOn hq_mem hp_mem (hq_eq.trans hp_eq.symm)⟩

/-- Monotonicity of subsonic solvability along the pipe: if a subsonic solution exists at $L$ and
$0 \le x \le L$, then a subsonic solution exists at $x$. -/
theorem hasSubsonicOutlet_of_le {P : PipeParams} (hP : IsPhysicalPipe P) {x L p_u χ : ℝ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hL : HasSubsonicOutlet P L p_u χ) :
    HasSubsonicOutlet P x p_u χ := by
  rcases hL with ⟨hpu, pL, hpL_mem, hpL_eq⟩
  refine ⟨hpu, ?_⟩
  set c := (1 / 2 : ℝ) * P.rsT * P.scaledFriction
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) hP.rsT_pos) hP.scaledFriction_pos
  have htarget_eq :
      pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x =
        pipeAuxF P χ p_u - c * (χ * |χ|) * x := by dsimp [c]; ring
  have hpL_eq' : pipeAuxF P χ pL = pipeAuxF P χ p_u - c * (χ * |χ|) * L := by
    rw [hpL_eq]; dsimp [c]; ring
  by_cases hχ : 0 ≤ χ
  · have hq : 0 ≤ c * (χ * |χ|) := mul_nonneg hc_pos.le (mul_nonneg hχ (abs_nonneg χ))
    have hcx_nonneg : 0 ≤ c * (χ * |χ|) * x := mul_nonneg hq hx0
    have hcx_le : c * (χ * |χ|) * x ≤ c * (χ * |χ|) * L := mul_le_mul_of_nonneg_left hxL hq
    have hpL_le_pu : pL ≤ p_u := by
      by_contra hlt; push Not at hlt
      have := (strictMonoOn_pipeAuxF hP χ) hpu hpL_mem hlt; linarith
    have hsub : Set.Icc pL p_u ⊆ subsonicInterval P χ :=
      fun q hq_mem ↦ ⟨lt_of_lt_of_le hpL_mem.1 hq_mem.1, lt_of_le_of_lt hq_mem.2 hpu.2⟩
    have hcont : ContinuousOn (pipeAuxF P χ) (Set.Icc pL p_u) :=
      fun q hq_mem ↦ (hasDerivAt_pipeAuxF hP (hsub hq_mem)).continuousAt.continuousWithinAt
    have hmem : pipeAuxF P χ p_u - c * (χ * |χ|) * x ∈
        Set.Icc (pipeAuxF P χ pL) (pipeAuxF P χ p_u) := ⟨by linarith, by linarith⟩
    rcases intermediate_value_Icc hpL_le_pu hcont hmem with ⟨p, hp_c, hp_v⟩
    exact ⟨p, hsub hp_c, by linarith⟩
  · push Not at hχ
    have hq : c * (χ * |χ|) < 0 :=
      mul_neg_of_pos_of_neg hc_pos (mul_neg_of_neg_of_pos hχ (abs_pos.mpr hχ.ne))
    have hcx_nonpos : c * (χ * |χ|) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq.le hx0
    have hcx_ge : c * (χ * |χ|) * L ≤ c * (χ * |χ|) * x := mul_le_mul_of_nonpos_left hxL hq.le
    have hpu_le_pL : p_u ≤ pL := by
      by_contra hlt; push Not at hlt
      have := (strictMonoOn_pipeAuxF hP χ) hpL_mem hpu hlt; linarith
    have hsub : Set.Icc p_u pL ⊆ subsonicInterval P χ :=
      fun q hq_mem ↦ ⟨lt_of_lt_of_le hpu.1 hq_mem.1, lt_of_le_of_lt hq_mem.2 hpL_mem.2⟩
    have hcont : ContinuousOn (pipeAuxF P χ) (Set.Icc p_u pL) :=
      fun q hq_mem ↦ (hasDerivAt_pipeAuxF hP (hsub hq_mem)).continuousAt.continuousWithinAt
    have hmem : pipeAuxF P χ p_u - c * (χ * |χ|) * x ∈
        Set.Icc (pipeAuxF P χ p_u) (pipeAuxF P χ pL) := ⟨by linarith, by linarith⟩
    rcases intermediate_value_Icc hpu_le_pL hcont hmem with ⟨p, hp_c, hp_v⟩
    exact ⟨p, hsub hp_c, by linarith⟩

/-- For nonpositive mass flux $\chi \le 0$ and $x \ge 0$, every subsonic inlet pressure
$p_u \in (|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$ automatically admits a subsonic pressure
solution at $x$, because $F(p; \chi) \to +\infty$ as $p \to (1 / |\alpha|)^-$. -/
theorem hasSubsonicOutlet_of_flux_nonpos {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hχ : χ ≤ 0) (hx : 0 ≤ x) (hpu : p_u ∈ subsonicInterval P χ) :
    HasSubsonicOutlet P x p_u χ := by
  refine ⟨hpu, ?_⟩
  have hα_neg : P.agaAlpha < 0 := hP.agaAlpha_neg
  have hα_ne : P.agaAlpha ≠ 0 := hα_neg.ne
  have hub_eq : 1 / |P.agaAlpha| = -1 / P.agaAlpha := by rw [hP.abs_agaAlpha]; ring
  rcases subsonicInterval_bounds hP hpu with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hpu_ub : p_u < -1 / P.agaAlpha := by linarith [hpu.2]
  have hp_sq_lt : p_u ^ 2 < 1 / P.agaAlpha ^ 2 := by
    have hsq := pow_lt_pow_left₀ hpu_ub hpu_pos.le (by norm_num : 2 ≠ 0)
    have hrhs : (-1 / P.agaAlpha) ^ 2 = 1 / P.agaAlpha ^ 2 := by ring
    rwa [hrhs] at hsq
  set c₁ := 1 / P.agaAlpha ^ 2 - χ ^ 2 * P.rsT
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  set target := pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x
  have hdrop_nonpos : (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hP.rsT_pos.le)
          (mul_nonpos_of_nonpos_of_nonneg hχ (abs_nonneg χ)))
        hP.scaledFriction_pos.le) hx
  have hpu_le_target : pipeAuxF P χ p_u ≤ target := by dsimp [target]; linarith
  set M := max 0 (target + 1 / P.agaAlpha ^ 2 + χ ^ 2 * P.rsT * Real.log (-1 / P.agaAlpha))
  set δ := min (1 + P.agaAlpha * p_u) (Real.exp (-M / c₁))
  have hδ_pos : 0 < δ := lt_min hcf_u (Real.exp_pos _)
  have hδ_le_cf : δ ≤ 1 + P.agaAlpha * p_u := min_le_left _ _
  set p₁ := (δ - 1) / P.agaAlpha
  have hpu_le_p₁ : p_u ≤ p₁ := by dsimp [p₁]; rw [le_div_iff_of_neg hα_neg]; linarith
  have hp₁_lt_ub : p₁ < 1 / |P.agaAlpha| := by
    rw [hub_eq]; dsimp [p₁]; exact div_lt_div_of_neg_of_lt hα_neg (by linarith)
  have hcf_p₁ : 1 + P.agaAlpha * p₁ = δ := by dsimp [p₁]; field_simp; ring
  have hlog_δ : Real.log δ ≤ -M / c₁ :=
    (Real.log_le_log hδ_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
  have hc₁_log : M ≤ -c₁ * Real.log δ := by
    have hmul := mul_le_mul_of_nonneg_left hlog_δ hc₁_pos.le
    have hrhs : c₁ * (-M / c₁) = -M := by field_simp [hc₁_pos.ne']
    linarith
  have hterm1 : -(1 / P.agaAlpha ^ 2) < (1 / P.agaAlpha) * p₁ := by
    have hmul := mul_lt_mul_of_neg_left (by linarith [hp₁_lt_ub] : p₁ < -1 / P.agaAlpha)
      (one_div_neg.mpr hα_neg)
    have hlhs : 1 / P.agaAlpha * (-1 / P.agaAlpha) = -(1 / P.agaAlpha ^ 2) := by ring
    rwa [hlhs] at hmul
  have hterm3 : χ ^ 2 * P.rsT * Real.log p₁ ≤ χ ^ 2 * P.rsT * Real.log (-1 / P.agaAlpha) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_lt_of_le hpu_pos hpu_le_p₁) (by linarith [hp₁_lt_ub]))
      (mul_nonneg (sq_nonneg χ) hP.rsT_pos.le)
  have htarget_le_p₁ : target ≤ pipeAuxF P χ p₁ := by
    have hM_ge : target + 1 / P.agaAlpha ^ 2 + χ ^ 2 * P.rsT * Real.log (-1 / P.agaAlpha) ≤ M :=
      le_max_right _ _
    rw [pipeAuxF_def, hcf_p₁, abs_of_pos hδ_pos]
    have hcoeff : (χ ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2) * Real.log δ = -c₁ * Real.log δ := by
      dsimp [c₁]; ring
    linarith
  have hsub : Set.Icc p_u p₁ ⊆ subsonicInterval P χ :=
    fun q hq_mem ↦ ⟨lt_of_lt_of_le hpu.1 hq_mem.1, lt_of_le_of_lt hq_mem.2 hp₁_lt_ub⟩
  have hcont : ContinuousOn (pipeAuxF P χ) (Set.Icc p_u p₁) :=
    fun q hq_mem ↦ (hasDerivAt_pipeAuxF hP (hsub hq_mem)).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc hpu_le_p₁ hcont ⟨hpu_le_target, htarget_le_p₁⟩ with ⟨p, hp_c, hp_v⟩
  exact ⟨p, hsub hp_c, hp_v⟩

theorem hasSubsonicOutlet_zero_x {P : PipeParams} {p_u χ : ℝ}
    (hpu : p_u ∈ subsonicInterval P χ) : HasSubsonicOutlet P 0 p_u χ := ⟨hpu, p_u, hpu, by ring⟩

theorem hasSubsonicOutlet_zero_flux {P : PipeParams} (x : ℝ) {p_u : ℝ}
    (hpu : p_u ∈ subsonicInterval P 0) : HasSubsonicOutlet P x p_u 0 := ⟨hpu, p_u, hpu, by simp⟩

/-- Implicitly defined gas pressure $p(x, p_u, \chi)$ along a pipe: the unique solution in
$(|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$ to $F(p; \chi) = F(p_u; \chi) - \frac{1}{2}
R_{\mathrm{s}} T \chi |\chi| \theta x$ when `IsPhysicalPipe P ∧ HasSubsonicOutlet P x p_u χ` holds,
and $0$ otherwise. -/
noncomputable def pipePressure (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  @dite ℝ (IsPhysicalPipe P ∧ HasSubsonicOutlet P x p_u χ) (Classical.dec _)
    (fun h ↦ h.2.2.choose) (fun _ ↦ 0)

theorem pipePressure_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressure P x p_u χ =
      @dite ℝ (IsPhysicalPipe P ∧ HasSubsonicOutlet P x p_u χ) (Classical.dec _)
        (fun h ↦ h.2.2.choose) (fun _ ↦ 0) := rfl

/-- When a subsonic outlet exists, `pipePressure P x p_u χ` belongs to `subsonicInterval P χ`. -/
theorem pipePressure_mem_subsonicInterval {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressure P x p_u χ ∈ subsonicInterval P χ := by
  rw [pipePressure_def]; split_ifs with h
  · exact h.2.2.choose_spec.1
  · exact False.elim (h ⟨hP, hOut⟩)

/-- Defining implicit equation $F(p(x, p_u, \chi); \chi) = F(p_u; \chi) - \frac{1}{2}
R_{\mathrm{s}} T \chi |\chi| \theta x$. -/
theorem pipeAuxF_pipePressure {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    pipeAuxF P χ (pipePressure P x p_u χ) =
      pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x := by
  rw [pipePressure_def]; split_ifs with h
  · exact h.2.2.choose_spec.2
  · exact False.elim (h ⟨hP, hOut⟩)

/-- Characterization of `pipePressure P x p_u χ` among subsonic candidate pressures. -/
theorem pipePressure_eq_iff {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ p : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) (hp : p ∈ subsonicInterval P χ) :
    pipePressure P x p_u χ = p ↔
      pipeAuxF P χ p =
        pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x :=
  ⟨fun h ↦ h ▸ pipeAuxF_pipePressure hP hOut,
    fun heq ↦ (strictMonoOn_pipeAuxF hP χ).injOn (pipePressure_mem_subsonicInterval hP hOut) hp
      ((pipeAuxF_pipePressure hP hOut).trans heq.symm)⟩

theorem pipePressure_zero_x {P : PipeParams} (hP : IsPhysicalPipe P) {p_u χ : ℝ}
    (hpu : p_u ∈ subsonicInterval P χ) : pipePressure P 0 p_u χ = p_u := by
  rw [pipePressure_eq_iff hP (hasSubsonicOutlet_zero_x hpu) hpu]; ring

theorem pipePressure_zero_flux {P : PipeParams} (hP : IsPhysicalPipe P) (x : ℝ) {p_u : ℝ}
    (hpu : p_u ∈ subsonicInterval P 0) : pipePressure P x p_u 0 = p_u := by
  rw [pipePressure_eq_iff hP (hasSubsonicOutlet_zero_flux x hpu) hpu]; simp

/-- Flow-reversal solvability: reversing mass flux $\chi \mapsto -\chi$ from the outlet pressure
$p(x, p_u, \chi)$ admits a subsonic solution. -/
theorem hasSubsonicOutlet_reverse {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasSubsonicOutlet P x (pipePressure P x p_u χ) (-χ) := by
  refine ⟨by simpa using pipePressure_mem_subsonicInterval hP hOut,
    p_u, by simpa using hOut.1, ?_⟩
  have heq := pipeAuxF_pipePressure hP hOut
  simp only [pipeAuxF_neg_flux, abs_neg]; linarith

/-- Pipe flow-reversal identity: $p(x, p(x, p_u, \chi), -\chi) = p_u$. -/
theorem pipePressure_reverse {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressure P x (pipePressure P x p_u χ) (-χ) = p_u := by
  rw [pipePressure_eq_iff hP (hasSubsonicOutlet_reverse hP hOut) (by simpa using hOut.1)]
  have heq := pipeAuxF_pipePressure hP hOut
  simp only [pipeAuxF_neg_flux, abs_neg]; linarith

/-- Closed-form partial derivative $\frac{\partial p}{\partial p_u}(x, p_u, \chi) =
\frac{F'(p_u; \chi)}{F'(p(x, p_u, \chi); \chi)}$. -/
noncomputable def pipePressureDerivPu (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  pipeAuxFDeriv P χ p_u / pipeAuxFDeriv P χ (pipePressure P x p_u χ)

theorem pipePressureDerivPu_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressureDerivPu P x p_u χ =
      pipeAuxFDeriv P χ p_u / pipeAuxFDeriv P χ (pipePressure P x p_u χ) := rfl

/-- Closed-form partial derivative $\frac{\partial p}{\partial \chi}(x, p_u, \chi)$ of outlet
pressure with respect to mass flux $\chi$. -/
noncomputable def pipePressureDerivFlux (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let p := pipePressure P x p_u χ
  (2 * χ * P.rsT * Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) -
      P.rsT * |χ| * P.scaledFriction * x) /
    pipeAuxFDeriv P χ p

theorem pipePressureDerivFlux_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressureDerivFlux P x p_u χ =
      (2 * χ * P.rsT *
          Real.log (((1 + P.agaAlpha * p_u) * pipePressure P x p_u χ) /
            ((1 + P.agaAlpha * pipePressure P x p_u χ) * p_u)) -
        P.rsT * |χ| * P.scaledFriction * x) /
        pipeAuxFDeriv P χ (pipePressure P x p_u χ) := rfl

/-- Closed-form partial derivative $\frac{\partial p}{\partial x}(x, p_u, \chi) =
\frac{-\frac{1}{2} R_{\mathrm{s}} T \chi |\chi| \theta}{F'(p(x, p_u, \chi); \chi)}$. -/
noncomputable def pipePressureDerivX (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  (-(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction) /
    pipeAuxFDeriv P χ (pipePressure P x p_u χ)

theorem pipePressureDerivX_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressureDerivX P x p_u χ =
      (-(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction) /
        pipeAuxFDeriv P χ (pipePressure P x p_u χ) := rfl

private theorem hasDerivAt_mul_abs (χ : ℝ) :
    HasDerivAt (fun q : ℝ ↦ q * |q|) (2 * |χ|) χ := by
  rcases lt_trichotomy 0 χ with hpos | rfl | hneg
  · rw [abs_of_pos hpos]
    refine (hasDerivAt_congr (hasDerivAt_pow 2 χ) (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with q hq; rw [abs_of_pos hq, sq]
  · rw [hasDerivAt_iff_isLittleO]; simp only [abs_zero, mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with q hq
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hq.le (abs_nonneg q)
  · have h : HasDerivAt (fun q : ℝ ↦ -(q ^ 2)) (-2 * χ) χ :=
      hasDerivAt_congr (hasDerivAt_pow 2 χ).neg (by ring)
    have habs : 2 * |χ| = -2 * χ := by rw [abs_of_neg hneg]; ring
    rw [habs]; refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with q hq; rw [abs_of_neg hq]; ring

private theorem hasStrictDerivAt_mul_abs (χ : ℝ) :
    HasStrictDerivAt (fun q : ℝ ↦ q * |q|) (2 * |χ|) χ :=
  @hasStrictDerivAt_of_hasDerivAt_of_continuousAt ℝ _ ℝ _ _ (fun q ↦ q * |q|)
    (fun q ↦ 2 * |q|) χ (Filter.Eventually.of_forall hasDerivAt_mul_abs)
    (continuous_const.mul continuous_abs).continuousAt

private theorem hasStrictFDerivAt_pipeAuxF_joint {P : PipeParams} (hP : IsPhysicalPipe P)
    {χ p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / |P.agaAlpha|)) :
    HasStrictFDerivAt (fun qp : ℝ × ℝ ↦ pipeAuxF P qp.1 qp.2)
      ((2 * χ * P.rsT * (Real.log (1 + P.agaAlpha * p) - Real.log p)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        pipeAuxFDeriv P χ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (χ, p) := by
  have hcf_pos : 0 < 1 + P.agaAlpha * p := by
    simpa [compFactor_def] using (compFactor_pos_iff hP.agaAlpha_neg p).mpr hp.2
  have hα_ne : P.agaAlpha ≠ 0 := hP.agaAlpha_neg.ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hcf_ne : 1 + P.agaAlpha * p ≠ 0 := hcf_pos.ne'
  have hfst : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (χ, p) :=
    hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (χ, p) :=
    hasStrictFDerivAt_snd
  have hq2 : HasStrictFDerivAt (fun qp : ℝ × ℝ ↦ qp.1 ^ 2)
      ((2 * χ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (χ, p) := by
    have hc : HasStrictFDerivAt (fun qp : ℝ × ℝ ↦ qp.1 * qp.1)
        ((2 * χ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (χ, p) :=
      hasStrictFDerivAt_congr (hfst.mul hfst) fun v ↦ by simp [two_mul, add_mul]
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun qp : ℝ × ℝ ↦ (sq qp.1).symm)
  have hq2_rsT : HasStrictFDerivAt (fun qp : ℝ × ℝ ↦ qp.1 ^ 2 * P.rsT)
      ((2 * χ * P.rsT) • ContinuousLinearMap.fst ℝ ℝ ℝ) (χ, p) :=
    hasStrictFDerivAt_congr (hq2.mul_const P.rsT) fun v ↦ by
      simp [mul_assoc, mul_comm, mul_left_comm]
  have hlin : HasStrictFDerivAt (fun qp : ℝ × ℝ ↦ 1 + P.agaAlpha * qp.2)
      (P.agaAlpha • ContinuousLinearMap.snd ℝ ℝ ℝ) (χ, p) :=
    hasStrictFDerivAt_congr ((hsnd.const_mul P.agaAlpha).const_add 1) fun v ↦ by simp
  have hlog_cf : HasStrictFDerivAt (fun qp : ℝ × ℝ ↦ Real.log (1 + P.agaAlpha * qp.2))
      ((P.agaAlpha / (1 + P.agaAlpha * p)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (χ, p) :=
    hasStrictFDerivAt_congr (hlin.log hcf_ne) fun v ↦ by simp [div_eq_inv_mul, mul_assoc]
  have hclean : HasStrictFDerivAt
      (fun qp : ℝ × ℝ ↦ (1 / P.agaAlpha) * qp.2 +
        (qp.1 ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2) * Real.log (1 + P.agaAlpha * qp.2) -
        qp.1 ^ 2 * P.rsT * Real.log qp.2)
      ((2 * χ * P.rsT * (Real.log (1 + P.agaAlpha * p) - Real.log p)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        pipeAuxFDeriv P χ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (χ, p) := by
    refine hasStrictFDerivAt_congr
      (((hsnd.const_mul (1 / P.agaAlpha)).add ((hq2_rsT.sub_const _).mul hlog_cf)).sub
        (hq2_rsT.mul (hsnd.log hp_ne))) fun v ↦ ?_
    change (1 / P.agaAlpha) * v.2 +
        ((χ ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2) * ((P.agaAlpha / (1 + P.agaAlpha * p)) * v.2) +
          Real.log (1 + P.agaAlpha * p) * ((2 * χ * P.rsT) * v.1)) -
        ((χ ^ 2 * P.rsT) * (p⁻¹ * v.2) + Real.log p * ((2 * χ * P.rsT) * v.1)) =
      (2 * χ * P.rsT * (Real.log (1 + P.agaAlpha * p) - Real.log p)) * v.1 +
        pipeAuxFDeriv P χ p * v.2
    rw [pipeAuxFDeriv_def]; field_simp; ring
  have hev_F : (fun qp : ℝ × ℝ ↦ (1 / P.agaAlpha) * qp.2 +
      (qp.1 ^ 2 * P.rsT - 1 / P.agaAlpha ^ 2) * Real.log (1 + P.agaAlpha * qp.2) -
      qp.1 ^ 2 * P.rsT * Real.log qp.2) =ᶠ[nhds (χ, p)]
      (fun qp : ℝ × ℝ ↦ pipeAuxF P qp.1 qp.2) := by
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (1 / |P.agaAlpha|)) :=
      isOpen_univ.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨trivial, hp⟩] with qp hqp
    have hqp_cf : 0 < 1 + P.agaAlpha * qp.2 := by
      simpa [compFactor_def] using (compFactor_pos_iff hP.agaAlpha_neg qp.2).mpr hqp.2.2
    change _ = pipeAuxF P qp.1 qp.2
    rw [pipeAuxF_def, abs_of_pos hqp_cf]
  exact hclean.congr_of_eventuallyEq hev_F

private noncomputable def pipeImplicitCLE (a_x a_pu a_q d_p : ℝ) (hd : d_p ≠ 0) :
    ((ℝ × ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ × ℝ) × ℝ) where
  toFun v := (v.1, a_x * v.1.1 + a_pu * v.1.2.1 + a_q * v.1.2.2 + d_p * v.2)
  invFun w := (w.1, (w.2 - a_x * w.1.1 - a_pu * w.1.2.1 - a_q * w.1.2.2) / d_p)
  map_add' v w := by ext <;> simp; ring
  map_smul' r v := by ext <;> simp; ring
  left_inv v := by ext <;> simp; field_simp; ring
  right_inv w := by ext <;> simp; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Openness of the subsonic solvability condition `HasSubsonicOutlet` jointly in $(x, p_u, \chi)$
and joint strict Fréchet differentiability of `(x, p_u, χ) ↦ pipePressure P x p_u χ`. -/
theorem hasStrictFDerivAt_pipePressure_all {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    (∀ᶠ u : ℝ × ℝ × ℝ in nhds (x, p_u, χ), HasSubsonicOutlet P u.1 u.2.1 u.2.2) ∧
      HasStrictFDerivAt (fun u : ℝ × ℝ × ℝ ↦ pipePressure P u.1 u.2.1 u.2.2)
        (pipePressureDerivX P x p_u χ • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
          pipePressureDerivPu P x p_u χ •
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
          pipePressureDerivFlux P x p_u χ •
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (x, p_u, χ) := by
  set p₀ := pipePressure P x p_u χ
  have hp₀_sub : p₀ ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  have hpu_sub : p_u ∈ subsonicInterval P χ := hOut.1
  have hp₀_Ioo := subsonicInterval_subset_Ioo hP χ hp₀_sub
  have hpu_Ioo := subsonicInterval_subset_Ioo hP χ hpu_sub
  rcases subsonicInterval_bounds hP hp₀_sub with ⟨-, hcf_p₀, hp₀_pos⟩
  rcases subsonicInterval_bounds hP hpu_sub with ⟨-, hcf_pu, hpu_pos⟩
  set d_p := pipeAuxFDeriv P χ p₀
  have hd_ne : d_p ≠ 0 := (pipeAuxFDeriv_pos hP hp₀_sub).ne'
  set a_x := (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction
  set a_pu := -pipeAuxFDeriv P χ p_u
  set a_q := 2 * χ * P.rsT * ((Real.log (1 + P.agaAlpha * p₀) - Real.log p₀) -
      (Real.log (1 + P.agaAlpha * p_u) - Real.log p_u)) + P.rsT * |χ| * P.scaledFriction * x
  set Φ : ((ℝ × ℝ × ℝ) × ℝ) → ((ℝ × ℝ × ℝ) × ℝ) := fun v ↦
    (v.1, pipeAuxF P v.1.2.2 v.2 - pipeAuxF P v.1.2.2 v.1.2.1 +
      ((1 / 2 : ℝ) * P.rsT * P.scaledFriction * (v.1.2.2 * |v.1.2.2|)) * v.1.1)
  set z₀ : (ℝ × ℝ × ℝ) × ℝ := ((x, p_u, χ), p₀)
  have hΦ_z₀ : Φ z₀ = ((x, p_u, χ), 0) := by
    ext <;> simp only [Φ, z₀]
    have heq := pipeAuxF_pipePressure hP hOut
    change pipeAuxF P χ p₀ - pipeAuxF P χ p_u +
      ((1 / 2 : ℝ) * P.rsT * P.scaledFriction * (χ * |χ|)) * x = 0
    linarith
  set L := pipeImplicitCLE a_x a_pu a_q d_p hd_ne
  have hΦ_deriv : HasStrictFDerivAt Φ (L : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) × ℝ)) z₀ := by
    set π₁ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.fst ℝ _ _
    set π_p : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
    set π_x : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp π₁
    set π_pu : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp π₁)
    set π_q : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp π₁)
    have hπ₁ : HasStrictFDerivAt Prod.fst π₁ z₀ := hasStrictFDerivAt_fst
    have hπ_p : HasStrictFDerivAt Prod.snd π_p z₀ := hasStrictFDerivAt_snd
    have hπ_x : HasStrictFDerivAt (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.1) π_x z₀ :=
      hasStrictFDerivAt_fst.comp z₀ hπ₁
    have hπ_yz := hasStrictFDerivAt_snd.comp z₀ hπ₁
    have hπ_pu : HasStrictFDerivAt (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.2.1) π_pu z₀ :=
      hasStrictFDerivAt_fst.comp z₀ hπ_yz
    have hπ_q : HasStrictFDerivAt (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.2.2) π_q z₀ :=
      hasStrictFDerivAt_snd.comp z₀ hπ_yz
    have hF_p := (hasStrictFDerivAt_pipeAuxF_joint hP hp₀_Ioo).comp z₀ (hπ_q.prodMk hπ_p)
    have hF_pu := (hasStrictFDerivAt_pipeAuxF_joint hP hpu_Ioo).comp z₀ (hπ_q.prodMk hπ_pu)
    have hqabs_c := (hasStrictDerivAt_mul_abs χ).comp_hasStrictFDerivAt z₀ hπ_q
    have hqabs : HasStrictFDerivAt (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.2.2 * |v.1.2.2|)
        ((2 * |χ|) • π_q) z₀ := hasStrictFDerivAt_congr hqabs_c fun v ↦ by simp [mul_comm]
    have hfric := (hqabs.const_mul ((1 / 2 : ℝ) * P.rsT * P.scaledFriction)).mul hπ_x
    refine hasStrictFDerivAt_congr (hπ₁.prodMk ((hF_p.sub hF_pu).add hfric)) fun v ↦ ?_
    ext <;> try rfl
    change (2 * χ * P.rsT * (Real.log (1 + P.agaAlpha * p₀) - Real.log p₀)) * v.1.2.2 +
        pipeAuxFDeriv P χ p₀ * v.2 -
        ((2 * χ * P.rsT * (Real.log (1 + P.agaAlpha * p_u) - Real.log p_u)) * v.1.2.2 +
          pipeAuxFDeriv P χ p_u * v.1.2.1) +
        (((1 / 2 : ℝ) * P.rsT * P.scaledFriction * (χ * |χ|)) * v.1.1 +
          x * (((1 / 2 : ℝ) * P.rsT * P.scaledFriction) * ((2 * |χ|) * v.1.2.2))) =
      a_x * v.1.1 + a_pu * v.1.2.1 + a_q * v.1.2.2 + d_p * v.2
    dsimp [a_x, a_pu, a_q, d_p]; ring
  have hinv := hΦ_deriv.to_localInverse; rw [hΦ_z₀] at hinv
  have hι : HasStrictFDerivAt (fun u : ℝ × ℝ × ℝ ↦ (u, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).prod (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) (x, p_u, χ) :=
    (hasStrictFDerivAt_id (x, p_u, χ)).prodMk (hasStrictFDerivAt_const 0 (x, p_u, χ))
  set ψ : (ℝ × ℝ × ℝ) → ℝ := fun u ↦ (hΦ_deriv.localInverse Φ L z₀ (u, 0)).2
  have hψ_deriv : HasStrictFDerivAt ψ _ (x, p_u, χ) :=
    hasStrictFDerivAt_snd.comp (x, p_u, χ) (hinv.comp (x, p_u, χ) hι)
  have hright_ev : ∀ᶠ u : ℝ × ℝ × ℝ in nhds (x, p_u, χ),
      Φ (hΦ_deriv.localInverse Φ L z₀ (u, 0)) = (u, 0) := by
    have hr := hΦ_deriv.eventually_right_inverse; rw [hΦ_z₀] at hr
    exact hι.hasFDerivAt.continuousAt.eventually hr
  have hψ_cont : ContinuousAt ψ (x, p_u, χ) := hψ_deriv.hasFDerivAt.continuousAt
  have hψ_at : ψ (x, p_u, χ) = p₀ := by
    have hl := hΦ_deriv.localInverse_apply_image; rw [hΦ_z₀] at hl; exact congr_arg Prod.snd hl
  have hU_pu : ∀ᶠ u : ℝ × ℝ × ℝ in nhds (x, p_u, χ), u.2.1 ∈ subsonicInterval P u.2.2 := by
    have hc1 : Continuous (fun u : ℝ × ℝ × ℝ ↦ |u.2.2| * Real.sqrt P.rsT - u.2.1) :=
      ((continuous_abs.comp (continuous_snd.comp continuous_snd)).mul continuous_const).sub
        (continuous_fst.comp continuous_snd)
    have hc2 : Continuous (fun u : ℝ × ℝ × ℝ ↦ u.2.1 - 1 / |P.agaAlpha|) :=
      (continuous_fst.comp continuous_snd).sub continuous_const
    filter_upwards [(isOpen_Iio.preimage hc1).mem_nhds (sub_neg.mpr hpu_sub.1),
      (isOpen_Iio.preimage hc2).mem_nhds (sub_neg.mpr hpu_sub.2)] with u hu1 hu2
    exact ⟨sub_neg.mp hu1, sub_neg.mp hu2⟩
  have hU_p : ∀ᶠ u : ℝ × ℝ × ℝ in nhds (x, p_u, χ), ψ u ∈ subsonicInterval P u.2.2 := by
    have hc1 : ContinuousAt (fun u : ℝ × ℝ × ℝ ↦ |u.2.2| * Real.sqrt P.rsT - ψ u) (x, p_u, χ) :=
      (((continuous_abs.comp (continuous_snd.comp continuous_snd)).mul
        continuous_const).continuousAt).sub hψ_cont
    have hc2 : ContinuousAt (fun u : ℝ × ℝ × ℝ ↦ ψ u - 1 / |P.agaAlpha|) (x, p_u, χ) :=
      hψ_cont.sub continuousAt_const
    have hb1 : |χ| * Real.sqrt P.rsT - ψ (x, p_u, χ) < 0 := by
      rw [hψ_at]; exact sub_neg.mpr hp₀_sub.1
    have hb2 : ψ (x, p_u, χ) - 1 / |P.agaAlpha| < 0 := by
      rw [hψ_at]; exact sub_neg.mpr hp₀_sub.2
    filter_upwards [hc1.eventually (isOpen_Iio.mem_nhds hb1),
      hc2.eventually (isOpen_Iio.mem_nhds hb2)] with u hu1 hu2
    exact ⟨sub_neg.mp hu1, sub_neg.mp hu2⟩
  have hev_all : ∀ᶠ u : ℝ × ℝ × ℝ in nhds (x, p_u, χ),
      HasSubsonicOutlet P u.1 u.2.1 u.2.2 ∧ pipePressure P u.1 u.2.1 u.2.2 = ψ u := by
    filter_upwards [hright_ev, hU_pu, hU_p] with u hΦu hu_pu hu_p
    have hf1 : (hΦ_deriv.localInverse Φ L z₀ (u, 0)).1 = u := congr_arg Prod.fst hΦu
    have hs := congr_arg Prod.snd hΦu; dsimp [Φ, ψ] at hs; rw [hf1] at hs
    have heq_u : pipeAuxF P u.2.2 (ψ u) = pipeAuxF P u.2.2 u.2.1 -
        (1 / 2 : ℝ) * P.rsT * (u.2.2 * |u.2.2|) * P.scaledFriction * u.1 := by linarith
    have hOut_u : HasSubsonicOutlet P u.1 u.2.1 u.2.2 := ⟨hu_pu, ψ u, hu_p, heq_u⟩
    exact ⟨hOut_u, (pipePressure_eq_iff hP hOut_u hu_p).mpr heq_u⟩
  refine ⟨hev_all.mono fun _ h ↦ h.1, ?_⟩
  have hev_eq : ψ =ᶠ[nhds (x, p_u, χ)] (fun u : ℝ × ℝ × ℝ ↦ pipePressure P u.1 u.2.1 u.2.2) :=
    hev_all.mono fun _ h ↦ h.2.symm
  refine hasStrictFDerivAt_congr (hψ_deriv.congr_of_eventuallyEq hev_eq) fun u ↦ ?_
  have hlog_eq : Real.log (((1 + P.agaAlpha * p_u) * p₀) / ((1 + P.agaAlpha * p₀) * p_u)) =
      (Real.log (1 + P.agaAlpha * p_u) - Real.log p_u) -
        (Real.log (1 + P.agaAlpha * p₀) - Real.log p₀) := by
    rw [Real.log_div (mul_pos hcf_pu hp₀_pos).ne' (mul_pos hcf_p₀ hpu_pos).ne',
      Real.log_mul hcf_pu.ne' hp₀_pos.ne', Real.log_mul hcf_p₀.ne' hpu_pos.ne']; ring
  change (0 - a_x * u.1 - a_pu * u.2.1 - a_q * u.2.2) / d_p =
    pipePressureDerivX P x p_u χ * u.1 + pipePressureDerivPu P x p_u χ * u.2.1 +
      pipePressureDerivFlux P x p_u χ * u.2.2
  rw [pipePressureDerivX_def, pipePressureDerivPu_def, pipePressureDerivFlux_def]
  dsimp [a_x, a_pu, a_q, d_p, p₀]; rw [hlog_eq]; field_simp; ring

/-- Openness of `HasSubsonicOutlet P x p_u χ` around any subsonic state `(x, p_u, χ)`. -/
theorem eventually_hasSubsonicOutlet {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    ∀ᶠ u : ℝ × ℝ × ℝ in nhds (x, p_u, χ), HasSubsonicOutlet P u.1 u.2.1 u.2.2 :=
  (hasStrictFDerivAt_pipePressure_all hP hOut).1

/-- Openness of `HasSubsonicOutlet` in the inlet-pressure argument `p_u`. -/
theorem eventually_hasSubsonicOutlet_pu {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    ∀ᶠ u : ℝ in nhds p_u, HasSubsonicOutlet P x u χ := by
  have hin : ContinuousAt (fun u : ℝ ↦ (x, (u, χ))) p_u :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  exact hin.eventually (eventually_hasSubsonicOutlet hP hOut)

/-- Openness of `HasSubsonicOutlet` in the mass-flux argument `χ`. -/
theorem eventually_hasSubsonicOutlet_flux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    ∀ᶠ q : ℝ in nhds χ, HasSubsonicOutlet P x p_u q := by
  have hin : ContinuousAt (fun q : ℝ ↦ (x, (p_u, q))) χ :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  exact hin.eventually (eventually_hasSubsonicOutlet hP hOut)

/-- Joint strict Fréchet differentiability of `(p_u, χ) ↦ pipePressure P x p_u χ` at every
subsonic state `(p_u, χ)`, including across zero mass flux $\chi = 0$. -/
theorem hasStrictFDerivAt_pipePressure {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasStrictFDerivAt (fun uq : ℝ × ℝ ↦ pipePressure P x uq.1 uq.2)
      (pipePressureDerivPu P x p_u χ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pipePressureDerivFlux P x p_u χ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p_u, χ) := by
  have hin : HasStrictFDerivAt (fun uq : ℝ × ℝ ↦ (x, uq))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (p_u, χ) :=
    (hasStrictFDerivAt_const x (p_u, χ)).prodMk (hasStrictFDerivAt_id (p_u, χ))
  exact hasStrictFDerivAt_congr (((hasStrictFDerivAt_pipePressure_all hP hOut).2).comp (p_u, χ) hin)
    fun v ↦ by simp

/-- Joint Fréchet differentiability of `(p_u, χ) ↦ pipePressure P x p_u χ` at every subsonic
state `(p_u, χ)`. -/
theorem hasFDerivAt_pipePressure {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasFDerivAt (fun uq : ℝ × ℝ ↦ pipePressure P x uq.1 uq.2)
      (pipePressureDerivPu P x p_u χ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pipePressureDerivFlux P x p_u χ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p_u, χ) :=
  (hasStrictFDerivAt_pipePressure hP hOut).hasFDerivAt

theorem continuousAt_pipePressure {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    ContinuousAt (fun uq : ℝ × ℝ ↦ pipePressure P x uq.1 uq.2) (p_u, χ) :=
  (hasFDerivAt_pipePressure hP hOut).continuousAt

/-! ### First-order partial derivatives and pressure-drop sign laws -/

/-- Partial derivative of `pipePressure P x p_u χ` with respect to inlet pressure `p_u`. -/
theorem hasDerivAt_pipePressure_pu {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun u ↦ pipePressure P x u χ) (pipePressureDerivPu P x p_u χ) p_u := by
  have hin : HasDerivAt (fun u : ℝ ↦ (u, χ)) (1, 0) p_u :=
    (hasDerivAt_id p_u).prodMk (hasDerivAt_const p_u χ)
  have hcomp := (hasFDerivAt_pipePressure hP hOut).comp_hasDerivAt p_u hin
  exact hasDerivAt_congr hcomp (by simp)

/-- Partial derivative of `pipePressure P x p_u χ` with respect to mass flux `χ` (including at
`χ = 0`). -/
theorem hasDerivAt_pipePressure_flux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun q ↦ pipePressure P x p_u q) (pipePressureDerivFlux P x p_u χ) χ := by
  have hin : HasDerivAt (fun q : ℝ ↦ (p_u, q)) (0, 1) χ :=
    (hasDerivAt_const χ p_u).prodMk (hasDerivAt_id χ)
  have hcomp := (hasFDerivAt_pipePressure hP hOut).comp_hasDerivAt χ hin
  exact hasDerivAt_congr hcomp (by simp)

/-- Partial derivative of `pipePressure P x p_u χ` with respect to position `x`. -/
theorem hasDerivAt_pipePressure_x {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun y ↦ pipePressure P y p_u χ) (pipePressureDerivX P x p_u χ) x := by
  have hin : HasDerivAt (fun y : ℝ ↦ (y, (p_u, χ))) (1, (0, 0)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (p_u, χ))
  have hcomp := ((hasStrictFDerivAt_pipePressure_all hP hOut).2).hasFDerivAt.comp_hasDerivAt x hin
  exact hasDerivAt_congr hcomp (by simp)

/-- Strict positivity $\frac{\partial p}{\partial p_u}(x, p_u, \chi) > 0$. -/
theorem pipePressureDerivPu_pos {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    0 < pipePressureDerivPu P x p_u χ :=
  div_pos (pipeAuxFDeriv_pos hP hOut.1)
    (pipeAuxFDeriv_pos hP (pipePressure_mem_subsonicInterval hP hOut))

/-- Sign of $\frac{\partial p}{\partial x}(x, p_u, \chi)$: opposite to the sign of $\chi$. -/
theorem pipePressureDerivX_sign {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    Real.sign (pipePressureDerivX P x p_u χ) = -Real.sign χ := by
  have hden := pipeAuxFDeriv_pos hP (pipePressure_mem_subsonicInterval hP hOut)
  rcases lt_trichotomy 0 χ with hpos | rfl | hneg
  · have hnum : -(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction < 0 := by
      have hq : 0 < χ * |χ| := mul_pos hpos (abs_pos.mpr hpos.ne')
      have hc : 0 < (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction :=
        mul_pos (mul_pos (mul_pos (by norm_num) hP.rsT_pos) hq) hP.scaledFriction_pos
      linarith
    rw [pipePressureDerivX_def, Real.sign_of_neg (div_neg_of_neg_of_pos hnum hden),
      Real.sign_of_pos hpos]
  · simp [pipePressureDerivX_def]
  · have hnum : 0 < -(1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction := by
      have hq : χ * |χ| < 0 := mul_neg_of_neg_of_pos hneg (abs_pos.mpr hneg.ne)
      have hc : (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hP.rsT_pos) hq)
          hP.scaledFriction_pos
      linarith
    rw [pipePressureDerivX_def, Real.sign_of_pos (div_pos hnum hden), Real.sign_of_neg hneg]
    norm_num

/-- Pressure comparison for positive mass flux: if $x > 0$ and $\chi > 0$, then
$p(x, p_u, \chi) < p_u$. -/
theorem pipePressure_lt_pu_of_flux_pos {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : 0 < χ) (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressure P x p_u χ < p_u := by
  have heq := pipeAuxF_pipePressure hP hOut
  have hdrop : 0 < (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hP.rsT_pos)
      (mul_pos hχ (abs_pos.mpr hχ.ne'))) hP.scaledFriction_pos) hx
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq_p | hlt_p
  · rw [← heq_p] at heq; linarith
  · have := (strictMonoOn_pipeAuxF hP χ) hOut.1 (pipePressure_mem_subsonicInterval hP hOut) hlt_p
    linarith

/-- Pressure comparison for negative mass flux: if $x > 0$ and $\chi < 0$, then
$p_u < p(x, p_u, \chi)$. -/
theorem pu_lt_pipePressure_of_flux_neg {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ < 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    p_u < pipePressure P x p_u χ := by
  have heq := pipeAuxF_pipePressure hP hOut
  have hdrop : (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * x < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hP.rsT_pos)
          (mul_neg_of_neg_of_pos hχ (abs_pos.mpr hχ.ne)))
        hP.scaledFriction_pos) hx
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq_p | hlt_p
  · rw [heq_p] at heq; linarith
  · have := (strictMonoOn_pipeAuxF hP χ) (pipePressure_mem_subsonicInterval hP hOut) hOut.1 hlt_p
    linarith

/-- Sign identity $\mathrm{sign}(p_u - p(x, p_u, \chi)) = \mathrm{sign}(\chi)$ for $x > 0$. -/
theorem sign_pu_sub_pipePressure {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hOut : HasSubsonicOutlet P x p_u χ) :
    Real.sign (p_u - pipePressure P x p_u χ) = Real.sign χ := by
  rcases lt_trichotomy 0 χ with hpos | rfl | hneg
  · rw [Real.sign_of_pos (sub_pos.mpr (pipePressure_lt_pu_of_flux_pos hP hx hpos hOut)),
      Real.sign_of_pos hpos]
  · rw [pipePressure_zero_flux hP x hOut.1, sub_self, Real.sign_zero]
  · rw [Real.sign_of_neg (sub_neg.mpr (pu_lt_pipePressure_of_flux_neg hP hx hneg hOut)),
      Real.sign_of_neg hneg]

/-- Vanishing of $\frac{\partial p}{\partial \chi}(x, p_u, 0) = 0$. -/
@[simp]
theorem pipePressureDerivFlux_zero {P : PipeParams} (x p_u : ℝ) :
    pipePressureDerivFlux P x p_u 0 = 0 := by simp [pipePressureDerivFlux_def]

/-- Strict negativity $\frac{\partial p}{\partial \chi}(x, p_u, \chi) < 0$ for $x > 0$ and
$\chi \ne 0$. -/
theorem pipePressureDerivFlux_neg {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ ≠ 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFlux P x p_u χ < 0 := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨-, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨-, hcf_u, hpu_pos⟩
  have hden_pos : 0 < pipeAuxFDeriv P χ p := pipeAuxFDeriv_pos hP hp_sub
  have hfric_pos : 0 < P.rsT * |χ| * P.scaledFriction * x :=
    mul_pos (mul_pos (mul_pos hP.rsT_pos (abs_pos.mpr hχ)) hP.scaledFriction_pos) hx
  rw [pipePressureDerivFlux_def]
  refine div_neg_of_neg_of_pos ?_ hden_pos
  rcases lt_or_gt_of_ne hχ with hneg | hpos
  · have hlt : p_u < p := pu_lt_pipePressure_of_flux_neg hP hx hneg hOut
    have hnum_gt : (1 + P.agaAlpha * p) * p_u < (1 + P.agaAlpha * p_u) * p := by nlinarith
    have hlog_pos : 0 < Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) :=
      Real.log_pos ((one_lt_div (mul_pos hcf_p hpu_pos)).mpr hnum_gt)
    have h1 : 2 * χ * P.rsT *
        Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hP.rsT_pos) hlog_pos
    linarith
  · have hlt : p < p_u := pipePressure_lt_pu_of_flux_pos hP hx hpos hOut
    have hnum_lt : (1 + P.agaAlpha * p_u) * p < (1 + P.agaAlpha * p) * p_u := by nlinarith
    have hdiv_pos : 0 < ((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u) :=
      div_pos (mul_pos hcf_u hp_pos) (mul_pos hcf_p hpu_pos)
    have hlog_neg : Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) < 0 :=
      Real.log_neg hdiv_pos ((div_lt_one (mul_pos hcf_p hpu_pos)).mpr hnum_lt)
    have h1 : 2 * χ * P.rsT *
        Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) hP.rsT_pos) hlog_neg
    linarith

end Papers.arxiv_2208_06444
