module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtang Ma, Zhengyang Lu, Zhenyu Cui,
   "Delta family approach for the stochastic control problems of utility maximization",
   arXiv:2202.12745 (v1), https://arxiv.org/abs/2202.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Control and Stopping Under Stochastic Local Volatility Models

This module formalizes Section 3.3 of Ma, Lu, and Cui (`arXiv:2202.12745v1`), covering mixed
stochastic optimal control and discretionary stopping under general stochastic local volatility
(SLV) models via operator splitting and the delta family expansion.

## Main declarations

- `Papers.arxiv_2202_12745.SLVModel`: Parametric specification of a stochastic local volatility
  model $(\omega, \eta, \Gamma, \beta, \zeta)$.
- `Papers.arxiv_2202_12745.hestonSLVModel`, `Papers.arxiv_2202_12745.fourTwoSLVModel`, and
  `Papers.arxiv_2202_12745.alphaHyperSLVModel`: The three canonical SLV instances in Remark 3.1
  (Heston, $4/2$, and $\alpha$-Hypergeometric models).
- `Papers.arxiv_2202_12745.slvGenerator`, `Papers.arxiv_2202_12745.slvGeneratorCorr`, and
  `Papers.arxiv_2202_12745.slvOptimalStrategy`: Infinitesimal generator of the wealth-asset-
  variance process and the sign-corrected closed-form optimal portfolio strategy, with proof of
  strict global quadratic maximization (`slvGeneratorCorr_le_optimal`).
- `Papers.arxiv_2202_12745.IsComplementaritySolution`,
  `Papers.arxiv_2202_12745.operatorSplittingStep`,
  `Papers.arxiv_2202_12745.operatorSplittingStep_isComplementaritySolution`, and
  `Papers.arxiv_2202_12745.operatorSplittingStep_unique`: Existence, uniqueness, and
  monotonicity of the exact linear complementarity projection in the operator-splitting step.
- `Papers.arxiv_2202_12745.slvStoppingPredictStep`,
  `Papers.arxiv_2202_12745.slvStoppingSingleStep`,
  `Papers.arxiv_2202_12745.slvStoppingBackwardCoeffs`, and
  `Papers.arxiv_2202_12745.slvStoppingStrategy`: Full three-dimensional delta family backward
  recursion (Algorithm 5) with terminal conditions $V^N, \psi^N = 0$ and concrete parameters for
  Example 3.3.

## Source correspondence

- `Cui-Ma-HJB-ver8.1.tex`, Section 3.3, Remark 3.1 (Equations (3.21)–(3.23)), Equations
  (3.24)–(3.36)
  (HJB variational inequality, nonlinear complementarity system, operator splitting, and optimal
  strategy), Algorithm 5 (Equations (3.38)–(3.39)), and Example 3.3 (Equation (3.37)).
- See `README.md` (`## Formalization Notes`) for the sign/derivative corrections to Equation
  (3.36), Algorithm 5 branch/payoff/step-size repairs, and the repaired `(1 / 2) * m.zeta v ^ 2`
  variance diffusion coefficient after Equation (3.24).
-/

public section

namespace Papers.arxiv_2202_12745

open MeasureTheory

section SLVModels

/-- Coefficient functions defining a stochastic local volatility (SLV) model
`dS_t / S_t = ω(S_t, V_t) dt + η(V_t) Γ(S_t) dW_t^1`,
`dV_t = β(V_t) dt + ζ(V_t) dW_t^2` (Section 3.3). -/
@[ext]
structure SLVModel where
  /-- Drift coefficient `ω(s, v)` of the risky asset price. -/
  omega : ℝ → ℝ → ℝ
  /-- Volatility-of-asset factor `η(v)` depending on the variance state `v`. -/
  eta : ℝ → ℝ
  /-- Local-volatility factor `Γ(s)` depending on the asset price `s`. -/
  gamma : ℝ → ℝ
  /-- Drift coefficient `β(v)` of the variance process. -/
  beta : ℝ → ℝ
  /-- Diffusion coefficient `ζ(v)` of the variance process. -/
  zeta : ℝ → ℝ

/-- Heston stochastic volatility model as a special case of `SLVModel` (Remark 3.1 (i),
Equation (3.21)). -/
@[expose] noncomputable def hestonSLVModel (r lam kappa theta sigma : ℝ) : SLVModel where
  omega := fun s v ↦ (r + lam * v) * s
  eta := fun v ↦ Real.sqrt v
  gamma := fun s ↦ s
  beta := fun v ↦ kappa * (theta - v)
  zeta := fun v ↦ sigma * Real.sqrt v

/-- Grasselli's $4/2$ stochastic volatility model as a special case of `SLVModel` (Remark 3.1 (ii),
Equation (3.22)). -/
@[expose] noncomputable def fourTwoSLVModel (r lam kappa theta sigma a b : ℝ) : SLVModel where
  omega := fun s v ↦ (r + lam * v) * s
  eta := fun v ↦ a * Real.sqrt v + b / Real.sqrt v
  gamma := fun s ↦ s
  beta := fun v ↦ kappa * (theta - v)
  zeta := fun v ↦ sigma * Real.sqrt v

/-- $\alpha$-Hypergeometric stochastic volatility model as a special case of `SLVModel`
(Remark 3.1 (iii), Equation (3.23)). -/
@[expose] noncomputable def alphaHyperSLVModel (r lam kappa theta sigma a : ℝ) : SLVModel where
  omega := fun s v ↦ (r + lam * v) * s
  eta := fun v ↦ Real.exp v
  gamma := fun s ↦ s
  beta := fun v ↦ kappa * (theta - Real.exp (a * v))
  zeta := fun v ↦ sigma * Real.sqrt v

/-- When `a = 1` and `b = 0`, the $4/2$ SLV model reduces identically to the Heston SLV model. -/
theorem fourTwoSLVModel_one_zero_eq_heston (r lam kappa theta sigma : ℝ) :
    fourTwoSLVModel r lam kappa theta sigma 1 0 = hestonSLVModel r lam kappa theta sigma := by
  ext s v <;> simp [fourTwoSLVModel, hestonSLVModel]

end SLVModels

section SLVGeneratorAndOptimalControl

/-- Infinitesimal generator `\mathcal{L}^\pi[f]` for the discounted wealth-asset-variance
process `(X_t, S_t, V_t)` under an SLV model (Section 3.3, display following Equation (3.24),
with Itô's variance-diffusion term `(1 / 2) * m.zeta v ^ 2 * fvv`). -/
@[expose] noncomputable def slvGenerator
    (m : SLVModel) (r disc pi x s v f fx fs fv fxx fss fvv fxs fxv fsv : ℝ) : ℝ :=
  -disc * f +
    (r + (m.omega s v / s - r) * pi) * x * fx +
    (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * pi ^ 2 * x ^ 2 * fxx +
    m.omega s v * fs +
    (1 / 2) * m.eta v ^ 2 * m.gamma s ^ 2 * fss +
    m.beta v * fv +
    (1 / 2) * m.zeta v ^ 2 * fvv +
    m.eta v ^ 2 * m.gamma s ^ 2 * (pi * x / s) * fxs +
    m.zeta v * m.eta v * m.gamma s * (pi * x / s * fxv + fsv)

/-- Infinitesimal generator `\mathcal{L}^\pi[f]` with explicit correlation parameter `ρ`
(Section 3.3, display following Equation (3.24), with Itô's variance-diffusion term
`(1 / 2) * m.zeta v ^ 2 * fvv`). -/
@[expose] noncomputable def slvGeneratorCorr (m : SLVModel)
    (r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv : ℝ) : ℝ :=
  -disc * f +
    (r + (m.omega s v / s - r) * pi) * x * fx +
    (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * pi ^ 2 * x ^ 2 * fxx +
    m.omega s v * fs +
    (1 / 2) * m.eta v ^ 2 * m.gamma s ^ 2 * fss +
    m.beta v * fv +
    (1 / 2) * m.zeta v ^ 2 * fvv +
    m.eta v ^ 2 * m.gamma s ^ 2 * (pi * x / s) * fxs +
    m.zeta v * m.eta v * m.gamma s * rho * (pi * x / s * fxv + fsv)

/-- Discrepancy between `slvGeneratorCorr` (using Itô's `ζ(v)²`) and the literal preprint display
after Equation (3.24) (which prints `ζ(v)` without squaring). -/
theorem slvGeneratorCorr_sub_uncorrected (m : SLVModel)
    (r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv : ℝ) :
    slvGeneratorCorr m r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv -
      (-disc * f +
        (r + (m.omega s v / s - r) * pi) * x * fx +
        (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * pi ^ 2 * x ^ 2 * fxx +
        m.omega s v * fs +
        (1 / 2) * m.eta v ^ 2 * m.gamma s ^ 2 * fss +
        m.beta v * fv +
        (1 / 2) * m.zeta v * fvv +
        m.eta v ^ 2 * m.gamma s ^ 2 * (pi * x / s) * fxs +
        m.zeta v * m.eta v * m.gamma s * rho * (pi * x / s * fxv + fsv)) =
      (1 / 2) * m.zeta v * (m.zeta v - 1) * fvv := by
  have hζ : (1 / 2 : ℝ) * m.zeta v ^ 2 * fvv - (1 / 2 : ℝ) * m.zeta v * fvv =
      (1 / 2 : ℝ) * m.zeta v * (m.zeta v - 1) * fvv := by ring
  simp only [slvGeneratorCorr]
  linarith [hζ]

/-- Consistency check: under `hestonSLVModel` with `0 ≤ v`, the variance diffusion coefficient in
`slvGeneratorCorr` equals `(1 / 2) * sigma ^ 2 * v`, matching the Heston generator. -/
theorem slvGeneratorCorr_heston_zeta_sq (r lam kappa theta sigma v : ℝ) (hv : 0 ≤ v) :
    (1 / 2 : ℝ) * (hestonSLVModel r lam kappa theta sigma).zeta v ^ 2 =
      (1 / 2 : ℝ) * sigma ^ 2 * v := by
  simp only [hestonSLVModel, mul_pow, Real.sq_sqrt hv]
  ring

/-- Sign-corrected closed-form optimal investment strategy `\pi^*` maximizing
`slvGeneratorCorr` over unconstrained portfolio weights `\pi` (Equation (3.36)). -/
@[expose] noncomputable def slvOptimalStrategy
    (m : SLVModel) (r rho x s v fx fxx fxs fxv : ℝ) : ℝ :=
  -((m.omega s v - r * s) * s * fx) / (m.eta v ^ 2 * m.gamma s ^ 2 * x * fxx) -
    (s * fxs) / (x * fxx) -
    (m.zeta v * rho * s * fxv) / (m.eta v * m.gamma s * x * fxx)

/-- Uncorrected sign-omitted formula printed in Equation (3.36) of `arXiv:2202.12745v1` (recorded
to demonstrate the sign discrepancy in `README.md#formalization-notes`). -/
@[expose] noncomputable def slvUncorrectedStrategy
    (m : SLVModel) (r rho x s v fx fxx fxs fxv : ℝ) : ℝ :=
  ((m.omega s v - r * s) * s * fx) / (m.eta v ^ 2 * m.gamma s ^ 2 * x * fxx) +
    (s * fxs) / (x * fxx) +
    (m.zeta v * rho * s * fxv) / (m.eta v * m.gamma s * x * fxx)

/-- Exact quadratic completion-of-squares decomposition of `slvGeneratorCorr` around
`slvOptimalStrategy`. -/
theorem slvGeneratorCorr_quadratic_decomp (m : SLVModel)
    {r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv : ℝ}
    (hs : s ≠ 0) (hx : x ≠ 0) (heta : m.eta v ≠ 0) (hgamma : m.gamma s ≠ 0) (hfxx : fxx ≠ 0) :
    slvGeneratorCorr m r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv -
      slvGeneratorCorr m r disc rho (slvOptimalStrategy m r rho x s v fx fxx fxs fxv)
        x s v f fx fs fv fxx fss fvv fxs fxv fsv =
      ((1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * x ^ 2 * fxx) *
        (pi - slvOptimalStrategy m r rho x s v fx fxx fxs fxv) ^ 2 := by
  simp only [slvGeneratorCorr, slvOptimalStrategy]
  field_simp [hs, hx, heta, hgamma, hfxx]
  ring

/-- Global optimality of `slvOptimalStrategy` (Equation (3.36) corrected): when the value
function is strictly concave in wealth (`fxx < 0`) and `s, x, η(v), Γ(s) ≠ 0`,
`slvOptimalStrategy` globally maximizes `π ↦ slvGeneratorCorr ... π ...` over all `π : ℝ`. -/
theorem slvGeneratorCorr_le_optimal (m : SLVModel)
    {r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv : ℝ}
    (hs : s ≠ 0) (hx : x ≠ 0) (heta : m.eta v ≠ 0) (hgamma : m.gamma s ≠ 0) (hfxx : fxx < 0) :
    slvGeneratorCorr m r disc rho pi x s v f fx fs fv fxx fss fvv fxs fxv fsv ≤
      slvGeneratorCorr m r disc rho (slvOptimalStrategy m r rho x s v fx fxx fxs fxv)
        x s v f fx fs fv fxx fss fvv fxs fxv fsv := by
  have hdecomp := slvGeneratorCorr_quadratic_decomp (m := m) (r := r) (disc := disc)
    (rho := rho) (pi := pi) (x := x) (s := s) (v := v) (f := f) (fx := fx) (fs := fs)
    (fv := fv) (fxx := fxx) (fss := fss) (fvv := fvv) (fxs := fxs) (fxv := fxv) (fsv := fsv)
    hs hx heta hgamma (ne_of_lt hfxx)
  have hcoeff_nonpos : (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * x ^ 2 * fxx ≤ 0 := by
    have h1 : 0 ≤ (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * x ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos h1 (le_of_lt hfxx)
  have hsq_nonneg : 0 ≤ (pi - slvOptimalStrategy m r rho x s v fx fxx fxs fxv) ^ 2 := sq_nonneg _
  have hdiff_nonpos :
      ((1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * x ^ 2 * fxx) *
        (pi - slvOptimalStrategy m r rho x s v fx fxx fxs fxv) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hsq_nonneg
  linarith

/-- Specialization check: under `hestonSLVModel` with `0 < v`, `s ≠ 0`, and `fxs = 0`,
`slvOptimalStrategy` reduces to the Heston optimal strategy `-(lam * fx + rho * sigma * fxv) /
(x * fxx)`. -/
theorem slvOptimalStrategy_heston_eq (r lam kappa theta sigma rho x s v fx fxx fxv : ℝ)
    (hv : 0 < v) (hs : s ≠ 0) :
    slvOptimalStrategy (hestonSLVModel r lam kappa theta sigma) r rho x s v fx fxx 0 fxv =
      -(lam * fx + rho * sigma * fxv) / (x * fxx) := by
  have hsqrt : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
  simp only [slvOptimalStrategy, hestonSLVModel]
  field_simp [hs, hsqrt]
  rw [hsq]
  ring

/-- Demonstration that the sign-omitted formula `slvUncorrectedStrategy` from Equation (3.36)
strictly underperforms `slvOptimalStrategy` whenever `fxx < 0`, `fxs = fxv = 0`, and
`(m.omega s v - r * s) * fx ≠ 0`. -/
theorem slvUncorrectedStrategy_lt_optimal_val (m : SLVModel)
    {r disc rho x s v f fx fs fv fxx fss fvv fsv : ℝ}
    (hs : s ≠ 0) (hx : x ≠ 0) (heta : m.eta v ≠ 0) (hgamma : m.gamma s ≠ 0)
    (hfxx : fxx < 0) (hprem : (m.omega s v - r * s) * fx ≠ 0) :
    slvGeneratorCorr m r disc rho (slvUncorrectedStrategy m r rho x s v fx fxx 0 0)
        x s v f fx fs fv fxx fss fvv 0 0 fsv <
      slvGeneratorCorr m r disc rho (slvOptimalStrategy m r rho x s v fx fxx 0 0)
        x s v f fx fs fv fxx fss fvv 0 0 fsv := by
  have hdecomp := slvGeneratorCorr_quadratic_decomp (m := m) (r := r) (disc := disc)
    (rho := rho) (pi := slvUncorrectedStrategy m r rho x s v fx fxx 0 0)
    (x := x) (s := s) (v := v) (f := f) (fx := fx) (fs := fs)
    (fv := fv) (fxx := fxx) (fss := fss) (fvv := fvv) (fxs := 0) (fxv := 0) (fsv := fsv)
    hs hx heta hgamma (ne_of_lt hfxx)
  have hcoeff_neg : (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * x ^ 2 * fxx < 0 := by
    have h1 : 0 < (1 / 2) * (m.eta v ^ 2 * m.gamma s ^ 2 / s ^ 2) * x ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg h1 hfxx
  have hdiff_ne : slvUncorrectedStrategy m r rho x s v fx fxx 0 0 -
      slvOptimalStrategy m r rho x s v fx fxx 0 0 ≠ 0 := by
    simp only [slvUncorrectedStrategy, slvOptimalStrategy]
    have hnum : 2 * ((m.omega s v - r * s) * s * fx) ≠ 0 := by
      have : (m.omega s v - r * s) * s * fx = ((m.omega s v - r * s) * fx) * s := by ring
      rw [this]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hprem hs)
    have hden : m.eta v ^ 2 * m.gamma s ^ 2 * x * fxx ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 heta) (pow_ne_zero 2 hgamma)) hx)
        (ne_of_lt hfxx)
    have hsimp :
        ((m.omega s v - r * s) * s * fx) / (m.eta v ^ 2 * m.gamma s ^ 2 * x * fxx) +
          (s * 0) / (x * fxx) + (m.zeta v * rho * s * 0) / (m.eta v * m.gamma s * x * fxx) -
        (-((m.omega s v - r * s) * s * fx) / (m.eta v ^ 2 * m.gamma s ^ 2 * x * fxx) -
          (s * 0) / (x * fxx) - (m.zeta v * rho * s * 0) / (m.eta v * m.gamma s * x * fxx)) =
        (2 * ((m.omega s v - r * s) * s * fx)) / (m.eta v ^ 2 * m.gamma s ^ 2 * x * fxx) := by
      ring
    rw [hsimp]
    exact div_ne_zero hnum hden
  have hsq_pos : 0 < (slvUncorrectedStrategy m r rho x s v fx fxx 0 0 -
      slvOptimalStrategy m r rho x s v fx fxx 0 0) ^ 2 := sq_pos_of_ne_zero hdiff_ne
  have hprod_neg := mul_neg_of_neg_of_pos hcoeff_neg hsq_pos
  linarith

end SLVGeneratorAndOptimalControl

section OperatorSplittingComplementarity

/-- Linear complementarity conditions for the second half-step of the operator splitting scheme
(Section 3.3, Equations (3.33)–(3.34)): given predicted
value `Vtilde`, previous slack `psiNext`, exercise payoff `G`, and step size `h`, `(psi, V)` solves
`(V - Vtilde) / h = psi - psiNext`, `0 ≤ psi`, `G ≤ V`, and `psi * (V - G) = 0`. -/
@[expose] def IsComplementaritySolution (h Vtilde psiNext G psi V : ℝ) : Prop :=
  (V - Vtilde) / h = psi - psiNext ∧ 0 ≤ psi ∧ G ≤ V ∧ psi * (V - G) = 0

/-- Exact closed-form operator-splitting projection (Equation (3.35)):
returns `(0, Vtilde - h * psiNext)` in the continuation region
and `((G - Vtilde) / h + psiNext, G)` in the early-exercise region. -/
@[expose] noncomputable def operatorSplittingStep (h Vtilde psiNext G : ℝ) : ℝ × ℝ :=
  if G ≤ Vtilde - h * psiNext then
    (0, Vtilde - h * psiNext)
  else
    ((G - Vtilde) / h + psiNext, G)

/-- Existence and soundness of `operatorSplittingStep` (Equation (3.35)): for `0 < h`, the
explicit piecewise formula satisfies all four linear complementarity conditions. -/
theorem operatorSplittingStep_isComplementaritySolution {h : ℝ} (hh : 0 < h)
    (Vtilde psiNext G : ℝ) :
    IsComplementaritySolution h Vtilde psiNext G
      (operatorSplittingStep h Vtilde psiNext G).1
      (operatorSplittingStep h Vtilde psiNext G).2 := by
  have hhne : h ≠ 0 := ne_of_gt hh
  unfold IsComplementaritySolution operatorSplittingStep
  split_ifs with hcond
  · refine ⟨?_, le_refl 0, hcond, by simp⟩
    field_simp [hhne]
    ring
  · push Not at hcond
    refine ⟨?_, ?_, le_refl G, by simp⟩
    · field_simp [hhne]
      ring
    · have hpos : 0 < (G - (Vtilde - h * psiNext)) / h := div_pos (by linarith) hh
      have heq : (G - Vtilde) / h + psiNext = (G - (Vtilde - h * psiNext)) / h := by
        field_simp [hhne]
        ring
      rw [heq]
      exact le_of_lt hpos

/-- Uniqueness of the operator-splitting projection: for `0 < h`, any pair `(psi, V)` satisfying
`IsComplementaritySolution h Vtilde psiNext G psi V` coincides with `operatorSplittingStep`. -/
theorem operatorSplittingStep_unique {h : ℝ} (hh : 0 < h)
    {Vtilde psiNext G psi V : ℝ}
    (hsol : IsComplementaritySolution h Vtilde psiNext G psi V) :
    (psi, V) = operatorSplittingStep h Vtilde psiNext G := by
  have hhne : h ≠ 0 := ne_of_gt hh
  rcases hsol with ⟨heq, hpsi_nonneg, hVG, hcomp⟩
  have hV_rel : V = Vtilde + h * (psi - psiNext) := by
    have hmul := congrArg (· * h) heq
    rw [div_mul_cancel₀ _ hhne] at hmul
    linarith
  unfold operatorSplittingStep
  rcases mul_eq_zero.mp hcomp with hpsi0 | hVG0
  · have hV_eq : V = Vtilde - h * psiNext := by
      rw [hV_rel, hpsi0]
      ring
    have hcond : G ≤ Vtilde - h * psiNext := hV_eq ▸ hVG
    simp only [hcond, ↓reduceIte]
    exact Prod.ext hpsi0 hV_eq
  · have hV_eq : V = G := sub_eq_zero.mp hVG0
    have hpsi_eq : psi = (G - Vtilde) / h + psiNext := by
      rw [← hV_eq, heq]
      ring
    by_cases hcond : G ≤ Vtilde - h * psiNext
    · have hpsi_nonpos : psi ≤ 0 := by
        rw [hpsi_eq]
        have h1 : (G - Vtilde) / h ≤ -psiNext := by
          rw [div_le_iff₀ hh]
          linarith
        linarith
      have hpsi0 : psi = 0 := le_antisymm hpsi_nonpos hpsi_nonneg
      have hG_eq : G = Vtilde - h * psiNext := by
        rw [← hV_eq, hV_rel, hpsi0]
        ring
      simp only [hcond, ↓reduceIte]
      exact Prod.ext hpsi0 (hV_eq.trans hG_eq)
    · simp only [hcond, ↓reduceIte]
      exact Prod.ext hpsi_eq hV_eq

/-- Monotonicity of the projected value `V^n` with respect to `Vtilde`. -/
theorem operatorSplittingStep_snd_mono {h : ℝ}
    {Vtilde₁ Vtilde₂ psiNext G : ℝ} (hV : Vtilde₁ ≤ Vtilde₂) :
    (operatorSplittingStep h Vtilde₁ psiNext G).2 ≤
      (operatorSplittingStep h Vtilde₂ psiNext G).2 := by
  unfold operatorSplittingStep
  split_ifs with h1 h2 h2
  · linarith
  · exfalso
    apply h2
    linarith
  · exact h2
  · exact le_refl G

end OperatorSplittingComplementarity

section Algorithm5AndExample3

/-- Three-dimensional index `(k₀, k₁, k₂)` on `Fin (M₀ + 1) × Fin (M₁ + 1) × Fin (M₂ + 1)`
used in the SLV delta family recursion (Section 3.3). -/
abbrev SLVIndex (M₀ M₁ M₂ : ℕ) := Fin (M₀ + 1) × Fin (M₁ + 1) × Fin (M₂ + 1)

/-- Affine coordinate transformation `\hat{\mathbf{v}}(\mathbf{y})` mapping
`[-1, 1]^3` onto `∏_{i=0}^2 [vmin i, vmax i]` (Section 3.3). -/
@[expose] noncomputable def slvCoordFromUnit (vmin vmax y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (vmax i - vmin i) * (y i + 1) / 2 + vmin i

/-- Inverse affine coordinate transformation `\tilde{\mathbf{v}}(\mathbf{v})` mapping
`∏_{i=0}^2 [vmin i, vmax i]` onto `[-1, 1]^3` (Section 3.3). -/
@[expose] noncomputable def slvCoordToUnit (vmin vmax v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  2 * (v i - vmin i) / (vmax i - vmin i) - 1

/-- Three-dimensional tensor-product basis evaluation `g_0,m₀(y₀) g_1,m₁(y₁) g_2,m₂(y₂)`. -/
@[expose] def slvBasisProd (g : Fin 3 → ℕ → ℝ → ℝ) {M₀ M₁ M₂ : ℕ}
    (m : SLVIndex M₀ M₁ M₂) (y : Fin 3 → ℝ) : ℝ :=
  g 0 m.1.val (y 0) * g 1 m.2.1.val (y 1) * g 2 m.2.2.val (y 2)

/-- Truncated three-dimensional value or slack function expansion in physical coordinates `v`
(Algorithm 5). -/
@[expose] noncomputable def slvApproxValue (g : Fin 3 → ℕ → ℝ → ℝ) {M₀ M₁ M₂ : ℕ}
    (vmin vmax : Fin 3 → ℝ) (coeffs : SLVIndex M₀ M₁ M₂ → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ m : SLVIndex M₀ M₁ M₂, coeffs m * slvBasisProd g m (slvCoordToUnit vmin vmax v)

/-- Three-dimensional Galerkin projection on `[-1, 1]^3` computing the expansion coefficients of
`F(\hat{\mathbf{v}}(\mathbf{y}))` (Algorithm 5). -/
@[expose] noncomputable def slvProjectCube (g : Fin 3 → ℕ → ℝ → ℝ) {M₀ M₁ M₂ : ℕ}
    (vmin vmax : Fin 3 → ℝ) (F : (Fin 3 → ℝ) → ℝ) (m : SLVIndex M₀ M₁ M₂) : ℝ :=
  ∫ y₀ in (-1 : ℝ)..1, ∫ y₁ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..1,
    F (slvCoordFromUnit vmin vmax ![y₀, y₁, y₂]) *
      g 0 m.1.val y₀ * g 1 m.2.1.val y₁ * g 2 m.2.2.val y₂

/-- Explicit prediction step for the spectral coefficients `\widetilde{V}^n_{\mathbf{m}}` in
Algorithm 5 (Equation (3.38), with the step-size factor `h` restored on `psiNext m` to match the
operator splitting equation (3.32)). -/
@[expose] def slvStoppingPredictStep (h disc : ℝ) (M₀ M₁ M₂ : ℕ)
    (genInner : SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ)
    (vNext psiNext : SLVIndex M₀ M₁ M₂ → ℝ) (m : SLVIndex M₀ M₁ M₂) : ℝ :=
  (1 - disc * h) * vNext m + h * psiNext m +
    h * ∑ k : SLVIndex M₀ M₁ M₂, vNext k * genInner m k

/-- Discrepancy between `slvStoppingPredictStep` and the literal preprint display in Equation
(3.38) (which omits the factor `h` in front of `\psi^{n+1}_{\mathbf{m}}`). -/
theorem slvStoppingPredictStep_sub_uncorrected (h disc : ℝ) (M₀ M₁ M₂ : ℕ)
    (genInner : SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ)
    (vNext psiNext : SLVIndex M₀ M₁ M₂ → ℝ) (m : SLVIndex M₀ M₁ M₂) :
    slvStoppingPredictStep h disc M₀ M₁ M₂ genInner vNext psiNext m -
      ((1 - disc * h) * vNext m + psiNext m +
        h * ∑ k : SLVIndex M₀ M₁ M₂, vNext k * genInner m k) =
      (h - 1) * psiNext m := by
  simp only [slvStoppingPredictStep]
  ring

/-- Consistency cancellation between the prediction step and the continuation branch of the
operator-splitting projection: writing `Vtilde = c + h * psiNext`, the continuation branch
`Vtilde - h * psiNext` cancels `h * psiNext` cleanly to `c`. -/
theorem slvStoppingPredict_splitting_cancel {h c psiNext G : ℝ}
    (hcont : G ≤ c) :
    operatorSplittingStep h (c + h * psiNext) psiNext G = (0, c) := by
  have hsub : (c + h * psiNext) - h * psiNext = c := by ring
  simp only [operatorSplittingStep, hsub, hcont, ↓reduceIte]

/-- Terminal value coefficients `V^N_{\mathbf{m}}` of Algorithm 5 (Equation (3.39), using the
exercise payoff `G(x) = U(x - L)` from Equation (3.24)). -/
@[expose] noncomputable def slvStoppingTerminalCoeffs (g : Fin 3 → ℕ → ℝ → ℝ)
    {M₀ M₁ M₂ : ℕ} (vmin vmax : Fin 3 → ℝ) (G : ℝ → ℝ) (m : SLVIndex M₀ M₁ M₂) : ℝ :=
  slvProjectCube g vmin vmax (fun v ↦ G (v 0)) m

/-- Terminal slack coefficients `\psi^N_{\mathbf{m}} = 0` of Algorithm 5 (Equation (3.39)). -/
@[expose] def slvStoppingTerminalSlackCoeffs (M₀ M₁ M₂ : ℕ) : SLVIndex M₀ M₁ M₂ → ℝ :=
  fun _ ↦ 0

/-- Single backward time step of Algorithm 5 (`Cui-Ma-HJB-ver8.1.tex`, lines 965–988), mapping
`(V^{n+1}, \psi^{n+1})` to `(V^n, \psi^n)` via the prediction step, pointwise linear complementarity
projection `operatorSplittingStep`, and cube Galerkin projection. -/
@[expose] noncomputable def slvStoppingSingleStep (h disc : ℝ) {M₀ M₁ M₂ : ℕ}
    (vmin vmax : Fin 3 → ℝ) (g : Fin 3 → ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (genInner : (SLVIndex M₀ M₁ M₂ → ℝ) → SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ)
    (state : (SLVIndex M₀ M₁ M₂ → ℝ) × (SLVIndex M₀ M₁ M₂ → ℝ)) :
    (SLVIndex M₀ M₁ M₂ → ℝ) × (SLVIndex M₀ M₁ M₂ → ℝ) :=
  let vNext := state.1
  let psiNext := state.2
  let vTildeCoeffs := slvStoppingPredictStep h disc M₀ M₁ M₂ (genInner vNext) vNext psiNext
  let vTildeFn : (Fin 3 → ℝ) → ℝ := slvApproxValue g vmin vmax vTildeCoeffs
  let psiNextFn : (Fin 3 → ℝ) → ℝ := slvApproxValue g vmin vmax psiNext
  let psiFn : (Fin 3 → ℝ) → ℝ :=
    fun v ↦ (operatorSplittingStep h (vTildeFn v) (psiNextFn v) (G (v 0))).1
  let vFn : (Fin 3 → ℝ) → ℝ :=
    fun v ↦ (operatorSplittingStep h (vTildeFn v) (psiNextFn v) (G (v 0))).2
  (slvProjectCube g vmin vmax vFn, slvProjectCube g vmin vmax psiFn)

/-- Full multi-step backward recursion of Algorithm 5 (`Cui-Ma-HJB-ver8.1.tex`, lines 961–1009):
`slvStoppingBackwardCoeffs ... k` produces `(V^{N - k}, \psi^{N - k})` after `k` backward
operator-splitting steps starting from the terminal condition `(V^N, \psi^N = 0)` at `k = 0`. -/
@[expose] noncomputable def slvStoppingBackwardCoeffs (h disc : ℝ) {M₀ M₁ M₂ : ℕ}
    (vmin vmax : Fin 3 → ℝ) (g : Fin 3 → ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (genInner : (SLVIndex M₀ M₁ M₂ → ℝ) → SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ) :
    ℕ → (SLVIndex M₀ M₁ M₂ → ℝ) × (SLVIndex M₀ M₁ M₂ → ℝ)
  | 0 => (slvStoppingTerminalCoeffs g vmin vmax G, slvStoppingTerminalSlackCoeffs M₀ M₁ M₂)
  | k + 1 =>
    slvStoppingSingleStep h disc vmin vmax g G genInner
      (slvStoppingBackwardCoeffs h disc vmin vmax g G genInner k)

/-- Base case (`k = 0`) of `slvStoppingBackwardCoeffs` recovers the terminal value coefficients
and zero terminal slack `\psi^N = 0` (Equation (3.39)). -/
@[simp]
theorem slvStoppingBackwardCoeffs_zero (h disc : ℝ) {M₀ M₁ M₂ : ℕ}
    (vmin vmax : Fin 3 → ℝ) (g : Fin 3 → ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (genInner : (SLVIndex M₀ M₁ M₂ → ℝ) → SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ) :
    slvStoppingBackwardCoeffs h disc vmin vmax g G genInner 0 =
      (slvStoppingTerminalCoeffs g vmin vmax G, slvStoppingTerminalSlackCoeffs M₀ M₁ M₂) :=
  rfl

/-- Inductive step (`k + 1`) of `slvStoppingBackwardCoeffs` applies `slvStoppingSingleStep` to
step `k`. -/
@[simp]
theorem slvStoppingBackwardCoeffs_succ (h disc : ℝ) {M₀ M₁ M₂ : ℕ}
    (vmin vmax : Fin 3 → ℝ) (g : Fin 3 → ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (genInner : (SLVIndex M₀ M₁ M₂ → ℝ) → SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ)
    (k : ℕ) :
    slvStoppingBackwardCoeffs h disc vmin vmax g G genInner (k + 1) =
      slvStoppingSingleStep h disc vmin vmax g G genInner
        (slvStoppingBackwardCoeffs h disc vmin vmax g G genInner k) :=
  rfl

/-- At every spatial point `v : Fin 3 → ℝ` and backward index `k`, the pointwise operator-splitting
update inside step `k + 1` of `slvStoppingBackwardCoeffs` satisfies all four complementarity
conditions whenever `0 < h`. -/
theorem slvStoppingBackwardCoeffs_pointwise_complementarity {h : ℝ} (hh : 0 < h) (disc : ℝ)
    {M₀ M₁ M₂ : ℕ} (vmin vmax : Fin 3 → ℝ) (g : Fin 3 → ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (genInner : (SLVIndex M₀ M₁ M₂ → ℝ) → SLVIndex M₀ M₁ M₂ → SLVIndex M₀ M₁ M₂ → ℝ)
    (k : ℕ) (v : Fin 3 → ℝ) :
    let state := slvStoppingBackwardCoeffs h disc vmin vmax g G genInner k
    let vTildeFn := slvApproxValue g vmin vmax
      (slvStoppingPredictStep h disc M₀ M₁ M₂ (genInner state.1) state.1 state.2)
    let psiNextFn := slvApproxValue g vmin vmax state.2
    let split := operatorSplittingStep h (vTildeFn v) (psiNextFn v) (G (v 0))
    IsComplementaritySolution h (vTildeFn v) (psiNextFn v) (G (v 0)) split.1 split.2 :=
  operatorSplittingStep_isComplementaritySolution hh _ _ _

/-- Feedback optimal portfolio strategy in Algorithm 5: returns `piStar` in the continuation
region (`psi = 0`) and `0` once the exercise boundary (`psi ≠ 0`) is reached. -/
@[expose] noncomputable def slvStoppingStrategy (psi piStar : ℝ) : ℝ :=
  if psi = 0 then piStar else 0

@[simp]
lemma slvStoppingStrategy_of_psi_eq_zero {psi piStar : ℝ} (hpsi : psi = 0) :
    slvStoppingStrategy psi piStar = piStar := by
  simp [slvStoppingStrategy, hpsi]

@[simp]
lemma slvStoppingStrategy_of_psi_ne_zero {psi piStar : ℝ} (hpsi : psi ≠ 0) :
    slvStoppingStrategy psi piStar = 0 := by
  simp [slvStoppingStrategy, hpsi]

/-- Concrete SLV model for Example 3.3, Heston specification
(`r = 0.05, λ = 0.5, κ = 10, θ = 0.05, σ = 0.5`, inherited from Example 3.1). -/
@[expose] noncomputable def example3HestonModel : SLVModel :=
  hestonSLVModel 0.05 0.5 10 0.05 0.5

/-- Concrete SLV model for Example 3.3, $4/2$ specification
(`ρ = -0.7, σ = 0.2, κ = 1.8, θ = 0.04, r = 0.02, a = 0.5, b = 0.04`, parameterized by
market price of risk `lam` since `λ` is not numerically fixed in Example 3.3). -/
@[expose] noncomputable def example3FourTwoModel (lam : ℝ) : SLVModel :=
  fourTwoSLVModel 0.02 lam 1.8 0.04 0.2 0.5 0.04

/-- Concrete SLV model for Example 3.3, $\alpha$-Hypergeometric specification
(`ρ = -0.7, σ = 0.2, κ = 1.8, θ = 0.04, r = 0.02, a = 0.01`, parameterized by market price of
risk `lam` since `λ` is not numerically fixed in Example 3.3). -/
@[expose] noncomputable def example3AlphaHyperModel (lam : ℝ) : SLVModel :=
  alphaHyperSLVModel 0.02 lam 1.8 0.04 0.2 0.01

/-- Example 3.3 utility discount factor for the Heston model (`γ = 0.15`). -/
@[expose] def example3HestonGamma : ℝ := 0.15
/-- Example 3.3 utility discount factor for the $4/2$ and $\alpha$-Hyper models (`γ = 0.05`). -/
@[expose] def example3SlvGamma : ℝ := 0.05
/-- Example 3.3 minimum wealth threshold `L = 1.0`. -/
@[expose] def example3L : ℝ := 1.0
/-- Example 3.3 Brownian correlation for the $4/2$ and $\alpha$-Hyper models (`ρ = -0.7`). -/
@[expose] def example3Rho : ℝ := -0.7
/-- Example 3.3 horizon `T = 1`. -/
@[expose] def example3T : ℝ := 1
/-- Example 3.3 basis truncation order `M = 12`. -/
@[expose] def example3M : ℕ := 12
/-- Example 3.3 time grid step count `N = 5000`. -/
@[expose] def example3N : ℕ := 5000

/-- Verification of non-degeneracy of the $4/2$ SLV volatility factor at `v = 0.04` in
Example 3.3 (`(example3FourTwoModel lam).eta 0.04 = 0.3` for any `lam : ℝ`). -/
theorem example3FourTwoModel_eta_at_theta (lam : ℝ) :
    (example3FourTwoModel lam).eta 0.04 = 0.3 := by
  have hsqrt : Real.sqrt 0.04 = 0.2 := by
    rw [show (0.04 : ℝ) = 0.2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [example3FourTwoModel, fourTwoSLVModel]
  rw [hsqrt]
  norm_num

end Algorithm5AndExample3

end Papers.arxiv_2202_12745
