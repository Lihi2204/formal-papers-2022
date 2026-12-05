module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Nasresfahani, M. R. Eslahchi,
   "Numerical convergence and stability analysis for a nonlinear mathematical model of prostate
   cancer", arXiv:2203.16453, https://arxiv.org/abs/2203.16453. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.IntegratingFactor
public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2203_16453.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporal BDF2 Discretization, Truncation Bounds, and Radius Equation Erratum

Formalization of the uniform time mesh, modified BDF2 time-derivative approximation, linear
extrapolation, semi-discrete parabolic PDE truncation error, and the exact truncation-error
refutation for the unextrapolated radius equation together with its linearly extrapolated quadratic
repair, proven under standard Lean axioms.

## Main declarations

* Mesh and BDF2 time-derivative equivalence: `timeStep`, `halfModifiedStep`, `meshPoint`,
  `bdf2TimeApprox`, `bdf2TimeApprox_eq_bdf2Derivative`, `bdf2TimeApprox_eq_vBDF2Diff`.
* Time truncation and extrapolation error bounds: `bdf2TruncationErr`,
  `extrapolationTruncationErr`, `abs_bdf2TruncationErr_le`,
  `abs_extrapolationTruncationErr_le`, `pdeSemiDiscreteErr`, `pdeSemiDiscrete_identity`,
  `pdeSemiDiscreteErr_eq_of_solves`, `abs_pdeSemiDiscreteErr_le`.
* Radius equation truncation analysis: `rTimeTruncationErr`, `rTimeTruncationErr_identity`,
  `rTimeTruncationErrCorrected`, `abs_rTimeTruncationErrCorrected_le`, `exactR_taylor_sub_lower`,
  `exactR_taylor_sub_lower_bwd`, `neg_rTimeTruncationErr_exactR_ge`,
  `abs_rTimeTruncationErr_exactR_ge`, `not_rTimeTruncationErr_quadratic`.

## Source correspondence

* `elsarticle-template.tex:194-208, 229` (`arXiv:2203.16453`): uniform time mesh, modified BDF2
  step, time-derivative and extrapolation truncation errors.
* `elsarticle-template.tex:217-233` (`\ref{trunc1}`): semi-discrete parabolic residual and bound.
* `elsarticle-template.tex:234-242` (`\ref{khyksl}`-`\ref{trunc2}`): radius ODE discretization
  and refutation of the unextrapolated $O(h^2)$ claim.

## Formalization Notes

* `elsarticle-template.tex:234-242` (`\ref{khyksl}`-`\ref{trunc2}`): the paper claims
  `‖E_R^n‖_∞ < c₃ h²` for the unextrapolated radius update using `v_n(1)`. This is refuted on the
  smooth exact solution `(exactP, exactV, exactR)` by `not_rTimeTruncationErr_quadratic`; replacing
  `v_n(1)` by the linear extrapolation `2 v_n(1) - v_{n-1}(1)` yields the quadratic bound
  `abs_rTimeTruncationErrCorrected_le`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2203_16453

/-! ### Mesh and BDF2 time-derivative equivalence -/

section TimeMeshAndBDF2

/-- Uniform time step size `h = T / M`. -/
def timeStep (T : ℝ) (M : ℕ) : ℝ := T / M

/-- Definitional equality for `timeStep`. -/
theorem timeStep_def : timeStep = fun (T : ℝ) (M : ℕ) ↦ T / (M : ℝ) := by rfl

/-- Application lemma for `timeStep`. -/
@[simp]
theorem timeStep_apply (T : ℝ) (M : ℕ) : timeStep T M = T / M := by rfl

/-- Modified BDF2 step size `h* = 2h / 3`. -/
def halfModifiedStep (h : ℝ) : ℝ := 2 * h / 3

/-- Definitional equality for `halfModifiedStep`. -/
theorem halfModifiedStep_def : halfModifiedStep = fun h ↦ 2 * h / 3 := by rfl

/-- Application lemma for `halfModifiedStep`. -/
@[simp]
theorem halfModifiedStep_apply (h : ℝ) : halfModifiedStep h = 2 * h / 3 := by rfl

/-- Uniform temporal mesh point `t_i = i * (T / M)`. -/
def meshPoint (T : ℝ) (M i : ℕ) : ℝ := (i : ℝ) * (T / M)

/-- Definitional equality for `meshPoint`. -/
theorem meshPoint_def : meshPoint = fun (T : ℝ) (M i : ℕ) ↦ (i : ℝ) * (T / (M : ℝ)) := by rfl

/-- Application lemma for `meshPoint`. -/
@[simp]
theorem meshPoint_apply (T : ℝ) (M i : ℕ) : meshPoint T M i = (i : ℝ) * (T / M) := by rfl

/-- Non-classical BDF2 time-derivative approximation
`(zNext - zCurr + (zPrev - zCurr) / 3) / (2 * h / 3)`. -/
def bdf2TimeApprox (h zPrev zCurr zNext : ℝ) : ℝ :=
  (zNext - zCurr + (zPrev - zCurr) / 3) / (2 * h / 3)

/-- Definitional equality for `bdf2TimeApprox`. -/
theorem bdf2TimeApprox_def :
    bdf2TimeApprox = fun h zPrev zCurr zNext ↦
      (zNext - zCurr + (zPrev - zCurr) / 3) / (2 * h / 3) := by rfl

/-- Application lemma for `bdf2TimeApprox`. -/
@[simp]
theorem bdf2TimeApprox_apply (h zPrev zCurr zNext : ℝ) :
    bdf2TimeApprox h zPrev zCurr zNext =
      (zNext - zCurr + (zPrev - zCurr) / 3) / (2 * h / 3) := by rfl

/-- Equivalence between `bdf2TimeApprox` and `bdf2Derivative`. -/
theorem bdf2TimeApprox_eq_bdf2Derivative (h zPrev zCurr zNext : ℝ) :
    bdf2TimeApprox h zPrev zCurr zNext = bdf2Derivative h zPrev zCurr zNext := by
  rw [bdf2TimeApprox_apply, bdf2Derivative_apply]
  by_cases hh : h = 0
  · simp [hh]
  · field_simp [hh]; ring

/-- Equivalence between `bdf2TimeApprox` and the uniform-step `vBDF2Diff` operator. -/
theorem bdf2TimeApprox_eq_vBDF2Diff {h : ℝ} (hh : h ≠ 0) (zPrev zCurr zNext : ℝ) :
    bdf2TimeApprox h zPrev zCurr zNext =
      NumericalAnalysis.vBDF2Diff h 1 zNext zCurr zPrev := by
  rw [bdf2TimeApprox_apply, NumericalAnalysis.vBDF2Diff_def,
    NumericalAnalysis.vBDF2Coeff0_one, NumericalAnalysis.vBDF2Coeff1_one,
    NumericalAnalysis.vBDF2Coeff2_one]
  simp only [smul_eq_mul]
  field_simp [hh]; ring

end TimeMeshAndBDF2

/-! ### Time truncation and extrapolation error bounds -/

section TruncationBounds

/-- Local truncation error `E_z^{n,1}` of the BDF2 time-derivative formula. -/
def bdf2TruncationErr (z : ℝ → ℝ → ℝ) (ρ t h : ℝ) : ℝ :=
  deriv (z ρ) (t + h) - bdf2TimeApprox h (z ρ (t - h)) (z ρ t) (z ρ (t + h))

/-- Definitional equality for `bdf2TruncationErr`. -/
theorem bdf2TruncationErr_def :
    bdf2TruncationErr = fun z ρ t h ↦
      deriv (z ρ) (t + h) - bdf2TimeApprox h (z ρ (t - h)) (z ρ t) (z ρ (t + h)) := by rfl

/-- Application lemma for `bdf2TruncationErr`. -/
@[simp]
theorem bdf2TruncationErr_apply (z : ℝ → ℝ → ℝ) (ρ t h : ℝ) :
    bdf2TruncationErr z ρ t h =
      deriv (z ρ) (t + h) - bdf2TimeApprox h (z ρ (t - h)) (z ρ t) (z ρ (t + h)) := by rfl

/-- Local truncation error `E_z^{n,2}` of the linear extrapolation formula. -/
def extrapolationTruncationErr (z : ℝ → ℝ → ℝ) (ρ t h : ℝ) : ℝ :=
  z ρ (t + h) - (2 * z ρ t - z ρ (t - h))

/-- Definitional equality for `extrapolationTruncationErr`. -/
theorem extrapolationTruncationErr_def :
    extrapolationTruncationErr = fun z ρ t h ↦
      z ρ (t + h) - (2 * z ρ t - z ρ (t - h)) := by rfl

/-- Application lemma for `extrapolationTruncationErr`. -/
@[simp]
theorem extrapolationTruncationErr_apply (z : ℝ → ℝ → ℝ) (ρ t h : ℝ) :
    extrapolationTruncationErr z ρ t h =
      z ρ (t + h) - (2 * z ρ t - z ρ (t - h)) := by rfl

/-- Quadratic bound `|bdf2TruncationErr z ρ t h| ≤ (1 / 3) * B₃ * h ^ 2` for `C^3` curves. -/
theorem abs_bdf2TruncationErr_le {z : ℝ → ℝ → ℝ} {z' z'' z''' : ℝ → ℝ} {ρ t h B₃ : ℝ}
    (hh : 0 < h)
    (hz : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt (z ρ) (z' s) s)
    (hz' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt z' (z'' s) s)
    (hz'' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt z'' (z''' s) s)
    (hB₃ : ∀ s ∈ Set.Icc (t - h) (t + h), |z''' s| ≤ B₃) :
    |bdf2TruncationErr z ρ t h| ≤ (1 / 3) * B₃ * h ^ 2 := by
  have hmem : t + h ∈ Set.Icc (t - h) (t + h) := ⟨by linarith, le_rfl⟩
  have hderiv : deriv (z ρ) (t + h) = z' (t + h) := (hz (t + h) hmem).deriv
  have hbd := NumericalAnalysis.norm_vBDF2Diff_sub_deriv_le (E := ℝ)
    (u := z ρ) (u' := z') (u'' := z'') (u''' := z''')
    (tPrev := t - h) (tCurr := t) (tNext := t + h) (dtPrev := h) (dt := h)
    (ρ := 1) (ρMin := 1) (M₃ := B₃)
    hh hh (by ring) (by ring) (by rw [div_self hh.ne']) zero_lt_one le_rfl
    hz hz' hz'' (fun s hs ↦ by simpa [Real.norm_eq_abs] using hB₃ s hs)
  rw [bdf2TruncationErr_apply, hderiv, bdf2TimeApprox_eq_vBDF2Diff hh.ne']
  rw [Real.norm_eq_abs, abs_sub_comm] at hbd
  linarith

/-- Quadratic bound `|extrapolationTruncationErr z ρ t h| ≤ B₂ * h ^ 2` for `C^2` curves. -/
theorem abs_extrapolationTruncationErr_le {z : ℝ → ℝ → ℝ} {z' z'' : ℝ → ℝ} {ρ t h B₂ : ℝ}
    (hh : 0 < h)
    (hz : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt (z ρ) (z' s) s)
    (hz' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt z' (z'' s) s)
    (hB₂ : ∀ s ∈ Set.Icc (t - h) (t + h), |z'' s| ≤ B₂) :
    |extrapolationTruncationErr z ρ t h| ≤ B₂ * h ^ 2 := by
  have hbd := NumericalAnalysis.norm_vBDF2Extrap_sub_le (E := ℝ)
    (u := z ρ) (u' := z') (u'' := z'')
    (tPrev := t - h) (tCurr := t) (tNext := t + h) (dtPrev := h) (dt := h)
    (ρ := 1) (M₂ := B₂)
    hh hh (by ring) (by ring) (by rw [div_self hh.ne'])
    hz hz' (fun s hs ↦ by simpa [Real.norm_eq_abs] using hB₂ s hs)
  have hextrap : NumericalAnalysis.vBDF2Extrap 1 (z ρ t) (z ρ (t - h)) =
      2 * z ρ t - z ρ (t - h) := by
    rw [NumericalAnalysis.vBDF2Extrap_def]
    simp only [smul_eq_mul]; ring
  rw [extrapolationTruncationErr_apply]
  rw [hextrap, Real.norm_eq_abs, abs_sub_comm] at hbd
  linarith

/-- Combined semi-discrete parabolic PDE residual `E_p^n`. -/
def pdeSemiDiscreteErr (b a_s K δ₁ w₁ β₁ I D_p : ℝ) (p v : ℝ → ℝ → ℝ) (R : ℝ → ℝ)
    (ρ t h : ℝ) : ℝ :=
  2 * tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t) -
    tumorReaction b a_s K δ₁ w₁ β₁ I (t - h) (p ρ (t - h)) -
    bdf2TimeApprox h (p ρ (t - h)) (p ρ t) (p ρ (t + h)) +
    ((ρ + 1) * (2 * v 1 t - v 1 (t - h)) / R (t + h)) * deriv (fun x ↦ p x (t + h)) ρ +
    (4 * D_p / (R (t + h) ^ 2 * (ρ + 1) ^ 2)) *
      deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y (t + h)) x) ρ

/-- Definitional equality for `pdeSemiDiscreteErr`. -/
theorem pdeSemiDiscreteErr_def :
    pdeSemiDiscreteErr = fun b a_s K δ₁ w₁ β₁ I D_p p v R ρ t h ↦
      2 * tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t) -
        tumorReaction b a_s K δ₁ w₁ β₁ I (t - h) (p ρ (t - h)) -
        bdf2TimeApprox h (p ρ (t - h)) (p ρ t) (p ρ (t + h)) +
        ((ρ + 1) * (2 * v 1 t - v 1 (t - h)) / R (t + h)) * deriv (fun x ↦ p x (t + h)) ρ +
        (4 * D_p / (R (t + h) ^ 2 * (ρ + 1) ^ 2)) *
          deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y (t + h)) x) ρ := by rfl

/-- Application lemma for `pdeSemiDiscreteErr`. -/
@[simp]
theorem pdeSemiDiscreteErr_apply (b a_s K δ₁ w₁ β₁ I D_p : ℝ) (p v : ℝ → ℝ → ℝ)
    (R : ℝ → ℝ) (ρ t h : ℝ) :
    pdeSemiDiscreteErr b a_s K δ₁ w₁ β₁ I D_p p v R ρ t h =
      2 * tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t) -
        tumorReaction b a_s K δ₁ w₁ β₁ I (t - h) (p ρ (t - h)) -
        bdf2TimeApprox h (p ρ (t - h)) (p ρ t) (p ρ (t + h)) +
        ((ρ + 1) * (2 * v 1 t - v 1 (t - h)) / R (t + h)) * deriv (fun x ↦ p x (t + h)) ρ +
        (4 * D_p / (R (t + h) ^ 2 * (ρ + 1) ^ 2)) *
          deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y (t + h)) x) ρ := by rfl

/-- Semi-discrete parabolic PDE identity satisfied by any functions `(p, v, R)` for `h ≠ 0`. -/
theorem pdeSemiDiscrete_identity (b a_s K δ₁ w₁ β₁ I D_p : ℝ) (p v : ℝ → ℝ → ℝ)
    (R : ℝ → ℝ) {ρ t h : ℝ} (hh : h ≠ 0) :
    p ρ (t + h) -
      halfModifiedStep h * (((ρ + 1) * (2 * v 1 t - v 1 (t - h)) / R (t + h)) *
        deriv (fun x ↦ p x (t + h)) ρ) -
      halfModifiedStep h * ((4 * D_p / (R (t + h) ^ 2 * (ρ + 1) ^ 2)) *
        deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y (t + h)) x) ρ) =
    halfModifiedStep h * (2 * tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t) -
        tumorReaction b a_s K δ₁ w₁ β₁ I (t - h) (p ρ (t - h))) +
      p ρ t - (p ρ (t - h) - p ρ t) / 3 -
      halfModifiedStep h * pdeSemiDiscreteErr b a_s K δ₁ w₁ β₁ I D_p p v R ρ t h := by
  rw [pdeSemiDiscreteErr_apply, halfModifiedStep_apply, bdf2TimeApprox_apply]
  field_simp [hh]; ring

/-- Expression of `pdeSemiDiscreteErr` in terms of `bdf2TruncationErr` and
`extrapolationTruncationErr` along a solution of the front-fixed tumor problem. -/
theorem pdeSemiDiscreteErr_eq_of_solves {a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T ρ t h : ℝ}
    {p₀ : ℝ → ℝ} {p v : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hρ : ρ ∈ Set.Ioo (-1) 1) (hth : t + h ∈ Set.Icc 0 T)
    (hsol : SolvesFrontFixedTumorProblem a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T p₀ p v R) :
    pdeSemiDiscreteErr b a_s K δ₁ w₁ β₁ I D_p p v R ρ t h =
      bdf2TruncationErr p ρ t h -
        ((ρ + 1) * deriv (fun x ↦ p x (t + h)) ρ / R (t + h)) *
          extrapolationTruncationErr v 1 t h -
        extrapolationTruncationErr
          (fun _ s ↦ tumorReaction b a_s K δ₁ w₁ β₁ I s (p ρ s)) ρ t h := by
  rw [solvesFrontFixedTumorProblem_def] at hsol
  have hpde := hsol.2.2.2.2.1 ρ hρ (t + h) hth
  rw [pdeSemiDiscreteErr_apply, bdf2TruncationErr_apply, extrapolationTruncationErr_apply,
    extrapolationTruncationErr_apply]
  linear_combination -hpde

/-- Second-order bound on the combined semi-discrete parabolic residual `pdeSemiDiscreteErr`. -/
theorem abs_pdeSemiDiscreteErr_le
    {a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T ρ t h B₃ V₂ F₂ M_p R_min : ℝ}
    {p₀ : ℝ → ℝ} {p v : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    {p' p'' p''' v₁' v₁'' f' f'' : ℝ → ℝ}
    (hh : 0 < h) (hρ : ρ ∈ Set.Ioo (-1) 1) (hth : t + h ∈ Set.Icc 0 T)
    (hsol : SolvesFrontFixedTumorProblem a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T p₀ p v R)
    (hp : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt (fun τ ↦ p ρ τ) (p' s) s)
    (hp' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt p' (p'' s) s)
    (hp'' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt p'' (p''' s) s)
    (hB₃ : ∀ s ∈ Set.Icc (t - h) (t + h), |p''' s| ≤ B₃)
    (hv : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt (v 1) (v₁' s) s)
    (hv' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt v₁' (v₁'' s) s)
    (hV₂ : ∀ s ∈ Set.Icc (t - h) (t + h), |v₁'' s| ≤ V₂)
    (hf : ∀ s ∈ Set.Icc (t - h) (t + h),
      HasDerivAt (fun τ ↦ tumorReaction b a_s K δ₁ w₁ β₁ I τ (p ρ τ)) (f' s) s)
    (hf' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt f' (f'' s) s)
    (hF₂ : ∀ s ∈ Set.Icc (t - h) (t + h), |f'' s| ≤ F₂)
    (hMp : |deriv (fun x ↦ p x (t + h)) ρ| ≤ M_p)
    (hRmin : 0 < R_min) (hR : R_min ≤ R (t + h)) :
    |pdeSemiDiscreteErr b a_s K δ₁ w₁ β₁ I D_p p v R ρ t h| ≤
      ((1 / 3) * B₃ + (2 * M_p / R_min) * V₂ + F₂) * h ^ 2 := by
  have hb1 := abs_bdf2TruncationErr_le (z := p) hh hp hp' hp'' hB₃
  have hb2 := abs_extrapolationTruncationErr_le (z := v) (ρ := 1) hh hv hv' hV₂
  have hb3 := abs_extrapolationTruncationErr_le
    (z := fun _ s ↦ tumorReaction b a_s K δ₁ w₁ β₁ I s (p ρ s)) (ρ := ρ) hh hf hf' hF₂
  have hmem : t + h ∈ Set.Icc (t - h) (t + h) := ⟨by linarith, le_rfl⟩
  have hV₂_nn : 0 ≤ V₂ := (abs_nonneg _).trans (hV₂ (t + h) hmem)
  have hR_pos : 0 < R (t + h) := hRmin.trans_le hR
  have hrho_bd : |ρ + 1| ≤ 2 := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hcoeff_bd : |(ρ + 1) * deriv (fun x ↦ p x (t + h)) ρ / R (t + h)| ≤ 2 * M_p / R_min := by
    rw [abs_div, abs_mul, abs_of_pos hR_pos]
    have hnum : |ρ + 1| * |deriv (fun x ↦ p x (t + h)) ρ| ≤ 2 * M_p :=
      mul_le_mul hrho_bd hMp (abs_nonneg _) zero_le_two
    exact (div_le_div_of_nonneg_right hnum hR_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith [(abs_nonneg _).trans hMp]) hRmin hR)
  rw [pdeSemiDiscreteErr_eq_of_solves hρ hth hsol]
  calc |bdf2TruncationErr p ρ t h -
          ((ρ + 1) * deriv (fun x ↦ p x (t + h)) ρ / R (t + h)) *
            extrapolationTruncationErr v 1 t h -
          extrapolationTruncationErr
            (fun _ s ↦ tumorReaction b a_s K δ₁ w₁ β₁ I s (p ρ s)) ρ t h|
      ≤ |bdf2TruncationErr p ρ t h -
            ((ρ + 1) * deriv (fun x ↦ p x (t + h)) ρ / R (t + h)) *
              extrapolationTruncationErr v 1 t h| +
          |extrapolationTruncationErr
            (fun _ s ↦ tumorReaction b a_s K δ₁ w₁ β₁ I s (p ρ s)) ρ t h| := abs_sub _ _
    _ ≤ (|bdf2TruncationErr p ρ t h| +
            |((ρ + 1) * deriv (fun x ↦ p x (t + h)) ρ / R (t + h)) *
              extrapolationTruncationErr v 1 t h|) +
          |extrapolationTruncationErr
            (fun _ s ↦ tumorReaction b a_s K δ₁ w₁ β₁ I s (p ρ s)) ρ t h| :=
        add_le_add (abs_sub _ _) le_rfl
    _ = |bdf2TruncationErr p ρ t h| +
          |(ρ + 1) * deriv (fun x ↦ p x (t + h)) ρ / R (t + h)| *
            |extrapolationTruncationErr v 1 t h| +
          |extrapolationTruncationErr
            (fun _ s ↦ tumorReaction b a_s K δ₁ w₁ β₁ I s (p ρ s)) ρ t h| := by
        rw [abs_mul]
    _ ≤ (1 / 3) * B₃ * h ^ 2 + (2 * M_p / R_min) * (V₂ * h ^ 2) + F₂ * h ^ 2 :=
        add_le_add (add_le_add hb1 (mul_le_mul hcoeff_bd hb2 (abs_nonneg _)
          (div_nonneg (mul_nonneg zero_le_two ((abs_nonneg _).trans hMp)) hRmin.le))) hb3
    _ = ((1 / 3) * B₃ + (2 * M_p / R_min) * V₂ + F₂) * h ^ 2 := by ring

end TruncationBounds

/-! ### Radius equation truncation error and refutation of quadratic claim -/

section RadiusTruncation

/-- Unextrapolated truncation residual `E_R^n` of the radius BDF2 equation. -/
def rTimeTruncationErr (R v₁ : ℝ → ℝ) (t h : ℝ) : ℝ :=
  v₁ t - bdf2TimeApprox h (R (t - h)) (R t) (R (t + h))

/-- Definitional equality for `rTimeTruncationErr`. -/
theorem rTimeTruncationErr_def :
    rTimeTruncationErr = fun R v₁ t h ↦
      v₁ t - bdf2TimeApprox h (R (t - h)) (R t) (R (t + h)) := by rfl

/-- Application lemma for `rTimeTruncationErr`. -/
@[simp]
theorem rTimeTruncationErr_apply (R v₁ : ℝ → ℝ) (t h : ℝ) :
    rTimeTruncationErr R v₁ t h =
      v₁ t - bdf2TimeApprox h (R (t - h)) (R t) (R (t + h)) := by rfl

/-- Algebraic rearrangement of `rTimeTruncationErr` matching the semi-discrete radius update. -/
theorem rTimeTruncationErr_identity (R v₁ : ℝ → ℝ) {t h : ℝ} (hh : h ≠ 0) :
    R (t + h) = R t - (R (t - h) - R t) / 3 + halfModifiedStep h * v₁ t -
      halfModifiedStep h * rTimeTruncationErr R v₁ t h := by
  rw [rTimeTruncationErr_apply, halfModifiedStep_apply, bdf2TimeApprox_apply]
  field_simp [hh]; ring

/-- Linearly extrapolated truncation residual for the radius BDF2 equation. -/
def rTimeTruncationErrCorrected (R v₁ : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (2 * v₁ t - v₁ (t - h)) - bdf2TimeApprox h (R (t - h)) (R t) (R (t + h))

/-- Definitional equality for `rTimeTruncationErrCorrected`. -/
theorem rTimeTruncationErrCorrected_def :
    rTimeTruncationErrCorrected = fun R v₁ t h ↦
      (2 * v₁ t - v₁ (t - h)) - bdf2TimeApprox h (R (t - h)) (R t) (R (t + h)) := by rfl

/-- Application lemma for `rTimeTruncationErrCorrected`. -/
@[simp]
theorem rTimeTruncationErrCorrected_apply (R v₁ : ℝ → ℝ) (t h : ℝ) :
    rTimeTruncationErrCorrected R v₁ t h =
      (2 * v₁ t - v₁ (t - h)) - bdf2TimeApprox h (R (t - h)) (R t) (R (t + h)) := by rfl

/-- Quadratic truncation error bound for the extrapolated radius equation. -/
theorem abs_rTimeTruncationErrCorrected_le
    {R v₁ v₁' v₁'' R' R'' R''' : ℝ → ℝ} {t h B₂ B₃ : ℝ} (hh : 0 < h)
    (hRv : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt R (v₁ s) s)
    (hv₁ : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt v₁ (v₁' s) s)
    (hv₁' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt v₁' (v₁'' s) s)
    (hB₂ : ∀ s ∈ Set.Icc (t - h) (t + h), |v₁'' s| ≤ B₂)
    (hR : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt R (R' s) s)
    (hR' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt R' (R'' s) s)
    (hR'' : ∀ s ∈ Set.Icc (t - h) (t + h), HasDerivAt R'' (R''' s) s)
    (hB₃ : ∀ s ∈ Set.Icc (t - h) (t + h), |R''' s| ≤ B₃) :
    |rTimeTruncationErrCorrected R v₁ t h| ≤ (B₂ + (1 / 3) * B₃) * h ^ 2 := by
  have hmem : t + h ∈ Set.Icc (t - h) (t + h) := ⟨by linarith, le_rfl⟩
  have hderiv : deriv R (t + h) = v₁ (t + h) := (hRv (t + h) hmem).deriv
  have hb1 := abs_extrapolationTruncationErr_le
    (z := fun _ s ↦ v₁ s) (ρ := 0) hh hv₁ hv₁' hB₂
  have hb2 := abs_bdf2TruncationErr_le (z := fun _ s ↦ R s) (ρ := 0) hh hR hR' hR'' hB₃
  have hsplit : rTimeTruncationErrCorrected R v₁ t h =
      -extrapolationTruncationErr (fun _ s ↦ v₁ s) 0 t h +
        bdf2TruncationErr (fun _ s ↦ R s) 0 t h := by
    rw [rTimeTruncationErrCorrected_apply, extrapolationTruncationErr_apply,
      bdf2TruncationErr_apply, hderiv]
    ring
  rw [hsplit]
  calc |-extrapolationTruncationErr (fun _ s ↦ v₁ s) 0 t h +
          bdf2TruncationErr (fun _ s ↦ R s) 0 t h|
      ≤ |-extrapolationTruncationErr (fun _ s ↦ v₁ s) 0 t h| +
          |bdf2TruncationErr (fun _ s ↦ R s) 0 t h| := abs_add_le _ _
    _ = |extrapolationTruncationErr (fun _ s ↦ v₁ s) 0 t h| +
          |bdf2TruncationErr (fun _ s ↦ R s) 0 t h| := by rw [abs_neg]
    _ ≤ B₂ * h ^ 2 + (1 / 3) * B₃ * h ^ 2 := add_le_add hb1 hb2
    _ = (B₂ + (1 / 3) * B₃) * h ^ 2 := by ring

private lemma exactR_quad_taylor_monotone_aux (t : ℝ) :
    let φ : ℝ → ℝ := fun x ↦
      exactR x - exactR t - (x - t) * deriv exactR t - (1 / 80) * (x - t) ^ 2
    let φ' : ℝ → ℝ := fun x ↦ deriv exactR x - deriv exactR t - (1 / 40) * (x - t)
    (∀ x, HasDerivAt φ (φ' x) x) ∧
      (∀ x, HasDerivAt φ' (deriv (deriv exactR) x - 1 / 40) x) := by
  intro φ φ'
  have hdR : ∀ x, HasDerivAt exactR (deriv exactR x) x := fun x ↦
    (hasDerivAt_exactR x).congr_deriv (hasDerivAt_exactR x).deriv.symm
  have hd2R : ∀ x, HasDerivAt (deriv exactR) (deriv (deriv exactR) x) x := fun x ↦
    (hasDerivAt_deriv_exactR x).congr_deriv (hasDerivAt_deriv_exactR x).deriv.symm
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 := (hdR x).sub_const (exactR t)
    have h2 := ((hasDerivAt_id x).sub_const t).mul_const (deriv exactR t)
    have h3 := (((hasDerivAt_id x).sub_const t).pow 2).const_mul (1 / 80 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp only [φ', id_eq]; ring)
  · have h1 := (hd2R x).sub_const (deriv exactR t)
    have h2 := ((hasDerivAt_id x).sub_const t).const_mul (1 / 40 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)

/-- Forward quadratic Taylor lower bound for `exactR` on `[0, 1]`. -/
theorem exactR_taylor_sub_lower {t h : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 ≤ h) (hth : t + h ≤ 1) :
    (1 / 80) * h ^ 2 ≤ exactR (t + h) - exactR t - h * deriv exactR t := by
  let φ : ℝ → ℝ := fun x ↦
    exactR x - exactR t - (x - t) * deriv exactR t - (1 / 80) * (x - t) ^ 2
  let φ' : ℝ → ℝ := fun x ↦ deriv exactR x - deriv exactR t - (1 / 40) * (x - t)
  obtain ⟨hφ, hφ'⟩ := exactR_quad_taylor_monotone_aux t
  have hsub : Set.Icc t (t + h) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨ht.1.trans hx.1, hx.2.trans hth⟩
  have hmono' : MonotoneOn φ' (Set.Icc t (t + h)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t (t + h))
      (fun x _ ↦ (hφ' x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ' x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hφ' x).deriv]
    exact sub_nonneg.mpr (exactR_second_deriv_ge x (hsub (interior_subset hx)))
  have hφ'_nonneg : ∀ x ∈ Set.Icc t (t + h), 0 ≤ φ' x := fun x hx ↦ by
    have ht0 : φ' t = 0 := by simp [φ']
    exact ht0.symm.le.trans (hmono' ⟨le_rfl, by linarith⟩ hx hx.1)
  have hmono : MonotoneOn φ (Set.Icc t (t + h)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t (t + h))
      (fun x _ ↦ (hφ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hφ x).deriv]
    exact hφ'_nonneg x (interior_subset hx)
  have ht0 : φ t = 0 := by simp [φ]
  have hle := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rw [ht0] at hle
  dsimp only [φ] at hle
  linarith [show t + h - t = h by ring]

/-- Backward quadratic Taylor lower bound for `exactR` on `[0, 1]`. -/
theorem exactR_taylor_sub_lower_bwd {t h : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 ≤ h) (hth : 0 ≤ t - h) :
    (1 / 80) * h ^ 2 ≤ exactR (t - h) - exactR t + h * deriv exactR t := by
  let φ : ℝ → ℝ := fun x ↦
    exactR x - exactR t - (x - t) * deriv exactR t - (1 / 80) * (x - t) ^ 2
  let φ' : ℝ → ℝ := fun x ↦ deriv exactR x - deriv exactR t - (1 / 40) * (x - t)
  obtain ⟨hφ, hφ'⟩ := exactR_quad_taylor_monotone_aux t
  have hsub : Set.Icc (t - h) t ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨hth.trans hx.1, hx.2.trans ht.2⟩
  have hmono' : MonotoneOn φ' (Set.Icc (t - h) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (t - h) t)
      (fun x _ ↦ (hφ' x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ' x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hφ' x).deriv]
    exact sub_nonneg.mpr (exactR_second_deriv_ge x (hsub (interior_subset hx)))
  have hφ'_nonpos : ∀ x ∈ Set.Icc (t - h) t, φ' x ≤ 0 := fun x hx ↦ by
    have ht0 : φ' t = 0 := by simp [φ']
    exact (hmono' hx ⟨by linarith, le_rfl⟩ hx.2).trans ht0.le
  have hneg_mono : MonotoneOn (fun x ↦ -φ x) (Set.Icc (t - h) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (t - h) t)
      (fun x _ ↦ (hφ x).neg.continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ x).neg.differentiableAt.differentiableWithinAt) ?_
    intro x hx
    change 0 ≤ deriv (-φ) x
    rw [(hφ x).neg.deriv]
    exact neg_nonneg.mpr (hφ'_nonpos x (interior_subset hx))
  have ht0 : (-φ) t = 0 := by simp [φ]
  have hle : (-φ) (t - h) ≤ (-φ) t :=
    hneg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rw [ht0] at hle
  have hle' : -φ (t - h) ≤ 0 := hle
  dsimp only [φ] at hle'
  have hsub_eq : t - h - t = -h := by ring
  rw [hsub_eq] at hle'
  linarith [show (-h) ^ 2 = h ^ 2 by ring]

/-- Signed linear lower bound `h / 40 ≤ -rTimeTruncationErr exactR (exactV 1) t h` on `[0, 1]`. -/
theorem neg_rTimeTruncationErr_exactR_ge {t h : ℝ} (hh : 0 < h)
    (htl : 0 ≤ t - h) (htr : t + h ≤ 1) :
    h / 40 ≤ -rTimeTruncationErr exactR (exactV 1) t h := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfwd := exactR_taylor_sub_lower ht hh.le htr
  have hbwd := exactR_taylor_sub_lower_bwd ht hh.le htl
  have hV : exactV 1 t = deriv exactR t := by
    rw [exactV_apply, (hasDerivAt_exactR t).deriv]; ring
  rw [rTimeTruncationErr_apply, hV, bdf2TimeApprox_apply]
  have hnum : (1 / 20 : ℝ) * h ^ 2 ≤
      3 * (exactR (t + h) - exactR t - h * deriv exactR t) +
        (exactR (t - h) - exactR t + h * deriv exactR t) := by linarith
  have hid : (bdf2TimeApprox h (exactR (t - h)) (exactR t) (exactR (t + h)) -
        deriv exactR t) =
      (3 * (exactR (t + h) - exactR t - h * deriv exactR t) +
        (exactR (t - h) - exactR t + h * deriv exactR t)) / (2 * h) := by
    rw [bdf2TimeApprox_apply]
    field_simp [hh.ne']; ring
  rw [bdf2TimeApprox_apply] at hid
  rw [show -((deriv exactR t -
      (exactR (t + h) - exactR t + (exactR (t - h) - exactR t) / 3) / (2 * h / 3))) =
    (exactR (t + h) - exactR t + (exactR (t - h) - exactR t) / 3) / (2 * h / 3) -
      deriv exactR t by ring, hid]
  calc h / 40 = ((1 / 20 : ℝ) * h ^ 2) / (2 * h) := by field_simp [hh.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)

/-- Linear lower bound `h / 40 ≤ |rTimeTruncationErr exactR (exactV 1) t h|` on `[0, 1]`. -/
theorem abs_rTimeTruncationErr_exactR_ge {t h : ℝ} (hh : 0 < h)
    (htl : 0 ≤ t - h) (htr : t + h ≤ 1) :
    h / 40 ≤ |rTimeTruncationErr exactR (exactV 1) t h| :=
  (neg_rTimeTruncationErr_exactR_ge hh htl htr).trans (neg_le_abs _)

/-- Refutation of the claimed quadratic bound `|E_R^n| < c₃ * h^2` for `exactR`. -/
theorem not_rTimeTruncationErr_quadratic :
    ¬ ∃ c₃ > 0, ∀ M : ℕ, 2 ≤ M → ∀ n : ℕ, 1 ≤ n → n < M →
      |rTimeTruncationErr exactR (exactV 1) (meshPoint 1 M n) (timeStep 1 M)| <
        c₃ * (timeStep 1 M) ^ 2 := by
  rintro ⟨c₃, _, hbd⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 : ℝ) (40 * c₃))
  have hM2_real : (2 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hM40 : 40 * c₃ < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hM2 : 2 ≤ M := by exact_mod_cast hM2_real.le
  have hMpos : (0 : ℝ) < M := by positivity
  have hstep : 0 < timeStep 1 M := by rw [timeStep_apply]; positivity
  have hlt := hbd M hM2 1 le_rfl (by omega)
  have htl : 0 ≤ meshPoint 1 M 1 - timeStep 1 M := by
    rw [meshPoint_apply, timeStep_apply]; simp
  have htr : meshPoint 1 M 1 + timeStep 1 M ≤ 1 := by
    rw [meshPoint_apply, timeStep_apply, Nat.cast_one, one_mul,
      show (1 : ℝ) / M + 1 / M = 2 / M by ring]
    exact (div_le_one hMpos).mpr hM2_real.le
  have hge := abs_rTimeTruncationErr_exactR_ge hstep htl htr
  have hcomb : timeStep 1 M / 40 < c₃ * (timeStep 1 M) ^ 2 := hge.trans_lt hlt
  have hdiv : 1 / 40 < c₃ * timeStep 1 M := by nlinarith [hstep]
  rw [timeStep_apply] at hdiv
  have hmul : (M : ℝ) * (1 / 40) < (M : ℝ) * (c₃ * (1 / M)) :=
    mul_lt_mul_of_pos_left hdiv hMpos
  have hclean : (M : ℝ) * (c₃ * (1 / M)) = c₃ := by field_simp [hMpos.ne']
  linarith

end RadiusTruncation

end Papers.arxiv_2203_16453
