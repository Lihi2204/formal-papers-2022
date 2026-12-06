module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941, https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import Papers.arxiv_2204_11941.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Closed-Form Joint Probability Generating Functions (Theorem 1a and Theorem 1b)

Formalizes the closed-form solutions to the backward Kolmogorov differential equation system
`(eq:backward_A)`–`(eq:backward_B)` for the two-type continuous-time stem-cell branching process of
Nam H. Nguyen and Marek Kimmel, *Stochastic Models of Stem Cells and Their Descendants under
Different Criticality Assumptions* (`arXiv:2204.11941`), in the two critical-$B$-cell regimes:

1. **Theorem 1a (bi-critical case, $\alpha = 1/2$ and $p = 1/2$)**: solves the Riccati backward
   equation via reduction to the modified Bessel differential equation in terms of
   `Complex.besselI` (`bicriticalFB`, `bicriticalFA`, `theorem1a_bicritical_pgf`).
2. **Theorem 1b (non-critical $A$-cells and critical $B$-cells, $\alpha \ne 1/2$ and $p = 1/2$)**:
   solves the Riccati backward equation via reduction to Whittaker's confluent differential
   equation in terms of `Complex.whittakerM` and `Complex.whittakerW` (`noncriticalACriticalBFA`,
   `theorem1b_noncriticalA_criticalB_pgf`).

All results are proved under standard Lean axioms.

## Main declarations

- Theorem 1a definitions (`(B_theorem1)`, `(I_theorem1)`, `(FA_theorem1)`, `(kappa_theorem1)`,
  `(C_theorem1)`): `bicriticalMu`, `bicriticalW`, `bicriticalFB`, `bicriticalTheta`,
  `bicriticalI0Minus`, `bicriticalI0Plus`, `bicriticalI1Minus`, `bicriticalI1Plus`,
  `bicriticalFAOfConst`, `bicriticalKappa`, `bicriticalConstC`, `bicriticalFA`.
- Theorem 1a theorems: `hasDerivAt_bicriticalFB`, `hasDerivAt_bicriticalFAOfConst`,
  `bicriticalFA_zero`, `theorem1a_bicritical_pgf`.
- Theorem 1b definitions (`(MW_theorem2)`, `(FA_theorem2)`): `noncriticalACriticalBTheta`,
  `noncriticalACriticalBTheta1`, `noncriticalACriticalBTheta2`, `noncriticalACriticalBM0`,
  `noncriticalACriticalBM1`, `noncriticalACriticalBW0`, `noncriticalACriticalBW1`,
  `noncriticalACriticalBFAOfConst`, `noncriticalACriticalBKappa`, `noncriticalACriticalBConstC`,
  `noncriticalACriticalBFA`.
- Theorem 1b theorems: `hasDerivAt_noncriticalACriticalBFAOfConst`,
  `noncriticalACriticalBFA_zero`, `theorem1b_noncriticalA_criticalB_pgf`.

## Source correspondence

- `arxiv.tex`:
  - Section 4.2, Theorem 1(a): `bicriticalMu`, `bicriticalW`,
    `bicriticalFB`, `bicriticalTheta`, `bicriticalI0Minus`, `bicriticalI0Plus`,
    `bicriticalI1Minus`, `bicriticalI1Plus`, `bicriticalFAOfConst`, `bicriticalKappa`,
    `bicriticalConstC`, `bicriticalFA`, `theorem1a_bicritical_pgf`.
  - Section 4.2, Theorem 1(b) and Supplement,
    Proof of Theorem 1b: `noncriticalACriticalBTheta`, `noncriticalACriticalBTheta1`,
    `noncriticalACriticalBTheta2`, `noncriticalACriticalBM0`, `noncriticalACriticalBM1`,
    `noncriticalACriticalBW0`, `noncriticalACriticalBW1`, `noncriticalACriticalBFAOfConst`,
    `noncriticalACriticalBKappa`, `noncriticalACriticalBConstC`, `noncriticalACriticalBFA`,
    `theorem1b_noncriticalA_criticalB_pgf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_11941

/-! ### 1. Shared helper lemmas for complex square roots and time reparametrization -/

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sq, ← Complex.cpow_add _ _ hz, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hz)

private lemma inv_cpow_half_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (z⁻¹) ^ (1 / 2 : ℂ) = (z ^ (1 / 2 : ℂ))⁻¹ := by
  apply Complex.inv_cpow; intro hpi
  rw [Complex.arg_eq_pi_iff] at hpi
  rcases Complex.mem_slitPlane_iff.mp hz with h | h
  · linarith
  · exact h hpi.2

private lemma hasDerivAt_cpow_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) (1 / (2 * w ^ (1 / 2 : ℂ))) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hsq : w ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hw0
  refine ((hasDerivAt_id w).cpow_const hw).congr_deriv ?_
  dsimp only [id_eq]
  have h1 : w ^ ((1 - 2) / 2 : ℂ) * w ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hw0, show ((1 - 2) / 2 : ℂ) + 1 / 2 = 0 by norm_num,
      Complex.cpow_zero]
  field_simp [hw0, hsq]; linear_combination h1

private lemma hasDerivAt_inv_cpow_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ ↦ 1 / (2 * u ^ (1 / 2 : ℂ))) (-(1 / (4 * w * w ^ (1 / 2 : ℂ)))) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hsq : w ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hw0
  have hd := ((hasDerivAt_cpow_half hw).const_mul (2 : ℂ)).inv (mul_ne_zero two_ne_zero hsq)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [one_div])).congr_deriv ?_
  have hsq2 : (w ^ (1 / 2 : ℂ)) ^ 2 = w := cpow_half_sq w
  field_simp [hw0, hsq]; rw [hsq2]; ring

private lemma cpow_half_re_pos_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hgt : w.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ ?_
    rw [Complex.arg_eq_pi_iff] at hpi
    rcases Complex.mem_slitPlane_iff.mp hw with h | h
    · linarith
    · exact h hpi.2
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
  rw [him]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  (Complex.ofRealCLM.hasDerivAt (x := t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-! ### 2. Part 1 (Theorem 1a): Bi-critical case ($\alpha = 1 / 2$, $p = 1 / 2$) -/

/-- Dimensionless rate ratio $\mu = 4\lambda_A / \lambda_B$ (Theorem 1a–1b). -/
@[nolint defsWithUnderscore]
def bicriticalMu (P : StemCellParams) : ℂ := 4 * (P.lamA : ℂ) / (P.lamB : ℂ)

/-- Definitional unfolding of `bicriticalMu`. -/
theorem bicriticalMu_def (P : StemCellParams) :
    bicriticalMu P = 4 * (P.lamA : ℂ) / (P.lamB : ℂ) := by rfl

/-- Characteristic time variable $w(t) = \frac{\lambda_B t (1 - y) / 4 + 1}{1 - y} = \frac{1}{1 -
F_B(x, y, t)}$ in the critical-$B$-cell regime. -/
@[nolint defsWithUnderscore]
def bicriticalW (P : StemCellParams) (y : ℂ) (t : ℝ) : ℂ :=
  ((P.lamB : ℂ) * (t : ℂ) * (1 - y) / 4 + 1) / (1 - y)

/-- Definitional unfolding of `bicriticalW`. -/
theorem bicriticalW_def (P : StemCellParams) (y : ℂ) (t : ℝ) :
    bicriticalW P y t = ((P.lamB : ℂ) * (t : ℂ) * (1 - y) / 4 + 1) / (1 - y) := by rfl

/-- Explicit solution $F_B(x, y, t) = \frac{\lambda_B t (1 - y) / 2 + 2y}{\lambda_B t (1 - y) / 2
+ 2}$ to the critical-$B$-cell backward equation `(eq:backward_B)` (eq. `(B_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalFB (P : StemCellParams) (_x y : ℂ) (t : ℝ) : ℂ :=
  ((P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 * y) / ((P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2)

/-- Definitional unfolding of `bicriticalFB`. -/
theorem bicriticalFB_def (P : StemCellParams) (x y : ℂ) (t : ℝ) :
    bicriticalFB P x y t =
      ((P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 * y) /
        ((P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2) := by rfl

/-- Bessel order parameter $\theta = \sqrt{1 - \mu} = (1 - \mu)^{1 / 2}$ in Theorem 1a. -/
@[nolint defsWithUnderscore]
def bicriticalTheta (P : StemCellParams) : ℂ := (1 - bicriticalMu P) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `bicriticalTheta`. -/
theorem bicriticalTheta_def (P : StemCellParams) :
    bicriticalTheta P = (1 - bicriticalMu P) ^ (1 / 2 : ℂ) := by rfl

/-- Shorthand $I_0^-(w) = I(-\theta, \mu\sqrt{w})$ (eq. `(I_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalI0Minus (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.besselI (-bicriticalTheta P) (bicriticalMu P * w ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `bicriticalI0Minus`. -/
theorem bicriticalI0Minus_def (P : StemCellParams) (w : ℂ) :
    bicriticalI0Minus P w =
      Complex.besselI (-bicriticalTheta P) (bicriticalMu P * w ^ (1 / 2 : ℂ)) := by rfl

/-- Shorthand $I_0^+(w) = I(\theta, \mu\sqrt{w})$ (eq. `(I_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalI0Plus (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.besselI (bicriticalTheta P) (bicriticalMu P * w ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `bicriticalI0Plus`. -/
theorem bicriticalI0Plus_def (P : StemCellParams) (w : ℂ) :
    bicriticalI0Plus P w =
      Complex.besselI (bicriticalTheta P) (bicriticalMu P * w ^ (1 / 2 : ℂ)) := by rfl

/-- Shorthand $I_1^-(w) = I(-\theta + 1, \mu\sqrt{w})$ (eq. `(I_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalI1Minus (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.besselI (-bicriticalTheta P + 1) (bicriticalMu P * w ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `bicriticalI1Minus`. -/
theorem bicriticalI1Minus_def (P : StemCellParams) (w : ℂ) :
    bicriticalI1Minus P w =
      Complex.besselI (-bicriticalTheta P + 1) (bicriticalMu P * w ^ (1 / 2 : ℂ)) := by rfl

/-- Shorthand $I_1^+(w) = I(\theta + 1, \mu\sqrt{w})$ (eq. `(I_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalI1Plus (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.besselI (bicriticalTheta P + 1) (bicriticalMu P * w ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `bicriticalI1Plus`. -/
theorem bicriticalI1Plus_def (P : StemCellParams) (w : ℂ) :
    bicriticalI1Plus P w =
      Complex.besselI (bicriticalTheta P + 1) (bicriticalMu P * w ^ (1 / 2 : ℂ)) := by rfl

/-- General solution $F_A(w)$ in the bi-critical case parametrized by integration constant $C$
(eq. `(FA_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalFAOfConst (P : StemCellParams) (C w : ℂ) : ℂ :=
  (-4 / bicriticalMu P) *
    (bicriticalMu P / (2 * w ^ (1 / 2 : ℂ)) *
      (((-bicriticalTheta P / (bicriticalMu P * w ^ (1 / 2 : ℂ)) * bicriticalI0Minus P w +
          bicriticalI1Minus P w) +
        C * (bicriticalTheta P / (bicriticalMu P * w ^ (1 / 2 : ℂ)) * bicriticalI0Plus P w +
          bicriticalI1Plus P w)) /
        (bicriticalI0Minus P w + C * bicriticalI0Plus P w)) +
      1 / (2 * w) - bicriticalMu P * (1 + w) / (4 * w))

/-- Definitional unfolding of `bicriticalFAOfConst`. -/
theorem bicriticalFAOfConst_def (P : StemCellParams) (C w : ℂ) :
    bicriticalFAOfConst P C w =
      (-4 / bicriticalMu P) *
        (bicriticalMu P / (2 * w ^ (1 / 2 : ℂ)) *
          (((-bicriticalTheta P / (bicriticalMu P * w ^ (1 / 2 : ℂ)) * bicriticalI0Minus P w +
              bicriticalI1Minus P w) +
            C * (bicriticalTheta P / (bicriticalMu P * w ^ (1 / 2 : ℂ)) * bicriticalI0Plus P w +
              bicriticalI1Plus P w)) /
            (bicriticalI0Minus P w + C * bicriticalI0Plus P w)) +
          1 / (2 * w) - bicriticalMu P * (1 + w) / (4 * w)) := by rfl

/-- Auxiliary constant $\kappa = \frac{2 - y - x}{2\sqrt{1 - y}} - \frac{\sqrt{1 - y}}{\mu}$
determining the integration constant in Theorem 1a (eq. `(kappa_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalKappa (P : StemCellParams) (x y : ℂ) : ℂ :=
  (2 - y - x) / (2 * (1 - y) ^ (1 / 2 : ℂ)) - (1 - y) ^ (1 / 2 : ℂ) / bicriticalMu P

/-- Definitional unfolding of `bicriticalKappa`. -/
theorem bicriticalKappa_def (P : StemCellParams) (x y : ℂ) :
    bicriticalKappa P x y =
      (2 - y - x) / (2 * (1 - y) ^ (1 / 2 : ℂ)) - (1 - y) ^ (1 / 2 : ℂ) / bicriticalMu P := by rfl

/-- Integration constant $C = C(x, y)$ determined by $F_A(w = 1 / (1 - y)) = x$ in Theorem 1a
(eq. `(C_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalConstC (P : StemCellParams) (x y : ℂ) : ℂ :=
  let w0 : ℂ := 1 / (1 - y)
  let sqrt1y : ℂ := (1 - y) ^ (1 / 2 : ℂ)
  (bicriticalKappa P x y * bicriticalI0Minus P w0 -
    (-bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Minus P w0 +
      bicriticalI1Minus P w0)) /
  ((bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Plus P w0 + bicriticalI1Plus P w0) -
    bicriticalKappa P x y * bicriticalI0Plus P w0)

/-- Definitional unfolding of `bicriticalConstC`. -/
theorem bicriticalConstC_def (P : StemCellParams) (x y : ℂ) :
    bicriticalConstC P x y =
      let w0 : ℂ := 1 / (1 - y)
      let sqrt1y : ℂ := (1 - y) ^ (1 / 2 : ℂ)
      (bicriticalKappa P x y * bicriticalI0Minus P w0 -
        (-bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Minus P w0 +
          bicriticalI1Minus P w0)) /
      ((bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Plus P w0 +
          bicriticalI1Plus P w0) -
        bicriticalKappa P x y * bicriticalI0Plus P w0) := by rfl

/-- Closed-form joint probability generating function $F_A(x, y, t)$ in the bi-critical case
(Theorem 1a, eqs. `(FA_theorem1)`, `(C_theorem1)`, `(kappa_theorem1)`). -/
@[nolint defsWithUnderscore]
def bicriticalFA (P : StemCellParams) (x y : ℂ) (t : ℝ) : ℂ :=
  bicriticalFAOfConst P (bicriticalConstC P x y) (bicriticalW P y t)

/-- Definitional unfolding of `bicriticalFA`. -/
theorem bicriticalFA_def (P : StemCellParams) (x y : ℂ) (t : ℝ) :
    bicriticalFA P x y t =
      bicriticalFAOfConst P (bicriticalConstC P x y) (bicriticalW P y t) := by rfl

private lemma bicriticalMu_ne_zero (P : StemCellParams) : bicriticalMu P ≠ 0 := by
  have hA : (P.lamA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamA_pos.ne'
  have hB : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
  dsimp only [bicriticalMu]; exact div_ne_zero (mul_ne_zero (by norm_num) hA) hB

private lemma bicriticalTheta_sq (P : StemCellParams) :
    bicriticalTheta P ^ 2 = 1 - bicriticalMu P :=
  cpow_half_sq (1 - bicriticalMu P)

private lemma bicriticalMu_mul_cpow_half_mem_slitPlane (P : StemCellParams) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : bicriticalMu P * w ^ (1 / 2 : ℂ) ∈ Complex.slitPlane := by
  left
  have hμ : bicriticalMu P = ((4 * P.lamA / P.lamB : ℝ) : ℂ) := by
    dsimp only [bicriticalMu]; push_cast; rfl
  have hμ_pos : 0 < 4 * P.lamA / P.lamB := by
    have := P.lamA_pos; have := P.lamB_pos; positivity
  rw [hμ, Complex.re_ofReal_mul]; exact mul_pos hμ_pos (cpow_half_re_pos_of_slitPlane hw)

private lemma bicriticalW_zero (P : StemCellParams) (y : ℂ) : bicriticalW P y 0 = 1 / (1 - y) := by
  simp [bicriticalW]

private lemma hasDerivAt_bicriticalW (P : StemCellParams) {y : ℂ} (hy : 1 - y ≠ 0) (t : ℝ) :
    HasDerivAt (bicriticalW P y) ((P.lamB : ℂ) / 4) t := by
  have hd := (((((hasDerivAt_ofReal_complex t).const_mul (P.lamB : ℂ)).mul_const (1 - y)).div_const
    4).add_const 1).div_const (1 - y)
  refine hd.congr_deriv ?_; field_simp [hy]

private lemma bicriticalFB_zero (P : StemCellParams) (x y : ℂ) : bicriticalFB P x y 0 = y := by
  simp [bicriticalFB]

private lemma bicriticalFB_eq_sub_div_bicriticalW (P : StemCellParams) {y : ℂ}
    (hy : 1 - y ≠ 0) (x : ℂ) (t : ℝ)
    (hden : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 ≠ 0) :
    bicriticalFB P x y t = (bicriticalW P y t - 1) / bicriticalW P y t := by
  have hw0 : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 4 + 1 ≠ 0 := fun h ↦
    hden (by linear_combination 2 * h)
  dsimp only [bicriticalFB, bicriticalW]
  set u := (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 4 + 1
  have h1 : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 * y = 2 * u - 2 * (1 - y) := by
    dsimp only [u]; ring
  have h2 : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 = 2 * u := by dsimp only [u]; ring
  rw [h1, h2]; field_simp [hy, hw0]

/-- Verification that `bicriticalFB` solves the critical-$B$-cell backward Kolmogorov ODE
`(eq:backward_B)` when $p = 1 / 2$ (`P.IsCriticalB`). -/
theorem hasDerivAt_bicriticalFB {P : StemCellParams} (hB : P.IsCriticalB) (x y : ℂ) {t : ℝ}
    (hden : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 ≠ 0) :
    HasDerivAt (bicriticalFB P x y)
      (-(P.lamB : ℂ) * bicriticalFB P x y t +
        (P.lamB : ℂ) * progenyPGFB (P.p : ℂ) (P.q : ℂ) 0 (bicriticalFB P x y t)) t := by
  have hd_num := (((((hasDerivAt_ofReal_complex t).const_mul (P.lamB : ℂ)).mul_const
    (1 - y)).div_const 2).add_const (2 * y))
  have hd_den := (((((hasDerivAt_ofReal_complex t).const_mul (P.lamB : ℂ)).mul_const
    (1 - y)).div_const 2).add_const 2)
  refine (hd_num.div hd_den hden).congr_deriv ?_
  have hp : (P.p : ℂ) = 1 / 2 := by rw [hB]; norm_num
  have hq : (P.q : ℂ) = 1 / 2 := by
    have hqR : P.q = 1 / 2 := by rw [StemCellParams.q_def, hB]; norm_num
    rw [hqR]; norm_num
  dsimp only [bicriticalFB]
  rw [progenyPGFB_def, hp, hq]
  set D := (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2
  have hnum : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 * y = D - 2 * (1 - y) := by
    dsimp only [D]; ring
  rw [hnum]; field_simp [hden]; ring

private def bicriticalBesselMode (P : StemCellParams) (ν w : ℂ) : ℂ :=
  w ^ (1 / 2 : ℂ) * Complex.besselI ν (bicriticalMu P * w ^ (1 / 2 : ℂ))

private def bicriticalBesselModeDeriv (P : StemCellParams) (ν w : ℂ) : ℂ :=
  (1 / (2 * w ^ (1 / 2 : ℂ))) * Complex.besselI ν (bicriticalMu P * w ^ (1 / 2 : ℂ)) +
    (bicriticalMu P / 2) * deriv (Complex.besselI ν) (bicriticalMu P * w ^ (1 / 2 : ℂ))

private lemma hasDerivAt_bicriticalBesselMode (P : StemCellParams) (ν : ℂ) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (bicriticalBesselMode P ν) (bicriticalBesselModeDeriv P ν w) w := by
  have hsq : w ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero (Complex.slitPlane_ne_zero hw)
  have hz := bicriticalMu_mul_cpow_half_mem_slitPlane P hw
  have hd_bessel := (Complex.hasDerivAt_besselI ν hz).differentiableAt.hasDerivAt.comp w
    ((hasDerivAt_cpow_half hw).const_mul (bicriticalMu P))
  refine ((hasDerivAt_cpow_half hw).mul hd_bessel).congr_deriv ?_
  dsimp only [bicriticalBesselModeDeriv, Function.comp_def]; field_simp [hsq]

private lemma hasDerivAt_bicriticalBesselModeDeriv (P : StemCellParams) {ν : ℂ}
    (hν : ν ^ 2 = 1 - bicriticalMu P) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (bicriticalBesselModeDeriv P ν)
      ((bicriticalMu P / (4 * w)) * (bicriticalMu P - 1 / w) * bicriticalBesselMode P ν w) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hsq : w ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hw0
  have hz : bicriticalMu P * w ^ (1 / 2 : ℂ) ∈ Complex.slitPlane :=
    bicriticalMu_mul_cpow_half_mem_slitPlane P hw
  have hz0 : bicriticalMu P * w ^ (1 / 2 : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hz
  have hd_arg := (hasDerivAt_cpow_half hw).const_mul (bicriticalMu P)
  have hd_bessel := (Complex.hasDerivAt_besselI ν hz).differentiableAt.hasDerivAt.comp w hd_arg
  have hev_d1 : deriv (Complex.besselI ν) =ᶠ[𝓝 (bicriticalMu P * w ^ (1 / 2 : ℂ))]
      fun u ↦ (Complex.besselI (ν - 1) u + Complex.besselI (ν + 1) u) / 2 := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu
    exact Complex.deriv_besselI_eq_add_div ν hu
  have hdiff_d1 : DifferentiableAt ℂ (deriv (Complex.besselI ν))
      (bicriticalMu P * w ^ (1 / 2 : ℂ)) :=
    ((((Complex.hasDerivAt_besselI_div (ν - 1) hz).add
      (Complex.hasDerivAt_besselI_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq
      hev_d1).differentiableAt
  have hd_d1 : HasDerivAt (fun u : ℂ ↦ deriv (Complex.besselI ν) (bicriticalMu P * u ^ (1 / 2 : ℂ)))
      (deriv (deriv (Complex.besselI ν)) (bicriticalMu P * w ^ (1 / 2 : ℂ)) *
        (bicriticalMu P * (1 / (2 * w ^ (1 / 2 : ℂ))))) w := by
    simpa [Function.comp_def] using hdiff_d1.hasDerivAt.comp w hd_arg
  refine (((hasDerivAt_inv_cpow_half hw).mul hd_bessel).add
    (hd_d1.const_mul (bicriticalMu P / 2))).congr_deriv ?_
  have hode := Complex.sq_mul_deriv_deriv_besselI_sub ν hz
  have hsq2 : (w ^ (1 / 2 : ℂ)) ^ 2 = w := cpow_half_sq w
  dsimp only [bicriticalBesselMode, Function.comp_def]
  generalize bicriticalMu P = μ at hz0 hode hν ⊢
  generalize w ^ (1 / 2 : ℂ) = s at hsq hz0 hsq2 hode ⊢
  rcases hsq2 with rfl
  generalize Complex.besselI ν (μ * s) = I0 at hode ⊢
  generalize deriv (Complex.besselI ν) (μ * s) = I1 at hode ⊢
  generalize deriv (deriv (Complex.besselI ν)) (μ * s) = I2 at hode ⊢
  field_simp [hw0, hsq, hz0] at hode ⊢
  linear_combination 4 * hode + 4 * I0 * hν

private def bicriticalT (P : StemCellParams) (C w : ℂ) : ℂ :=
  w ^ (1 / 2 : ℂ) * (bicriticalI0Minus P w + C * bicriticalI0Plus P w)

private def bicriticalTDeriv (P : StemCellParams) (C w : ℂ) : ℂ :=
  (bicriticalMu P / 2) *
      ((-bicriticalTheta P / (bicriticalMu P * w ^ (1 / 2 : ℂ)) * bicriticalI0Minus P w +
          bicriticalI1Minus P w) +
        C * (bicriticalTheta P / (bicriticalMu P * w ^ (1 / 2 : ℂ)) * bicriticalI0Plus P w +
          bicriticalI1Plus P w)) +
    (1 / (2 * w)) * bicriticalT P C w

private lemma bicriticalT_eq_modes (P : StemCellParams) (C w : ℂ) :
    bicriticalT P C w =
      bicriticalBesselMode P (-bicriticalTheta P) w +
        C * bicriticalBesselMode P (bicriticalTheta P) w := by
  dsimp only [bicriticalT, bicriticalBesselMode, bicriticalI0Minus, bicriticalI0Plus]; ring

private lemma bicriticalTDeriv_eq_modes (P : StemCellParams) (C : ℂ) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    bicriticalTDeriv P C w =
      bicriticalBesselModeDeriv P (-bicriticalTheta P) w +
        C * bicriticalBesselModeDeriv P (bicriticalTheta P) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hsq : w ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hw0
  have hsq2 : (w ^ (1 / 2 : ℂ)) ^ 2 = w := cpow_half_sq w
  have hz := bicriticalMu_mul_cpow_half_mem_slitPlane P hw
  have hz0 : bicriticalMu P * w ^ (1 / 2 : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hz
  dsimp only [bicriticalTDeriv, bicriticalT, bicriticalBesselModeDeriv, bicriticalI0Minus,
    bicriticalI0Plus, bicriticalI1Minus, bicriticalI1Plus]
  rw [Complex.deriv_besselI (-bicriticalTheta P) hz, Complex.deriv_besselI (bicriticalTheta P) hz]
  generalize w ^ (1 / 2 : ℂ) = s at hsq hsq2 hz0 ⊢
  generalize Complex.besselI (-bicriticalTheta P) (bicriticalMu P * s) = I0m at *
  generalize Complex.besselI (bicriticalTheta P) (bicriticalMu P * s) = I0p at *
  generalize Complex.besselI (-bicriticalTheta P + 1) (bicriticalMu P * s) = I1m at *
  generalize Complex.besselI (bicriticalTheta P + 1) (bicriticalMu P * s) = I1p at *
  field_simp [hw0, hsq, hz0]; linear_combination (I0m + C * I0p) * hsq2

private lemma bicriticalFAOfConst_eq_T (P : StemCellParams) (C : ℂ) {w : ℂ} (hw : w ≠ 0)
    (hT : bicriticalI0Minus P w + C * bicriticalI0Plus P w ≠ 0) :
    bicriticalFAOfConst P C w =
      (-4 / bicriticalMu P) *
        (bicriticalTDeriv P C w / bicriticalT P C w - bicriticalMu P * (1 + w) / (4 * w)) := by
  have hsq : w ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hw
  have hμ0 : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
  dsimp only [bicriticalFAOfConst, bicriticalTDeriv, bicriticalT]
  generalize w ^ (1 / 2 : ℂ) = s at hsq ⊢
  generalize bicriticalI0Minus P w = I0m at hT ⊢; generalize bicriticalI0Plus P w = I0p at hT ⊢
  generalize bicriticalI1Minus P w = I1m at *; generalize bicriticalI1Plus P w = I1p at *
  generalize bicriticalMu P = μ at hμ0 ⊢; generalize bicriticalTheta P = θ at *
  field_simp [hw, hsq, hμ0, hT]

/-- Verification that `bicriticalFAOfConst` solves the Riccati differential equation with respect
to $w$ in the bi-critical case $\alpha = 1 / 2$ (Section 4.2, proof of Theorem 1a). -/
theorem hasDerivAt_bicriticalFAOfConst {P : StemCellParams} (hα : P.alpha = 1 / 2)
    (C : ℂ) {w : ℂ} (hw : w ∈ Complex.slitPlane)
    (hT : bicriticalI0Minus P w + C * bicriticalI0Plus P w ≠ 0) :
    HasDerivAt (bicriticalFAOfConst P C)
      (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2 * bicriticalFAOfConst P C w ^ 2 +
        bicriticalMu P * (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * ((w - 1) / w) - 1) *
          bicriticalFAOfConst P C w +
        bicriticalMu P * (P.alpha : ℂ) ^ 2 * ((w - 1) / w) ^ 2) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hTw : bicriticalT P C w ≠ 0 := mul_ne_zero (cpow_half_ne_zero hw0) hT
  have hθm : (-bicriticalTheta P) ^ 2 = 1 - bicriticalMu P := by
    rw [neg_sq]; exact bicriticalTheta_sq P
  have hdT : HasDerivAt (bicriticalT P C) (bicriticalTDeriv P C w) w := by
    have heq : (fun u ↦ bicriticalBesselMode P (-bicriticalTheta P) u +
        C * bicriticalBesselMode P (bicriticalTheta P) u) = bicriticalT P C :=
      funext fun u ↦ (bicriticalT_eq_modes P C u).symm
    rw [← heq, bicriticalTDeriv_eq_modes P C hw]
    exact (hasDerivAt_bicriticalBesselMode P (-bicriticalTheta P) hw).add
      ((hasDerivAt_bicriticalBesselMode P (bicriticalTheta P) hw).const_mul C)
  have hdT' : HasDerivAt (bicriticalTDeriv P C)
      ((bicriticalMu P / (4 * w)) * (bicriticalMu P - 1 / w) * bicriticalT P C w) w := by
    have hev : bicriticalTDeriv P C =ᶠ[𝓝 w]
        fun u ↦ bicriticalBesselModeDeriv P (-bicriticalTheta P) u +
          C * bicriticalBesselModeDeriv P (bicriticalTheta P) u := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with u hu
      exact bicriticalTDeriv_eq_modes P C hu
    refine (((hasDerivAt_bicriticalBesselModeDeriv P hθm hw).add
      ((hasDerivAt_bicriticalBesselModeDeriv P (bicriticalTheta_sq P) hw).const_mul
        C)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [bicriticalT_eq_modes P C w]; ring
  have hd_sub : HasDerivAt (fun u : ℂ ↦ bicriticalMu P * (1 + u) / (4 * u))
      (-(bicriticalMu P / (4 * w ^ 2))) w := by
    refine ((((hasDerivAt_id w).const_add (1 : ℂ)).const_mul (bicriticalMu P)).div
      ((hasDerivAt_id w).const_mul (4 : ℂ)) (mul_ne_zero (by norm_num) hw0)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hw0]; ring
  have hcont {ν : ℂ} : ContinuousAt
      (fun u ↦ Complex.besselI ν (bicriticalMu P * u ^ (1 / 2 : ℂ))) w :=
    ((Complex.hasDerivAt_besselI ν (bicriticalMu_mul_cpow_half_mem_slitPlane P hw)).comp w
      ((hasDerivAt_cpow_half hw).const_mul _)).continuousAt
  have hev_T : ∀ᶠ u in 𝓝 w, bicriticalI0Minus P u + C * bicriticalI0Plus P u ≠ 0 :=
    (hcont.add (hcont.const_mul C)).eventually_ne hT
  have hev_FA : bicriticalFAOfConst P C =ᶠ[𝓝 w]
      fun u ↦ (-4 / bicriticalMu P) *
        (bicriticalTDeriv P C u / bicriticalT P C u - bicriticalMu P * (1 + u) / (4 * u)) := by
    filter_upwards [eventually_ne_nhds hw0, hev_T] with u hu huT
    exact bicriticalFAOfConst_eq_T P C hu huT
  refine (((hdT'.div hdT hTw).sub hd_sub).const_mul (-4 / bicriticalMu P)).congr_of_eventuallyEq
    hev_FA |>.congr_deriv ?_
  rw [bicriticalFAOfConst_eq_T P C hw0 hT]
  have hαC : (P.alpha : ℂ) = 1 / 2 := by rw [hα]; norm_num
  rw [hαC]; field_simp [hw0, hTw, bicriticalMu_ne_zero P]; ring

/-- Initial condition $F_A(x, y, 0) = x$ for `bicriticalFA` (Theorem 1a). -/
theorem bicriticalFA_zero (P : StemCellParams) (x y : ℂ) (hy : 1 - y ∈ Complex.slitPlane)
    (hden : let w0 : ℂ := 1 / (1 - y)
      let sqrt1y : ℂ := (1 - y) ^ (1 / 2 : ℂ)
      (bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Plus P w0 +
        bicriticalI1Plus P w0) - bicriticalKappa P x y * bicriticalI0Plus P w0 ≠ 0)
    (hT0 : let w0 : ℂ := 1 / (1 - y)
      bicriticalI0Minus P w0 + bicriticalConstC P x y * bicriticalI0Plus P w0 ≠ 0) :
    bicriticalFA P x y 0 = x := by
  have hy0 : 1 - y ≠ 0 := Complex.slitPlane_ne_zero hy
  have hsqrt1y : (1 - y) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hy0
  have hsqrt1y2 : ((1 - y) ^ (1 / 2 : ℂ)) ^ 2 = 1 - y := cpow_half_sq (1 - y)
  have hw0_sqrt : (1 / (1 - y)) ^ (1 / 2 : ℂ) = ((1 - y) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [one_div]; exact inv_cpow_half_of_slitPlane hy
  have hμ0 : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
  dsimp only [bicriticalFA]; rw [bicriticalW_zero]
  let w0 : ℂ := 1 / (1 - y)
  change bicriticalFAOfConst P (bicriticalConstC P x y) w0 = x
  have hR : ((-bicriticalTheta P / (bicriticalMu P * w0 ^ (1 / 2 : ℂ)) * bicriticalI0Minus P w0 +
        bicriticalI1Minus P w0) +
      bicriticalConstC P x y *
        (bicriticalTheta P / (bicriticalMu P * w0 ^ (1 / 2 : ℂ)) * bicriticalI0Plus P w0 +
          bicriticalI1Plus P w0)) /
    (bicriticalI0Minus P w0 + bicriticalConstC P x y * bicriticalI0Plus P w0) =
    bicriticalKappa P x y := by
    dsimp only [bicriticalConstC] at hT0 ⊢
    change (bicriticalTheta P * (1 - y) ^ (1 / 2 : ℂ) / bicriticalMu P * bicriticalI0Plus P w0 +
        bicriticalI1Plus P w0) - bicriticalKappa P x y * bicriticalI0Plus P w0 ≠ 0 at hden
    dsimp only [w0] at hden hT0 ⊢; rw [hw0_sqrt]
    generalize (1 - y) ^ (1 / 2 : ℂ) = s at hsqrt1y hden hT0 ⊢
    generalize bicriticalI0Minus P (1 / (1 - y)) = I0m at hT0 ⊢
    generalize bicriticalI0Plus P (1 / (1 - y)) = I0p at hden hT0 ⊢
    generalize bicriticalI1Minus P (1 / (1 - y)) = I1m at hT0 ⊢
    generalize bicriticalI1Plus P (1 / (1 - y)) = I1p at hden hT0 ⊢
    generalize bicriticalKappa P x y = κ at hden hT0 ⊢
    generalize bicriticalMu P = μ at hμ0 hden hT0 ⊢
    generalize bicriticalTheta P = θ at hden hT0 ⊢
    have hden' : θ * s * I0p + μ * I1p - μ * κ * I0p ≠ 0 := by
      intro h0; apply hden; field_simp [hμ0]; linear_combination h0
    rw [div_eq_iff hT0]; field_simp [hsqrt1y, hμ0, hden']; ring
  dsimp only [bicriticalFAOfConst]; rw [hR]; dsimp only [bicriticalKappa, w0]; rw [hw0_sqrt]
  generalize (1 - y) ^ (1 / 2 : ℂ) = s at hsqrt1y hsqrt1y2 ⊢; generalize bicriticalMu P = μ at hμ0 ⊢
  field_simp [hy0, hsqrt1y, hμ0]; linear_combination 8 * hsqrt1y2

/-- **Theorem 1a (Bi-critical case)**: when $\alpha = 1 / 2$ and $p = 1 / 2$, `(bicriticalFA P x y,
bicriticalFB P x y)` solves the backward Kolmogorov differential equation system
`(eq:backward_A)`–`(eq:backward_B)` with initial values $(x, y)$. -/
theorem theorem1a_bicritical_pgf {P : StemCellParams} (h : P.IsBicritical) (x y : ℂ)
    (S : Set ℝ) (hy : 1 - y ∈ Complex.slitPlane)
    (hC_den : let w0 : ℂ := 1 / (1 - y)
      let sqrt1y : ℂ := (1 - y) ^ (1 / 2 : ℂ)
      (bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Plus P w0 +
        bicriticalI1Plus P w0) - bicriticalKappa P x y * bicriticalI0Plus P w0 ≠ 0)
    (hT0 : let w0 : ℂ := 1 / (1 - y)
      bicriticalI0Minus P w0 + bicriticalConstC P x y * bicriticalI0Plus P w0 ≠ 0)
    (hS_slit : ∀ t ∈ S, bicriticalW P y t ∈ Complex.slitPlane)
    (hS_nz : ∀ t ∈ S,
      bicriticalI0Minus P (bicriticalW P y t) +
        bicriticalConstC P x y * bicriticalI0Plus P (bicriticalW P y t) ≠ 0) :
    SatisfiesBackwardSystem P x y S (bicriticalFA P x y) (bicriticalFB P x y) := by
  have hy0 : 1 - y ≠ 0 := Complex.slitPlane_ne_zero hy
  refine ⟨bicriticalFA_zero P x y hy hC_den hT0, bicriticalFB_zero P x y, fun t ht ↦ ?_⟩
  have hw_slit : bicriticalW P y t ∈ Complex.slitPlane := hS_slit t ht
  have hw0 : bicriticalW P y t ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hden : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 ≠ 0 := by
    intro h0; apply hw0; dsimp only [bicriticalW]
    have h4 : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 4 + 1 = 0 := by linear_combination h0 / 2
    rw [h4, zero_div]
  refine ⟨?_, hasDerivAt_bicriticalFB h.2 x y hden⟩
  refine ((hasDerivAt_bicriticalFAOfConst h.1 (bicriticalConstC P x y) hw_slit
    (hS_nz t ht)).comp t (hasDerivAt_bicriticalW P hy0 t)).congr_deriv ?_
  have hFB := bicriticalFB_eq_sub_div_bicriticalW P hy0 x t hden
  dsimp only [bicriticalFA, Function.comp_def]; rw [progenyPGFA_def, hFB]
  have hμ : (P.lamB : ℂ) / 4 * bicriticalMu P = (P.lamA : ℂ) := by
    have hB0 : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
    dsimp only [bicriticalMu]; field_simp [hB0]
  generalize bicriticalFAOfConst P (bicriticalConstC P x y) (bicriticalW P y t) = FA
  generalize (bicriticalW P y t - 1) / bicriticalW P y t = W
  linear_combination
    (FA ^ 2 * (1 - (P.alpha : ℂ)) ^ 2 +
      FA * (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * W - 1) + (P.alpha : ℂ) ^ 2 * W ^ 2) * hμ

/-! ### 3. Part 2 (Theorem 1b): Non-critical $A$-cells and critical $B$-cells ($\alpha \ne 1/2$,
$p = 1/2$) -/

/-- Rescaling parameter $\theta = |1 - 2\alpha| \mu$ in Theorem 1b. -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBTheta (P : StemCellParams) : ℂ :=
  ((|1 - 2 * P.alpha| : ℝ) : ℂ) * bicriticalMu P

/-- Definitional unfolding of `noncriticalACriticalBTheta`. -/
theorem noncriticalACriticalBTheta_def (P : StemCellParams) :
    noncriticalACriticalBTheta P = ((|1 - 2 * P.alpha| : ℝ) : ℂ) * bicriticalMu P := by rfl

/-- First Whittaker parameter $\theta_1 = -\frac{\mu(1 - \alpha)\alpha}{|1 - 2\alpha|}$ in
Theorem 1b. -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBTheta1 (P : StemCellParams) : ℂ :=
  -(bicriticalMu P * (1 - (P.alpha : ℂ)) * (P.alpha : ℂ)) / ((|1 - 2 * P.alpha| : ℝ) : ℂ)

/-- Definitional unfolding of `noncriticalACriticalBTheta1`. -/
theorem noncriticalACriticalBTheta1_def (P : StemCellParams) :
    noncriticalACriticalBTheta1 P =
      -(bicriticalMu P * (1 - (P.alpha : ℂ)) * (P.alpha : ℂ)) /
        ((|1 - 2 * P.alpha| : ℝ) : ℂ) := by rfl

/-- Second Whittaker parameter $\theta_2 = \frac{1}{2}\sqrt{1 - 4\mu\alpha + 4\mu\alpha^2}$ in
Theorem 1b. -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBTheta2 (P : StemCellParams) : ℂ :=
  (1 / 2 : ℂ) *
    (1 - 4 * bicriticalMu P * (P.alpha : ℂ) + 4 * bicriticalMu P * (P.alpha : ℂ) ^ 2) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `noncriticalACriticalBTheta2`. -/
theorem noncriticalACriticalBTheta2_def (P : StemCellParams) :
    noncriticalACriticalBTheta2 P =
      (1 / 2 : ℂ) *
        (1 - 4 * bicriticalMu P * (P.alpha : ℂ) +
          4 * bicriticalMu P * (P.alpha : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by rfl

/-- Shorthand $M_0(w) = M(\theta_1, \theta_2, \theta w)$ (eq. `(MW_theorem2)`). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBM0 (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.whittakerM (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w)

/-- Definitional unfolding of `noncriticalACriticalBM0`. -/
theorem noncriticalACriticalBM0_def (P : StemCellParams) (w : ℂ) :
    noncriticalACriticalBM0 P w =
      Complex.whittakerM (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P)
        (noncriticalACriticalBTheta P * w) := by rfl

/-- Shorthand $M_1(w) = M(\theta_1 + 1, \theta_2, \theta w)$ (eq. `(MW_theorem2)`). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBM1 (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.whittakerM (noncriticalACriticalBTheta1 P + 1) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w)

/-- Definitional unfolding of `noncriticalACriticalBM1`. -/
theorem noncriticalACriticalBM1_def (P : StemCellParams) (w : ℂ) :
    noncriticalACriticalBM1 P w =
      Complex.whittakerM (noncriticalACriticalBTheta1 P + 1) (noncriticalACriticalBTheta2 P)
        (noncriticalACriticalBTheta P * w) := by rfl

/-- Shorthand $W_0(w) = W(\theta_1, \theta_2, \theta w)$ (eq. `(MW_theorem2)`). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBW0 (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.whittakerW (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w)

/-- Definitional unfolding of `noncriticalACriticalBW0`. -/
theorem noncriticalACriticalBW0_def (P : StemCellParams) (w : ℂ) :
    noncriticalACriticalBW0 P w =
      Complex.whittakerW (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P)
        (noncriticalACriticalBTheta P * w) := by rfl

/-- Shorthand $W_1(w) = W(\theta_1 + 1, \theta_2, \theta w)$ (eq. `(MW_theorem2)`). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBW1 (P : StemCellParams) (w : ℂ) : ℂ :=
  Complex.whittakerW (noncriticalACriticalBTheta1 P + 1) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w)

/-- Definitional unfolding of `noncriticalACriticalBW1`. -/
theorem noncriticalACriticalBW1_def (P : StemCellParams) (w : ℂ) :
    noncriticalACriticalBW1 P w =
      Complex.whittakerW (noncriticalACriticalBTheta1 P + 1) (noncriticalACriticalBTheta2 P)
        (noncriticalACriticalBTheta P * w) := by rfl

/-- General solution $F_A(w)$ in the non-critical-$A$, critical-$B$ case parametrized by
integration constant $C$ (eq. `(FA_theorem2)`). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBFAOfConst (P : StemCellParams) (C w : ℂ) : ℂ :=
  (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)) *
    (noncriticalACriticalBTheta P / 2 - noncriticalACriticalBTheta1 P / w +
      (1 / w) *
        (((1 / 2 + noncriticalACriticalBTheta1 P + noncriticalACriticalBTheta2 P) *
            noncriticalACriticalBM1 P w - C * noncriticalACriticalBW1 P w) /
          (noncriticalACriticalBM0 P w + C * noncriticalACriticalBW0 P w)) -
      bicriticalMu P * (w + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - w)) / (2 * w))

/-- Definitional unfolding of `noncriticalACriticalBFAOfConst`. -/
theorem noncriticalACriticalBFAOfConst_def (P : StemCellParams) (C w : ℂ) :
    noncriticalACriticalBFAOfConst P C w =
      (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)) *
        (noncriticalACriticalBTheta P / 2 - noncriticalACriticalBTheta1 P / w +
          (1 / w) *
            (((1 / 2 + noncriticalACriticalBTheta1 P + noncriticalACriticalBTheta2 P) *
                noncriticalACriticalBM1 P w - C * noncriticalACriticalBW1 P w) /
              (noncriticalACriticalBM0 P w + C * noncriticalACriticalBW0 P w)) -
          bicriticalMu P *
            (w + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - w)) / (2 * w)) := by rfl

/-- Auxiliary constant $\kappa = \frac{1}{1 - y}\left(-\mu(1 - \alpha)^2 x + \frac{\mu(1 -
2\alpha(1 - \alpha)y)}{2} - \frac{\theta}{2} + \theta_1(1 - y)\right)$ determining the
integration constant in Theorem 1b. -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBKappa (P : StemCellParams) (x y : ℂ) : ℂ :=
  (1 / (1 - y)) *
    (-bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2 * x +
      bicriticalMu P * (1 - 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * y) / 2 -
      noncriticalACriticalBTheta P / 2 + noncriticalACriticalBTheta1 P * (1 - y))

/-- Definitional unfolding of `noncriticalACriticalBKappa`. -/
theorem noncriticalACriticalBKappa_def (P : StemCellParams) (x y : ℂ) :
    noncriticalACriticalBKappa P x y =
      (1 / (1 - y)) *
        (-bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2 * x +
          bicriticalMu P * (1 - 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * y) / 2 -
          noncriticalACriticalBTheta P / 2 + noncriticalACriticalBTheta1 P * (1 - y)) := by rfl

/-- Integration constant $C = C(x, y)$ determined by $F_A(w = 1 / (1 - y)) = x$ in Theorem 1b. -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBConstC (P : StemCellParams) (x y : ℂ) : ℂ :=
  let w0 : ℂ := 1 / (1 - y)
  ((1 / 2 + noncriticalACriticalBTheta1 P + noncriticalACriticalBTheta2 P) *
      noncriticalACriticalBM1 P w0 -
    noncriticalACriticalBKappa P x y * noncriticalACriticalBM0 P w0) /
  (noncriticalACriticalBKappa P x y * noncriticalACriticalBW0 P w0 + noncriticalACriticalBW1 P w0)

/-- Definitional unfolding of `noncriticalACriticalBConstC`. -/
theorem noncriticalACriticalBConstC_def (P : StemCellParams) (x y : ℂ) :
    noncriticalACriticalBConstC P x y =
      let w0 : ℂ := 1 / (1 - y)
      ((1 / 2 + noncriticalACriticalBTheta1 P + noncriticalACriticalBTheta2 P) *
          noncriticalACriticalBM1 P w0 -
        noncriticalACriticalBKappa P x y * noncriticalACriticalBM0 P w0) /
      (noncriticalACriticalBKappa P x y * noncriticalACriticalBW0 P w0 +
        noncriticalACriticalBW1 P w0) := by rfl

/-- Closed-form joint probability generating function $F_A(x, y, t)$ in the non-critical-$A$,
critical-$B$ case (Theorem 1b, eqs. `(FA_theorem2)` and `(MW_theorem2)`). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBFA (P : StemCellParams) (x y : ℂ) (t : ℝ) : ℂ :=
  noncriticalACriticalBFAOfConst P (noncriticalACriticalBConstC P x y) (bicriticalW P y t)

/-- Definitional unfolding of `noncriticalACriticalBFA`. -/
theorem noncriticalACriticalBFA_def (P : StemCellParams) (x y : ℂ) (t : ℝ) :
    noncriticalACriticalBFA P x y t =
      noncriticalACriticalBFAOfConst P (noncriticalACriticalBConstC P x y)
        (bicriticalW P y t) := by rfl

private lemma abs_one_sub_two_alpha_pos {P : StemCellParams} (hα : P.alpha ≠ 1 / 2) :
    0 < |1 - 2 * P.alpha| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hα (by linarith))

private lemma noncriticalACriticalBTheta_pos_real {P : StemCellParams} (hα : P.alpha ≠ 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ noncriticalACriticalBTheta P = (r : ℂ) :=
  ⟨|1 - 2 * P.alpha| * (4 * P.lamA / P.lamB),
    by have := abs_one_sub_two_alpha_pos hα; have := P.lamA_pos; have := P.lamB_pos; positivity,
    by dsimp only [noncriticalACriticalBTheta, bicriticalMu]; push_cast; ring⟩

private lemma noncriticalACriticalBTheta_ne_zero {P : StemCellParams} (hα : P.alpha ≠ 1 / 2) :
    noncriticalACriticalBTheta P ≠ 0 := by
  obtain ⟨r, hr, hθ⟩ := noncriticalACriticalBTheta_pos_real hα
  rw [hθ]; exact Complex.ofReal_ne_zero.mpr hr.ne'

private lemma noncriticalACriticalBTheta_mul_re_pos {P : StemCellParams} (hα : P.alpha ≠ 1 / 2)
    {w : ℂ} (hw : 0 < w.re) : 0 < (noncriticalACriticalBTheta P * w).re := by
  obtain ⟨r, hr, hθ⟩ := noncriticalACriticalBTheta_pos_real hα
  rw [hθ, Complex.re_ofReal_mul]; exact mul_pos hr hw

private lemma noncriticalACriticalBTheta_sq (P : StemCellParams) :
    noncriticalACriticalBTheta P ^ 2 =
      bicriticalMu P ^ 2 * (1 - 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ))) := by
  have habs : ((|1 - 2 * P.alpha| : ℝ) : ℂ) ^ 2 = (1 - 2 * (P.alpha : ℂ)) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  dsimp only [noncriticalACriticalBTheta]; rw [mul_pow, habs]; ring

private lemma noncriticalACriticalBTheta_mul_theta1 {P : StemCellParams} (hα : P.alpha ≠ 1 / 2) :
    noncriticalACriticalBTheta P * noncriticalACriticalBTheta1 P =
      -(bicriticalMu P ^ 2 * (1 - (P.alpha : ℂ)) * (P.alpha : ℂ)) := by
  have h1 : ((|1 - 2 * P.alpha| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_one_sub_two_alpha_pos hα).ne'
  dsimp only [noncriticalACriticalBTheta, noncriticalACriticalBTheta1]; field_simp [h1]

private lemma noncriticalACriticalBTheta2_sq (P : StemCellParams) :
    noncriticalACriticalBTheta2 P ^ 2 =
      1 / 4 - bicriticalMu P * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) := by
  dsimp only [noncriticalACriticalBTheta2]; rw [mul_pow, cpow_half_sq]; ring

private lemma noncriticalACriticalBTheta2_pole_free (P : StemCellParams) (n : ℕ) :
    1 + 2 * noncriticalACriticalBTheta2 P + (n : ℂ) ≠ 0 := by
  let r : ℝ := 1 - 4 * (4 * P.lamA / P.lamB) * P.alpha + 4 * (4 * P.lamA / P.lamB) * P.alpha ^ 2
  have h2θ : 2 * noncriticalACriticalBTheta2 P = (r : ℂ) ^ (1 / 2 : ℂ) := by
    dsimp only [noncriticalACriticalBTheta2, bicriticalMu, r]; push_cast; ring
  rw [h2θ]
  rcases le_or_gt 0 r with hr | hr
  · have hcp : (r : ℂ) ^ (1 / 2 : ℂ) = (((r ^ (1 / 2 : ℝ) : ℝ)) : ℂ) := by
      rw [Complex.ofReal_cpow hr]; push_cast; rfl
    rw [hcp]; intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Real.rpow_nonneg hr (1 / 2 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  · intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.one_im, Complex.natCast_im, Complex.zero_im, zero_add,
      add_zero] at him
    have hsq : ((r : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (r : ℂ) := cpow_half_sq (r : ℂ)
    have hre_s : (r : ℂ) ^ (1 / 2 : ℂ) = (((r : ℂ) ^ (1 / 2 : ℂ)).re : ℂ) := Complex.ext rfl him
    rw [hre_s, ← Complex.ofReal_pow] at hsq
    have hr_eq : ((r : ℂ) ^ (1 / 2 : ℂ)).re ^ 2 = r := Complex.ofReal_injective hsq
    nlinarith [sq_nonneg ((r : ℂ) ^ (1 / 2 : ℂ)).re]

private def noncriticalACriticalBT (P : StemCellParams) (C w : ℂ) : ℂ :=
  noncriticalACriticalBM0 P w + C * noncriticalACriticalBW0 P w

private def noncriticalACriticalBTDeriv (P : StemCellParams) (C w : ℂ) : ℂ :=
  (noncriticalACriticalBTheta P / 2 - noncriticalACriticalBTheta1 P / w) *
      noncriticalACriticalBT P C w +
    (1 / w) *
      ((1 / 2 + noncriticalACriticalBTheta1 P + noncriticalACriticalBTheta2 P) *
          noncriticalACriticalBM1 P w - C * noncriticalACriticalBW1 P w)

private lemma noncriticalACriticalBTDeriv_eq_deriv {P : StemCellParams} (hα : P.alpha ≠ 1 / 2)
    (C : ℂ) {w : ℂ} (hw : 0 < w.re) :
    noncriticalACriticalBTDeriv P C w =
      noncriticalACriticalBTheta P *
        (deriv (Complex.whittakerM (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P))
            (noncriticalACriticalBTheta P * w) +
          C * deriv
            (Complex.whittakerW (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P))
            (noncriticalACriticalBTheta P * w)) := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have hθ0 : noncriticalACriticalBTheta P ≠ 0 := noncriticalACriticalBTheta_ne_zero hα
  have hθw : 0 < (noncriticalACriticalBTheta P * w).re :=
    noncriticalACriticalBTheta_mul_re_pos hα hw
  dsimp only [noncriticalACriticalBTDeriv, noncriticalACriticalBT, noncriticalACriticalBM0,
    noncriticalACriticalBM1, noncriticalACriticalBW0, noncriticalACriticalBW1]
  rw [Complex.deriv_whittakerM _ (noncriticalACriticalBTheta2_pole_free P) (Or.inl hθw),
    Complex.deriv_whittakerW _ _ hθw]
  generalize Complex.whittakerM (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w) = M0 at *
  generalize Complex.whittakerM (noncriticalACriticalBTheta1 P + 1) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w) = M1 at *
  generalize Complex.whittakerW (noncriticalACriticalBTheta1 P) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w) = W0 at *
  generalize Complex.whittakerW (noncriticalACriticalBTheta1 P + 1) (noncriticalACriticalBTheta2 P)
    (noncriticalACriticalBTheta P * w) = W1 at *
  field_simp [hw0, hθ0]; ring

private lemma noncriticalACriticalBFAOfConst_eq_T {P : StemCellParams} (hα1 : P.alpha ≠ 1)
    (C : ℂ) {w : ℂ} (hw : w ≠ 0)
    (hT : noncriticalACriticalBM0 P w + C * noncriticalACriticalBW0 P w ≠ 0) :
    noncriticalACriticalBFAOfConst P C w =
      (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)) *
        (noncriticalACriticalBTDeriv P C w / noncriticalACriticalBT P C w -
          bicriticalMu P * (w + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - w)) / (2 * w)) := by
  have h1α : 1 - (P.alpha : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hα1 (Complex.ofReal_injective h.symm))
  have hμ0 : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
  dsimp only [noncriticalACriticalBFAOfConst, noncriticalACriticalBTDeriv, noncriticalACriticalBT]
  generalize noncriticalACriticalBM0 P w = M0 at hT ⊢
  generalize noncriticalACriticalBM1 P w = M1 at *
  generalize noncriticalACriticalBW0 P w = W0 at hT ⊢
  generalize noncriticalACriticalBW1 P w = W1 at *
  generalize bicriticalMu P = μ at hμ0 ⊢; generalize noncriticalACriticalBTheta P = θ at *
  generalize noncriticalACriticalBTheta1 P = θ₁ at *
  generalize noncriticalACriticalBTheta2 P = θ₂ at *
  generalize (P.alpha : ℂ) = α at h1α ⊢
  field_simp [hw, hμ0, h1α, hT]

/-- Verification that `noncriticalACriticalBFAOfConst` solves the Riccati differential equation with
respect to $w$ in the non-critical-$A$, critical-$B$ case $\alpha \ne 1 / 2$ (Theorem 1b). -/
theorem hasDerivAt_noncriticalACriticalBFAOfConst {P : StemCellParams} (hα_half : P.alpha ≠ 1 / 2)
    (hα_one : P.alpha ≠ 1) (C : ℂ) {w : ℂ} (hw : 0 < w.re)
    (hT : noncriticalACriticalBM0 P w + C * noncriticalACriticalBW0 P w ≠ 0) :
    HasDerivAt (noncriticalACriticalBFAOfConst P C)
      (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2 * noncriticalACriticalBFAOfConst P C w ^ 2 +
        bicriticalMu P * (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * ((w - 1) / w) - 1) *
          noncriticalACriticalBFAOfConst P C w +
        bicriticalMu P * (P.alpha : ℂ) ^ 2 * ((w - 1) / w) ^ 2) w := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have h1α : 1 - (P.alpha : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hα_one (Complex.ofReal_injective h.symm))
  have hθ0 : noncriticalACriticalBTheta P ≠ 0 := noncriticalACriticalBTheta_ne_zero hα_half
  have hθw : 0 < (noncriticalACriticalBTheta P * w).re :=
    noncriticalACriticalBTheta_mul_re_pos hα_half hw
  have hTw : noncriticalACriticalBT P C w ≠ 0 := hT
  let θ := noncriticalACriticalBTheta P; let θ₁ := noncriticalACriticalBTheta1 P
  let θ₂ := noncriticalACriticalBTheta2 P; let hμ := noncriticalACriticalBTheta2_pole_free P
  have hd_arg : HasDerivAt (fun u : ℂ ↦ θ * u) θ w := by simpa using (hasDerivAt_id w).const_mul θ
  have hdM :
      HasDerivAt (noncriticalACriticalBM0 P) (θ * deriv (Complex.whittakerM θ₁ θ₂) (θ * w)) w :=
    ((Complex.hasDerivAt_whittakerM θ₁ hμ (Or.inl hθw)).differentiableAt.hasDerivAt.comp w
      hd_arg).congr_deriv (by ring)
  have hdW :
      HasDerivAt (noncriticalACriticalBW0 P) (θ * deriv (Complex.whittakerW θ₁ θ₂) (θ * w)) w :=
    ((Complex.hasDerivAt_whittakerW θ₁ θ₂ hθw).differentiableAt.hasDerivAt.comp w
      hd_arg).congr_deriv (by ring)
  have hdT : HasDerivAt (noncriticalACriticalBT P C) (noncriticalACriticalBTDeriv P C w) w := by
    rw [noncriticalACriticalBTDeriv_eq_deriv hα_half C hw]
    exact (hdM.add (hdW.const_mul C)).congr_deriv (by ring)
  have hev_dM : deriv (Complex.whittakerM θ₁ θ₂) =ᶠ[𝓝 (θ * w)]
      fun z ↦ (1 / 2 - θ₁ * z⁻¹) * Complex.whittakerM θ₁ θ₂ z +
        ((1 / 2 + θ₁ + θ₂) * z⁻¹) * Complex.whittakerM (θ₁ + 1) θ₂ z := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds (Or.inl hθw)] with z hz
    simpa only [div_eq_mul_inv] using Complex.deriv_whittakerM θ₁ hμ hz
  have hdiff_dM : DifferentiableAt ℂ (deriv (Complex.whittakerM θ₁ θ₂)) (θ * w) := by
    have hz0 : θ * w ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hθw)
    exact (((((differentiableAt_inv hz0).const_mul θ₁).const_sub (1 / 2) |>.mul
        (Complex.hasDerivAt_whittakerM θ₁ hμ (Or.inl hθw)).differentiableAt).add
      (((differentiableAt_inv hz0).const_mul (1 / 2 + θ₁ + θ₂)).mul
        (Complex.hasDerivAt_whittakerM (θ₁ + 1) hμ
          (Or.inl hθw)).differentiableAt)).hasDerivAt.congr_of_eventuallyEq
      hev_dM).differentiableAt
  have hev_dW : deriv (Complex.whittakerW θ₁ θ₂) =ᶠ[𝓝 (θ * w)]
      fun z ↦ (1 / 2 - θ₁ * z⁻¹) * Complex.whittakerW θ₁ θ₂ z -
        z⁻¹ * Complex.whittakerW (θ₁ + 1) θ₂ z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hθw] with z hz
    simpa only [div_eq_mul_inv, one_mul] using Complex.deriv_whittakerW θ₁ θ₂ hz
  have hdiff_dW : DifferentiableAt ℂ (deriv (Complex.whittakerW θ₁ θ₂)) (θ * w) := by
    have hz0 : θ * w ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hθw)
    exact (((((differentiableAt_inv hz0).const_mul θ₁).const_sub (1 / 2) |>.mul
        (Complex.hasDerivAt_whittakerW θ₁ θ₂ hθw).differentiableAt).sub
      ((differentiableAt_inv hz0).mul
        (Complex.hasDerivAt_whittakerW (θ₁ + 1) θ₂
          hθw).differentiableAt)).hasDerivAt.congr_of_eventuallyEq
      hev_dW).differentiableAt
  have hev_T' : noncriticalACriticalBTDeriv P C =ᶠ[𝓝 w]
      fun u ↦ θ * (deriv (Complex.whittakerM θ₁ θ₂) (θ * u) +
        C * deriv (Complex.whittakerW θ₁ θ₂) (θ * u)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with u hu
    exact noncriticalACriticalBTDeriv_eq_deriv hα_half C hu
  have hd_dM : HasDerivAt (fun u : ℂ ↦ deriv (Complex.whittakerM θ₁ θ₂) (θ * u))
      (deriv (deriv (Complex.whittakerM θ₁ θ₂)) (θ * w) * θ) w := by
    simpa [Function.comp_def] using hdiff_dM.hasDerivAt.comp w hd_arg
  have hd_dW : HasDerivAt (fun u : ℂ ↦ deriv (Complex.whittakerW θ₁ θ₂) (θ * u))
      (deriv (deriv (Complex.whittakerW θ₁ θ₂)) (θ * w) * θ) w := by
    simpa [Function.comp_def] using hdiff_dW.hasDerivAt.comp w hd_arg
  let Q : ℂ :=
    bicriticalMu P ^ 2 * (w + 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - w)) / (4 * w) -
      bicriticalMu P * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) / w ^ 2
  have hdT' : HasDerivAt (noncriticalACriticalBTDeriv P C)
      (Q * noncriticalACriticalBT P C w) w := by
    refine ((hd_dM.add (hd_dW.const_mul C)).const_mul θ).congr_of_eventuallyEq
      hev_T' |>.congr_deriv ?_
    have hodeM := Complex.whittakerM_ode θ₁ hμ (Or.inl hθw)
    have hodeW := Complex.whittakerW_ode θ₁ θ₂ hθw
    have hθsq := noncriticalACriticalBTheta_sq P
    have hθθ1 := noncriticalACriticalBTheta_mul_theta1 hα_half
    have hθ2sq := noncriticalACriticalBTheta2_sq P
    have hθ0' : θ ≠ 0 := hθ0
    dsimp only [Q, noncriticalACriticalBT, noncriticalACriticalBM0, noncriticalACriticalBW0]
    change θ * (deriv (deriv (Complex.whittakerM θ₁ θ₂)) (θ * w) * θ +
        C * (deriv (deriv (Complex.whittakerW θ₁ θ₂)) (θ * w) * θ)) = _
    change deriv (deriv (Complex.whittakerM θ₁ θ₂)) (θ * w) +
        (-1 / 4 + θ₁ / (θ * w) + (1 / 4 - θ₂ ^ 2) / (θ * w) ^ 2) *
          Complex.whittakerM θ₁ θ₂ (θ * w) = 0 at hodeM
    change deriv (deriv (Complex.whittakerW θ₁ θ₂)) (θ * w) +
        (-1 / 4 + θ₁ / (θ * w) + (1 / 4 - θ₂ ^ 2) / (θ * w) ^ 2) *
          Complex.whittakerW θ₁ θ₂ (θ * w) = 0 at hodeW
    generalize Complex.whittakerM θ₁ θ₂ (θ * w) = M0 at hodeM ⊢
    generalize Complex.whittakerW θ₁ θ₂ (θ * w) = W0 at hodeW ⊢
    generalize deriv (deriv (Complex.whittakerM θ₁ θ₂)) (θ * w) = M2 at hodeM ⊢
    generalize deriv (deriv (Complex.whittakerW θ₁ θ₂)) (θ * w) = W2 at hodeW ⊢
    generalize bicriticalMu P = μ at hθsq hθθ1 hθ2sq ⊢; generalize (P.alpha : ℂ) = α at *
    have hodeM_poly : 4 * θ ^ 2 * w ^ 2 * M2 - θ ^ 2 * w ^ 2 * M0 + 4 * θ * θ₁ * w * M0 +
        (1 - 4 * θ₂ ^ 2) * M0 = 0 := by
      have h0 : 4 * (M2 + (-1 / 4 + θ₁ / (θ * w) + (1 / 4 - θ₂ ^ 2) / (θ * w) ^ 2) * M0) = 0 := by
        rw [hodeM, mul_zero]
      field_simp [hw0, hθ0'] at h0; linear_combination h0
    have hodeW_poly : 4 * θ ^ 2 * w ^ 2 * W2 - θ ^ 2 * w ^ 2 * W0 + 4 * θ * θ₁ * w * W0 +
        (1 - 4 * θ₂ ^ 2) * W0 = 0 := by
      have h0 : 4 * (W2 + (-1 / 4 + θ₁ / (θ * w) + (1 / 4 - θ₂ ^ 2) / (θ * w) ^ 2) * W0) = 0 := by
        rw [hodeW, mul_zero]
      field_simp [hw0, hθ0'] at h0; linear_combination h0
    field_simp [hw0]
    linear_combination hodeM_poly + C * hodeW_poly + (w ^ 2 * (M0 + C * W0)) * hθsq -
      (4 * w * (M0 + C * W0)) * hθθ1 + 4 * (M0 + C * W0) * hθ2sq
  have hd_sub : HasDerivAt
      (fun u : ℂ ↦ bicriticalMu P * (u + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - u)) /
        (2 * u))
      (-(bicriticalMu P * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) / w ^ 2)) w := by
    have hnum : HasDerivAt
        (fun u : ℂ ↦ bicriticalMu P * (u + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - u)))
        (bicriticalMu P * (1 + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * -1)) w :=
      (((hasDerivAt_id w).add (((hasDerivAt_id w).const_sub 1).const_mul
        (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ))))).const_mul
        (bicriticalMu P)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
    refine (hnum.div ((hasDerivAt_id w).const_mul (2 : ℂ))
      (mul_ne_zero two_ne_zero hw0)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hw0]; ring
  have hev_T : ∀ᶠ u in 𝓝 w, noncriticalACriticalBM0 P u + C * noncriticalACriticalBW0 P u ≠ 0 :=
    (hdM.continuousAt.add (hdW.continuousAt.const_mul C)).eventually_ne hT
  have hev_FA : noncriticalACriticalBFAOfConst P C =ᶠ[𝓝 w]
      fun u ↦ (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)) *
        (noncriticalACriticalBTDeriv P C u / noncriticalACriticalBT P C u -
          bicriticalMu P * (u + 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (1 - u)) / (2 * u)) := by
    filter_upwards [eventually_ne_nhds hw0, hev_T] with u hu huT
    exact noncriticalACriticalBFAOfConst_eq_T hα_one C hu huT
  refine (((hdT'.div hdT hTw).sub hd_sub).const_mul
    (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2))).congr_of_eventuallyEq
      hev_FA |>.congr_deriv ?_
  rw [noncriticalACriticalBFAOfConst_eq_T hα_one C hw0 hT]
  dsimp only [Q]; field_simp [hw0, hTw, bicriticalMu_ne_zero P, h1α]; ring

/-- Initial condition $F_A(x, y, 0) = x$ for `noncriticalACriticalBFA` (Theorem 1b). -/
theorem noncriticalACriticalBFA_zero {P : StemCellParams} (hα_one : P.alpha ≠ 1) (x y : ℂ)
    (hy : 1 - y ≠ 0)
    (hden : let w0 : ℂ := 1 / (1 - y)
      noncriticalACriticalBKappa P x y * noncriticalACriticalBW0 P w0 +
        noncriticalACriticalBW1 P w0 ≠ 0)
    (hT0 : let w0 : ℂ := 1 / (1 - y)
      noncriticalACriticalBM0 P w0 +
        noncriticalACriticalBConstC P x y * noncriticalACriticalBW0 P w0 ≠ 0) :
    noncriticalACriticalBFA P x y 0 = x := by
  have h1α : 1 - (P.alpha : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hα_one (Complex.ofReal_injective h.symm))
  have hμ0 : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
  dsimp only [noncriticalACriticalBFA]; rw [bicriticalW_zero]
  let w0 : ℂ := 1 / (1 - y)
  change noncriticalACriticalBFAOfConst P (noncriticalACriticalBConstC P x y) w0 = x
  have hR : ((1 / 2 + noncriticalACriticalBTheta1 P + noncriticalACriticalBTheta2 P) *
        noncriticalACriticalBM1 P w0 -
      noncriticalACriticalBConstC P x y * noncriticalACriticalBW1 P w0) /
    (noncriticalACriticalBM0 P w0 +
      noncriticalACriticalBConstC P x y * noncriticalACriticalBW0 P w0) =
    noncriticalACriticalBKappa P x y := by
    dsimp only [noncriticalACriticalBConstC] at hT0 ⊢
    change noncriticalACriticalBKappa P x y * noncriticalACriticalBW0 P w0 +
      noncriticalACriticalBW1 P w0 ≠ 0 at hden
    generalize noncriticalACriticalBM0 P w0 = M0 at hT0 ⊢
    generalize noncriticalACriticalBM1 P w0 = M1 at *
    generalize noncriticalACriticalBW0 P w0 = W0 at hden hT0 ⊢
    generalize noncriticalACriticalBW1 P w0 = W1 at hden hT0 ⊢
    generalize noncriticalACriticalBKappa P x y = κ at hden hT0 ⊢
    generalize noncriticalACriticalBTheta1 P = θ₁ at *
    generalize noncriticalACriticalBTheta2 P = θ₂ at *
    rw [div_eq_iff hT0]; field_simp [hden]; ring
  dsimp only [noncriticalACriticalBFAOfConst]; rw [hR]; dsimp only [noncriticalACriticalBKappa, w0]
  generalize bicriticalMu P = μ at hμ0 ⊢; generalize noncriticalACriticalBTheta P = θ at *
  generalize noncriticalACriticalBTheta1 P = θ₁ at *; generalize (P.alpha : ℂ) = α at h1α ⊢
  field_simp [hy, hμ0, h1α]; ring

/-- **Theorem 1b (Non-critical $A$-cells and critical $B$-cells)**: when $\alpha \ne 1 / 2$
(with $\alpha \ne 1$) and $p = 1 / 2$, `(noncriticalACriticalBFA P x y, bicriticalFB P x y)` solves
the backward Kolmogorov differential equation system `(eq:backward_A)`–`(eq:backward_B)` with
initial values $(x, y)$. -/
theorem theorem1b_noncriticalA_criticalB_pgf {P : StemCellParams} (h : P.IsNoncriticalACriticalB)
    (hα_one : P.alpha ≠ 1) (x y : ℂ) (S : Set ℝ) (hy : 1 - y ≠ 0)
    (hC_den : let w0 : ℂ := 1 / (1 - y)
      noncriticalACriticalBKappa P x y * noncriticalACriticalBW0 P w0 +
        noncriticalACriticalBW1 P w0 ≠ 0)
    (hT0 : let w0 : ℂ := 1 / (1 - y)
      noncriticalACriticalBM0 P w0 +
        noncriticalACriticalBConstC P x y * noncriticalACriticalBW0 P w0 ≠ 0)
    (hS_re : ∀ t ∈ S, 0 < (bicriticalW P y t).re)
    (hS_nz : ∀ t ∈ S,
      noncriticalACriticalBM0 P (bicriticalW P y t) +
        noncriticalACriticalBConstC P x y * noncriticalACriticalBW0 P (bicriticalW P y t) ≠ 0) :
    SatisfiesBackwardSystem P x y S (noncriticalACriticalBFA P x y) (bicriticalFB P x y) := by
  refine ⟨noncriticalACriticalBFA_zero hα_one x y hy hC_den hT0,
    bicriticalFB_zero P x y, fun t ht ↦ ?_⟩
  have hw_re : 0 < (bicriticalW P y t).re := hS_re t ht
  have hw0 : bicriticalW P y t ≠ 0 := fun h0 ↦ by rw [h0] at hw_re; simp at hw_re
  have hden : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 2 + 2 ≠ 0 := by
    intro h0; apply hw0; dsimp only [bicriticalW]
    have h4 : (P.lamB : ℂ) * (t : ℂ) * (1 - y) / 4 + 1 = 0 := by linear_combination h0 / 2
    rw [h4, zero_div]
  refine ⟨((hasDerivAt_noncriticalACriticalBFAOfConst h.1 hα_one (noncriticalACriticalBConstC P x y)
    hw_re (hS_nz t ht)).comp t (hasDerivAt_bicriticalW P hy t)).congr_deriv ?_,
    hasDerivAt_bicriticalFB h.2 x y hden⟩
  have hFB := bicriticalFB_eq_sub_div_bicriticalW P hy x t hden
  dsimp only [noncriticalACriticalBFA, Function.comp_def]; rw [progenyPGFA_def, hFB]
  have hμ : (P.lamB : ℂ) / 4 * bicriticalMu P = (P.lamA : ℂ) := by
    have hB0 : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
    dsimp only [bicriticalMu]; field_simp [hB0]
  generalize noncriticalACriticalBFAOfConst P (noncriticalACriticalBConstC P x y)
    (bicriticalW P y t) = FA; generalize (bicriticalW P y t - 1) / bicriticalW P y t = W
  linear_combination (FA ^ 2 * (1 - (P.alpha : ℂ)) ^ 2 +
    FA * (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * W - 1) + (P.alpha : ℂ) ^ 2 * W ^ 2) * hμ

end Papers.arxiv_2204_11941

end
