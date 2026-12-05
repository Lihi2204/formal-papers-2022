module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import Papers.arxiv_2203_10055.Defs
public import Papers.arxiv_2203_10055.PointInteractionKernel
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Point-Interaction Definitions, Bounds, and Transmission Algebra

This module defines the `2 × 2` unitary interface matrix `J`, the coefficients `η^{(x,y)}`,
`ω_±`, `μ_±^{(x,y)}`, `μ_0^{(x,y)}`, and the point-interaction Green's function `G(t, x, y)`
from Subsection 5.2 (*Arbitrary point interactions*, `main.tex:1030-1142`) of Peter Schlosser,
*Time evolution of superoscillations for the Schrödinger equation in `ℝ \ {0}`*,
`arXiv:2203.10055v1`, and establishes the PDE, reduced-kernel estimates, and one-sided boundary
traces for piecewise combinations of `pointKernelG1`, `pointKernelG0`, and `pointKernelFree`,
together with a formal counterexample to the sign typo in `main.tex:1093` (`Eq_G1`).

## Main declarations

* `Papers.«arxiv-2203.10055».unitaryPointMatrix`: `J = e^{i ϕ} [[α, -conj β], [β, conj α]]`,
  with `unitaryPointMatrix_mul_conjTranspose` and `conjTranspose_mul_unitaryPointMatrix`.
* `Papers.«arxiv-2203.10055».pointEta`, `pointOmegaPlus`, `pointOmegaMinus`, `pointMuPlus`,
  `pointMuMinus`, `pointMuZero`, `pointInteractionGreen`: Green's function coefficients and kernel.
* `Papers.«arxiv-2203.10055».pointInteractionGreenLiteralTypo`: literal `main.tex:1066` Case I
  expression used to state the Case I counterexample in `PointInteractions.lean`.
* `Papers.«arxiv-2203.10055».pointKernelG1LiteralTypo` and
  `Papers.«arxiv-2203.10055».not_schrodinger_pointKernelG1LiteralTypo`: formal counterexample
  refuting the positive-exponent sign typo printed in `main.tex:1093` (`Eq_G1`).

## Source correspondence

* `main.tex:1041-1044` (`Eq_J`) — `unitaryPointMatrix`, `unitaryPointMatrix_mul_conjTranspose`,
  `conjTranspose_mul_unitaryPointMatrix`
* `main.tex:1049-1075` (`Eq_G_point`, `Eq_eta`, Cases I–III) — `pointInteractionGreen`,
  `pointEta`, `pointOmegaPlus`, `pointOmegaMinus`, `pointMuPlus`, `pointMuMinus`, `pointMuZero`

## Formalization notes

In `main.tex:1066` (Case I, `Re(α) ≠ -cos ϕ`), `μ_±^{(x,y)}` is printed as
`+(ω_± / 2) (Θ(x y) + η^{(x,y)})`, missing the overall minus sign and the `-η^{(x,y)}` sign in
`μ_-^{(x,y)}` (cf. Case II in `main.tex:1071`, `-(ω_+ / 2) (Θ(x y) + η)`, and [ABCS21_1,
Theorem 2.4]). `pointMuPlus` and `pointMuMinus` use `-(ω_± / 2) (Θ(x y) ± η^{(x,y)})`, while
`pointInteractionGreenLiteralTypo` records the literal Case I expression.

In `main.tex:1093` (`Eq_G1`), the exponential factor is printed with `+` instead of `-` as
`exp((|x| + z)^2 / (4 i t))`. `pointKernelG1LiteralTypo` records this literal expression, and
`not_schrodinger_pointKernelG1LiteralTypo` proves that at `ω = 0` it fails the free Schrödinger
equation in `Re(z) > 0`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology Real Interval Matrix ComplexConjugate ENNReal

namespace Papers.arxiv_2203_10055

/-! ### Unitary `2 × 2` interface matrix and point-interaction Green's function -/

/-- The `2 × 2` unitary matrix `J = e^{i ϕ} [[α, -conj β], [β, conj α]]` (`Eq_J`). -/
def unitaryPointMatrix (ϕ : ℝ) (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Complex.I * (ϕ : ℂ)) • Matrix.of ![![α, -conj β], ![β, conj α] ]

theorem unitaryPointMatrix_def (ϕ : ℝ) (α β : ℂ) :
    unitaryPointMatrix ϕ α β =
      Complex.exp (Complex.I * (ϕ : ℂ)) • Matrix.of ![![α, -conj β], ![β, conj α] ] := by rfl

private lemma exp_I_mul_conj_exp_I (ϕ : ℝ) :
    Complex.exp (Complex.I * (ϕ : ℂ)) * conj (Complex.exp (Complex.I * (ϕ : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add,
    show Complex.I * (ϕ : ℂ) + conj (Complex.I * (ϕ : ℂ)) = 0 by simp, Complex.exp_zero]

/-- Right unitarity `J * Jᴴ = 1` when `‖α‖^2 + ‖β‖^2 = 1`. -/
theorem unitaryPointMatrix_mul_conjTranspose (ϕ : ℝ) {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    unitaryPointMatrix ϕ α β * (unitaryPointMatrix ϕ α β)ᴴ = 1 := by
  have hexp := exp_I_mul_conj_exp_I ϕ
  have hnorm : α * conj α + β * conj β = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, hαβ, Complex.ofReal_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unitaryPointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination (α * conj α + β * conj β) * hexp + hnorm
  · ring
  · ring
  · linear_combination (α * conj α + β * conj β) * hexp + hnorm

/-- Left unitarity `Jᴴ * J = 1` when `‖α‖^2 + ‖β‖^2 = 1`. -/
theorem conjTranspose_mul_unitaryPointMatrix (ϕ : ℝ) {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    (unitaryPointMatrix ϕ α β)ᴴ * unitaryPointMatrix ϕ α β = 1 := by
  have hexp : conj (Complex.exp (Complex.I * (ϕ : ℂ))) * Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
    rw [mul_comm]; exact exp_I_mul_conj_exp_I ϕ
  have hnorm : conj α * α + conj β * β = 1 := by
    rw [mul_comm (conj α), mul_comm (conj β), Complex.mul_conj', Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hαβ, Complex.ofReal_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unitaryPointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination (conj α * α + conj β * β) * hexp + hnorm
  · ring
  · ring
  · linear_combination (conj α * α + conj β * β) * hexp + hnorm

/-- Quadrant coupling coefficient `η^{(x,y)}` (`Eq_eta`, `main.tex:1056-1057`). -/
def pointEta (α β : ℂ) (x y : ℝ) : ℂ :=
  if |α.re| = 1 then 0
  else ((1 / Real.sqrt (1 - α.re ^ 2) : ℝ) : ℂ) *
    (if 0 < x ∧ 0 < y then -(α.im : ℂ) else if 0 < x ∧ y < 0 then -Complex.I * conj β
     else if x < 0 ∧ 0 < y then Complex.I * β else if x < 0 ∧ y < 0 then (α.im : ℂ) else 0)

theorem pointEta_def (α β : ℂ) (x y : ℝ) :
    pointEta α β x y =
      if |α.re| = 1 then 0
      else ((1 / Real.sqrt (1 - α.re ^ 2) : ℝ) : ℂ) *
        (if 0 < x ∧ 0 < y then -(α.im : ℂ) else if 0 < x ∧ y < 0 then -Complex.I * conj β
         else if x < 0 ∧ 0 < y then Complex.I * β else if x < 0 ∧ y < 0 then (α.im : ℂ) else 0) :=
  by rfl

/-- Spectral parameter `ω_+` in Cases I, II, and III (`main.tex:1064-1075`). -/
def pointOmegaPlus (ϕ : ℝ) (α : ℂ) : ℝ :=
  if α.re ≠ -Real.cos ϕ then (-Real.sin ϕ + Real.sqrt (1 - α.re ^ 2)) / (Real.cos ϕ + α.re)
  else if α.re ≠ -1 then Real.cos ϕ / Real.sin ϕ else 0

theorem pointOmegaPlus_def (ϕ : ℝ) (α : ℂ) :
    pointOmegaPlus ϕ α =
      if α.re ≠ -Real.cos ϕ then (-Real.sin ϕ + Real.sqrt (1 - α.re ^ 2)) / (Real.cos ϕ + α.re)
      else if α.re ≠ -1 then Real.cos ϕ / Real.sin ϕ else 0 := by rfl

/-- Spectral parameter `ω_-` in Cases I, II, and III (`main.tex:1064-1075`). -/
def pointOmegaMinus (ϕ : ℝ) (α : ℂ) : ℝ :=
  if α.re ≠ -Real.cos ϕ then (-Real.sin ϕ - Real.sqrt (1 - α.re ^ 2)) / (Real.cos ϕ + α.re) else 0

theorem pointOmegaMinus_def (ϕ : ℝ) (α : ℂ) :
    pointOmegaMinus ϕ α =
      if α.re ≠ -Real.cos ϕ then (-Real.sin ϕ - Real.sqrt (1 - α.re ^ 2)) / (Real.cos ϕ + α.re)
      else 0 := by rfl

/-- Weight `μ_+^{(x,y)}` across Cases I–III (with repaired Case I minus sign). -/
def pointMuPlus (ϕ : ℝ) (α β : ℂ) (x y : ℝ) : ℂ :=
  if α.re ≠ -Real.cos ϕ ∨ α.re ≠ -1 then
    -(((pointOmegaPlus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) + pointEta α β x y)
  else 0

theorem pointMuPlus_def (ϕ : ℝ) (α β : ℂ) (x y : ℝ) :
    pointMuPlus ϕ α β x y =
      if α.re ≠ -Real.cos ϕ ∨ α.re ≠ -1 then
        -(((pointOmegaPlus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) + pointEta α β x y)
      else 0 := by rfl

/-- Weight `μ_-^{(x,y)}` across Cases I–III (with repaired Case I signs `-(ω_- / 2) (Θ - η)`). -/
def pointMuMinus (ϕ : ℝ) (α β : ℂ) (x y : ℝ) : ℂ :=
  if α.re ≠ -Real.cos ϕ then
    -(((pointOmegaMinus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) - pointEta α β x y)
  else 0

theorem pointMuMinus_def (ϕ : ℝ) (α β : ℂ) (x y : ℝ) :
    pointMuMinus ϕ α β x y =
      if α.re ≠ -Real.cos ϕ then
        -(((pointOmegaMinus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) - pointEta α β x y)
      else 0 := by rfl

/-- Weight `μ_0^{(x,y)}` across Cases I, II, and III (`main.tex:1066-1075`). -/
def pointMuZero (ϕ : ℝ) (α β : ℂ) (x y : ℝ) : ℂ :=
  if α.re ≠ -Real.cos ϕ then (realSign (x * y) : ℂ)
  else if α.re ≠ -1 then pointEta α β x y - (heavisideStep (-(x * y)) : ℂ) else -1

theorem pointMuZero_def (ϕ : ℝ) (α β : ℂ) (x y : ℝ) :
    pointMuZero ϕ α β x y =
      if α.re ≠ -Real.cos ϕ then (realSign (x * y) : ℂ)
      else if α.re ≠ -1 then pointEta α β x y - (heavisideStep (-(x * y)) : ℂ) else -1 := by rfl

/-- Point-interaction Green's function `G(t, x, y)` (`Eq_G_point`, `main.tex:1050-1051`). -/
def pointInteractionGreen (ϕ : ℝ) (α β : ℂ) (t x y : ℝ) : ℂ :=
  pointMuPlus ϕ α β x y *
      scaledErfcLambda
        ((((|x| + |y| : ℝ) : ℂ)) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (pointOmegaPlus ϕ α : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
      Complex.exp (-(((|x| + |y| : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) +
    pointMuMinus ϕ α β x y *
      scaledErfcLambda
        ((((|x| + |y| : ℝ) : ℂ)) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (pointOmegaMinus ϕ α : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
      Complex.exp (-(((|x| + |y| : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) +
    pointMuZero ϕ α β x y / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
      Complex.exp (-(((|x| + |y| : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) +
    1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
      Complex.exp (-(((x - y : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointInteractionGreen_def (ϕ : ℝ) (α β : ℂ) (t x y : ℝ) :
    pointInteractionGreen ϕ α β t x y =
      pointMuPlus ϕ α β x y *
          scaledErfcLambda
            ((((|x| + |y| : ℝ) : ℂ)) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
              (pointOmegaPlus ϕ α : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(((|x| + |y| : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) +
        pointMuMinus ϕ α β x y *
          scaledErfcLambda
            ((((|x| + |y| : ℝ) : ℂ)) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
              (pointOmegaMinus ϕ α : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(((|x| + |y| : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) +
        pointMuZero ϕ α β x y / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(((|x| + |y| : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) +
        1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(((x - y : ℝ) : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

/-- Literal `main.tex:1066` Case I expression with `+((ω_± / 2)) * (Θ(x y) + η^{(x,y)})`, used
strictly to state `not_satisfiesTransmission_pointInteractionGreenLiteralTypo`. -/
def pointInteractionGreenLiteralTypo (ϕ : ℝ) (α β : ℂ) (t x y : ℝ) : ℂ :=
  (if α.re ≠ -Real.cos ϕ then
      (((pointOmegaPlus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) + pointEta α β x y)
    else pointMuPlus ϕ α β x y) * pointKernelG1 (pointOmegaPlus ϕ α) t x ((|y| : ℝ) : ℂ) +
    (if α.re ≠ -Real.cos ϕ then
      (((pointOmegaMinus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) + pointEta α β x y)
    else pointMuMinus ϕ α β x y) * pointKernelG1 (pointOmegaMinus ϕ α) t x ((|y| : ℝ) : ℂ) +
    pointMuZero ϕ α β x y * pointKernelG0 t x ((|y| : ℝ) : ℂ) + pointKernelFree t x (y : ℂ)

theorem pointInteractionGreenLiteralTypo_def (ϕ : ℝ) (α β : ℂ) (t x y : ℝ) :
    pointInteractionGreenLiteralTypo ϕ α β t x y =
      (if α.re ≠ -Real.cos ϕ then
          (((pointOmegaPlus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) + pointEta α β x y)
        else pointMuPlus ϕ α β x y) * pointKernelG1 (pointOmegaPlus ϕ α) t x ((|y| : ℝ) : ℂ) +
        (if α.re ≠ -Real.cos ϕ then
          (((pointOmegaMinus ϕ α / 2 : ℝ) : ℂ)) * ((heavisideStep (x * y) : ℂ) + pointEta α β x y)
        else pointMuMinus ϕ α β x y) * pointKernelG1 (pointOmegaMinus ϕ α) t x ((|y| : ℝ) : ℂ) +
        pointMuZero ϕ α β x y * pointKernelG0 t x ((|y| : ℝ) : ℂ) +
        pointKernelFree t x (y : ℂ) := by rfl

/-! ### PDE, boundary traces, and reduced-kernel bounds for `pointLinearCombo` -/

/-- Regularity (`AC_{1,2}`) and pointwise free Schrödinger PDE for `pointLinearCombo`. -/
theorem memAC12_and_schrodinger_pointLinearCombo (ωP ωM : ℝ)
    (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ) (w z : ℂ) :
    MemAC12 ⊤
        (fun t x ↦ pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t x w z) ∧
      ∀ t > 0, ∀ x ≠ 0,
        Complex.I * deriv (fun s ↦
            pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg s x w z) t =
          -deriv (deriv (fun s ↦
            pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t s w z)) x := by
  let F : ℝ → ℝ → ℂ := fun t x ↦
    pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t x w z
  have hbr : ∀ (c₁ c₂ c₃ : ℂ) (σ : ℝ) (I : Set ℝ), IsOpen I →
      (∀ t : ℝ, ∀ y ∈ I, F t y = pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t y w z) →
      ∀ t > 0, ∀ x ∈ I, HasDerivAt (F t) (pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t x w z) x ∧
        HasDerivAt (deriv (F t)) (pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t x w z) x :=
    fun c₁ c₂ c₃ σ I hI hF t ht x hx ↦
      ⟨(hasDerivAt_pointSmoothBranch_x ht x w z).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hI.mem_nhds hx) (hF t)),
        (hasDerivAt_pointSmoothBranch_xx ht x w z).congr_of_eventuallyEq <| by
          filter_upwards [hI.mem_nhds hx] with y hy
          exact ((hasDerivAt_pointSmoothBranch_x ht y w z).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hI.mem_nhds hy) (hF t))).deriv⟩
  have hpos := hbr cP_pos cM_pos c0_pos 1 (Ioi 0) isOpen_Ioi (fun _ _ hy ↦
    pointLinearCombo_eq_pos ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hy w z)
  have hneg := hbr cP_neg cM_neg c0_neg (-1) (Iio 0) isOpen_Iio (fun _ _ hy ↦
    pointLinearCombo_eq_neg ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hy w z)
  have hbt : ∀ (c₁ c₂ c₃ : ℂ) (σ : ℝ), σ ^ 2 = 1 → ∀ x : ℝ,
      (∀ s : ℝ, F s x = pointSmoothBranch ωP ωM c₁ c₂ c₃ σ s x w z) →
      IsLocallyACOn (Ioi 0) (fun s ↦ F s x) ∧ ∀ t > 0, HasDerivAt (fun s ↦ F s x)
        (Complex.I * pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t x w z) t :=
    fun c₁ c₂ c₃ σ hσ2 x hFx ↦ by
      obtain ⟨hdt, hct⟩ := hasDerivAt_pointSmoothBranch_t_and_cont (ωP := ωP) (ωM := ωM)
        c₁ c₂ c₃ hσ2 x w z
      rw [show (fun s ↦ F s x) = _ from funext hFx]
      exact ⟨isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩ hdt hct, hdt⟩
  refine ⟨memAC12_def _ _ |>.mpr ⟨fun x hx ↦ ?_, fun t ht ↦ ?_⟩, fun t ht x hx ↦ ?_⟩
  · rw [timeInterval_top]; rcases lt_or_gt_of_ne hx with hxn | hxp
    · exact (hbt cP_neg cM_neg c0_neg (-1) (by norm_num) x fun s ↦
        pointLinearCombo_eq_neg ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hxn w z).1
    · exact (hbt cP_pos cM_pos c0_pos 1 (by norm_num) x fun s ↦
        pointLinearCombo_eq_pos ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hxp w z).1
  · rw [timeInterval_top] at ht; rw [isLocallyACPunctured_def, isLocallyACPunctured_def]
    have hc := fun (c₁ c₂ c₃ : ℂ) (σ : ℝ) ↦
      continuous_pointSmoothBranch_s ωP ωM c₁ c₂ c₃ σ t w z
    exact ⟨⟨isLocallyACOn_of_hasDerivAt isOpen_Iio ordConnected_Iio ⟨-1, by norm_num⟩
        (fun x hx ↦ (hneg t ht x hx).1) (hc _ _ _ _).2.1.continuousOn,
      isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
        (fun x hx ↦ (hpos t ht x hx).1) (hc _ _ _ _).2.1.continuousOn⟩,
      ⟨isLocallyACOn_of_hasDerivAt isOpen_Iio ordConnected_Iio ⟨-1, by norm_num⟩
        (fun x hx ↦ (hneg t ht x hx).2) (hc _ _ _ _).2.2.continuousOn,
      isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
        (fun x hx ↦ (hpos t ht x hx).2) (hc _ _ _ _).2.2.continuousOn⟩⟩
  · rcases lt_or_gt_of_ne hx with hxn | hxp
    · have ht' := (hbt cP_neg cM_neg c0_neg (-1) (by norm_num) x fun s ↦
        pointLinearCombo_eq_neg ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hxn w z).2 t ht
      rw [ht'.deriv, (hneg t ht x hxn).2.deriv, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · have ht' := (hbt cP_pos cM_pos c0_pos 1 (by norm_num) x fun s ↦
        pointLinearCombo_eq_pos ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hxp w z).2 t ht
      rw [ht'.deriv, (hpos t ht x hxp).2.deriv, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- One-sided boundary values and spatial derivatives at `x = 0±` for `pointLinearCombo`. -/
theorem tendsto_pointLinearCombo_zero_pm {ωP ωM : ℝ}
    {cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ} {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let u := fun x : ℝ ↦
      pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t x
        (((|y| : ℝ) : ℂ)) (y : ℂ)
    let r : ℂ := ((|y| : ℝ) : ℂ)
    let g0 : ℂ := pointKernelG0 t 0 r
    let g1P : ℂ := pointKernelG1 ωP t 0 r
    let g1M : ℂ := pointKernelG1 ωM t 0 r
    Tendsto u (𝓝[>] 0) (𝓝 (cP_pos * g1P + cM_pos * g1M + (c0_pos + 1) * g0)) ∧
      Tendsto u (𝓝[<] 0) (𝓝 (cP_neg * g1P + cM_neg * g1M + (c0_neg + 1) * g0)) ∧
      Tendsto (deriv u) (𝓝[>] 0)
        (𝓝 (cP_pos * ((ωP : ℂ) * g1P - 2 * g0) + cM_pos * ((ωM : ℂ) * g1M - 2 * g0) +
          ((-c0_pos * r + (y : ℂ)) / (2 * Complex.I * (t : ℂ))) * g0)) ∧
      Tendsto (deriv u) (𝓝[<] 0)
        (𝓝 (-(cP_neg * ((ωP : ℂ) * g1P - 2 * g0) + cM_neg * ((ωM : ℂ) * g1M - 2 * g0) +
          ((-c0_neg * r - (y : ℂ)) / (2 * Complex.I * (t : ℂ))) * g0))) := by
  intro u r g0 g1P g1M
  have hg0_free : pointGaussProfile t ((0 : ℂ) - (y : ℂ)) = g0 := by
    rw [pointGaussProfile_def, show g0 = pointKernelG0 t 0 r from rfl, pointKernelG0_def]
    have hsq : (-((y : ℂ))) ^ 2 = r ^ 2 := by
      dsimp only [r]; rw [neg_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    simp [hsq]
  have htr : ∀ (c₁ c₂ c₃ : ℂ) (σ : ℝ), σ ^ 2 = 1 → ∀ (F : Filter ℝ) (I : Set ℝ), F ≤ 𝓝 0 →
      IsOpen I → I ∈ F → (∀ s ∈ I, u s = pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t s r (y : ℂ)) →
      Tendsto u F (𝓝 (c₁ * g1P + c₂ * g1M + (c₃ + 1) * g0)) ∧
        Tendsto (deriv u) F (𝓝 ((σ : ℂ) * (c₁ * ((ωP : ℂ) * g1P - 2 * g0) +
          c₂ * ((ωM : ℂ) * g1M - 2 * g0) +
          ((-c₃ * r + (σ : ℂ) * (y : ℂ)) / (2 * Complex.I * (t : ℂ))) * g0))) := by
    intro c₁ c₂ c₃ σ hσ2 F I hF hI hIF hIeq
    have hl := ((continuous_pointSmoothBranch_s ωP ωM c₁ c₂ c₃ σ t r (y : ℂ)).1.tendsto
      0).mono_left hF
    have hdl := ((continuous_pointSmoothBranch_s ωP ωM c₁ c₂ c₃ σ t r (y : ℂ)).2.1.tendsto
      0).mono_left hF
    have hv0 : pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t 0 r (y : ℂ) =
        c₁ * g1P + c₂ * g1M + (c₃ + 1) * g0 := by
      rw [pointSmoothBranch_def, Complex.ofReal_zero, mul_zero, zero_add, hg0_free]
      simp [g1P, g1M, g0, pointErfcProfile_def, pointKernelG1_def, pointGaussProfile_def,
        pointKernelG0_def]; ring
    have hvX : pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t 0 r (y : ℂ) =
        (σ : ℂ) * (c₁ * ((ωP : ℂ) * g1P - 2 * g0) + c₂ * ((ωM : ℂ) * g1M - 2 * g0) +
          ((-c₃ * r + (σ : ℂ) * (y : ℂ)) / (2 * Complex.I * (t : ℂ))) * g0) := by
      have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      rw [pointSmoothBranchX_def]; dsimp only
      rw [Complex.ofReal_zero, mul_zero, zero_add, hg0_free]
      simp [g1P, g1M, g0, pointErfcProfile_def, pointKernelG1_def, pointGaussProfile_def,
        pointKernelG0_def, one_div]
      linear_combination -(y : ℂ) * ((Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (2 : ℂ)⁻¹)⁻¹ *
        Complex.exp (-r ^ 2 / (4 * Complex.I * (t : ℂ))) * Complex.I⁻¹ * (t : ℂ)⁻¹ / 4 * hσc
    refine ⟨(hv0 ▸ hl).congr' (by filter_upwards [hIF] with s hs using (hIeq s hs).symm),
      (hvX ▸ hdl).congr' ?_⟩
    filter_upwards [hIF] with s hs
    exact (((hasDerivAt_pointSmoothBranch_x ht s r (y : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hs) hIeq)).deriv).symm
  obtain ⟨hp1, hp2⟩ := htr cP_pos cM_pos c0_pos 1 (by norm_num) (𝓝[>] 0) (Ioi 0)
    nhdsWithin_le_nhds isOpen_Ioi self_mem_nhdsWithin (fun s hs ↦
      pointLinearCombo_eq_pos ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hs r (y : ℂ))
  obtain ⟨hn1, hn2⟩ := htr cP_neg cM_neg c0_neg (-1) (by norm_num) (𝓝[<] 0) (Iio 0)
    nhdsWithin_le_nhds isOpen_Iio self_mem_nhdsWithin (fun s hs ↦
      pointLinearCombo_eq_neg ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hs r (y : ℂ))
  exact ⟨hp1, hn1, by simpa using hp2, by simpa [sub_eq_add_neg] using hn2⟩

private lemma reducedPhase_mul_profiles {t : ℝ} (ht : 0 < t) {x σ : ℝ}
    (hσ : (σ : ℂ) * (x : ℂ) = ((|x| : ℝ) : ℂ)) {w z : ℂ}
    (hw : (w = z ∧ 0 < z.re ∧ 0 ≤ z.im) ∨ (w = -z ∧ 0 < (-z).re ∧ 0 ≤ (-z).im)) (ω : ℝ) :
    let e0 := Complex.exp (-Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (x : ℂ)) ^ 2)
    let u := (σ : ℂ) * (x : ℂ) + w
    ‖e0 * pointErfcProfile ω t u‖ ≤ ‖scaledErfcLambda ((ω * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ ∧
      ‖e0 * pointGaussProfile t u‖ ≤ 1 / (2 * Real.sqrt (Real.pi * t)) ∧
      ‖e0 * pointGaussProfile t ((x : ℂ) - z)‖ ≤ 1 / (2 * Real.sqrt (Real.pi * t)) := by
  intro e0 u
  have hwz : w ^ 2 = z ^ 2 := by rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring
  have hw_im : (w = z ∧ 0 ≤ z.im) ∨ (w = -z ∧ 0 ≤ (-z).im) := by
    rcases hw with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩; exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩]
  have hu_eq : u = ((|x| : ℝ) : ℂ) + w := by dsimp only [u]; rw [hσ]
  have hnorm_eu : ‖e0 * Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ)))‖ ≤ 1 := by
    dsimp only [e0]; rw [hu_eq, ← Complex.exp_add, reducedPhase_add_neg_div_four_I ht x w z hwz]
    exact norm_exp_reducedPhase_le_one ht x hw_im
  refine ⟨?_, ?_, ?_⟩
  · rw [pointErfcProfile_def, mul_left_comm, norm_mul]
    have hre : ω * Real.sqrt t / Real.sqrt 2 ≤
        (u / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)).re := by
      rw [hu_eq, re_erfcArg ht |x| ω w]
      have hpos : 0 ≤ (|x| + w.re + w.im) / (2 * Real.sqrt (2 * t)) := by
        rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact div_nonneg (by linarith [abs_nonneg x]) (by positivity)
      linarith
    exact (mul_le_mul (norm_scaledErfcLambda_le_norm_ofReal hre) hnorm_eu
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  · rw [pointGaussProfile_def, mul_left_comm, norm_mul, norm_inv_two_cpow_I_mul_pi_mul ht]
    exact (mul_le_mul_of_nonneg_left hnorm_eu (by positivity)).trans_eq (mul_one _)
  · have hv_eq : e0 * pointGaussProfile t ((x : ℂ) - z) =
        1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) := by
      simpa [e0, reducedGreensKernel_def, pointKernelFree_def, pointGaussProfile_def] using
        reducedGreensKernel_pointKernelFree ht x z
    rw [hv_eq, norm_inv_two_cpow_I_mul_pi_mul ht]

/-- Time-dependent baseline envelope `L(t)` appearing in reduced point-interaction bounds. -/
def pointBoundL (ωP ωM t : ℝ) : ℝ :=
  ‖scaledErfcLambda ((ωP * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ +
    ‖scaledErfcLambda ((ωM * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ +
    1 / (2 * Real.sqrt (Real.pi * t))

/-- Zeroth-order spatial growth coefficient `A_0(t, x)` for the reduced Green's kernel. -/
def pointBoundA0 (ωP ωM K t _x : ℝ) : ℝ := 4 * K * pointBoundL ωP ωM t

/-- First-order spatial derivative coefficient `A_1(t, x)` for the reduced Green's kernel. -/
def pointBoundA1 (ωP ωM K t x : ℝ) : ℝ :=
  2 * K * (max |ωP| |ωM| + 3 + 2 * (|x| + 1) / t) * pointBoundL ωP ωM t

/-- Second-order spatial and time derivative coefficient `A_2(t, x)` for the reduced kernel. -/
def pointBoundA2 (ωP ωM K t x : ℝ) : ℝ :=
  let m := max |ωP| |ωM| + 1; let r₁ := (|x| + 1) / (2 * t)
  let r₂ := 1 / (2 * t) + (|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2)
  2 * K * (3 * r₂ + r₁ * (2 * m + 6 + 5 * r₁) + m ^ 2 + 2 * m) * pointBoundL ωP ωM t

theorem pointBoundL_def (ωP ωM t : ℝ) :
    pointBoundL ωP ωM t =
      ‖scaledErfcLambda ((ωP * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ +
        ‖scaledErfcLambda ((ωM * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ +
        1 / (2 * Real.sqrt (Real.pi * t)) := by rfl

theorem pointBoundA0_def (ωP ωM K t x : ℝ) :
    pointBoundA0 ωP ωM K t x = 4 * K * pointBoundL ωP ωM t := by rfl

theorem pointBoundA1_def (ωP ωM K t x : ℝ) :
    pointBoundA1 ωP ωM K t x =
      2 * K * (max |ωP| |ωM| + 3 + 2 * (|x| + 1) / t) * pointBoundL ωP ωM t := by rfl

theorem pointBoundA2_def (ωP ωM K t x : ℝ) :
    pointBoundA2 ωP ωM K t x =
      let m := max |ωP| |ωM| + 1; let r₁ := (|x| + 1) / (2 * t)
      let r₂ := 1 / (2 * t) + (|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2)
      2 * K * (3 * r₂ + r₁ * (2 * m + 6 + 5 * r₁) + m ^ 2 + 2 * m) * pointBoundL ωP ωM t := by
  rfl

theorem pointBoundL_nonneg (ωP ωM t : ℝ) : 0 ≤ pointBoundL ωP ωM t := by
  dsimp only [pointBoundL]; positivity

theorem continuousOn_pointBoundL (ωP ωM : ℝ) : ContinuousOn (pointBoundL ωP ωM) (Ioi 0) :=
  (((continuous_scaledErfcLambda.comp (Complex.continuous_ofReal.comp
      ((continuous_const.mul Real.continuous_sqrt).div_const _))).norm.continuousOn.add
    (continuous_scaledErfcLambda.comp (Complex.continuous_ofReal.comp
      ((continuous_const.mul Real.continuous_sqrt).div_const _))).norm.continuousOn)).add
    (continuousOn_const.div (continuousOn_const.mul (Real.continuous_sqrt.comp
      (continuous_const.mul continuous_id)).continuousOn)
      fun _ ht ↦ by positivity [mem_Ioi.mp ht])

private lemma hasDerivAt_reducedFactor {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∀ y : ℝ, HasDerivAt (fun r : ℝ ↦
        Complex.exp (-Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (r : ℂ)) ^ 2))
      ((Complex.I * (z - (y : ℂ)) / (2 * (t : ℂ))) *
        Complex.exp (-Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (y : ℂ)) ^ 2)) y) ∧
    ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦
        Complex.exp (-Complex.I * (((1 / (4 * s) : ℝ) : ℂ)) * (z - (x : ℂ)) ^ 2))
      ((Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) *
        Complex.exp (-Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (x : ℂ)) ^ 2)) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsub : HasDerivAt (fun r : ℝ ↦ z - (r : ℂ)) (-1) y :=
      ((hasDerivAt_const y z).sub Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hsq : HasDerivAt (fun r : ℝ ↦ (z - (r : ℂ)) ^ 2) (2 * (z - (y : ℂ)) * (-1)) y := by
      simpa [Function.comp_def, pow_one] using (hasDerivAt_pow 2 (z - (y : ℂ))).comp y hsub
    refine ((Complex.hasDerivAt_exp _).comp y
      (hsq.const_mul (-Complex.I * (((1 / (4 * t) : ℝ) : ℂ))))).congr_deriv ?_
    push_cast; field_simp [ht0]; ring
  · have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ ↦ (((1 / (4 * s) : ℝ) : ℂ))) (-1 / (4 * (t : ℂ) ^ 2)) t := by
      simpa [one_div] using ((h4.inv (by positivity : 4 * t ≠ 0)).ofReal_comp).congr_deriv
        (by push_cast; field_simp [ht0])
    refine ((Complex.hasDerivAt_exp _).comp t
      ((hinv.const_mul (-Complex.I)).mul_const ((z - (x : ℂ)) ^ 2))).congr_deriv ?_
    push_cast; field_simp [ht0]

private lemma norm_sub_ofReal_bounds (x : ℝ) {v z : ℂ} (hv : ‖v‖ ≤ |x| + ‖z‖) :
    ‖v‖ ≤ (|x| + 1) * Real.exp ‖z‖ ∧ ‖v‖ ^ 2 ≤ (|x| ^ 2 + 2 * |x| + 2) * Real.exp ‖z‖ := by
  have hexp_ge1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  have hz1 : ‖z‖ ≤ Real.exp ‖z‖ := by linarith only [Real.add_one_le_exp ‖z‖]
  have hz2 : ‖z‖ ^ 2 ≤ 2 * Real.exp ‖z‖ := by
    linarith only [Real.quadratic_le_exp_of_nonneg (norm_nonneg z), norm_nonneg z]
  refine ⟨by linarith only [hv, hz1, mul_le_mul_of_nonneg_left hexp_ge1 (abs_nonneg x)], ?_⟩
  have h2 : ‖v‖ ^ 2 ≤ (|x| + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hexp_ge1)]

private lemma norm_erfc_deriv_term {c d g : ℂ} {ω m r K L E : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hE : 1 ≤ E) (hc : ‖c‖ ≤ K) (hω : |ω| ≤ m) (hd : ‖d‖ ≤ r * E)
    (hg : ‖g‖ ≤ L) (hterm1 : ∀ e : ℂ, ‖e‖ ≤ L → ‖c * ((ω : ℂ) * e - 2 * g)‖ ≤ K * (m + 2) * L * E) :
    (∀ e : ℂ, ‖e‖ ≤ L → ‖c * ((ω : ℂ) * e - 2 * g)‖ ≤ K * (m + 2) * L * E) ∧
      (∀ e : ℂ, ‖e‖ ≤ L → ‖c * ((ω : ℂ) ^ 2 * e - 2 * (ω : ℂ) * g - 2 * (d * g))‖ ≤
        K * (m ^ 2 + 2 * m + 2 * r) * L * E) := by
  refine ⟨hterm1, fun e he ↦ ?_⟩
  have h1 : ‖(ω : ℂ) ^ 2 * e‖ ≤ m ^ 2 * L := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg ω) hω 2) he (norm_nonneg _) (by positivity)
  have h2 : ‖2 * (ω : ℂ) * g‖ ≤ 2 * m * L := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hω hg (norm_nonneg _) hm)
      zero_le_two).trans_eq (by ring)
  have h3 : ‖2 * (d * g)‖ ≤ 2 * r * L * E := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hd hg (norm_nonneg _)
      (mul_nonneg hr (by positivity))) zero_le_two]
  have hbase : (m ^ 2 + 2 * m) * L ≤ (m ^ 2 + 2 * m) * L * E :=
    le_mul_of_one_le_right (by positivity) hE
  have hs : ‖(ω : ℂ) ^ 2 * e - 2 * (ω : ℂ) * g - 2 * (d * g)‖ ≤
      (m ^ 2 + 2 * m + 2 * r) * L * E :=
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (by linarith only [h1, h2, h3, hbase])
  rw [norm_mul]; exact (mul_le_mul hc hs (norm_nonneg _) hK).trans_eq (by ring)

private lemma reducedSmoothBranch_bounds (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) {σ : ℝ} (hσ2 : σ ^ 2 = 1)
    {K : ℝ} (hK : 1 ≤ K ∧ ‖c₁‖ ≤ K ∧ ‖c₂‖ ≤ K ∧ ‖c₃‖ ≤ K) {t x : ℝ} (ht : 0 < t)
    (hσx : (σ : ℂ) * (x : ℂ) = ((|x| : ℝ) : ℂ)) {w z : ℂ}
    (hw : (w = z ∧ 0 < z.re ∧ 0 ≤ z.im) ∨ (w = -z ∧ 0 < (-z).re ∧ 0 ≤ (-z).im)) :
    let H := fun (s y : ℝ) ↦
      Complex.exp (-Complex.I * (((1 / (4 * s) : ℝ) : ℂ)) * (z - (y : ℂ)) ^ 2) *
        pointSmoothBranch ωP ωM c₁ c₂ c₃ σ s y w z
    ‖H t x‖ ≤ pointBoundA0 ωP ωM K t x ∧
      ‖deriv (H t) x‖ ≤ pointBoundA1 ωP ωM K t x * Real.exp ‖z‖ ∧
      ‖deriv (deriv (H t)) x‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) ∧
      ‖deriv (fun s ↦ H s x) t‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) := by
  intro H
  let e : ℝ → ℝ → ℂ := fun s y ↦
    Complex.exp (-Complex.I * (((1 / (4 * s) : ℝ) : ℂ)) * (z - (y : ℂ)) ^ 2)
  let BX := fun y ↦ pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t y w z
  let BXX := fun y ↦ pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t y w z
  let u := (σ : ℂ) * (x : ℂ) + w; let v := (x : ℂ) - z
  let m := max |ωP| |ωM| + 1; let L := pointBoundL ωP ωM t
  let r₁ := (|x| + 1) / (2 * t); let r₂ := 1 / (2 * t) + (|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2)
  have hK1 : 1 ≤ K := hK.1; have hK0 : 0 ≤ K := by linarith only [hK1]
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hL0 : 0 ≤ L := pointBoundL_nonneg ωP ωM t
  have hr1 : 0 ≤ r₁ := by positivity
  have hr2 : 0 ≤ r₂ := by positivity
  have hr12 : 1 / (2 * t) ≤ r₂ := by
    dsimp only [r₂]; linarith only [show 0 ≤ (|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2) by positivity]
  have hΩP : |ωP| ≤ m := by dsimp only [m]; linarith only [le_max_left |ωP| |ωM|]
  have hΩM : |ωM| ≤ m := by dsimp only [m]; linarith only [le_max_right |ωP| |ωM|]
  have hσ_norm : ‖(σ : ℂ)‖ = 1 := by rcases sq_eq_one_iff.mp hσ2 with rfl | rfl <;> simp
  have hexp_ge1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  have hexp_le2 : Real.exp ‖z‖ ≤ Real.exp (2 * ‖z‖) :=
    Real.exp_le_exp.mpr (by linarith only [norm_nonneg z])
  have hexp_sq : Real.exp ‖z‖ * Real.exp ‖z‖ = Real.exp (2 * ‖z‖) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnorm_w : ‖w‖ = ‖z‖ := by rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  obtain ⟨heP, heGu, heGv⟩ := reducedPhase_mul_profiles ht hσx hw ωP
  obtain ⟨heM, _, _⟩ := reducedPhase_mul_profiles ht hσx hw ωM
  let eP := e t x * pointErfcProfile ωP t u; let eM := e t x * pointErfcProfile ωM t u
  let gU := e t x * pointGaussProfile t u; let gV := e t x * pointGaussProfile t v
  have hlP_le : ‖eP‖ ≤ L := heP.trans (by
    dsimp only [L, pointBoundL]
    linarith only [norm_nonneg (scaledErfcLambda ((ωM * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)),
      show 0 ≤ 1 / (2 * Real.sqrt (Real.pi * t)) by positivity])
  have hlM_le : ‖eM‖ ≤ L := heM.trans (by
    dsimp only [L, pointBoundL]
    linarith only [norm_nonneg (scaledErfcLambda ((ωP * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)),
      show 0 ≤ 1 / (2 * Real.sqrt (Real.pi * t)) by positivity])
  have hg_le : 1 / (2 * Real.sqrt (Real.pi * t)) ≤ L := by
    dsimp only [L, pointBoundL]
    linarith only [norm_nonneg (scaledErfcLambda ((ωP * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)),
      norm_nonneg (scaledErfcLambda ((ωM * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ))]
  have hnGu : ‖gU‖ ≤ L := heGu.trans hg_le
  have hnGv : ‖gV‖ ≤ L := heGv.trans hg_le
  obtain ⟨hu_lin, hu_sq⟩ := norm_sub_ofReal_bounds x (v := u) (by
    dsimp only [u]; rw [hσx, ← hnorm_w]
    simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le ((|x| : ℝ) : ℂ) w)
  obtain ⟨hv_lin, hv_sq⟩ := norm_sub_ofReal_bounds x (v := v) (by
    simpa [v, Complex.norm_real, Real.norm_eq_abs] using norm_sub_le (x : ℂ) z)
  have hdu : ∀ w' : ℂ, ‖w'‖ ≤ (|x| + 1) * Real.exp ‖z‖ →
      ‖-w' / (2 * Complex.I * (t : ℂ))‖ ≤ r₁ * Real.exp ‖z‖ := fun w' hw' ↦ by
    rw [norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg ht.le, div_le_iff₀ (by positivity)]
    exact hw'.trans_eq (by dsimp only [r₁]; field_simp [ht.ne'])
  have hqu : ∀ w' : ℂ, ‖w'‖ ^ 2 ≤ (|x| ^ 2 + 2 * |x| + 2) * Real.exp ‖z‖ →
      ‖-1 / (2 * Complex.I * (t : ℂ)) + w' ^ 2 / (-4 * (t : ℂ) ^ 2)‖ ≤ r₂ * Real.exp ‖z‖ :=
    fun w' hw' ↦ (norm_add_le _ _).trans <| by
      have h1 : ‖-1 / (2 * Complex.I * (t : ℂ))‖ = 1 / (2 * t) := by
        rw [norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          mul_one, Complex.norm_of_nonneg ht.le]
      have h2 : ‖w' ^ 2 / (-4 * (t : ℂ) ^ 2)‖ ≤
          (|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2) * Real.exp ‖z‖ := by
        rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
          Complex.norm_of_nonneg ht.le, div_le_iff₀ (by positivity)]
        exact hw'.trans_eq (by field_simp [ht.ne'])
      dsimp only [r₂]; rw [add_mul]
      exact add_le_add (h1.le.trans (le_mul_of_one_le_right (by positivity) hexp_ge1)) h2
  have hlin : ∀ (c eW : ℂ) (ω : ℝ), ‖c‖ ≤ K → |ω| ≤ m → ‖eW‖ ≤ L →
      ‖c * ((ω : ℂ) * eW - 2 * gU)‖ ≤ K * (m + 2) * L * Real.exp ‖z‖ := fun c eW ω hc hω he ↦ by
    have hbase : (m + 2) * L ≤ (m + 2) * L * Real.exp ‖z‖ :=
      le_mul_of_one_le_right (by positivity) hexp_ge1
    have hsub : ‖(ω : ℂ) * eW - 2 * gU‖ ≤ (m + 2) * L * Real.exp ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul (2 : ℂ), Complex.norm_ofNat]
      linarith only [mul_le_mul hω he (norm_nonneg _) hm0, hnGu, hbase]
    rw [norm_mul]; exact (mul_le_mul hc hsub (norm_nonneg _) hK0).trans_eq (by ring)
  have hmulK : ∀ (c d g : ℂ) (r : ℝ), 0 ≤ r → ‖c‖ ≤ K → ‖d‖ ≤ r * Real.exp ‖z‖ → ‖g‖ ≤ L →
      ‖c * (d * g)‖ ≤ K * r * L * Real.exp ‖z‖ := fun c d g r hr hc hd hg ↦ by
    rw [norm_mul, norm_mul]
    exact (mul_le_mul hc (mul_le_mul hd hg (norm_nonneg _) (mul_nonneg hr (Real.exp_nonneg _)))
      (by positivity) hK0).trans_eq (by ring)
  have hmul1 : ∀ (d g : ℂ) (r : ℝ), 0 ≤ r → ‖d‖ ≤ r * Real.exp ‖z‖ → ‖g‖ ≤ L →
      ‖d * g‖ ≤ K * r * L * Real.exp ‖z‖ := fun d g r hr hd hg ↦ by
    simpa using hmulK 1 d g r hr (by simp [hK1]) hd hg
  have hb0 : ‖H t x‖ ≤ pointBoundA0 ωP ωM K t x := by
    change ‖e t x * pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t x w z‖ ≤ 4 * K * L
    rw [pointSmoothBranch_def, mul_add, mul_add, mul_add]
    have h4 : ‖e t x * (c₁ * pointErfcProfile ωP t u)‖ + ‖e t x * (c₂ * pointErfcProfile ωM t u)‖ +
        ‖e t x * (c₃ * pointGaussProfile t u)‖ + ‖gV‖ ≤ K * L + K * L + K * L + K * L := by
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_)
        (hnGv.trans (le_mul_of_one_le_left hL0 hK1))
      · rw [mul_left_comm, norm_mul]; exact mul_le_mul hK.2.1 hlP_le (norm_nonneg _) hK0
      · rw [mul_left_comm, norm_mul]; exact mul_le_mul hK.2.2.1 hlM_le (norm_nonneg _) hK0
      · rw [mul_left_comm, norm_mul]; exact mul_le_mul hK.2.2.2 hnGu (norm_nonneg _) hK0
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans (h4.trans_eq (by ring))
  have hbBX : ‖e t x * BX x‖ ≤ 2 * K * (m + 2 + r₁) * L * Real.exp ‖z‖ := by
    rw [show e t x * BX x = (σ : ℂ) * (c₁ * ((ωP : ℂ) * eP - 2 * gU) +
        c₂ * ((ωM : ℂ) * eM - 2 * gU) + c₃ * ((-u / (2 * Complex.I * (t : ℂ))) * gU)) +
        ((-v / (2 * Complex.I * (t : ℂ))) * gV) by
      dsimp only [BX, eP, eM, gU, gV]; rw [pointSmoothBranchX_def]; ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, hσ_norm, one_mul]
    have ha := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (hlin c₁ eP ωP hK.2.1 hΩP hlP_le) (hlin c₂ eM ωM hK.2.2.1 hΩM hlM_le)))
      (hmulK c₃ _ gU r₁ hr1 hK.2.2.2 (hdu u hu_lin) hnGu))
    linarith only [ha, hmul1 _ gV r₁ hr1 (hdu v hv_lin) hnGv]
  have hbBXX : ‖e t x * BXX x‖ ≤ 2 * K * (m ^ 2 + 2 * m + 2 * r₁ + r₂) * L * Real.exp ‖z‖ := by
    have hσc2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    rw [show e t x * BXX x = c₁ * ((ωP : ℂ) ^ 2 * eP - 2 * (ωP : ℂ) * gU -
          2 * ((-u / (2 * Complex.I * (t : ℂ))) * gU)) +
        c₂ * ((ωM : ℂ) ^ 2 * eM - 2 * (ωM : ℂ) * gU -
          2 * ((-u / (2 * Complex.I * (t : ℂ))) * gU)) +
        c₃ * ((-1 / (2 * Complex.I * (t : ℂ)) + u ^ 2 / (-4 * (t : ℂ) ^ 2)) * gU) +
        ((-1 / (2 * Complex.I * (t : ℂ)) + v ^ 2 / (-4 * (t : ℂ) ^ 2)) * gV) by
      dsimp only [BXX, eP, eM, gU, gV]; rw [pointSmoothBranchXX_def]; dsimp only
      rw [hσc2, one_mul]; ring]
    have hqP := (norm_erfc_deriv_term hK0 hm0 hL0 hr1 hexp_ge1 hK.2.1 hΩP (hdu u hu_lin) hnGu
      (fun e he ↦ hlin c₁ e ωP hK.2.1 hΩP he)).2 eP hlP_le
    have hqM := (norm_erfc_deriv_term hK0 hm0 hL0 hr1 hexp_ge1 hK.2.2.1 hΩM (hdu u hu_lin) hnGu
      (fun e he ↦ hlin c₂ e ωM hK.2.2.1 hΩM he)).2 eM hlM_le
    have ha := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hqP hqM))
      (hmulK c₃ _ gU r₂ hr2 hK.2.2.2 (hqu u hu_sq) hnGu)))
      (hmul1 _ gV r₂ hr2 (hqu v hv_sq) hnGv))
    linarith only [ha]
  have ⟨hde_y, hde_t⟩ := hasDerivAt_reducedFactor ht z
  have hdH_y : ∀ y : ℝ, HasDerivAt (H t)
      ((Complex.I * (z - (y : ℂ)) / (2 * (t : ℂ))) * H t y + e t y * BX y) y := fun y ↦
    ((hde_y y).mul (hasDerivAt_pointSmoothBranch_x ht y w z)).congr_deriv (by dsimp only [H]; ring)
  have hddH_x : HasDerivAt (deriv (H t)) ((-Complex.I / (2 * (t : ℂ))) * H t x +
      (Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * deriv (H t) x +
      (Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * (e t x * BX x) + e t x * BXX x) x := by
    have hsub : HasDerivAt (fun r : ℝ ↦ z - (r : ℂ)) (-1) x :=
      ((hasDerivAt_const x z).sub Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (z - (r : ℂ)) / (2 * (t : ℂ)))
        (-Complex.I / (2 * (t : ℂ))) x :=
      ((hsub.const_mul Complex.I).div_const (2 * (t : ℂ))).congr_deriv (by ring)
    have heq : (fun y : ℝ ↦
        Complex.I * (z - (y : ℂ)) / (2 * (t : ℂ)) * H t y + e t y * BX y) = deriv (H t) :=
      funext fun y ↦ (hdH_y y).deriv.symm
    exact (((hlin.mul ((hdH_y x).congr_deriv (hdH_y x).deriv.symm)).add
      ((hde_y x).mul (hasDerivAt_pointSmoothBranch_xx ht x w z))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]; rw [← heq])).congr_deriv
      (by dsimp only [H, BX, BXX]; ring)
  have hdH_t : HasDerivAt (fun s ↦ H s x)
      ((Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) * H t x +
        Complex.I * (e t x * BXX x)) t := by
    obtain ⟨hdB_t, _⟩ :=
      hasDerivAt_pointSmoothBranch_t_and_cont (ωP := ωP) (ωM := ωM) c₁ c₂ c₃ hσ2 x w z
    exact ((hde_t x).mul (hdB_t t ht)).congr_deriv (by dsimp only [H, BXX]; ring)
  have hfac1 : ‖Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))‖ ≤ r₁ * Real.exp ‖z‖ := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg ht.le, div_le_iff₀ (by positivity)]
    exact (by simpa [v, norm_sub_rev] using hv_lin : ‖z - (x : ℂ)‖ ≤ (|x| + 1) * Real.exp ‖z‖)
      |>.trans_eq (by dsimp only [r₁]; field_simp [ht.ne'])
  have hA1_eq : pointBoundA1 ωP ωM K t x = 2 * K * (m + 2 + 4 * r₁) * L := by
    dsimp only [pointBoundA1, m, r₁, L]; ring
  have hb0' : ‖H t x‖ ≤ 4 * K * L := hb0
  have hb1 : ‖deriv (H t) x‖ ≤ pointBoundA1 ωP ωM K t x * Real.exp ‖z‖ := by
    rw [(hdH_y x).deriv, hA1_eq]
    have hm : ‖(Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * H t x‖ ≤
        r₁ * Real.exp ‖z‖ * (4 * K * L) := by
      rw [norm_mul]
      exact mul_le_mul hfac1 hb0' (norm_nonneg _) (mul_nonneg hr1 (Real.exp_nonneg _))
    have hadd := (norm_add_le _ _).trans (add_le_add hm hbBX)
    have hpos : 0 ≤ 2 * K * r₁ * L * Real.exp ‖z‖ := by positivity
    linarith only [hadd, hpos]
  have hexp2_ge1 : 1 ≤ Real.exp (2 * ‖z‖) := hexp_ge1.trans hexp_le2
  have hA2_eq : pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) =
      (4 * K * r₂ * L + 2 * K * r₁ * (m + 2 + 4 * r₁) * L + 2 * K * r₁ * (m + 2 + r₁) * L +
        2 * K * (m ^ 2 + 2 * m + 2 * r₁ + r₂) * L) * Real.exp (2 * ‖z‖) := by
    dsimp only [pointBoundA2, m, r₁, r₂, L]; ring
  have hBXX2 :
      ‖e t x * BXX x‖ ≤ 2 * K * (m ^ 2 + 2 * m + 2 * r₁ + r₂) * L * Real.exp (2 * ‖z‖) :=
    hbBXX.trans (mul_le_mul_of_nonneg_left hexp_le2 (by positivity))
  have hb2 : ‖deriv (deriv (H t)) x‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) := by
    rw [hddH_x.deriv]
    have hd0 : ‖(-Complex.I / (2 * (t : ℂ))) * H t x‖ ≤ 4 * K * r₂ * L * Real.exp (2 * ‖z‖) := by
      rw [norm_mul, norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg ht.le]
      exact ((mul_le_mul hr12 hb0' (norm_nonneg _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hexp2_ge1)).trans_eq (by ring)
    have hd1 : ‖(Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * deriv (H t) x‖ ≤
        2 * K * r₁ * (m + 2 + 4 * r₁) * L * Real.exp (2 * ‖z‖) := by
      rw [norm_mul]
      exact (mul_le_mul hfac1 (by simpa [hA1_eq] using hb1) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [← hexp_sq]; ring)
    have hd2 : ‖(Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * (e t x * BX x)‖ ≤
        2 * K * r₁ * (m + 2 + r₁) * L * Real.exp (2 * ‖z‖) := by
      rw [norm_mul]; exact (mul_le_mul hfac1 hbBX (norm_nonneg _) (by positivity)).trans_eq
        (by rw [← hexp_sq]; ring)
    have ha := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hd0 hd1)) hd2)) hBXX2)
    linarith only [ha, hA2_eq]
  have hbt : ‖deriv (fun s ↦ H s x) t‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) := by
    rw [hdH_t.deriv]
    have hft : ‖(Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) * H t x‖ ≤
        4 * K * r₂ * L * Real.exp (2 * ‖z‖) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul,
        Complex.norm_ofNat, norm_pow, Complex.norm_of_nonneg ht.le]
      have hq : ‖z - (x : ℂ)‖ ^ 2 / (4 * t ^ 2) ≤ r₂ * Real.exp ‖z‖ := by
        rw [div_le_iff₀ (by positivity)]
        have hv2 : ‖z - (x : ℂ)‖ ^ 2 ≤ (|x| ^ 2 + 2 * |x| + 2) * Real.exp ‖z‖ := by
          simpa [v, norm_sub_rev] using hv_sq
        have hr2_ge : (|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2) ≤ r₂ := by
          dsimp only [r₂]; linarith only [show 0 ≤ 1 / (2 * t) by positivity]
        calc ‖z - (x : ℂ)‖ ^ 2
            _ ≤ ((|x| ^ 2 + 2 * |x| + 2) / (4 * t ^ 2) * Real.exp ‖z‖) * (4 * t ^ 2) :=
              hv2.trans (le_of_eq (by field_simp [ht.ne']))
            _ ≤ (r₂ * Real.exp ‖z‖) * (4 * t ^ 2) := by gcongr
      exact ((mul_le_mul hq hb0' (norm_nonneg _) (by positivity)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hexp_le2 (by positivity))
    have hbXX2 : ‖Complex.I * (e t x * BXX x)‖ ≤
        2 * K * (m ^ 2 + 2 * m + 2 * r₁ + r₂) * L * Real.exp (2 * ‖z‖) := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact hBXX2
    have hex1 : 0 ≤ (2 * K * r₁ * (m + 2 + 4 * r₁) * L + 2 * K * r₁ * (m + 2 + r₁) * L) *
        Real.exp (2 * ‖z‖) := by positivity
    exact (norm_add_le _ _).trans ((add_le_add hft hbXX2).trans (by linarith only [hA2_eq, hex1]))
  exact ⟨hb0, hb1, hb2, hbt⟩

/-- Reduced-kernel and derivative estimates for `pointLinearCombo` on `S_{π/4}`. -/
theorem reducedKernel_pointLinearCombo_bounds (ωP ωM : ℝ)
    (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ) (K : ℝ)
    (hK : 1 ≤ K ∧ ‖cP_pos‖ ≤ K ∧ ‖cP_neg‖ ≤ K ∧ ‖cM_pos‖ ≤ K ∧ ‖cM_neg‖ ≤ K ∧
      ‖c0_pos‖ ≤ K ∧ ‖c0_neg‖ ≤ K) :
    ∀ {t : ℝ}, 0 < t → ∀ {x : ℝ}, x ≠ 0 → ∀ {w z : ℂ},
      ((w = z ∧ 0 < z.re ∧ 0 ≤ z.im) ∨ (w = -z ∧ 0 < (-z).re ∧ 0 ≤ (-z).im)) →
      let Gtilde := fun s y ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r))
        (fun r q ζ ↦ pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg r q w ζ)
        s y z
      ‖Gtilde t x‖ ≤ pointBoundA0 ωP ωM K t x ∧
        ‖deriv (Gtilde t) x‖ ≤ pointBoundA1 ωP ωM K t x * Real.exp ‖z‖ ∧
        ‖deriv (deriv (Gtilde t)) x‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) ∧
        ‖deriv (fun s ↦ Gtilde s x) t‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) := by
  intro t ht x hx w z hw Gtilde
  have go : ∀ (c₁ c₂ c₃ : ℂ) (σ : ℝ), σ ^ 2 = 1 →
      ‖c₁‖ ≤ K → ‖c₂‖ ≤ K → ‖c₃‖ ≤ K → (σ : ℂ) * (x : ℂ) = ((|x| : ℝ) : ℂ) →
      (∀ s y, (y < 0 ∧ σ = -1 ∨ 0 < y ∧ σ = 1) →
        pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg s y w z =
          pointSmoothBranch ωP ωM c₁ c₂ c₃ σ s y w z) →
      (σ = -1 ∧ x < 0 ∨ σ = 1 ∧ 0 < x) →
      ‖Gtilde t x‖ ≤ pointBoundA0 ωP ωM K t x ∧
        ‖deriv (Gtilde t) x‖ ≤ pointBoundA1 ωP ωM K t x * Real.exp ‖z‖ ∧
        ‖deriv (deriv (Gtilde t)) x‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) ∧
        ‖deriv (fun s ↦ Gtilde s x) t‖ ≤ pointBoundA2 ωP ωM K t x * Real.exp (2 * ‖z‖) := by
    intro c₁ c₂ c₃ σ hσ2 hc₁ hc₂ hc₃ hσx hbranch hsign
    obtain ⟨b0, b1, b2, bt⟩ :=
      reducedSmoothBranch_bounds ωP ωM c₁ c₂ c₃ hσ2 ⟨hK.1, hc₁, hc₂, hc₃⟩ ht hσx hw
    have hev_x : Gtilde t =ᶠ[𝓝 x] fun y ↦
        Complex.exp (-Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (y : ℂ)) ^ 2) *
          pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t y w z := by
      rcases hsign with ⟨rfl, hxn⟩ | ⟨rfl, hxp⟩
      · filter_upwards [Iio_mem_nhds hxn] with y hy
        dsimp only [Gtilde]; rw [reducedGreensKernel_def, hbranch t y (Or.inl ⟨hy, rfl⟩)]
      · filter_upwards [Ioi_mem_nhds hxp] with y hy
        dsimp only [Gtilde]; rw [reducedGreensKernel_def, hbranch t y (Or.inr ⟨hy, rfl⟩)]
    have hev_t : (fun s ↦ Gtilde s x) = fun s ↦
        Complex.exp (-Complex.I * (((1 / (4 * s) : ℝ) : ℂ)) * (z - (x : ℂ)) ^ 2) *
          pointSmoothBranch ωP ωM c₁ c₂ c₃ σ s x w z := funext fun s ↦ by
      dsimp only [Gtilde]; rw [reducedGreensKernel_def]
      rcases hsign with ⟨rfl, hxn⟩ | ⟨rfl, hxp⟩
      · rw [hbranch s x (Or.inl ⟨hxn, rfl⟩)]
      · rw [hbranch s x (Or.inr ⟨hxp, rfl⟩)]
    rw [hev_x.self_of_nhds, hev_x.deriv_eq, (hev_x.deriv).deriv_eq, hev_t]; exact ⟨b0, b1, b2, bt⟩
  rcases lt_or_gt_of_ne hx with hxn | hxp
  · exact go cP_neg cM_neg c0_neg (-1) (by norm_num) hK.2.2.1 hK.2.2.2.2.1 hK.2.2.2.2.2.2
      (by rw [abs_of_neg hxn]; push_cast; ring) (fun s y h ↦ by
        rcases h with ⟨hy, _⟩ | ⟨_, h1⟩
        · exact pointLinearCombo_eq_neg ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hy w z
        · norm_num at h1) (Or.inl ⟨rfl, hxn⟩)
  · exact go cP_pos cM_pos c0_pos 1 (by norm_num) hK.2.1 hK.2.2.2.1 hK.2.2.2.2.2.1
      (by rw [abs_of_pos hxp]; push_cast; ring) (fun s y h ↦ by
        rcases h with ⟨_, h1⟩ | ⟨hy, _⟩
        · norm_num at h1
        · exact pointLinearCombo_eq_pos ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg hy w z)
      (Or.inr ⟨rfl, hxp⟩)

/-- Literal `main.tex:1093` (`Eq_G1`) expression with positive exponent
`exp((|x| + z)^2 / (4 i t))`, used strictly to state `not_schrodinger_pointKernelG1LiteralTypo`. -/
def pointKernelG1LiteralTypo (ω t x : ℝ) (z : ℂ) : ℂ :=
  scaledErfcLambda
    ((((|x| : ℝ) : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
    Complex.exp ((((|x| : ℝ) : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointKernelG1LiteralTypo_def (ω t x : ℝ) (z : ℂ) :
    pointKernelG1LiteralTypo ω t x z =
      scaledErfcLambda
        ((((|x| : ℝ) : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp ((((|x| : ℝ) : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

private lemma pointKernelG1LiteralTypo_eq_exp_mul {t : ℝ} (ht : t ≠ 0) (x : ℝ) (z : ℂ) :
    pointKernelG1LiteralTypo 0 t x z =
      Complex.exp ((((|x| : ℝ) : ℂ) + z) ^ 2 / (2 * Complex.I * (t : ℂ))) *
        pointErfcProfile 0 t (((|x| : ℝ) : ℂ) + z) := by
  rw [pointKernelG1LiteralTypo_def, pointErfcProfile_def]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [ht0, Complex.I_ne_zero]; ring

private lemma pointKernelG1LiteralTypo_derivs {z : ℂ} {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    let u : ℂ := (x : ℂ) + z
    let E : ℂ := Complex.exp (u ^ 2 / (2 * Complex.I * (t : ℂ)))
    let H : ℂ := pointErfcProfile 0 t u
    let g : ℂ := pointGaussProfile t u
    Complex.I * deriv (fun s ↦ pointKernelG1LiteralTypo 0 s x z) t +
        deriv (deriv (fun y ↦ pointKernelG1LiteralTypo 0 t y z)) x =
      E * ((1 / (Complex.I * (t : ℂ)) - 3 * u ^ 2 / (2 * (t : ℂ) ^ 2)) * H -
        4 * (u / (Complex.I * (t : ℂ))) * g) := by
  intro u E H g
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hEx : ∀ {s : ℝ} (hs : 0 < s) (y : ℝ),
      HasDerivAt (fun v : ℝ ↦ Complex.exp (((v : ℂ) + z) ^ 2 / (2 * Complex.I * (s : ℂ))))
        (Complex.exp (((y : ℂ) + z) ^ 2 / (2 * Complex.I * (s : ℂ))) *
          (((y : ℂ) + z) / (Complex.I * (s : ℂ)))) y := fun {s} hs y ↦ by
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsq : HasDerivAt (fun v : ℝ ↦ ((v : ℂ) + z) ^ 2) (2 * ((y : ℂ) + z)) y := by
      simpa [Function.comp_def, pow_one] using
        (hasDerivAt_pow 2 ((y : ℂ) + z)).comp y ((Complex.ofRealCLM.hasDerivAt).add_const z)
    refine (((Complex.hasDerivAt_exp _).scomp y
      (hsq.div_const (2 * Complex.I * (s : ℂ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [smul_eq_mul]; field_simp [hs0, Complex.I_ne_zero]
  have hdx : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt (fun v : ℝ ↦ pointKernelG1LiteralTypo 0 t v z)
        (Complex.exp (((y : ℂ) + z) ^ 2 / (2 * Complex.I * (t : ℂ))) *
          ((((y : ℂ) + z) / (Complex.I * (t : ℂ))) * pointErfcProfile 0 t ((y : ℂ) + z) -
            2 * pointGaussProfile t ((y : ℂ) + z))) y := fun y hy ↦ by
    have hev : (fun v : ℝ ↦ pointKernelG1LiteralTypo 0 t v z) =ᶠ[𝓝 y]
        fun v : ℝ ↦ Complex.exp (((v : ℂ) + z) ^ 2 / (2 * Complex.I * (t : ℂ))) *
          pointErfcProfile 0 t ((v : ℂ) + z) := by
      filter_upwards [Ioi_mem_nhds hy] with v hv
      rw [pointKernelG1LiteralTypo_eq_exp_mul ht.ne' v z, abs_of_pos hv]
    have hH : HasDerivAt (fun v : ℝ ↦ pointErfcProfile 0 t ((v : ℂ) + z))
        (-2 * pointGaussProfile t ((y : ℂ) + z)) y := by
      refine (((hasDerivAt_pointErfcProfile_u (ω := 0) ht ((y : ℂ) + z)).scomp y
        ((Complex.ofRealCLM.hasDerivAt (x := y)).add_const z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp
    refine (((hEx ht y).mul hH).congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hdxx :
      HasDerivAt (deriv (fun v : ℝ ↦ pointKernelG1LiteralTypo 0 t v z))
        (E * ((1 / (Complex.I * (t : ℂ)) + u ^ 2 / (Complex.I * (t : ℂ)) ^ 2) * H -
          3 * (u / (Complex.I * (t : ℂ))) * g)) x := by
    have hev : deriv (fun v : ℝ ↦ pointKernelG1LiteralTypo 0 t v z) =ᶠ[𝓝 x]
        fun y : ℝ ↦ Complex.exp (((y : ℂ) + z) ^ 2 / (2 * Complex.I * (t : ℂ))) *
          ((((y : ℂ) + z) / (Complex.I * (t : ℂ))) * pointErfcProfile 0 t ((y : ℂ) + z) -
            2 * pointGaussProfile t ((y : ℂ) + z)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hdx y hy).deriv
    have hq : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) + z) / (Complex.I * (t : ℂ)))
        (1 / (Complex.I * (t : ℂ))) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const z).div_const
        (Complex.I * (t : ℂ))
    have hH : HasDerivAt (fun y : ℝ ↦ pointErfcProfile 0 t ((y : ℂ) + z)) (-2 * g) x := by
      dsimp only [g, u]
      refine (((hasDerivAt_pointErfcProfile_u (ω := 0) ht ((x : ℂ) + z)).scomp x
        ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp
    have hg : HasDerivAt (fun y : ℝ ↦ pointGaussProfile t ((y : ℂ) + z))
        ((-u / (2 * Complex.I * (t : ℂ))) * g) x := by
      dsimp only [g, u]
      refine (((hasDerivAt_pointGaussProfile_u ht ((x : ℂ) + z)).scomp x
        ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp
    refine (((hEx ht x).mul ((hq.mul hH).sub (hg.const_mul 2))).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply, smul_eq_mul, E, H, g, u]
    field_simp [ht0, Complex.I_ne_zero]; ring
  have hdt : HasDerivAt (fun s : ℝ ↦ pointKernelG1LiteralTypo 0 s x z)
      (E * (-u ^ 2 / (2 * Complex.I * (t : ℂ) ^ 2)) * H + E * ((u / (t : ℂ)) * g)) t := by
    have hev : (fun s : ℝ ↦ pointKernelG1LiteralTypo 0 s x z) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Complex.exp (u ^ 2 / (2 * Complex.I * (s : ℂ))) * pointErfcProfile 0 s u := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [pointKernelG1LiteralTypo_eq_exp_mul hs.ne' x z, abs_of_pos hx]
    have harg : HasDerivAt (fun s : ℝ ↦ u ^ 2 / (2 * Complex.I * (s : ℂ)))
        (-u ^ 2 / (2 * Complex.I * (t : ℂ) ^ 2)) t := by
      have hden : HasDerivAt (fun s : ℝ ↦ 2 * Complex.I * (s : ℂ)) (2 * Complex.I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Complex.I)
      refine ((hasDerivAt_const t (u ^ 2)).div hden
        (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ht0)).congr_deriv ?_
      field_simp [ht0, Complex.I_ne_zero]; ring
    have hEt : HasDerivAt (fun s : ℝ ↦ Complex.exp (u ^ 2 / (2 * Complex.I * (s : ℂ))))
        (E * (-u ^ 2 / (2 * Complex.I * (t : ℂ) ^ 2))) t :=
      (((Complex.hasDerivAt_exp _).scomp t harg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [E]; simp only [smul_eq_mul]; ring)
    have hHt : HasDerivAt (fun s : ℝ ↦ pointErfcProfile 0 s u) ((u / (t : ℂ)) * g) t :=
      (hasDerivAt_pointErfcProfile_t (ω := 0) ht u).congr_deriv
        (by dsimp only [g]; simp; ring)
    exact (hEt.mul hHt).congr_of_eventuallyEq hev
  rw [hdt.deriv, hdxx.deriv, mul_pow, Complex.I_sq]
  field_simp [ht0, Complex.I_ne_zero]
  grind [Complex.I_sq]

/-- Formal counterexample refuting the positive-exponent literal display `Eq_G1`
(`main.tex:1093`): for `ω = 0` and `z₀ = 6 √i - 1` (`0 < Re(z₀)`), `pointKernelG1LiteralTypo`
violates the free Schrödinger equation `i ∂_t G_1 = -∂_xx G_1` both pointwise at `(1, 1)` and on
an open positive-measure neighborhood in `(0, ∞) × (ℝ \ {0})`. -/
theorem not_schrodinger_pointKernelG1LiteralTypo :
    let z₀ : ℂ := 6 * (Complex.I : ℂ) ^ (1 / 2 : ℂ) - 1
    0 < z₀.re ∧ (1 : ℝ) ∈ timeInterval ⊤ ∧ (1 : ℝ) ≠ 0 ∧
      Complex.I * deriv (fun s ↦ pointKernelG1LiteralTypo 0 s 1 z₀) 1 ≠
        -deriv (deriv (fun y ↦ pointKernelG1LiteralTypo 0 1 y z₀)) 1 ∧
      ¬ ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ∈ timeInterval ⊤ → p.2 ≠ 0 →
        Complex.I * deriv (fun s ↦ pointKernelG1LiteralTypo 0 s p.2 z₀) p.1 =
          -deriv (deriv (fun y ↦ pointKernelG1LiteralTypo 0 p.1 y z₀)) p.2 := by
  intro z₀
  set si : ℂ := (Complex.I : ℂ) ^ (1 / 2 : ℂ)
  have hsi_sq : si ^ 2 = Complex.I := by
    dsimp only [si]
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, ← Complex.exp_nat_mul]
    rw [show (2 : ℕ) * ((Real.pi : ℂ) / 2 * Complex.I * (1 / 2 : ℂ)) =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hsi0 : si ≠ 0 := fun h0 ↦ Complex.I_ne_zero (by rw [← hsi_sq, h0]; norm_num)
  have hsi_re : si.re = Real.sqrt 2 / 2 := by
    have h : si = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I := by
      dsimp only [si]
      rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
        show (Real.pi : ℂ) / 2 * Complex.I * (1 / 2 : ℂ) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
    rw [h]; simp
  have hz₀_re : 0 < z₀.re := by
    have hz : z₀.re = 3 * Real.sqrt 2 - 1 := by
      dsimp only [z₀]; change (6 * si - 1).re = _; simp [hsi_re]; ring
    rw [hz]
    have h18 : (1 : ℝ) < 3 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  let res : ℝ × ℝ → ℂ := fun p ↦
    let u : ℂ := (p.2 : ℂ) + z₀
    Complex.exp (u ^ 2 / (2 * Complex.I * (p.1 : ℂ))) *
      ((1 / (Complex.I * (p.1 : ℂ)) - 3 * u ^ 2 / (2 * (p.1 : ℂ) ^ 2)) *
          pointErfcProfile 0 p.1 u -
        4 * (u / (Complex.I * (p.1 : ℂ))) * pointGaussProfile p.1 u)
  have hres_eq : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
      Complex.I * deriv (fun s ↦ pointKernelG1LiteralTypo 0 s p.2 z₀) p.1 +
        deriv (deriv (fun y ↦ pointKernelG1LiteralTypo 0 p.1 y z₀)) p.2 = res p :=
    fun p hp1 hp2 ↦ pointKernelG1LiteralTypo_derivs hp1 hp2
  have hres_11 : res (1, 1) ≠ 0 := by
    have hu : ((1 : ℝ) : ℂ) + z₀ = 6 * si := by dsimp only [z₀, si]; push_cast; ring
    have hu2 : (6 * si) ^ 2 = 36 * Complex.I := by rw [mul_pow, hsi_sq]; norm_num
    have hH : pointErfcProfile 0 1 (6 * si) = (TauCeti.Real.erfc 3 : ℂ) := by
      rw [pointErfcProfile_eq_exp_mul_erfc one_pos]
      have harg : 6 * si / (2 * (Complex.I * 1) ^ (1 / 2 : ℂ)) = ((3 : ℝ) : ℂ) := by
        rw [mul_one]; change 6 * si / (2 * si) = (3 : ℂ); field_simp [hsi0]; norm_num
      simp only [Complex.ofReal_zero, zero_mul, sq, Complex.exp_zero, one_mul, mul_zero,
        Complex.ofReal_one, add_zero]
      rw [harg, Complex.erfc_ofReal]
    have hg : pointGaussProfile 1 (6 * si) =
        (Real.exp (-9) / (2 * Real.sqrt Real.pi) : ℝ) / si := by
      have hcpi : (Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.sqrt Real.pi : ℂ) * si := by
        simpa [si] using cpow_I_mul_pi_mul_ofReal_half one_pos
      rw [pointGaussProfile_def, hcpi, hu2, Complex.ofReal_one, mul_one,
        show -(36 * Complex.I) / (4 * Complex.I) = ((-9 : ℝ) : ℂ) by
          field_simp [Complex.I_ne_zero]; norm_num, ← Complex.ofReal_exp]
      push_cast
      have hsp0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsp0, hsi0]
    have hprod : 4 * Complex.I * res (1, 1) =
        Complex.exp (18 : ℂ) *
          (((220 * TauCeti.Real.erfc 3 - 48 * Real.exp (-9) / Real.sqrt Real.pi : ℝ) : ℂ)) := by
      dsimp only [res]
      rw [hu, hH, hg, hu2, show (36 * Complex.I) / (2 * Complex.I * ((1 : ℝ) : ℂ)) = (18 : ℂ) by
        field_simp [Complex.I_ne_zero]; norm_num]
      simp only [Complex.ofReal_one, mul_one, one_pow]
      push_cast
      field_simp [Complex.I_ne_zero, hsi0]
      rw [Complex.I_sq]; ring
    intro h0
    have hzero : 4 * Complex.I * res (1, 1) = 0 := by rw [h0, mul_zero]
    rw [hprod, mul_eq_zero] at hzero
    rcases hzero with hexp0 | hreal0
    · exact Complex.exp_ne_zero _ hexp0
    · have hval0 : 220 * TauCeti.Real.erfc 3 - 48 * Real.exp (-9) / Real.sqrt Real.pi = 0 :=
        Complex.ofReal_eq_zero.mp hreal0
      have hasymp := TauCeti.Real.erfcAsympSum_even_lt_erfc 1 (by norm_num : (0 : ℝ) < 3)
      simp only [mul_one, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, pow_zero, pow_one, TauCeti.Real.erfcAsympCoeff_zero,
        TauCeti.Real.erfcAsympCoeff_succ, Nat.cast_zero, mul_zero, div_one] at hasymp
      norm_num at hasymp
      have hasymp' :
          (17 / 54 : ℝ) * (Real.exp (-9) / Real.sqrt Real.pi) < TauCeti.Real.erfc 3 := by
        linarith [hasymp, show Real.exp (-9) / (Real.sqrt Real.pi * 3) * (17 / 18) =
          (17 / 54) * (Real.exp (-9) / Real.sqrt Real.pi) by ring]
      have hq_pos : 0 < Real.exp (-9) / Real.sqrt Real.pi :=
        div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)
      have h48 : 48 * Real.exp (-9) / Real.sqrt Real.pi <
          220 * ((17 / 54 : ℝ) * (Real.exp (-9) / Real.sqrt Real.pi)) := by
        rw [show (48 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi =
          48 * (Real.exp (-9) / Real.sqrt Real.pi) by ring]
        nlinarith [hq_pos]
      linarith [hval0, hasymp', h48]
  have hneq11 : Complex.I * deriv (fun s ↦ pointKernelG1LiteralTypo 0 s 1 z₀) 1 ≠
      -deriv (deriv (fun y ↦ pointKernelG1LiteralTypo 0 1 y z₀)) 1 := fun h ↦ by
    apply hres_11
    rw [← hres_eq (1, 1) one_pos one_pos, h, neg_add_cancel]
  refine ⟨hz₀_re, by simp [zero_lt_one], one_ne_zero, hneq11, fun hae ↦ ?_⟩
  have hres_cont : ContinuousAt res (1, 1) := by
    have hp1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (1, 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt
    have hu : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + z₀) (1, 1) :=
      ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).continuousAt
    have hcp1 : ContinuousAt (fun p : ℝ × ℝ ↦ (Complex.I * (p.1 : ℂ)) ^ (1 / 2 : ℂ)) (1, 1) :=
      (continuousAt_const.mul hp1).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mpr (Or.inr <| by simp))
    have hcp2 : ContinuousAt
        (fun p : ℝ × ℝ ↦ (Complex.I * (Real.pi : ℂ) * (p.1 : ℂ)) ^ (1 / 2 : ℂ)) (1, 1) :=
      (continuousAt_const.mul hp1).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mpr (Or.inr <| by simp [Real.pi_pos.ne']))
    have hIt : ContinuousAt (fun p : ℝ × ℝ ↦ Complex.I * (p.1 : ℂ)) (1, 1) :=
      continuousAt_const.mul hp1
    have hIt0 : Complex.I * ((1 : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero one_ne_zero
    have h4It0 : 4 * Complex.I * ((1 : ℝ) : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero]
    have h2It0 : 2 * Complex.I * ((1 : ℝ) : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero]
    have h2t20 : 2 * ((1 : ℝ) : ℂ) ^ 2 ≠ 0 := by norm_num
    have h2cp10 : 2 * (Complex.I * ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hIt0))
    have h2cp20 : 2 * (Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by
        simp [Complex.I_ne_zero, Real.pi_pos.ne'])))
    have hcg : ContinuousAt (fun p : ℝ × ℝ ↦ pointGaussProfile p.1 ((p.2 : ℂ) + z₀)) (1, 1) := by
      simp only [pointGaussProfile_def]
      exact (continuousAt_const.div (continuousAt_const.mul hcp2) h2cp20).mul
        (Complex.continuous_exp.continuousAt.comp
          ((hu.pow 2).neg.div ((continuousAt_const.mul continuousAt_const).mul hp1) h4It0))
    have hce : ContinuousAt (fun p : ℝ × ℝ ↦ pointErfcProfile 0 p.1 ((p.2 : ℂ) + z₀)) (1, 1) := by
      simp only [pointErfcProfile_def, Complex.ofReal_zero, zero_mul, add_zero]
      exact (continuous_scaledErfcLambda.continuousAt.comp
        (hu.div (continuousAt_const.mul hcp1) h2cp10)).mul
        (Complex.continuous_exp.continuousAt.comp
          ((hu.pow 2).neg.div ((continuousAt_const.mul continuousAt_const).mul hp1) h4It0))
    have hE : ContinuousAt (fun p : ℝ × ℝ ↦
        Complex.exp (((p.2 : ℂ) + z₀) ^ 2 / (2 * Complex.I * (p.1 : ℂ)))) (1, 1) :=
      Complex.continuous_exp.continuousAt.comp
        ((hu.pow 2).div ((continuousAt_const.mul continuousAt_const).mul hp1) h2It0)
    exact hE.mul (((((continuousAt_const.div hIt hIt0).sub
      ((continuousAt_const.mul (hu.pow 2)).div (continuousAt_const.mul (hp1.pow 2)) h2t20)).mul
      hce)).sub ((continuousAt_const.mul (hu.div hIt hIt0)).mul hcg))
  have hev_bad : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1), 0 < p.1 ∧ 0 < p.2 ∧ res p ≠ 0 :=
    (((isOpen_Ioi.prod isOpen_Ioi).eventually_mem
      (⟨one_pos, one_pos⟩ : ((1 : ℝ), (1 : ℝ)) ∈ Ioi 0 ×ˢ Ioi 0)).and
      (hres_cont.eventually_ne hres_11)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2⟩
  rcases Metric.mem_nhds_iff.mp hev_bad with ⟨δ, hδ, hball⟩
  have hpos_meas : (0 : ℝ≥0∞) < (volume.prod volume) (Metric.ball ((1 : ℝ), (1 : ℝ)) δ) :=
    Metric.isOpen_ball.measure_pos (volume.prod volume) ⟨(1, 1), Metric.mem_ball_self hδ⟩
  have hnull : (volume.prod volume) (Metric.ball ((1 : ℝ), (1 : ℝ)) δ) = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae)
    rcases hball hp with ⟨hp1, hp2, hres⟩
    intro hfun
    apply hres
    rw [← hres_eq p hp1 hp2, hfun (by simp [hp1]) hp2.ne', neg_add_cancel]
  exact hpos_meas.ne' hnull

end Papers.arxiv_2203_10055
