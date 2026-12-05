module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl Henrik
   Johansson, "Observer Design for the State Estimation of Epidemic Processes",
   arXiv:2207.11977, https://arxiv.org/abs/2207.11977v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2207_11977.SystemObservability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Observer Architectures, Comparisons, and Proposed Observer Error Dynamics

This module formalizes existing nonlinear observer comparisons (Luenberger-like, vector-valued
MVT counterexample, OSL/QIB, and Arcak–Kokotović) and the proposed observer dynamics, error ODE,
and innovation-shifted Lipschitz criterion from Niazi and Johansson, "Observer Design for the State
Estimation of Epidemic Processes" (arXiv:2207.11977v1), in Lean with standard axioms.

## Main declarations

* **Existing Observers**: `IsLuenbergerObserverTrajectory` (`_def`/`_iff`),
  `hasDerivWithinAt_luenberger_error`, `mvtTestF` (`_def`), `mvtTrueJacobian` (`_def`),
  `mvtPrintedJacobian` (`_def`), `hasFDerivAt_mvtTestF`, `mvt_extended_counterexample`,
  `erratum_mvt_printed_jacobian_vanishes`, `IsOneSidedLipschitz` (`_def`/`_iff`),
  `IsQuadraticallyInnerBounded` (`_def`/`_iff`), `isOneSidedLipschitz_of_isLipschitz`,
  `isQuadraticallyInnerBounded_of_isLipschitz`, `IsArcakKokotovicObserverTrajectory`
  (`_def`/`_iff`), `hasDerivWithinAt_arcakKokotovic_error`,
  `innovation_lipschitz_of_global_lipschitz`.
* **Proposed Observer**: `proposedM` (`_def`), `proposedN` (`_def`), `IsProposedObserverTrajectory`
  (`_def`/`_iff`, `.hasDerivWithinAt_z`, `.v_eq`, `.xhat_eq`), `hasDerivWithinAt_proposed_error`,
  `IsInnovationLipschitz` (`_def`/`_iff`), `isInnovationLipschitz_of_global_lipschitz`,
  `erratum_lipschitz_not_innovation_lipschitz`.

## Source correspondence

- `arXiv-CDC22-25Jul22.tex`:
  - Section 4, eqs. (7)–(13): `IsLuenbergerObserverTrajectory`, `mvtTestF`,
    `mvt_extended_counterexample`, `IsOneSidedLipschitz`, `IsQuadraticallyInnerBounded`,
    `IsArcakKokotovicObserverTrajectory`, `innovation_lipschitz_of_global_lipschitz`, and
    `erratum_lipschitz_not_innovation_lipschitz`.
  - Section 5, eqs. (14)–(16): `proposedM`, `proposedN`, `IsProposedObserverTrajectory`,
    `hasDerivWithinAt_proposed_error`, `IsInnovationLipschitz`.

## Formalization Notes

- **Erratum 2 (Section 4.2 local-Lipschitz step)** (`arXiv:2207.11977v1`, Section 4.2, eqs. (2)
  and (13)): Domain-restricted `IsLipschitzOn` on `X = [-1, 1]^2` does not imply the
  innovation-shifted bound `IsInnovationLipschitz`, since `H xhat + K C (x - xhat)` can leave
  `H '' X` (`erratum_lipschitz_not_innovation_lipschitz`).
- **Erratum 4** (`arXiv:2207.11977v1`, Section 4.1.2): Placing `cos(c₁)` in entry `(2, 2)` rather
  than `(2, 1)` causes `mvtPrintedJacobian 0` to annihilate `(2π, 0)`
  (`erratum_mvt_printed_jacobian_vanishes`).
-/

@[expose] public section

open scoped Matrix Topology InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_11977

/-! ### 1. Existing Observers, MVT Counterexample, OSL, QIB, and Arcak–Kokotović -/

section ExistingObservers

variable {ιx ιf ιk ιy : Type*}

section Luenberger

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf] [Fintype ιy] [DecidableEq ιy]

/-- Trajectory of a Luenberger-like nonlinear observer
`xhatDot = A xhat + G f(H xhat) + L (y - C xhat)` on `[0, ∞)`. -/
def IsLuenbergerObserverTrajectory (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (L : Matrix ιx ιy ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (y : ℝ → EuclideanSpace ℝ ιy) (xhat : ℝ → EuclideanSpace ℝ ιx) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt xhat
    (plantRhs A G H f (xhat t) + L.toEuclideanLin (y t - C.toEuclideanLin (xhat t)))
    (Set.Ici 0) t

/-- Definitional unfolding of `IsLuenbergerObserverTrajectory`. -/
theorem isLuenbergerObserverTrajectory_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ)
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (L : Matrix ιx ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (y : ℝ → EuclideanSpace ℝ ιy)
    (xhat : ℝ → EuclideanSpace ℝ ιx) :
    IsLuenbergerObserverTrajectory A G H C L f y xhat = (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt xhat (plantRhs A G H f (xhat t) +
        L.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) (Set.Ici 0) t) := rfl

/-- Characterization of `IsLuenbergerObserverTrajectory`. -/
@[simp, grind =]
theorem isLuenbergerObserverTrajectory_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {L : Matrix ιx ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {y : ℝ → EuclideanSpace ℝ ιy}
    {xhat : ℝ → EuclideanSpace ℝ ιx} :
    IsLuenbergerObserverTrajectory A G H C L f y xhat ↔ ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt xhat (plantRhs A G H f (xhat t) +
        L.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) (Set.Ici 0) t := Iff.rfl

/-- Estimation error ODE for a Luenberger-like nonlinear observer. -/
theorem hasDerivWithinAt_luenberger_error {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {L : Matrix ιx ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
    (hx : IsPlantTrajectory A G H f X x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t))
    (hxhat : IsLuenbergerObserverTrajectory A G H C L f y xhat) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ x s - xhat s)
      ((A - L * C).toEuclideanLin (x t - xhat t) +
        G.toEuclideanLin (f (H.toEuclideanLin (x t)) - f (H.toEuclideanLin (xhat t))))
      (Set.Ici 0) t := by
  intro t ht
  refine ((hx.2 t ht).sub (hxhat t ht)).congr_deriv ?_
  rw [plantRhs_apply, plantRhs_apply, hy t ht]
  have hLC : ∀ u, (L * C).toEuclideanLin u = L.toEuclideanLin (C.toEuclideanLin u) := fun u ↦ by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  simp only [map_sub, LinearMap.sub_apply, hLC]
  abel

end Luenberger

/-- Vector-valued test map `z ↦ [cos (z₀), sin (z₀)]ᵀ` for the extended MVT counterexample. -/
noncomputable def mvtTestF (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (z 0), Real.sin (z 0)]

/-- Definitional unfolding of `mvtTestF`. -/
theorem mvtTestF_def (z : EuclideanSpace ℝ (Fin 2)) :
    mvtTestF z = !₂[Real.cos (z 0), Real.sin (z 0)] := rfl

/-- True Jacobian matrix `[[-sin c₀, 0], [cos c₀, 0]]` of `mvtTestF`. -/
noncomputable def mvtTrueJacobian (c₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.sin c₀, 0], ![Real.cos c₀, 0]]

/-- Definitional unfolding of `mvtTrueJacobian`. -/
theorem mvtTrueJacobian_def (c₀ : ℝ) :
    mvtTrueJacobian c₀ = Matrix.of ![![-Real.sin c₀, 0], ![Real.cos c₀, 0]] := rfl

/-- Printed Jacobian matrix `[[-sin c₀, 0], [0, cos c₀]]` appearing in the source example. -/
noncomputable def mvtPrintedJacobian (c₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.sin c₀, 0], ![0, Real.cos c₀]]

/-- Definitional unfolding of `mvtPrintedJacobian`. -/
theorem mvtPrintedJacobian_def (c₀ : ℝ) :
    mvtPrintedJacobian c₀ = Matrix.of ![![-Real.sin c₀, 0], ![0, Real.cos c₀]] := rfl

/-- Fréchet derivative of `mvtTestF` at any `c : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_mvtTestF (c : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt mvtTestF (mvtTrueJacobian (c 0)).toEuclideanLin.toContinuousLinearMap c := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hfun : mvtTestF = (fun z ↦ Real.cos (z 0) • e₀) + (fun z ↦ Real.sin (z 0) • e₁) := by
    ext z i; fin_cases i <;> simp [mvtTestF, e₀, e₁]
  let coord0L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    coord0L.mkContinuous 1 fun z ↦ by
      change |z 0| ≤ 1 * ‖z‖
      simpa only [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le z 0
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) coord0 c := coord0.hasFDerivAt
  have hcos := ((Real.hasDerivAt_cos (c 0)).hasFDerivAt.comp c h0).smul_const e₀
  have hsin := ((Real.hasDerivAt_sin (c 0)).hasFDerivAt.comp c h0).smul_const e₁
  have hsum := hcos.add hsin
  change HasFDerivAt ((fun z ↦ Real.cos (z 0) • e₀) + (fun z ↦ Real.sin (z 0) • e₁)) _ c at hsum
  rw [← hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext h i
  have hcoord : coord0 h = h 0 := rfl
  fin_cases i <;>
    · simp [hcoord, e₀, e₁, mvtTrueJacobian, dotProduct, Fin.sum_univ_two]
      ring

/-- Extended vector-valued MVT counterexample: for `x = (2π, 0)` and `xhat = 0`,
`mvtTestF x - mvtTestF xhat = 0`, `x - xhat ≠ 0`, yet `mvtTrueJacobian (c 0) (x - xhat) ≠ 0`
for every `c`. -/
theorem mvt_extended_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi, 0]
    let xhat : EuclideanSpace ℝ (Fin 2) := 0
    mvtTestF x - mvtTestF xhat = 0 ∧ x - xhat ≠ 0 ∧
      ∀ c : EuclideanSpace ℝ (Fin 2), (mvtTrueJacobian (c 0)).toEuclideanLin (x - xhat) ≠ 0 := by
  intro x xhat
  have hf : mvtTestF x - mvtTestF xhat = 0 := by
    ext i; fin_cases i <;> simp [mvtTestF, x, xhat, Real.cos_two_pi, Real.sin_two_pi]
  have hne : x - xhat ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    simp [x, xhat] at h00
  refine ⟨hf, hne, fun c hc ↦ ?_⟩
  have hc0 := congrFun (congrArg WithLp.ofLp hc) 0
  have hc1 := congrFun (congrArg WithLp.ofLp hc) 1
  simp only [mvtTrueJacobian, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.zero_apply, sub_zero, zero_mul, add_zero, x, xhat] at hc0 hc1
  have hsin : Real.sin (c 0) = 0 := by
    rcases mul_eq_zero.1 hc0 with h | h
    · exact neg_eq_zero.1 h
    · linarith [Real.pi_pos]
  have hcos : Real.cos (c 0) = 0 := by
    rcases mul_eq_zero.1 hc1 with h | h
    · exact h
    · linarith [Real.pi_pos]
  have h1 := Real.sin_sq_add_cos_sq (c 0)
  rw [hsin, hcos] at h1
  norm_num at h1

/-- Printed-Jacobian witness: at `c₀ = 0`, `mvtPrintedJacobian 0` annihilates the displacement
`![2 * Real.pi, 0]` and differs from `mvtTrueJacobian 0`. -/
theorem erratum_mvt_printed_jacobian_vanishes :
    mvtPrintedJacobian 0 *ᵥ ![2 * Real.pi, 0] = 0 ∧
      mvtPrintedJacobian 0 ≠ mvtTrueJacobian 0 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [mvtPrintedJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro heq
    have h10 := congrFun (congrFun heq 1) 0
    simp [mvtPrintedJacobian, mvtTrueJacobian] at h10

section OslQib

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]

/-- One-sided Lipschitz (OSL) property of `f` on `X` with constant `phi`. -/
def IsOneSidedLipschitz (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (phi : ℝ) : Prop :=
  ∀ x ∈ X, ∀ xhat ∈ X,
    ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ ≤
      phi * ‖x - xhat‖ ^ 2

/-- Definitional unfolding of `IsOneSidedLipschitz`. -/
theorem isOneSidedLipschitz_def (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (phi : ℝ) :
    IsOneSidedLipschitz G H f X phi = (∀ x ∈ X, ∀ xhat ∈ X,
      ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ ≤
        phi * ‖x - xhat‖ ^ 2) := rfl

/-- Characterization of `IsOneSidedLipschitz`. -/
@[simp, grind =]
theorem isOneSidedLipschitz_iff {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)} {phi : ℝ} :
    IsOneSidedLipschitz G H f X phi ↔ ∀ x ∈ X, ∀ xhat ∈ X,
      ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ ≤
        phi * ‖x - xhat‖ ^ 2 := Iff.rfl

/-- Quadratically inner bounded (QIB) property of `f` on `X` with constants `rho1, rho2`. -/
def IsQuadraticallyInnerBounded (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (rho1 rho2 : ℝ) : Prop :=
  ∀ x ∈ X, ∀ xhat ∈ X,
    ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ^ 2 ≤
      rho1 * ‖x - xhat‖ ^ 2 +
        rho2 * ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ

/-- Definitional unfolding of `IsQuadraticallyInnerBounded`. -/
theorem isQuadraticallyInnerBounded_def (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (rho1 rho2 : ℝ) :
    IsQuadraticallyInnerBounded G H f X rho1 rho2 = (∀ x ∈ X, ∀ xhat ∈ X,
      ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ^ 2 ≤
        rho1 * ‖x - xhat‖ ^ 2 + rho2 *
          ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)),
            x - xhat⟫_ℝ) := rfl

/-- Characterization of `IsQuadraticallyInnerBounded`. -/
@[simp, grind =]
theorem isQuadraticallyInnerBounded_iff {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {rho1 rho2 : ℝ} :
    IsQuadraticallyInnerBounded G H f X rho1 rho2 ↔ ∀ x ∈ X, ∀ xhat ∈ X,
      ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ^ 2 ≤
        rho1 * ‖x - xhat‖ ^ 2 + rho2 *
          ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ :=
  Iff.rfl

private lemma norm_G_f_sub_le_of_isLipschitz [Fintype ιk] {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ}
    (hlip : IsLipschitzOn H f X ℓ) {x xhat : EuclideanSpace ℝ ιx} (hx : x ∈ X) (hxhat : xhat ∈ X) :
    ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ≤
      ‖G‖ * ℓ * ‖H‖ * ‖x - xhat‖ := by
  have hG : ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ≤
      ‖G‖ * ‖f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) G) _
  have hf := hlip.2 x hx xhat hxhat
  have hH : ‖H.toEuclideanLin (x - xhat)‖ ≤ ‖H‖ * ‖x - xhat‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) H) _
  calc ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖
      ≤ ‖G‖ * ‖f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)‖ := hG
    _ ≤ ‖G‖ * (ℓ * ‖H.toEuclideanLin (x - xhat)‖) :=
        mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ ≤ ‖G‖ * (ℓ * (‖H‖ * ‖x - xhat‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hlip.1) (norm_nonneg _)
    _ = ‖G‖ * ℓ * ‖H‖ * ‖x - xhat‖ := by ring

/-- `IsLipschitzOn H f X ℓ` implies `IsOneSidedLipschitz` with constant `‖G‖ * ℓ * ‖H‖`. -/
theorem isOneSidedLipschitz_of_isLipschitz [Fintype ιk] {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ}
    (hlip : IsLipschitzOn H f X ℓ) :
    IsOneSidedLipschitz G H f X (‖G‖ * ℓ * ‖H‖) := fun x hx xhat hxhat ↦ by
  calc ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ
      ≤ ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ * ‖x - xhat‖ :=
        real_inner_le_norm _ _
    _ ≤ (‖G‖ * ℓ * ‖H‖ * ‖x - xhat‖) * ‖x - xhat‖ :=
        mul_le_mul_of_nonneg_right (norm_G_f_sub_le_of_isLipschitz hlip hx hxhat) (norm_nonneg _)
    _ = (‖G‖ * ℓ * ‖H‖) * ‖x - xhat‖ ^ 2 := by ring

/-- `IsLipschitzOn H f X ℓ` implies `IsQuadraticallyInnerBounded` with constants
`((‖G‖ * ℓ * ‖H‖) ^ 2, 0)`. -/
theorem isQuadraticallyInnerBounded_of_isLipschitz [Fintype ιk] {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ} (hlip : IsLipschitzOn H f X ℓ) :
    IsQuadraticallyInnerBounded G H f X ((‖G‖ * ℓ * ‖H‖) ^ 2) 0 := fun x hx xhat hxhat ↦ by
  have hsq : ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ^ 2 ≤
      (‖G‖ * ℓ * ‖H‖ * ‖x - xhat‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_G_f_sub_le_of_isLipschitz hlip hx hxhat) 2
  calc ‖G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat))‖ ^ 2
      ≤ (‖G‖ * ℓ * ‖H‖ * ‖x - xhat‖) ^ 2 := hsq
    _ = (‖G‖ * ℓ * ‖H‖) ^ 2 * ‖x - xhat‖ ^ 2 + 0 *
          ⟪G.toEuclideanLin (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)), x - xhat⟫_ℝ := by
        ring

end OslQib

section Arcak

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf] [Fintype ιy] [DecidableEq ιy]

/-- Trajectory of the Arcak–Kokotović observer
`xhatDot = A xhat + G f(H xhat + K(y - C xhat)) + L(y - C xhat)` on `[0, ∞)`. -/
def IsArcakKokotovicObserverTrajectory (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ)
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ) (L : Matrix ιx ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (y : ℝ → EuclideanSpace ℝ ιy) (xhat : ℝ → EuclideanSpace ℝ ιx) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt xhat (A.toEuclideanLin (xhat t) +
    G.toEuclideanLin
      (f (H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t)))) +
    L.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) (Set.Ici 0) t

/-- Definitional unfolding of `IsArcakKokotovicObserverTrajectory`. -/
theorem isArcakKokotovicObserverTrajectory_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ)
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ) (L : Matrix ιx ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (y : ℝ → EuclideanSpace ℝ ιy) (xhat : ℝ → EuclideanSpace ℝ ιx) :
    IsArcakKokotovicObserverTrajectory A G H C K L f y xhat = (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt xhat (A.toEuclideanLin (xhat t) +
        G.toEuclideanLin
          (f (H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t)))) +
        L.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) (Set.Ici 0) t) := rfl

/-- Characterization of `IsArcakKokotovicObserverTrajectory`. -/
@[simp, grind =]
theorem isArcakKokotovicObserverTrajectory_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {K : Matrix ιk ιy ℝ} {L : Matrix ιx ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {y : ℝ → EuclideanSpace ℝ ιy} {xhat : ℝ → EuclideanSpace ℝ ιx} :
    IsArcakKokotovicObserverTrajectory A G H C K L f y xhat ↔ ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt xhat (A.toEuclideanLin (xhat t) +
        G.toEuclideanLin
          (f (H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t)))) +
        L.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) (Set.Ici 0) t := Iff.rfl

/-- Estimation error ODE for the Arcak–Kokotović observer. -/
theorem hasDerivWithinAt_arcakKokotovic_error {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {K : Matrix ιk ιy ℝ} {L : Matrix ιx ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
    (hx : IsPlantTrajectory A G H f X x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t))
    (hxhat : IsArcakKokotovicObserverTrajectory A G H C K L f y xhat) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ x s - xhat s)
      ((A - L * C).toEuclideanLin (x t - xhat t) +
        G.toEuclideanLin (f (H.toEuclideanLin (x t)) -
          f (H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t)))))
      (Set.Ici 0) t := by
  intro t ht
  refine ((hx.2 t ht).sub (hxhat t ht)).congr_deriv ?_
  rw [plantRhs_apply, hy t ht]
  have hLC : ∀ u, (L * C).toEuclideanLin u = L.toEuclideanLin (C.toEuclideanLin u) := fun u ↦ by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  simp only [map_sub, LinearMap.sub_apply, hLC]
  abel

end Arcak

/-- Innovation-shifted Lipschitz bound from global `ℓ`-Lipschitzness of `f` on
`EuclideanSpace ℝ ιk`. -/
theorem innovation_lipschitz_of_global_lipschitz [Fintype ιx] [DecidableEq ιx] [Fintype ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy] (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (K : Matrix ιk ιy ℝ) {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {ℓ : ℝ}
    (hf : ∀ z₁ z₂ : EuclideanSpace ℝ ιk, ‖f z₁ - f z₂‖ ≤ ℓ * ‖z₁ - z₂‖)
    (x xhat : EuclideanSpace ℝ ιx) :
    ‖f (H.toEuclideanLin x) -
      f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))‖ ≤
      ℓ * ‖(H - K * C).toEuclideanLin (x - xhat)‖ := by
  have hdiff : H.toEuclideanLin x -
      (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat))) =
      (H - K * C).toEuclideanLin (x - xhat) := by
    ext i
    have hsub : (x - xhat).ofLp = x.ofLp - xhat.ofLp := rfl
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.add_apply,
      WithLp.ofLp_toLp, Matrix.sub_mulVec, hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Pi.sub_apply]
    ring
  simpa only [hdiff] using
    hf (H.toEuclideanLin x) (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))

end ExistingObservers

/-! ### 2. Proposed Observer Dynamics, Error Equation, and Innovation Lipschitz -/

section ProposedObserver

variable {ιx ιf ιk ιy : Type*}

/-- Gain matrix `M := A - L * C * A - J * C` of the proposed observer. -/
def proposedM [Fintype ιx] [Fintype ιy] (A : Matrix ιx ιx ℝ) (J L : Matrix ιx ιy ℝ)
    (C : Matrix ιy ιx ℝ) : Matrix ιx ιx ℝ := A - L * C * A - J * C

/-- Definitional unfolding of `proposedM`. -/
theorem proposedM_def [Fintype ιx] [Fintype ιy] (A : Matrix ιx ιx ℝ) (J L : Matrix ιx ιy ℝ)
    (C : Matrix ιy ιx ℝ) : proposedM A J L C = A - L * C * A - J * C := rfl

/-- Filter matrix `N := 1 - L * C` of the proposed observer. -/
def proposedN [DecidableEq ιx] [Fintype ιy] (L : Matrix ιx ιy ℝ) (C : Matrix ιy ιx ℝ) :
    Matrix ιx ιx ℝ := 1 - L * C

/-- Definitional unfolding of `proposedN`. -/
theorem proposedN_def [DecidableEq ιx] [Fintype ιy] (L : Matrix ιx ιy ℝ) (C : Matrix ιy ιx ℝ) :
    proposedN L C = 1 - L * C := rfl

section ProposedTraj

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf] [Fintype ιy] [DecidableEq ιy]

/-- Trajectory of the proposed observer `ż = M z + (M L + J) y + N G f(v)`,
`v = H xhat + K(y - C xhat)`, `xhat = z + L y` on `[0, ∞)`. -/
def IsProposedObserverTrajectory (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (y : ℝ → EuclideanSpace ℝ ιy)
    (z : ℝ → EuclideanSpace ℝ ιx) (v : ℝ → EuclideanSpace ℝ ιk)
    (xhat : ℝ → EuclideanSpace ℝ ιx) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z ((proposedM A J L C).toEuclideanLin (z t) +
    (proposedM A J L C * L + J).toEuclideanLin (y t) +
    (proposedN L C * G).toEuclideanLin (f (v t))) (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    v t = H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), xhat t = z t + L.toEuclideanLin (y t))

/-- Definitional unfolding of `IsProposedObserverTrajectory`. -/
theorem isProposedObserverTrajectory_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ)
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (y : ℝ → EuclideanSpace ℝ ιy)
    (z : ℝ → EuclideanSpace ℝ ιx) (v : ℝ → EuclideanSpace ℝ ιk)
    (xhat : ℝ → EuclideanSpace ℝ ιx) :
    IsProposedObserverTrajectory A G H C J L K f y z v xhat =
      ((∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z ((proposedM A J L C).toEuclideanLin (z t) +
        (proposedM A J L C * L + J).toEuclideanLin (y t) +
        (proposedN L C * G).toEuclideanLin (f (v t))) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        v t = H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), xhat t = z t + L.toEuclideanLin (y t))) := rfl

/-- Characterization of `IsProposedObserverTrajectory`. -/
@[simp, grind =]
theorem isProposedObserverTrajectory_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {y : ℝ → EuclideanSpace ℝ ιy}
    {z : ℝ → EuclideanSpace ℝ ιx} {v : ℝ → EuclideanSpace ℝ ιk}
    {xhat : ℝ → EuclideanSpace ℝ ιx} :
    IsProposedObserverTrajectory A G H C J L K f y z v xhat ↔
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z ((proposedM A J L C).toEuclideanLin (z t) +
        (proposedM A J L C * L + J).toEuclideanLin (y t) +
        (proposedN L C * G).toEuclideanLin (f (v t))) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        v t = H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t))) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), xhat t = z t + L.toEuclideanLin (y t)) := Iff.rfl

/-- Derivative equation for the internal observer state `z`. -/
theorem IsProposedObserverTrajectory.hasDerivWithinAt_z {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {y : ℝ → EuclideanSpace ℝ ιy}
    {z : ℝ → EuclideanSpace ℝ ιx} {v : ℝ → EuclideanSpace ℝ ιk} {xhat : ℝ → EuclideanSpace ℝ ιx}
    (hobs : IsProposedObserverTrajectory A G H C J L K f y z v xhat) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt z ((proposedM A J L C).toEuclideanLin (z t) +
      (proposedM A J L C * L + J).toEuclideanLin (y t) +
      (proposedN L C * G).toEuclideanLin (f (v t))) (Set.Ici 0) t := hobs.1 t ht

/-- Innovation argument equation `v = H xhat + K(y - C xhat)` for the proposed observer. -/
theorem IsProposedObserverTrajectory.v_eq {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {y : ℝ → EuclideanSpace ℝ ιy}
    {z : ℝ → EuclideanSpace ℝ ιx} {v : ℝ → EuclideanSpace ℝ ιk} {xhat : ℝ → EuclideanSpace ℝ ιx}
    (hobs : IsProposedObserverTrajectory A G H C J L K f y z v xhat) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) :
    v t = H.toEuclideanLin (xhat t) + K.toEuclideanLin (y t - C.toEuclideanLin (xhat t)) :=
  hobs.2.1 t ht

/-- State estimate equation `xhat = z + L y` for the proposed observer. -/
theorem IsProposedObserverTrajectory.xhat_eq {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {y : ℝ → EuclideanSpace ℝ ιy}
    {z : ℝ → EuclideanSpace ℝ ιx} {v : ℝ → EuclideanSpace ℝ ιk} {xhat : ℝ → EuclideanSpace ℝ ιx}
    (hobs : IsProposedObserverTrajectory A G H C J L K f y z v xhat) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) :
    xhat t = z t + L.toEuclideanLin (y t) := hobs.2.2 t ht

/-- Error representation `e = N x - z` and estimation error ODE
`eDot = M e + N G (f(H x) - f(v))` for the proposed observer on `[0, ∞)`. -/
theorem hasDerivWithinAt_proposed_error {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
    {v : ℝ → EuclideanSpace ℝ ιk} (hx : IsPlantTrajectory A G H f X x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t))
    (hobs : IsProposedObserverTrajectory A G H C J L K f y z v xhat) :
    let e : ℝ → EuclideanSpace ℝ ιx := fun t ↦ x t - xhat t
    (∀ t ∈ Set.Ici (0 : ℝ), e t = (proposedN L C).toEuclideanLin (x t) - z t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt e ((proposedM A J L C).toEuclideanLin (e t) +
        (proposedN L C * G).toEuclideanLin (f (H.toEuclideanLin (x t)) - f (v t)))
        (Set.Ici 0) t := by
  intro e
  have he_eq : ∀ t ∈ Set.Ici (0 : ℝ), e t = (proposedN L C).toEuclideanLin (x t) - z t := by
    intro t ht
    dsimp only [e]
    rw [hobs.xhat_eq t ht, hy t ht, proposedN_def, map_sub, LinearMap.sub_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    abel
  refine ⟨he_eq, fun t ht ↦ ?_⟩
  have hNx : HasDerivWithinAt (fun s ↦ (proposedN L C).toEuclideanLin (x s))
      ((proposedN L C).toEuclideanLin (plantRhs A G H f (x t))) (Set.Ici 0) t :=
    (proposedN L C).toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hx.2 t ht)
  refine ((hNx.sub (hobs.hasDerivWithinAt_z t ht)).congr (fun s hs ↦ he_eq s hs)
      (he_eq t ht)).congr_deriv ?_
  have hmat : proposedN L C * A - proposedM A J L C * proposedN L C -
      (proposedM A J L C * L + J) * C = 0 := by
    rw [proposedM_def, proposedN_def]
    set M := A - L * C * A - J * C
    have hMLC : M * (1 - L * C) + (M * L + J) * C = M + J * C := by
      calc M * (1 - L * C) + (M * L + J) * C
          = M - M * (L * C) + (M * L * C + J * C) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul]
        _ = M + J * C := by rw [Matrix.mul_assoc]; abel
    have hMJ : M + J * C = (1 - L * C) * A := by
      dsimp only [M]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [← sub_add_eq_sub_sub, hMLC, hMJ, sub_self]
  have hlin : (proposedN L C).toEuclideanLin (A.toEuclideanLin (x t)) -
      ((proposedM A J L C).toEuclideanLin (z t) +
        (proposedM A J L C * L + J).toEuclideanLin (y t)) =
      (proposedM A J L C).toEuclideanLin (e t) := by
    rw [he_eq t ht, hy t ht]
    have hzero : (proposedN L C * A - proposedM A J L C * proposedN L C -
        (proposedM A J L C * L + J) * C).toEuclideanLin (x t) = 0 := by
      rw [hmat, map_zero, LinearMap.zero_apply]
    simp only [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] at hzero ⊢
    rw [← sub_eq_zero, ← hzero]
    abel
  rw [plantRhs_apply, map_add]
  have hNG : (proposedN L C).toEuclideanLin (G.toEuclideanLin (f (H.toEuclideanLin (x t)))) =
      (proposedN L C * G).toEuclideanLin (f (H.toEuclideanLin (x t))) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hNG]
  calc (proposedN L C).toEuclideanLin (A.toEuclideanLin (x t)) +
        (proposedN L C * G).toEuclideanLin (f (H.toEuclideanLin (x t))) -
        ((proposedM A J L C).toEuclideanLin (z t) +
          (proposedM A J L C * L + J).toEuclideanLin (y t) +
          (proposedN L C * G).toEuclideanLin (f (v t)))
      = ((proposedN L C).toEuclideanLin (A.toEuclideanLin (x t)) -
          ((proposedM A J L C).toEuclideanLin (z t) +
            (proposedM A J L C * L + J).toEuclideanLin (y t))) +
        ((proposedN L C * G).toEuclideanLin (f (H.toEuclideanLin (x t))) -
          (proposedN L C * G).toEuclideanLin (f (v t))) := by abel
    _ = (proposedM A J L C).toEuclideanLin (e t) +
          (proposedN L C * G).toEuclideanLin (f (H.toEuclideanLin (x t)) - f (v t)) := by
        rw [hlin, ← map_sub ((proposedN L C * G).toEuclideanLin)]

end ProposedTraj

section InnovLip

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [Fintype ιk] [Fintype ιy] [DecidableEq ιy]

/-- Innovation-shifted Lipschitz property on `X`: `0 ≤ ℓ` and
`‖f(H x) - f(H xhat + K C (x - xhat))‖ ≤ ℓ * ‖(H - K * C) (x - xhat)‖` for `x ∈ X`. -/
def IsInnovationLipschitz (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
    ‖f (H.toEuclideanLin x) -
      f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))‖ ≤
      ℓ * ‖(H - K * C).toEuclideanLin (x - xhat)‖

/-- Definitional unfolding of `IsInnovationLipschitz`. -/
theorem isInnovationLipschitz_def (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (ℓ : ℝ) :
    IsInnovationLipschitz H C K f X ℓ = (0 ≤ ℓ ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
      ‖f (H.toEuclideanLin x) -
        f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))‖ ≤
        ℓ * ‖(H - K * C).toEuclideanLin (x - xhat)‖) := rfl

/-- Characterization of `IsInnovationLipschitz`. -/
@[simp, grind =]
theorem isInnovationLipschitz_iff {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ} :
    IsInnovationLipschitz H C K f X ℓ ↔ 0 ≤ ℓ ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
      ‖f (H.toEuclideanLin x) -
        f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))‖ ≤
        ℓ * ‖(H - K * C).toEuclideanLin (x - xhat)‖ := Iff.rfl

/-- Global `ℓ`-Lipschitzness of `f` on `EuclideanSpace ℝ ιk` implies `IsInnovationLipschitz` on any
state domain `X`. -/
theorem isInnovationLipschitz_of_global_lipschitz (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (K : Matrix ιk ιy ℝ) {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    (X : Set (EuclideanSpace ℝ ιx)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hf : ∀ z₁ z₂ : EuclideanSpace ℝ ιk, ‖f z₁ - f z₂‖ ≤ ℓ * ‖z₁ - z₂‖) :
    IsInnovationLipschitz H C K f X ℓ :=
  ⟨hℓ, fun x _ xhat ↦ innovation_lipschitz_of_global_lipschitz H C K hf x xhat⟩

end InnovLip

/-- Counterexample showing that domain-restricted `IsLipschitzOn` on `X = [-1, 1]^2` does not
imply `IsInnovationLipschitz` (even when `xhat ∈ X`), because `H xhat + K C (x - xhat)` can leave
`H '' X`. -/
theorem erratum_lipschitz_not_innovation_lipschitz :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) (-1) 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![-9]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ !₂[(1 / 100 : ℝ) * (z 1) ^ 3]
    IsLipschitzOn H f X (3 / 100) ∧
      ¬ IsInnovationLipschitz H C K f X (3 / 100) ∧
      ∃ x ∈ X, ∃ xhat ∈ X,
        (3 / 100 : ℝ) * ‖(H - K * C).toEuclideanLin (x - xhat)‖ <
          ‖f (H.toEuclideanLin x) -
            f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))‖ := by
  intro X H C K f
  have hlip : IsLipschitzOn H f X (3 / 100) := by
    refine ⟨by norm_num, fun u hu uhat huhat ↦ ?_⟩
    rw [ODE.mem_boxCube_iff] at hu huhat
    have hu1 := hu 1
    have huhat1 := huhat 1
    have hcub : u 1 ^ 3 - uhat 1 ^ 3 =
        (u 1 - uhat 1) * (u 1 ^ 2 + u 1 * uhat 1 + uhat 1 ^ 2) := by ring
    have hmid_le : |u 1 ^ 2 + u 1 * uhat 1 + uhat 1 ^ 2| ≤ 3 := by
      have h1 : u 1 ^ 2 ≤ 1 := by nlinarith [hu1.1, hu1.2]
      have h2 : uhat 1 ^ 2 ≤ 1 := by nlinarith [huhat1.1, huhat1.2]
      have h12 : |u 1 * uhat 1| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_le.mpr hu1, abs_le.mpr huhat1, abs_nonneg (u 1), abs_nonneg (uhat 1)]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h12).1, sq_nonneg (u 1), sq_nonneg (uhat 1)],
        by linarith [(abs_le.mp h12).2]⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_two]
    have hfdiff : (f (H.toEuclideanLin u) - f (H.toEuclideanLin uhat)) 0 =
        (1 / 100 : ℝ) * (u 1 ^ 3 - uhat 1 ^ 3) := by
      simp [f, H, Matrix.toEuclideanLin, Matrix.toLpLin_one]; ring
    have hH0 : H.toEuclideanLin (u - uhat) 0 = u 0 - uhat 0 := by
      simp [H, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hH1 : H.toEuclideanLin (u - uhat) 1 = u 1 - uhat 1 := by
      simp [H, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hfdiff, hH0, hH1, hcub, mul_pow, mul_pow]
    have hmid_sq : (u 1 ^ 2 + u 1 * uhat 1 + uhat 1 ^ 2) ^ 2 ≤ 9 := by
      have h := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3) |>.mpr hmid_le
      rw [sq_abs] at h
      linarith
    nlinarith [sq_nonneg (u 0 - uhat 0), sq_nonneg (u 1 - uhat 1)]
  have hwit : ∃ x ∈ X, ∃ xhat ∈ X,
      (3 / 100 : ℝ) * ‖(H - K * C).toEuclideanLin (x - xhat)‖ <
        ‖f (H.toEuclideanLin x) -
          f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let xhat : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    have hx : x ∈ X := fun i ↦ by fin_cases i <;> norm_num [x]
    have hxhat : xhat ∈ X := fun i ↦ by fin_cases i <;> norm_num [xhat]
    refine ⟨x, hx, xhat, hxhat, ?_⟩
    rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_one]
    have hfval : (f (H.toEuclideanLin x) -
        f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))) 0 = -10 := by
      simp [f, H, K, C, x, xhat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
      norm_num
    have hHKC0 : (H - K * C).toEuclideanLin (x - xhat) 0 = -1 := by
      simp [H, K, C, x, xhat, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hHKC1 : (H - K * C).toEuclideanLin (x - xhat) 1 = -10 := by
      simp [H, K, C, x, xhat, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      norm_num
    rw [hfval, hHKC0, hHKC1]
    norm_num
  refine ⟨hlip, fun hinnov ↦ ?_, hwit⟩
  obtain ⟨x, hx, xhat, _, hlt⟩ := hwit
  linarith [hinnov.2 x hx xhat]

end ProposedObserver

end Papers.arxiv_2207_11977
