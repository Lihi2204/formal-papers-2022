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
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nonlinear Epidemic System Class, Identifiability, Observability, and Detectability

This module formalizes system modeling, Lipschitz regularity, networked SIS dynamics, parameter
identifiability, state observability, asymptotic and tunable observers, prescribed-time tunability,
complex PBH detectability, and Lyapunov dissipation from Niazi and Johansson, "Observer Design for
the State Estimation of Epidemic Processes" (arXiv:2207.11977v1), in Lean with standard axioms.

## Main declarations

* **Plant & Lipschitz**: `plantRhs`, `plantRhs_def`, `plantRhs_apply`, `ofLp_plantRhs`,
  `IsPlantTrajectory`, `isPlantTrajectory_def`, `isPlantTrajectory_iff`,
  `IsPlantTrajectory.continuousOn`, `IsPlantTrajectory.hasDerivWithinAt_Ici`,
  `IsPlantTrajectory.of_hasDerivAt`, `IsLipschitzOn`, `isLipschitzOn_def`, `isLipschitzOn_iff`,
  `isLipschitzOn_of_jacobian_bound`, `erratum_lipschitz_compute_jacobian_wrt_x_counterexample`,
  `networkedSisA`, `networkedSisA_def`, `networkedSisF`, `networkedSisF_def`,
  `plantRhs_networkedSis_eq`.
* **Identifiability & Observability**: `IsParameterIdentifiable` (`_def`/`_iff`),
  `IsLocallyParameterIdentifiable` (`_def`/`_iff`), `IsGloballyObservable` (`_def`/`_iff`),
  `IsLocallyObservable` (`_def`/`_iff`), `IsTrajectoryDetectable` (`_def`/`_iff`),
  `IsGloballyObservable.isTrajectoryDetectable`, `IsObserverTrajectory` (`_def`/`_iff`),
  `IsAsymptoticObserver` (`_def`/`_iff`), `IsTunableObserver` (`_def`/`_iff`),
  `HasPrescribedTimeTunableObserver` (`_def`/`_iff`),
  `isTrajectoryDetectable_of_exists_asymptoticObserver`,
  `isTunableObserver_of_isAsymptoticObserver`,
  `isGloballyObservable_of_hasPrescribedTimeTunableObserver`,
  `hasPrescribedTimeTunableObserver_fullOutput_nonvacuity`,
  `erratum_tunable_observer_not_observable_counterexample`.
* **Detectability & Lyapunov**: `IsHurwitzDetectable` (`_def`/`_iff`),
  `isHurwitzDetectable_of_isObservable`, `isHurwitzDetectable_of_isHurwitzStable`,
  `isUnit_one_sub_mul_iff`, `isHurwitzDetectable_one_sub_mul_of_isUnit`,
  `isHurwitzStable_of_lyapunov_dissipation`,
  `erratum_assignability_singular_filter_counterexample`,
  `erratum_real_eigenvector_detectability_counterexample`.

## Source correspondence

- `arXiv-CDC22-25Jul22.tex`:
  - Section 2.1, eqs. (1)–(3) & networked SIS: `plantRhs`, `IsPlantTrajectory`, `IsLipschitzOn`,
    `isLipschitzOn_of_jacobian_bound`, `networkedSisA`, `networkedSisF`,
    `plantRhs_networkedSis_eq`.
  - Sections 2.2–2.3, eqs. (4)–(6): `IsParameterIdentifiable`, `IsLocallyParameterIdentifiable`,
    `IsGloballyObservable`, `IsLocallyObservable`, `IsTrajectoryDetectable`, `IsObserverTrajectory`,
    `IsAsymptoticObserver`, `IsTunableObserver`, `HasPrescribedTimeTunableObserver`, and
    implications.
  - Sections 3 & 5: `IsHurwitzDetectable`, `isUnit_one_sub_mul_iff`,
    `isHurwitzDetectable_one_sub_mul_of_isUnit`, `isHurwitzStable_of_lyapunov_dissipation`.

## Formalization Notes

- **Erratum 1** (`arXiv:2207.11977v1`, eq. (3)): Differentiating `x ↦ f (H x)` wrt `x` instead
  of `z ↦ f z` wrt `z = H x` can underestimate `ℓ` in (2)
  (`erratum_lipschitz_compute_jacobian_wrt_x_counterexample`).
- **Erratum 3** (`arXiv:2207.11977v1`, Sections 3 & 5):
  (a) Detectability of `(A, C)` does not make `(1 - L C) A - J C` Hurwitz-assignable when
  `1 - L C` is singular (`erratum_assignability_singular_filter_counterexample`);
  (b) Testing only real vectors `v ∈ ℝⁿ` misses complex-conjugate non-Hurwitz modes
  (`erratum_real_eigenvector_detectability_counterexample`).
- **Erratum 6** (`arXiv:2207.11977v1`, Section 2.3): Under the stated
  tunability quantifier order (`∀ ε > 0, ∃ T > 0`, `IsTunableObserver`, or even trajectory-uniform
  `T(ε) > 0`), the unobservable Hurwitz-stable plant `ẋ = -x, y = 0` on `[-1, 1]` admits
  asymptotic and tunable observers (`erratum_tunable_observer_not_observable_counterexample`).
  Observability does follow under prescribed-time tunability (`HasPrescribedTimeTunableObserver`,
  `isGloballyObservable_of_hasPrescribedTimeTunableObserver`).
-/

@[expose] public section

open Filter
open scoped Matrix Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2207_11977

/-! ### 1. Nonlinear System Class, Lipschitz Property, and Networked SIS -/

section NonlinearPlant

variable {ιx ιf ιk : Type*}

section PlantCore

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]

/-- Right-hand side vector field `x ↦ A x + G f(H x)` of the nonlinear plant dynamics. -/
noncomputable def plantRhs (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (x : EuclideanSpace ℝ ιx) :
    EuclideanSpace ℝ ιx :=
  A.toEuclideanLin x + G.toEuclideanLin (f (H.toEuclideanLin x))

/-- Definitional unfolding of `plantRhs`. -/
theorem plantRhs_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (x : EuclideanSpace ℝ ιx) :
    plantRhs A G H f x = A.toEuclideanLin x + G.toEuclideanLin (f (H.toEuclideanLin x)) := rfl

/-- Evaluation lemma for `plantRhs`. -/
@[simp, grind =]
theorem plantRhs_apply (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (x : EuclideanSpace ℝ ιx) :
    plantRhs A G H f x = A.toEuclideanLin x + G.toEuclideanLin (f (H.toEuclideanLin x)) := rfl

/-- Coordinate representation `(plantRhs A G H f x).ofLp`. -/
theorem ofLp_plantRhs (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (x : EuclideanSpace ℝ ιx) :
    (plantRhs A G H f x).ofLp = A *ᵥ x.ofLp + G *ᵥ (f (H.toEuclideanLin x)).ofLp := by
  simp [plantRhs_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- A curve `x` is a plant trajectory on `X` for `t ≥ 0` if `x t ∈ X` and
`HasDerivWithinAt x (plantRhs A G H f (x t)) (Set.Ici 0) t` for all `t ≥ 0`. -/
def IsPlantTrajectory (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (x : ℝ → EuclideanSpace ℝ ιx) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ X) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (plantRhs A G H f (x t)) (Set.Ici 0) t

/-- Definitional unfolding of `IsPlantTrajectory`. -/
theorem isPlantTrajectory_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (x : ℝ → EuclideanSpace ℝ ιx) :
    IsPlantTrajectory A G H f X x = ((∀ t ∈ Set.Ici (0 : ℝ), x t ∈ X) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (plantRhs A G H f (x t)) (Set.Ici 0) t) := rfl

/-- Characterization of `IsPlantTrajectory`. -/
@[simp, grind =]
theorem isPlantTrajectory_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x : ℝ → EuclideanSpace ℝ ιx} :
    IsPlantTrajectory A G H f X x ↔ (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ X) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (plantRhs A G H f (x t)) (Set.Ici 0) t := Iff.rfl

/-- Every plant trajectory is continuous on `[0, ∞)`. -/
theorem IsPlantTrajectory.continuousOn {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {x : ℝ → EuclideanSpace ℝ ιx}
    (hx : IsPlantTrajectory A G H f X x) :
    ContinuousOn x (Set.Ici (0 : ℝ)) := fun t ht ↦ (hx.2 t ht).continuousWithinAt

/-- Derivative within `[0, ∞)` extracted from `IsPlantTrajectory`. -/
theorem IsPlantTrajectory.hasDerivWithinAt_Ici {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {x : ℝ → EuclideanSpace ℝ ιx}
    (hx : IsPlantTrajectory A G H f X x) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt x (plantRhs A G H f (x t)) (Set.Ici 0) t := hx.2 t ht

/-- Constructor for `IsPlantTrajectory` from global derivatives on `[0, ∞)`. -/
theorem IsPlantTrajectory.of_hasDerivAt {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {x : ℝ → EuclideanSpace ℝ ιx}
    (hxX : ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ X)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (plantRhs A G H f (x t)) t) :
    IsPlantTrajectory A G H f X x := ⟨hxX, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

end PlantCore

section LipOn

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [Fintype ιk]

/-- `H`-Lipschitz property of `f` on `X` with constant `ℓ ≥ 0`. -/
def IsLipschitzOn (H : Matrix ιk ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ x ∈ X, ∀ xhat ∈ X,
    ‖f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)‖ ≤ ℓ * ‖H.toEuclideanLin (x - xhat)‖

/-- Definitional unfolding of `IsLipschitzOn`. -/
theorem isLipschitzOn_def (H : Matrix ιk ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) (ℓ : ℝ) :
    IsLipschitzOn H f X ℓ = (0 ≤ ℓ ∧ ∀ x ∈ X, ∀ xhat ∈ X,
      ‖f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)‖ ≤
        ℓ * ‖H.toEuclideanLin (x - xhat)‖) := rfl

/-- Characterization of `IsLipschitzOn`. -/
@[simp, grind =]
theorem isLipschitzOn_iff {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ} :
    IsLipschitzOn H f X ℓ ↔ 0 ≤ ℓ ∧ ∀ x ∈ X, ∀ xhat ∈ X,
      ‖f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)‖ ≤
        ℓ * ‖H.toEuclideanLin (x - xhat)‖ := Iff.rfl

/-- Mean-value Lipschitz bound via Fréchet derivatives of `z ↦ f z` on convex `H '' X`. -/
theorem isLipschitzOn_of_jacobian_bound {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {Df : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιk →L[ℝ] EuclideanSpace ℝ ιf}
    (hX : X.Nonempty) (hconv : Convex ℝ (H.toEuclideanLin '' X))
    (hf : ∀ z ∈ H.toEuclideanLin '' X, HasFDerivAt f (Df z) z)
    (hbdd : BddAbove ((fun z ↦ ‖Df z‖) '' (H.toEuclideanLin '' X))) :
    IsLipschitzOn H f X (sSup ((fun z ↦ ‖Df z‖) '' (H.toEuclideanLin '' X))) := by
  set S : Set ℝ := (fun z ↦ ‖Df z‖) '' (H.toEuclideanLin '' X)
  obtain ⟨x₀, hx₀⟩ := hX
  have hz₀ : H.toEuclideanLin x₀ ∈ H.toEuclideanLin '' X := ⟨x₀, hx₀, rfl⟩
  have hS_nonneg : 0 ≤ sSup S :=
    (norm_nonneg (Df (H.toEuclideanLin x₀))).trans (le_csSup hbdd ⟨_, hz₀, rfl⟩)
  refine ⟨hS_nonneg, fun x hx xhat hxhat ↦ ?_⟩
  have hz : H.toEuclideanLin x ∈ H.toEuclideanLin '' X := ⟨x, hx, rfl⟩
  have hzhat : H.toEuclideanLin xhat ∈ H.toEuclideanLin '' X := ⟨xhat, hxhat, rfl⟩
  have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz_mem ↦ (hf z hz_mem).hasFDerivWithinAt)
    (fun z hz_mem ↦ le_csSup hbdd ⟨z, hz_mem, rfl⟩) hzhat hz
  simpa only [map_sub] using hbound

end LipOn

/-- Counterexample showing that differentiating `x ↦ f (H x)` with respect to `x` rather than
`z ↦ f z` with respect to `z = H x` can underestimate the Lipschitz constant. -/
theorem erratum_lipschitz_compute_jacobian_wrt_x_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (2 : ℝ) • z
    let Df_x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    (∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt (fun u ↦ f (H.toEuclideanLin u)) (Df_x x) x) ∧
      sSup ((fun x ↦ ‖Df_x x‖) '' Set.univ) = 1 ∧
      ¬ IsLipschitzOn H f Set.univ 1 ∧ IsLipschitzOn H f Set.univ 2 := by
  intro H f Df_x
  have hcomp : (fun u : EuclideanSpace ℝ (Fin 2) ↦ f (H.toEuclideanLin u)) = id := by
    ext u i
    simp only [f, H, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, id_eq]
    ring
  have hderiv : ∀ x, HasFDerivAt (fun u ↦ f (H.toEuclideanLin u)) (Df_x x) x := fun x ↦ by
    rw [hcomp]; exact hasFDerivAt_id x
  have hsup : sSup ((fun x ↦ ‖Df_x x‖) '' Set.univ) = 1 := by
    have himg : (fun x ↦ ‖Df_x x‖) '' Set.univ = {(1 : ℝ)} := by ext r; simp [Df_x]
    rw [himg, csSup_singleton]
  have hnot : ¬ IsLipschitzOn H f Set.univ 1 := by
    intro hlip
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have hle := hlip.2 x trivial 0 trivial
    have hnormx : ‖x‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]
    simp only [f, H, map_smul, map_zero, sub_zero, smul_zero, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, one_mul, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hnormx] at hle
    norm_num at hle
  have htrue : IsLipschitzOn H f Set.univ 2 := by
    refine ⟨by norm_num, fun x _ xhat _ ↦ ?_⟩
    simp only [f, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), le_rfl]
  exact ⟨hderiv, hsup, hnot, htrue⟩

/-- Linear state matrix `B * W - D` of the networked SIS epidemic model. -/
def networkedSisA [Fintype ιx] (B D W : Matrix ιx ιx ℝ) : Matrix ιx ιx ℝ := B * W - D

/-- Definitional unfolding of `networkedSisA`. -/
theorem networkedSisA_def [Fintype ιx] (B D W : Matrix ιx ιx ℝ) :
    networkedSisA B D W = B * W - D := rfl

/-- Quadratic nonlinearity `x ↦ -diag(x) B W x` of the networked SIS epidemic model. -/
noncomputable def networkedSisF [Fintype ιx] (B W : Matrix ιx ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    EuclideanSpace ℝ ιx :=
  WithLp.toLp 2 (fun i ↦ -(x i * ((B * W) *ᵥ x.ofLp) i))

/-- Definitional unfolding of `networkedSisF`. -/
theorem networkedSisF_def [Fintype ιx] (B W : Matrix ιx ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    networkedSisF B W x = WithLp.toLp 2 (fun i ↦ -(x i * ((B * W) *ᵥ x.ofLp) i)) := rfl

/-- Equivalence between `plantRhs (networkedSisA B D W) 1 1 (networkedSisF B W) x` and the
standard networked SIS ODE `((1 - xᵢ) (B W x)ᵢ - (D x)ᵢ)ᵢ`. -/
theorem plantRhs_networkedSis_eq [Fintype ιx] [DecidableEq ιx] (B D W : Matrix ιx ιx ℝ)
    (x : EuclideanSpace ℝ ιx) :
    plantRhs (networkedSisA B D W) 1 1 (networkedSisF B W) x =
      WithLp.toLp 2 (fun i ↦ (1 - x i) * ((B * W) *ᵥ x.ofLp) i - (D *ᵥ x.ofLp) i) := by
  ext i
  simp only [plantRhs_apply, networkedSisA_def, networkedSisF_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec,
    PiLp.add_apply, Pi.sub_apply]
  ring

end NonlinearPlant

/-! ### 2. Identifiability, Observability, Detectability, and General Observers -/

section IdentifiabilityObservability

variable {ιp ιy ιx ιf ιk ιz : Type*}

/-- Global parameter identifiability on `Θ`. -/
def IsParameterIdentifiable (Θ : Set (EuclideanSpace ℝ ιp))
    (y : EuclideanSpace ℝ ιp → ℝ → EuclideanSpace ℝ ιy) : Prop :=
  ∀ θ ∈ Θ, ∀ θhat ∈ Θ, (∀ t ∈ Set.Ici (0 : ℝ), y θ t = y θhat t) → θ = θhat

/-- Definitional unfolding of `IsParameterIdentifiable`. -/
theorem isParameterIdentifiable_def (Θ : Set (EuclideanSpace ℝ ιp))
    (y : EuclideanSpace ℝ ιp → ℝ → EuclideanSpace ℝ ιy) :
    IsParameterIdentifiable Θ y =
      (∀ θ ∈ Θ, ∀ θhat ∈ Θ, (∀ t ∈ Set.Ici (0 : ℝ), y θ t = y θhat t) → θ = θhat) := rfl

/-- Characterization of `IsParameterIdentifiable`. -/
@[simp, grind =]
theorem isParameterIdentifiable_iff {Θ : Set (EuclideanSpace ℝ ιp)}
    {y : EuclideanSpace ℝ ιp → ℝ → EuclideanSpace ℝ ιy} :
    IsParameterIdentifiable Θ y ↔
      ∀ θ ∈ Θ, ∀ θhat ∈ Θ, (∀ t ∈ Set.Ici (0 : ℝ), y θ t = y θhat t) → θ = θhat := Iff.rfl

/-- Local parameter identifiability on `Θ`. -/
def IsLocallyParameterIdentifiable (Θ : Set (EuclideanSpace ℝ ιp))
    (y : EuclideanSpace ℝ ιp → ℝ → EuclideanSpace ℝ ιy) : Prop :=
  ∀ θ ∈ Θ, ∃ U, IsOpen U ∧ θ ∈ U ∧
    ∀ θ₁ ∈ Θ ∩ U, ∀ θ₂ ∈ Θ ∩ U, (∀ t ∈ Set.Ici (0 : ℝ), y θ₁ t = y θ₂ t) → θ₁ = θ₂

/-- Definitional unfolding of `IsLocallyParameterIdentifiable`. -/
theorem isLocallyParameterIdentifiable_def (Θ : Set (EuclideanSpace ℝ ιp))
    (y : EuclideanSpace ℝ ιp → ℝ → EuclideanSpace ℝ ιy) :
    IsLocallyParameterIdentifiable Θ y =
      (∀ θ ∈ Θ, ∃ U, IsOpen U ∧ θ ∈ U ∧
        ∀ θ₁ ∈ Θ ∩ U, ∀ θ₂ ∈ Θ ∩ U, (∀ t ∈ Set.Ici (0 : ℝ), y θ₁ t = y θ₂ t) → θ₁ = θ₂) :=
  rfl

/-- Characterization of `IsLocallyParameterIdentifiable`. -/
@[simp, grind =]
theorem isLocallyParameterIdentifiable_iff {Θ : Set (EuclideanSpace ℝ ιp)}
    {y : EuclideanSpace ℝ ιp → ℝ → EuclideanSpace ℝ ιy} :
    IsLocallyParameterIdentifiable Θ y ↔
      ∀ θ ∈ Θ, ∃ U, IsOpen U ∧ θ ∈ U ∧
        ∀ θ₁ ∈ Θ ∩ U, ∀ θ₂ ∈ Θ ∩ U, (∀ t ∈ Set.Ici (0 : ℝ), y θ₁ t = y θ₂ t) → θ₁ = θ₂ :=
  Iff.rfl

section PlantObs

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]

/-- Global observability of `(A, G, H, C, f)` on `X`. -/
def IsGloballyObservable (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) : Prop :=
  ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
    IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
    (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) → x 0 = xhat 0

/-- Definitional unfolding of `IsGloballyObservable`. -/
theorem isGloballyObservable_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) :
    IsGloballyObservable A G H C f X = (∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
      IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
      (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
      x 0 = xhat 0) := rfl

/-- Characterization of `IsGloballyObservable`. -/
@[simp, grind =]
theorem isGloballyObservable_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} :
    IsGloballyObservable A G H C f X ↔ ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
      IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
      (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
      x 0 = xhat 0 := Iff.rfl

/-- Local observability of `(A, G, H, C, f)` on `X`. -/
def IsLocallyObservable (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) : Prop :=
  ∀ x₀ ∈ X, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
    IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
    x 0 ∈ U → xhat 0 ∈ U →
    (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) → x 0 = xhat 0

/-- Definitional unfolding of `IsLocallyObservable`. -/
theorem isLocallyObservable_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) :
    IsLocallyObservable A G H C f X = (∀ x₀ ∈ X, ∃ U, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
        IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
        x 0 ∈ U → xhat 0 ∈ U →
        (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
        x 0 = xhat 0) := rfl

/-- Characterization of `IsLocallyObservable`. -/
@[simp, grind =]
theorem isLocallyObservable_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} :
    IsLocallyObservable A G H C f X ↔ ∀ x₀ ∈ X, ∃ U, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
        IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
        x 0 ∈ U → xhat 0 ∈ U →
        (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
        x 0 = xhat 0 := Iff.rfl

/-- Trajectory detectability of `(A, G, H, C, f)` on `X`. -/
def IsTrajectoryDetectable (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) : Prop :=
  ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
    IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
    (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
    Tendsto (fun t ↦ ‖x t - xhat t‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsTrajectoryDetectable`. -/
theorem isTrajectoryDetectable_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) :
    IsTrajectoryDetectable A G H C f X = (∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
      IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
      (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
      Tendsto (fun t ↦ ‖x t - xhat t‖) atTop (𝓝 0)) := rfl

/-- Characterization of `IsTrajectoryDetectable`. -/
@[simp, grind =]
theorem isTrajectoryDetectable_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} :
    IsTrajectoryDetectable A G H C f X ↔ ∀ x xhat : ℝ → EuclideanSpace ℝ ιx,
      IsPlantTrajectory A G H f X x → IsPlantTrajectory A G H f X xhat →
      (∀ t ∈ Set.Ici (0 : ℝ), C.toEuclideanLin (x t) = C.toEuclideanLin (xhat t)) →
      Tendsto (fun t ↦ ‖x t - xhat t‖) atTop (𝓝 0) := Iff.rfl

private lemma isPlantTrajectory_shift {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x : ℝ → EuclideanSpace ℝ ιx} (hx : IsPlantTrajectory A G H f X x) {T : ℝ}
    (hT : T ∈ Set.Ici (0 : ℝ)) :
    IsPlantTrajectory A G H f X (fun t ↦ x (t + T)) := by
  refine ⟨fun t ht ↦ hx.1 (t + T) (add_nonneg ht hT), fun t ht ↦ ?_⟩
  have hshift : HasDerivWithinAt (fun s : ℝ ↦ s + T) 1 (Set.Ici (0 : ℝ)) t :=
    ((hasDerivAt_id t).add_const T).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s + T) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ add_nonneg hs hT
  have hcomp := (hx.2 (t + T) (add_nonneg ht hT)).scomp t hshift hmaps
  simpa only [Function.comp_def, one_smul] using hcomp

/-- Global observability implies trajectory detectability. -/
theorem IsGloballyObservable.isTrajectoryDetectable {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} (hobs : IsGloballyObservable A G H C f X) :
    IsTrajectoryDetectable A G H C f X := by
  intro x xhat hx hxhat hy
  have hEq : ∀ T ∈ Set.Ici (0 : ℝ), x T = xhat T := fun T hT ↦ by
    have h0 := hobs (fun t ↦ x (t + T)) (fun t ↦ xhat (t + T))
      (isPlantTrajectory_shift hx hT) (isPlantTrajectory_shift hxhat hT)
      fun t ht ↦ hy (t + T) (add_nonneg ht hT)
    simpa only [zero_add] using h0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hEq t ht, sub_self, norm_zero]

end PlantObs

section ObsTraj

variable [Fintype ιz]

/-- Trajectory of a general continuous-time observer `ż = φ(z, y)`, `xhat = ψ(z, y)` on
`[0, ∞)`. -/
def IsObserverTrajectory (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
    (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx)
    (y : ℝ → EuclideanSpace ℝ ιy) (z : ℝ → EuclideanSpace ℝ ιz)
    (xhat : ℝ → EuclideanSpace ℝ ιx) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (φ (z t) (y t)) (Set.Ici 0) t) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), xhat t = ψ (z t) (y t)

/-- Definitional unfolding of `IsObserverTrajectory`. -/
theorem isObserverTrajectory_def
    (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
    (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx)
    (y : ℝ → EuclideanSpace ℝ ιy) (z : ℝ → EuclideanSpace ℝ ιz)
    (xhat : ℝ → EuclideanSpace ℝ ιx) :
    IsObserverTrajectory φ ψ y z xhat =
      ((∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (φ (z t) (y t)) (Set.Ici 0) t) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), xhat t = ψ (z t) (y t)) := rfl

/-- Characterization of `IsObserverTrajectory`. -/
@[simp, grind =]
theorem isObserverTrajectory_iff
    {φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz}
    {ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx}
    {y : ℝ → EuclideanSpace ℝ ιy} {z : ℝ → EuclideanSpace ℝ ιz}
    {xhat : ℝ → EuclideanSpace ℝ ιx} :
    IsObserverTrajectory φ ψ y z xhat ↔
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (φ (z t) (y t)) (Set.Ici 0) t) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), xhat t = ψ (z t) (y t) := Iff.rfl

private lemma isObserverTrajectory_congr_output
    {φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz}
    {ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ ιy} {z : ℝ → EuclideanSpace ℝ ιz}
    {xhat : ℝ → EuclideanSpace ℝ ιx} (hy : ∀ t ∈ Set.Ici (0 : ℝ), y₁ t = y₂ t)
    (hobs : IsObserverTrajectory φ ψ y₁ z xhat) : IsObserverTrajectory φ ψ y₂ z xhat :=
  ⟨fun t ht ↦ by rw [← hy t ht]; exact hobs.1 t ht,
   fun t ht ↦ by rw [← hy t ht]; exact hobs.2 t ht⟩

end ObsTraj

section ObsAsymp

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf] [Fintype ιz]

/-- `(φ, ψ)` is an asymptotic observer for `(A, G, H, C, f, X)` on `[0, ∞)`. -/
def IsAsymptoticObserver (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx))
    (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
    (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx) : Prop :=
  (∀ x, IsPlantTrajectory A G H f X x →
    ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
  ∀ x z xhat, IsPlantTrajectory A G H f X x →
    IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
    Tendsto (fun t ↦ ‖x t - xhat t‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsAsymptoticObserver`. -/
theorem isAsymptoticObserver_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx))
    (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
    (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx) :
    IsAsymptoticObserver A G H C f X φ ψ =
      ((∀ x, IsPlantTrajectory A G H f X x →
        ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
      ∀ x z xhat, IsPlantTrajectory A G H f X x →
        IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
        Tendsto (fun t ↦ ‖x t - xhat t‖) atTop (𝓝 0)) := rfl

/-- Characterization of `IsAsymptoticObserver`. -/
@[simp, grind =]
theorem isAsymptoticObserver_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)}
    {φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz}
    {ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx} :
    IsAsymptoticObserver A G H C f X φ ψ ↔
      (∀ x, IsPlantTrajectory A G H f X x →
        ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
      ∀ x z xhat, IsPlantTrajectory A G H f X x →
        IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
        Tendsto (fun t ↦ ‖x t - xhat t‖) atTop (𝓝 0) := Iff.rfl

/-- `(φ, ψ)` is a tunable observer for `(A, G, H, C, f, X)`. -/
def IsTunableObserver (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx))
    (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
    (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx) : Prop :=
  (∀ x, IsPlantTrajectory A G H f X x →
    ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
  ∀ x z xhat, IsPlantTrajectory A G H f X x →
    IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε

/-- Definitional unfolding of `IsTunableObserver`. -/
theorem isTunableObserver_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx))
    (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
    (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx) :
    IsTunableObserver A G H C f X φ ψ =
      ((∀ x, IsPlantTrajectory A G H f X x →
        ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
      ∀ x z xhat, IsPlantTrajectory A G H f X x →
        IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε) := rfl

/-- Characterization of `IsTunableObserver`. -/
@[simp, grind =]
theorem isTunableObserver_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ}
    {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)}
    {φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz}
    {ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx} :
    IsTunableObserver A G H C f X φ ψ ↔
      (∀ x, IsPlantTrajectory A G H f X x →
        ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
      ∀ x z xhat, IsPlantTrajectory A G H f X x →
        IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε := Iff.rfl

/-- Necessity of trajectory detectability for the existence of an asymptotic observer. -/
theorem isTrajectoryDetectable_of_exists_asymptoticObserver {A : Matrix ιx ιx ℝ}
    {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    (hex : ∃ (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
      (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx),
      IsAsymptoticObserver A G H C f X φ ψ) : IsTrajectoryDetectable A G H C f X := by
  obtain ⟨φ, ψ, hex_obs, hconv⟩ := hex
  intro x₁ x₂ hx₁ hx₂ hy
  obtain ⟨z, xhat, hz₁⟩ := hex_obs x₁ hx₁
  have hz₂ : IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x₂ t)) z xhat :=
    isObserverTrajectory_congr_output hy hz₁
  have h1 : Tendsto (fun t ↦ ‖x₁ t - xhat t‖) atTop (𝓝 0) := hconv x₁ z xhat hx₁ hz₁
  have h2 : Tendsto (fun t ↦ ‖x₂ t - xhat t‖) atTop (𝓝 0) := hconv x₂ z xhat hx₂ hz₂
  refine squeeze_zero (g := fun t ↦ ‖x₁ t - xhat t‖ + ‖x₂ t - xhat t‖)
    (fun t ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · calc ‖x₁ t - x₂ t‖ = ‖(x₁ t - xhat t) - (x₂ t - xhat t)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x₁ t - xhat t‖ + ‖x₂ t - xhat t‖ := norm_sub_le _ _
  · simpa only [add_zero] using h1.add h2

/-- Every asymptotic observer is a tunable observer. -/
theorem isTunableObserver_of_isAsymptoticObserver {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)}
    {φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz}
    {ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx}
    (hobs : IsAsymptoticObserver A G H C f X φ ψ) :
    IsTunableObserver A G H C f X φ ψ := by
  refine ⟨hobs.1, fun x z xhat hx hz ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hobs.2 x z xhat hx hz)) ε hε
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have hdist := hN t ((le_max_left N 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
  exact hdist.le

end ObsAsymp

section PrescribedTunable

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]

/-- Prescribed-time tunable observer property for `(A, G, H, C, f, X)`: for every horizon
`T > 0` and tolerance `ε > 0`, there exist a finite-dimensional observer state index `ιz` and
maps `(φ, ψ)` realizing an observer whose error is at most `ε` for all `t ≥ T`. -/
def HasPrescribedTimeTunableObserver (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ (ιz : Type) (_ : Fintype ιz)
      (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
      (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx),
      (∀ x, IsPlantTrajectory A G H f X x →
        ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
      ∀ x z xhat, IsPlantTrajectory A G H f X x →
        IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
        ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε

/-- Definitional unfolding of `HasPrescribedTimeTunableObserver`. -/
theorem hasPrescribedTimeTunableObserver_def (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ)
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) :
    HasPrescribedTimeTunableObserver A G H C f X = (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
      ∃ (ιz : Type) (_ : Fintype ιz)
        (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
        (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx),
        (∀ x, IsPlantTrajectory A G H f X x →
          ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
        ∀ x z xhat, IsPlantTrajectory A G H f X x →
          IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
          ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε) := rfl

/-- Characterization of `HasPrescribedTimeTunableObserver`. -/
@[simp, grind =]
theorem hasPrescribedTimeTunableObserver_iff {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ}
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} :
    HasPrescribedTimeTunableObserver A G H C f X ↔ ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
      ∃ (ιz : Type) (_ : Fintype ιz)
        (φ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιz)
        (ψ : EuclideanSpace ℝ ιz → EuclideanSpace ℝ ιy → EuclideanSpace ℝ ιx),
        (∀ x, IsPlantTrajectory A G H f X x →
          ∃ z xhat, IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat) ∧
        ∀ x z xhat, IsPlantTrajectory A G H f X x →
          IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
          ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε := Iff.rfl

/-- Prescribed-time tunability implies global observability. -/
theorem isGloballyObservable_of_hasPrescribedTimeTunableObserver
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    (htun : HasPrescribedTimeTunableObserver A G H C f X) :
    IsGloballyObservable A G H C f X := by
  intro x₁ x₂ hx₁ hx₂ hy
  have hpos : ∀ T : ℝ, 0 < T → x₁ T = x₂ T := by
    intro T hT
    by_contra hne
    have hdpos : 0 < ‖x₁ T - x₂ T‖ := norm_sub_pos_iff.mpr hne
    obtain ⟨ιz, _, φ, ψ, hex, hbd⟩ := htun T hT (‖x₁ T - x₂ T‖ / 3) (by positivity)
    obtain ⟨z, xhat, hz₁⟩ := hex x₁ hx₁
    have hz₂ : IsObserverTrajectory φ ψ (fun t ↦ C.toEuclideanLin (x₂ t)) z xhat :=
      isObserverTrajectory_congr_output hy hz₁
    have h1 : ‖x₁ T - xhat T‖ ≤ ‖x₁ T - x₂ T‖ / 3 := hbd x₁ z xhat hx₁ hz₁ T le_rfl
    have h2 : ‖x₂ T - xhat T‖ ≤ ‖x₁ T - x₂ T‖ / 3 := hbd x₂ z xhat hx₂ hz₂ T le_rfl
    have htri : ‖x₁ T - x₂ T‖ ≤ ‖x₁ T - xhat T‖ + ‖x₂ T - xhat T‖ := by
      calc ‖x₁ T - x₂ T‖ = ‖(x₁ T - xhat T) - (x₂ T - xhat T)‖ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x₁ T - xhat T‖ + ‖x₂ T - xhat T‖ := norm_sub_le _ _
    linarith
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by positivity
  have hseq_tend : Tendsto seq atTop (𝓝[Set.Ici (0 : ℝ)] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (hseq_pos n).le)
  have ht1 : Tendsto (fun n ↦ x₁ (seq n)) atTop (𝓝 (x₁ 0)) :=
    (hx₁.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hseq_tend
  have ht2 : Tendsto (fun n ↦ x₂ (seq n)) atTop (𝓝 (x₂ 0)) :=
    (hx₂.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hseq_tend
  have heq : (fun n ↦ x₁ (seq n)) = fun n ↦ x₂ (seq n) :=
    funext fun n ↦ hpos (seq n) (hseq_pos n)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

end PrescribedTunable

/-- Non-vacuity witness showing `HasPrescribedTimeTunableObserver` holds on a nonlinear
full-output system. -/
theorem hasPrescribedTimeTunableObserver_fullOutput_nonvacuity :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := ODE.boxCube (Fin 1) (-1) 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let G : Matrix (Fin 1) (Fin 1) ℝ := -1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ !₂[(z 0) ^ 3]
    HasPrescribedTimeTunableObserver A G H C f X ∧ IsGloballyObservable A G H C f X := by
  intro X A G H C f
  have htun : HasPrescribedTimeTunableObserver A G H C f X := by
    intro T hT ε hε
    refine ⟨Fin 1, inferInstance, fun _ _ ↦ 0, fun _ y ↦ y, fun x _ ↦ ?_,
      fun x z xhat _ hz t ht ↦ ?_⟩
    · refine ⟨fun _ ↦ 0, fun t ↦ C.toEuclideanLin (x t),
        fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0, fun _ _ ↦ rfl⟩
    · have ht0 : t ∈ Set.Ici (0 : ℝ) := hT.le.trans ht
      have hxhat : xhat t = x t := by
        simpa [C, Matrix.toEuclideanLin, Matrix.toLpLin_one] using hz.2 t ht0
      rw [hxhat, sub_self, norm_zero]
      exact hε.le
  exact ⟨htun, isGloballyObservable_of_hasPrescribedTimeTunableObserver htun⟩

end IdentifiabilityObservability

/-! ### 3. Complex PBH Detectability, Lyapunov Dissipation, and Assignability -/

section DetectabilityAndLyapunov

variable {ιx ιy : Type*}

/-- Complex Popov–Belevitch–Hautus detectability of a real matrix pair `(A, C)`. -/
def IsHurwitzDetectable [Fintype ιx] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ) : Prop :=
  ∀ (lam : ℂ) (v : ιx → ℂ), v ≠ 0 →
    (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → lam.re < 0

/-- Definitional unfolding of `IsHurwitzDetectable`. -/
theorem isHurwitzDetectable_def [Fintype ιx] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ) :
    IsHurwitzDetectable A C = (∀ (lam : ℂ) (v : ιx → ℂ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 →
      lam.re < 0) := rfl

/-- Characterization of `IsHurwitzDetectable`. -/
@[simp, grind =]
theorem isHurwitzDetectable_iff [Fintype ιx] {A : Matrix ιx ιx ℝ} {C : Matrix ιy ιx ℝ} :
    IsHurwitzDetectable A C ↔ ∀ (lam : ℂ) (v : ιx → ℂ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 →
      lam.re < 0 := Iff.rfl

/-- Kalman observability implies complex PBH detectability. -/
theorem isHurwitzDetectable_of_isObservable [Fintype ιx] [DecidableEq ιx] [Finite ιy]
    {A : Matrix ιx ιx ℝ} {C : Matrix ιy ιx ℝ} (hobs : Matrix.IsObservable A C) :
    IsHurwitzDetectable A C := fun lam v hv hAv hCv ↦
  False.elim (Matrix.isObservable_real_iff_pbh.mp hobs lam v hv hAv hCv)

/-- Hurwitz stability implies complex PBH detectability for any output matrix `C`. -/
theorem isHurwitzDetectable_of_isHurwitzStable [Fintype ιx] [DecidableEq ιx] {A : Matrix ιx ιx ℝ}
    (C : Matrix ιy ιx ℝ) (hA : Matrix.IsHurwitzStable A) :
    IsHurwitzDetectable A C := fun lam v hv hAv _ ↦
  (Matrix.isHurwitzStable_iff_forall_eigenvector A).1 hA lam v hv hAv

private lemma norm_exp_neg_decay_Ici {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (-u t) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), u t = Real.exp (-t) • u 0 := by
  let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp t • u t
  have hw : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w 0 (Set.Ici 0) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt Real.exp (Real.exp t) (Set.Ici 0) t :=
      (Real.hasDerivAt_exp t).hasDerivWithinAt
    refine (hexp.smul (hu t ht)).congr_deriv ?_
    simp [smul_neg]
  intro t ht
  have hbd := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ hw s hs)
    (fun _ _ ↦ by norm_num : ∀ s ∈ Set.Ici (0 : ℝ), ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ≤ 0)
    (Set.mem_Ici.mpr le_rfl) ht
  have hw_eq : w t = w 0 := by
    rw [sub_zero, zero_mul, norm_le_zero_iff] at hbd
    exact sub_eq_zero.mp hbd
  have hstep : Real.exp t • u t = u 0 := by simpa [w] using hw_eq
  calc u t = Real.exp (-t) • (Real.exp t • u t) := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • u 0 := by rw [hstep]

/-- Counterexample showing that under the quantifier order `∀ ε > 0, ∃ T > 0` (even when `T` is
uniform over trajectories), existence of an asymptotic and tunable observer does not imply
global or local observability. -/
theorem erratum_tunable_observer_not_observable_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := ODE.boxCube (Fin 1) (-1) 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let H : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let φ₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z _ ↦ -z
    let ψ₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z _ ↦ z
    let φ₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    let ψ₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    Matrix.IsHurwitzStable A ∧ IsHurwitzDetectable A C ∧
      IsTrajectoryDetectable A G H C f X ∧
      IsAsymptoticObserver A G H C f X φ₁ ψ₁ ∧ IsTunableObserver A G H C f X φ₁ ψ₁ ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ x z xhat, IsPlantTrajectory A G H f X x →
          IsObserverTrajectory φ₀ ψ₀ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
          ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε) ∧
      ¬ IsGloballyObservable A G H C f X ∧ ¬ IsLocallyObservable A G H C f X := by
  intro X A G H C f φ₁ ψ₁ φ₀ ψ₀
  have hplant_deriv : ∀ {x : ℝ → EuclideanSpace ℝ (Fin 1)},
      IsPlantTrajectory A G H f X x →
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (-x t) (Set.Ici 0) t := by
    intro x hx t ht
    refine (hx.2 t ht).congr_deriv ?_
    ext i
    simp [plantRhs_apply, A, G, f, Matrix.toEuclideanLin]
  have hA_hur : Matrix.IsHurwitzStable A := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro lam w hw hAw
    have h0 := congrFun hAw 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
      Matrix.neg_apply, Matrix.one_apply_eq, Complex.coe_algebraMap, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul, Pi.smul_apply, smul_eq_mul] at h0
    have hw0 : w 0 ≠ 0 := fun h ↦ hw (by ext i; fin_cases i; exact h)
    have hlam : lam = -1 := by
      have hfac : (lam + 1) * w 0 = 0 := by linear_combination -h0
      have := (mul_eq_zero.mp hfac).resolve_right hw0
      linear_combination this
    simp [hlam]
  have hAC_det : IsHurwitzDetectable A C := isHurwitzDetectable_of_isHurwitzStable C hA_hur
  have hasymp₁ : IsAsymptoticObserver A G H C f X φ₁ ψ₁ := by
    refine ⟨fun x _ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩, fun x z xhat hx hz ↦ ?_⟩
    · intro t _
      simpa [φ₁] using hasDerivWithinAt_const t (Set.Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
    · intro _ _; rfl
    · have hdiff : ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ x s - z s) (-(x t - z t)) (Set.Ici 0) t := fun t ht ↦ by
        refine ((hplant_deriv hx t ht).sub (hz.1 t ht)).congr_deriv ?_
        simp [φ₁]; abel
      have hsol := norm_exp_neg_decay_Ici hdiff
      have htend : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖x 0 - z 0‖) atTop (𝓝 0) := by
        simpa using
          ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖x 0 - z 0‖)
      refine squeeze_zero_norm' ?_ htend
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hxhat : xhat t = z t := hz.2 t ht
      rw [hxhat, hsol t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_of_eq (Real.norm_of_nonneg (by positivity))
  have htun₁ : IsTunableObserver A G H C f X φ₁ ψ₁ :=
    isTunableObserver_of_isAsymptoticObserver hasymp₁
  have hdet : IsTrajectoryDetectable A G H C f X :=
    isTrajectoryDetectable_of_exists_asymptoticObserver ⟨φ₁, ψ₁, hasymp₁⟩
  have hunif₀ : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ x z xhat, IsPlantTrajectory A G H f X x →
        IsObserverTrajectory φ₀ ψ₀ (fun t ↦ C.toEuclideanLin (x t)) z xhat →
        ∀ t : ℝ, T ≤ t → ‖x t - xhat t‖ ≤ ε := by
    intro ε hε
    refine ⟨max 1 (-Real.log ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun x z xhat hx hz t ht ↦ ?_⟩
    have ht0 : t ∈ Set.Ici (0 : ℝ) :=
      (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht).le
    have hxhat : xhat t = 0 := hz.2 t ht0
    have hsol := norm_exp_neg_decay_Ici (hplant_deriv hx) t ht0
    have hx0_mem : x 0 ∈ X := hx.1 0 (Set.mem_Ici.mpr le_rfl)
    have hx0_norm : ‖x 0‖ ≤ 1 := by
      have hbd := hx0_mem 0
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one]
      simpa only [one_pow] using sq_le_sq' hbd.1 hbd.2
    have hexp_le : Real.exp (-t) ≤ ε := by
      have hlog : -Real.log ε ≤ t := (le_max_right _ _).trans ht
      have hneg : -t ≤ Real.log ε := by linarith
      calc Real.exp (-t) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hneg
        _ = ε := Real.exp_log hε
    rw [hxhat, sub_zero, hsol, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-t) * ‖x 0‖ ≤ Real.exp (-t) * 1 :=
          mul_le_mul_of_nonneg_left hx0_norm (Real.exp_pos _).le
      _ = Real.exp (-t) := mul_one _
      _ ≤ ε := hexp_le
  have hex_sol : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      IsPlantTrajectory A G H f X (fun t ↦ !₂[r * Real.exp (-t)]) := by
    intro r hr0 hr1
    refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · intro i
      fin_cases i
      change -1 ≤ r * Real.exp (-t) ∧ r * Real.exp (-t) ≤ 1
      have hnonneg : 0 ≤ r * Real.exp (-t) := mul_nonneg hr0 (Real.exp_pos _).le
      have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      exact ⟨by linarith, (mul_le_of_le_one_right hr0 hexp1).trans hr1⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ (!₂[r * Real.exp (-s)] : EuclideanSpace ℝ (Fin 1)))
          (-(!₂[r * Real.exp (-t)] : EuclideanSpace ℝ (Fin 1))) t := by
        have hcomp : HasDerivAt (fun s : ℝ ↦ r * Real.exp (-s)) (-(r * Real.exp (-t))) t := by
          simpa [mul_neg, neg_mul] using ((hasDerivAt_id t).neg.exp.const_mul r)
        have heq : (fun s : ℝ ↦ (!₂[r * Real.exp (-s)] : EuclideanSpace ℝ (Fin 1))) =
            fun s ↦ (r * Real.exp (-s)) • (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by
          ext s i; fin_cases i; simp
        rw [heq]
        refine (hcomp.smul_const (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))).congr_deriv ?_
        ext i; fin_cases i; simp
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ext i; fin_cases i
      simp [plantRhs_apply, A, G, f, Matrix.toEuclideanLin]
  have hnot_glob : ¬ IsGloballyObservable A G H C f X := by
    intro hobs
    have hx1 := hex_sol 1 zero_le_one le_rfl
    have hx0 := hex_sol 0 le_rfl zero_le_one
    have h0 := hobs _ _ hx1 hx0 fun t _ ↦ by simp [C]
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    norm_num at hc0
  have hnot_loc : ¬ IsLocallyObservable A G H C f X := by
    intro hloc
    have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := fun i ↦ by fin_cases i; norm_num
    obtain ⟨U, hUopen, h0U, hU⟩ := hloc 0 h0X
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
    let r : ℝ := min 1 (δ / 2)
    have hr0 : 0 < r := lt_min zero_lt_one (by positivity)
    have hx1 := hex_sol r hr0.le (min_le_left _ _)
    have hx0 := hex_sol 0 le_rfl zero_le_one
    have hx1_mem : (!₂[r * Real.exp (-0)] : EuclideanSpace ℝ (Fin 1)) ∈ U := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hδ.le,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have hrd : r < δ := (min_le_right _ _).trans_lt (by linarith)
      simpa using sq_lt_sq' (by linarith) hrd
    have hx0_mem : (!₂[(0 : ℝ) * Real.exp (-0)] : EuclideanSpace ℝ (Fin 1)) ∈ U := by
      have hzero : (!₂[(0 : ℝ) * Real.exp (-0)] : EuclideanSpace ℝ (Fin 1)) = 0 := by
        ext i; simp
      rwa [hzero]
    have h0 := hU _ _ hx1 hx0 hx1_mem hx0_mem fun t _ ↦ by simp [C]
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    simp only [neg_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero] at hc0
    exact hr0.ne' (by simpa using hc0)
  exact ⟨hA_hur, hAC_det, hdet, hasymp₁, htun₁, hunif₀, hnot_glob, hnot_loc⟩

private lemma isUnit_one_sub_mul_of_isUnit [Fintype ιx] [DecidableEq ιx] [Fintype ιy]
    [DecidableEq ιy] {L : Matrix ιx ιy ℝ} {C : Matrix ιy ιx ℝ} (h : IsUnit (1 - L * C)) :
    IsUnit (1 - C * L) := by
  rcases h with ⟨u, hu⟩
  let U : Matrix ιx ιx ℝ := ↑(u⁻¹)
  have h1 : (1 - L * C) * U = 1 := by
    calc (1 - L * C) * U = (u : Matrix ιx ιx ℝ) * ↑(u⁻¹) := by rw [← hu]
      _ = 1 := u.mul_inv
  have h2 : U * (1 - L * C) = 1 := by
    calc U * (1 - L * C) = (↑(u⁻¹) : Matrix ιx ιx ℝ) * (u : Matrix ιx ιx ℝ) := by rw [← hu]
      _ = 1 := u.inv_mul
  have hLCU : L * C * U = U - 1 := by
    have hsub : U - L * C * U = 1 := by
      simpa [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using h1
    exact eq_sub_of_add_eq (by rw [← hsub]; abel)
  have hULC : U * L * C = U - 1 := by
    have hsub : U - U * L * C = 1 := by
      simpa [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using h2
    exact eq_sub_of_add_eq (by rw [← hsub]; abel)
  have hsubU : C * (U - 1) * L = C * U * L - C * L := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  refine ⟨⟨1 - C * L, 1 + C * U * L, ?_, ?_⟩, rfl⟩
  · calc (1 - C * L) * (1 + C * U * L)
        = 1 + C * U * L - C * L - C * (L * C * U) * L := by
          simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 + C * U * L - C * L - C * (U - 1) * L := by rw [hLCU]
      _ = 1 := by rw [hsubU]; abel
  · calc (1 + C * U * L) * (1 - C * L)
        = 1 - C * L + C * U * L - C * (U * L * C) * L := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 - C * L + C * U * L - C * (U - 1) * L := by rw [hULC]
      _ = 1 := by rw [hsubU]; abel

/-- Sylvester/Woodbury invertibility equivalence `IsUnit (1 - L * C) ↔ IsUnit (1 - C * L)`. -/
theorem isUnit_one_sub_mul_iff [Fintype ιx] [DecidableEq ιx] [Fintype ιy] [DecidableEq ιy]
    (L : Matrix ιx ιy ℝ) (C : Matrix ιy ιx ℝ) :
    IsUnit (1 - L * C) ↔ IsUnit (1 - C * L) :=
  ⟨isUnit_one_sub_mul_of_isUnit, isUnit_one_sub_mul_of_isUnit⟩

/-- Left-multiplying `A` by an invertible filter matrix `1 - L * C` preserves complex PBH
detectability of `(A, C)`. -/
theorem isHurwitzDetectable_one_sub_mul_of_isUnit [Fintype ιx] [DecidableEq ιx] [Fintype ιy]
    {A : Matrix ιx ιx ℝ} {C : Matrix ιy ιx ℝ} {L : Matrix ιx ιy ℝ}
    (hdet : IsHurwitzDetectable A C) (hunit : IsUnit (1 - L * C)) :
    IsHurwitzDetectable ((1 - L * C) * A) C := by
  intro lam v hv hNAv hCv
  let φ : Matrix ιx ιx ℝ →+* Matrix ιx ιx ℂ := (algebraMap ℝ ℂ).mapMatrix
  have hunitℂ : IsUnit ((1 - L * C).map (algebraMap ℝ ℂ)) := by
    simpa [φ, RingHom.mapMatrix_apply] using hunit.map φ
  have hN_mul_A : ((1 - L * C) * A).map (algebraMap ℝ ℂ) =
      (1 - L * C).map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  have hNv : (1 - L * C).map (algebraMap ℝ ℂ) *ᵥ v = v := by
    have hmap : (1 - L * C).map (algebraMap ℝ ℂ) =
        (1 : Matrix ιx ιx ℂ) - L.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ) := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, apply_ite]
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hCv,
      Matrix.mulVec_zero, sub_zero]
  have hAv_eq : (1 - L * C).map (algebraMap ℝ ℂ) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) =
      (1 - L * C).map (algebraMap ℝ ℂ) *ᵥ (lam • v) := by
    rw [Matrix.mulVec_mulVec, ← hN_mul_A, hNAv, Matrix.mulVec_smul, hNv]
  exact hdet lam v hv ((Matrix.mulVec_injective_iff_isUnit.mpr hunitℂ) hAv_eq) hCv

private lemma real_imag_eigen_split_loc [Fintype ιx] {M : Matrix ιx ιx ℝ} {z : ℂ} {w : ιx → ℂ}
    (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · have hre := congrArg Complex.re (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] at hre ⊢
    exact hre
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

private lemma dotProduct_mulVec_symm_real [Fintype ιx] {P : Matrix ιx ιx ℝ} (hP : P.IsHermitian)
    (u v : ιx → ℝ) : u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := by
  have hPT : Pᵀ = P := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP i) j
  calc u ⬝ᵥ P *ᵥ v = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [hPT]
    _ = v ⬝ᵥ P *ᵥ u := dotProduct_comm _ _

private lemma quad_pos_of_posDef_pair [Fintype ιx] {P : Matrix ιx ιx ℝ} (hP : P.PosDef)
    {u v : ιx → ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < u ⬝ᵥ P *ᵥ u + v ⬝ᵥ P *ᵥ v := by
  have hu0 : 0 ≤ u ⬝ᵥ P *ᵥ u := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg u
  have hv0 : 0 ≤ v ⬝ᵥ P *ᵥ v := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hu) hv0
  · exact add_pos_of_nonneg_of_pos hu0 (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hv)

/-- Lyapunov dissipation implies Hurwitz stability. -/
theorem isHurwitzStable_of_lyapunov_dissipation [Fintype ιx] [DecidableEq ιx] {M P : Matrix ιx ιx ℝ}
    (hP : P.PosDef) (hM : (-(Mᵀ * P + P * M)).PosDef) :
    Matrix.IsHurwitzStable M := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam w hw hMw
  set u : ιx → ℝ := fun i ↦ (w i).re
  set v : ιx → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hsplit := real_imag_eigen_split_loc hMw
  have hcross : u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := dotProduct_mulVec_symm_real hP.isHermitian u v
  have hrate :
      u ⬝ᵥ P *ᵥ (M *ᵥ u) + v ⬝ᵥ P *ᵥ (M *ᵥ v) = lam.re * (u ⬝ᵥ P *ᵥ u + v ⬝ᵥ P *ᵥ v) := by
    rw [hsplit.1, hsplit.2, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcross]
    ring
  have hdiss_eq : ∀ x : ιx → ℝ,
      x ⬝ᵥ (-(Mᵀ * P + P * M)) *ᵥ x = -(2 * (x ⬝ᵥ P *ᵥ (M *ᵥ x))) := by
    intro x
    have hT : x ⬝ᵥ (Mᵀ * P) *ᵥ x = x ⬝ᵥ P *ᵥ (M *ᵥ x) := by
      calc x ⬝ᵥ (Mᵀ * P) *ᵥ x = (x ᵥ* Mᵀ) ⬝ᵥ P *ᵥ x := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = (M *ᵥ x) ⬝ᵥ P *ᵥ x := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = x ⬝ᵥ P *ᵥ (M *ᵥ x) := dotProduct_mulVec_symm_real hP.isHermitian (M *ᵥ x) x
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add, hT,
      Matrix.mulVec_mulVec]
    ring
  have hE_pos := quad_pos_of_posDef_pair hP huv_ne
  have hQ_pos := quad_pos_of_posDef_pair hM huv_ne
  rw [hdiss_eq u, hdiss_eq v] at hQ_pos
  nlinarith

/-- Singular-filter counterexample: when `1 - L * C` is singular, observability and detectability
of `(A, C)` do not imply that `(1 - L * C) * A - J * C` can be made Hurwitz for any gain `J`. -/
theorem erratum_assignability_singular_filter_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    Matrix.IsObservable A C ∧ IsHurwitzDetectable A C ∧ ¬ IsUnit (1 - L * C) ∧
      ∀ J : Matrix (Fin 2) (Fin 1) ℝ, ¬ Matrix.IsHurwitzStable ((1 - L * C) * A - J * C) := by
  intro A C L
  have hobs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_fin]
    intro v hv
    have h0 := congrFun (hv ⟨0, by decide⟩) 0
    have h1 := congrFun (hv ⟨1, by decide⟩) 0
    simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      Pi.zero_apply, A, C] at h0
    simp only [pow_one, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      zero_add, Pi.zero_apply, A, C] at h1
    ext i; fin_cases i <;> assumption
  have hdet : IsHurwitzDetectable A C := isHurwitzDetectable_of_isObservable hobs
  have hnotunit : ¬ IsUnit (1 - L * C) := by
    intro hunit
    have hdet_unit : IsUnit (1 - L * C).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hdet_zero : (1 - L * C).det = 0 := by simp [Matrix.det_fin_two, L, C]
    rw [hdet_zero] at hdet_unit
    exact not_isUnit_zero hdet_unit
  have hNA_zero : (1 - L * C) * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A, C, L]
  have hnoJ : ∀ J : Matrix (Fin 2) (Fin 1) ℝ,
      ¬ Matrix.IsHurwitzStable ((1 - L * C) * A - J * C) := by
    intro J hH
    let v : Fin 2 → ℂ := ![0, 1]
    have hv : v ≠ 0 := fun h0 ↦ by have hv1 := congrFun h0 1; simp [v] at hv1
    have hCv : (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
      ext i; fin_cases i; simp [C, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hMv : (((1 - L * C) * A - J * C).map (algebraMap ℝ ℂ)) *ᵥ v = (0 : ℂ) • v := by
      rw [hNA_zero, zero_sub, zero_smul]
      have hmap : (-J * C).map (algebraMap ℝ ℂ) =
          -(J.map (algebraMap ℝ ℂ)) * C.map (algebraMap ℝ ℂ) := by
        ext i j; simp [Matrix.mul_apply]
      rw [show -(J * C) = (-J) * C by rw [Matrix.neg_mul], hmap, ← Matrix.mulVec_mulVec, hCv,
        Matrix.mulVec_zero]
    have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).1 hH 0 v hv hMv
    simp at hre
  exact ⟨hobs, hdet, hnotunit, hnoJ⟩

/-- Real-eigenvector detectability counterexample: checking the PBH test only on real vectors
`v : Fin 2 → ℝ` holds vacuously for `[[0, 1], [-1, 0]]` with `C = 0`, yet the pair fails complex
PBH detectability and cannot be stabilized by any output injection `J * C`. -/
theorem erratum_real_eigenvector_detectability_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := 0
    (∀ (lam : ℂ) (v : Fin 2 → ℝ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ (fun i ↦ (v i : ℂ)) = lam • (fun i ↦ (v i : ℂ)) →
      (C.map (algebraMap ℝ ℂ)) *ᵥ (fun i ↦ (v i : ℂ)) = 0 → lam.re < 0) ∧
      ¬ IsHurwitzDetectable A C ∧
      ∀ J : Matrix (Fin 2) (Fin 1) ℝ, ¬ Matrix.IsHurwitzStable (A - J * C) := by
  intro A C
  have hreal : ∀ (lam : ℂ) (v : Fin 2 → ℝ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ (fun i ↦ (v i : ℂ)) = lam • (fun i ↦ (v i : ℂ)) →
      (C.map (algebraMap ℝ ℂ)) *ᵥ (fun i ↦ (v i : ℂ)) = 0 → lam.re < 0 := by
    intro lam v hv hAv _
    have h0 : (v 1 : ℂ) = lam * (v 0 : ℂ) := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 0
    have h1 : -(v 0 : ℂ) = lam * (v 1 : ℂ) := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 1
    have him0 : 0 = lam.re * 0 + lam.im * v 0 := by simpa using congrArg Complex.im h0
    have him1 : 0 = lam.re * 0 + lam.im * v 1 := by simpa using congrArg Complex.im h1
    by_cases hlim : lam.im = 0
    · have hre0 : v 1 = lam.re * v 0 := by simpa [hlim] using congrArg Complex.re h0
      have hre1 : -v 0 = lam.re * v 1 := by simpa [hlim] using congrArg Complex.re h1
      have hsq : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        calc v 0 ^ 2 + v 1 ^ 2 = -(v 0 * (-v 0)) + v 1 * v 1 := by ring
          _ = -(v 0 * (lam.re * v 1)) + (lam.re * v 0) * v 1 := by rw [← hre1, ← hre0]
          _ = 0 := by ring
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact False.elim (hv (by ext i; fin_cases i <;> assumption))
    · rw [mul_zero, zero_add] at him0 him1
      have hv0 : v 0 = 0 := (mul_eq_zero.1 him0.symm).resolve_left hlim
      have hv1 : v 1 = 0 := (mul_eq_zero.1 him1.symm).resolve_left hlim
      exact False.elim (hv (by ext i; fin_cases i <;> assumption))
  let w : Fin 2 → ℂ := ![1, Complex.I]
  have hw : w ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [w] at h00
  have hAw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = Complex.I • w := by
    ext i; fin_cases i <;> simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hCw : (C.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by ext i; simp [C]
  have hnotdet : ¬ IsHurwitzDetectable A C := fun hdet ↦ by
    have hre := hdet Complex.I w hw hAw hCw; simp at hre
  have hnoJ : ∀ J : Matrix (Fin 2) (Fin 1) ℝ, ¬ Matrix.IsHurwitzStable (A - J * C) := by
    intro J hH
    have hsub : A - J * C = A := by simp [C]
    rw [hsub, Matrix.isHurwitzStable_iff_forall_eigenvector] at hH
    have hre := hH Complex.I w hw hAw
    simp at hre
  exact ⟨hreal, hnotdet, hnoJ⟩

end DetectabilityAndLyapunov

end Papers.arxiv_2207_11977
