module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.Billiard.AngularTwist
public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_12743.FourPeriodicCurve

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The Reversed Curve, Phase-Space Region B, and Concrete Witnesses

This module formalizes the time-reversed invariant curve $\bar{\alpha}$ of rotation number
$3/4$, the closed $T$-invariant connected domain $\mathcal{B}$ between $\alpha$ and
$\bar{\alpha}$, the period-strip change-of-variables formula to $(\psi, \delta)$ coordinates,
and concrete circle and ellipse witnesses for `FourPeriodicInvariantCurve` from Misha Bialy's
paper *Effective rigidity away from the boundary for centrally-symmetric billiards*
(`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.reversedGraph`,
  `reversedGraph_invariant_and_four_periodic`, `reversedGraph_lt_pα`:
  the time-reversed invariant curve $\bar{\alpha} = \{-p_\alpha(\varphi + \pi)\}$ of rotation
  number $3/4$.
- `Papers.arxiv_2209_12743.betweenRegionAngular`,
  `Papers.arxiv_2209_12743.betweenRegion`,
  `Papers.arxiv_2209_12743.betweenRegion_eq_image_angular`,
  `Papers.arxiv_2209_12743.measurableSet_betweenRegion`,
  `Papers.arxiv_2209_12743.isConnected_betweenRegion`,
  `Papers.arxiv_2209_12743.betweenRegion_invariant`,
  `Papers.arxiv_2209_12743.integral_strip_betweenRegion_eq_angular`:
  the closed $T$-invariant connected region $\mathcal{B}$ between $\alpha$ and $\bar{\alpha}$,
  its exact angular characterization, and its period-strip integral bridge.
- `Papers.arxiv_2209_12743.circleFourPeriodicCurve`,
  `Papers.arxiv_2209_12743.ellipseFourPeriodicCurve`: concrete circle and ellipse
  witnesses inhabiting `FourPeriodicInvariantCurve`.

## Source correspondence

- Reversed curve $\bar{\alpha}$ and region $\mathcal{B}$ (Introduction and Section 4):
  `reversedGraph`, `betweenRegion`, `betweenRegion_eq_image_angular`,
  `isConnected_betweenRegion`, `betweenRegion_invariant`,
  `integral_strip_betweenRegion_eq_angular`.
- Concrete witnesses: `circleFourPeriodicCurve`, `ellipseFourPeriodicCurve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_12743

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Real

/-! ### Part 1: Reversed Curve `ᾱ` -/

namespace FourPeriodicInvariantCurve

/-- The time-reversed invariant graph `p_{ᾱ}(φ) = -p_α(φ + π)` of rotation number `3 / 4`. -/
noncomputable def reversedGraph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : ℝ :=
  -α.pα (φ + Real.pi)

/-- Definitional unfolding of `FourPeriodicInvariantCurve.reversedGraph`. -/
theorem reversedGraph_def {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : α.reversedGraph = fun φ ↦ -α.pα (φ + Real.pi) := rfl

/-- Evaluation formula for `FourPeriodicInvariantCurve.reversedGraph`. -/
@[simp, grind =]
theorem reversedGraph_apply {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : α.reversedGraph φ = -α.pα (φ + Real.pi) := rfl

/-- `α.reversedGraph` is continuous. -/
theorem continuous_reversedGraph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Continuous α.reversedGraph :=
  (α.continuous_pα.comp (continuous_id.add continuous_const)).neg

/-- `α.reversedGraph` is `2π`-periodic. -/
theorem periodic_reversedGraph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Function.Periodic α.reversedGraph (2 * Real.pi) := by
  intro φ; simp only [reversedGraph_apply]
  rw [show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring, α.periodic_pα]

/-- Every point `(α.reversedGraph φ, φ)` belongs to `Dynamics.billiardPhaseSpace γ.h`. -/
theorem reversedGraph_mem_phaseSpace {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) :
    (α.reversedGraph φ, φ) ∈ Dynamics.billiardPhaseSpace γ.h := by
  have hmem := α.mem_phaseSpace (φ + Real.pi)
  rw [Dynamics.mem_billiardPhaseSpace_iff] at hmem ⊢
  change -γ.h (φ + Real.pi) < -α.pα (φ + Real.pi) ∧ -α.pα (φ + Real.pi) < γ.h φ
  change -γ.h (φ + Real.pi + Real.pi) < α.pα (φ + Real.pi) ∧
    α.pα (φ + Real.pi) < γ.h (φ + Real.pi) at hmem
  rw [show φ + Real.pi + Real.pi = φ + 2 * Real.pi by ring, γ.periodic_h] at hmem
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- The time-reversed graph point `(α.reversedGraph φ, φ)` equals
`Dynamics.billiardTimeReversal (α.pα (φ + π), φ + π)` modulo `2π` in `φ`. -/
theorem reversedGraph_eq_timeReversal {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) :
    (α.reversedGraph φ, φ + 2 * Real.pi) =
      Dynamics.billiardTimeReversal (α.pα (φ + Real.pi), φ + Real.pi) := by
  ext <;> [simp [reversedGraph_apply, Dynamics.billiardTimeReversal_apply];
    (simp [Dynamics.billiardTimeReversal_apply]; ring)]

/-- On `(ψ, π - α.angleProfile ψ)`, `angularToSymplectic γ.h` maps onto the reversed graph `ᾱ`. -/
theorem angularToSymplectic_pi_sub_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) :
    Dynamics.angularToSymplectic γ.h (ψ, Real.pi - α.angleProfile ψ) =
      (α.reversedGraph (ψ - Real.pi + α.angleProfile ψ), ψ - Real.pi + α.angleProfile ψ) := by
  have hp_α : Dynamics.bmMomentumPPrime (γ.h ψ) (deriv γ.h ψ) (α.angleProfile ψ) =
      α.pα (ψ + α.angleProfile ψ) := by
    have hf := congrArg Prod.fst (α.angularToNextSymplectic_angleProfile ψ)
    simp only [Dynamics.angularToNextSymplectic_apply] at hf
    rw [← α.add_angleProfile_eq] at hf
    exact hf
  have hp_rev : Dynamics.bmMomentumP (γ.h ψ) (deriv γ.h ψ) (Real.pi - α.angleProfile ψ) =
      -Dynamics.bmMomentumPPrime (γ.h ψ) (deriv γ.h ψ) (α.angleProfile ψ) := by
    simp only [Dynamics.bmMomentumP_apply, Dynamics.bmMomentumPPrime_apply,
      Real.cos_pi_sub, Real.sin_pi_sub]; ring
  ext
  · simp only [Dynamics.angularToSymplectic_apply, hp_rev, hp_α, reversedGraph_apply]
    rw [show ψ - Real.pi + α.angleProfile ψ + Real.pi = ψ + α.angleProfile ψ by ring]
  · simp only [Dynamics.angularToSymplectic_apply]; ring

private lemma billiardMapInv_sub_two_pi_mul_nat {γ : Geometry.SupportConvexCurve}
    (p θ : ℝ) (k : ℕ) :
    Dynamics.billiardMapInv γ.h (p, θ - k * (2 * Real.pi)) =
      ((Dynamics.billiardMapInv γ.h (p, θ)).1,
        (Dynamics.billiardMapInv γ.h (p, θ)).2 - k * (2 * Real.pi)) := by
  have h2 := Dynamics.billiardMapInv_add_two_pi (γ.contDiff_h.of_le one_le_two) γ.periodic_h
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : θ - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        θ - (k : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hs := h2 p (θ - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi))
    rw [hk, ih] at hs
    ext
    · exact (congrArg Prod.fst hs).symm
    · have hs2 := congrArg Prod.snd hs
      change (Dynamics.billiardMapInv γ.h (p, θ)).2 - (k : ℝ) * (2 * Real.pi) =
          (Dynamics.billiardMapInv γ.h (p, θ - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi))).2 +
            2 * Real.pi at hs2
      change (Dynamics.billiardMapInv γ.h (p, θ - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi))).2 =
          (Dynamics.billiardMapInv γ.h (p, θ)).2 - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
      push_cast at hs2 ⊢; linarith

private lemma iterate_four_billiardMap_add_two_pi_mul {γ : Geometry.SupportConvexCurve}
    (p θ : ℝ) (m : ℕ) :
    (Dynamics.billiardMap γ.h)^[4] (p, θ + m * (2 * Real.pi)) =
      (((Dynamics.billiardMap γ.h)^[4] (p, θ)).1,
        ((Dynamics.billiardMap γ.h)^[4] (p, θ)).2 + m * (2 * Real.pi)) := by
  have hstep : ∀ p₀ θ₀ : ℝ,
      (Dynamics.billiardMap γ.h)^[4] (p₀, θ₀ + 2 * Real.pi) =
        (((Dynamics.billiardMap γ.h)^[4] (p₀, θ₀)).1,
          ((Dynamics.billiardMap γ.h)^[4] (p₀, θ₀)).2 + 2 * Real.pi) := fun p₀ θ₀ ↦ by
    have hadd := Dynamics.billiardMap_add_two_pi (γ.contDiff_h.of_le one_le_two) γ.periodic_h
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hadd]
  induction m with
  | zero => simp
  | succ m ih =>
    have hk : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [hk, hstep, ih]
    ext
    · rfl
    · change ((Dynamics.billiardMap γ.h)^[4] (p, θ)).2 + (m : ℝ) * (2 * Real.pi) +
          2 * Real.pi =
        ((Dynamics.billiardMap γ.h)^[4] (p, θ)).2 + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)
      push_cast; ring

/-- The reversed graph `ᾱ` is invariant under `Dynamics.billiardMap γ.h` and its `4`th iterate
advances `φ` by `6π` (rotation number `3 / 4`). -/
theorem reversedGraph_invariant_and_four_periodic {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) :
    (Dynamics.billiardMap γ.h (α.reversedGraph φ, φ)).1 =
        α.reversedGraph (Dynamics.billiardMap γ.h (α.reversedGraph φ, φ)).2 ∧
      (Dynamics.billiardMap γ.h)^[4] (α.reversedGraph φ, φ) =
        (α.reversedGraph φ, φ + 6 * Real.pi) := by
  have h1 : ContDiff ℝ 1 γ.h := γ.contDiff_h.of_le one_le_two
  have hinv_all : ∀ θ : ℝ,
      (Dynamics.billiardMap γ.h (α.reversedGraph θ, θ)).1 =
        α.reversedGraph (Dynamics.billiardMap γ.h (α.reversedGraph θ, θ)).2 := fun θ ↦ by
    set θ' := α.stepAngle^[3] (θ - Real.pi)
    have h3 : α.stepAngle θ' = θ + Real.pi := by
      have heq : α.stepAngle θ' = α.stepAngle^[4] (θ - Real.pi) :=
        (Function.iterate_succ_apply' α.stepAngle 3 (θ - Real.pi)).symm
      rw [heq, α.iterate_four_stepAngle]; ring
    have htr := Dynamics.billiardTimeReversal_billiardMap γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos (α.mem_phaseSpace θ')
    have htr' := congrArg (Dynamics.billiardMap γ.h) htr
    have hmem_tr : Dynamics.billiardTimeReversal (α.pα θ', θ') ∈
        Dynamics.billiardPhaseSpace γ.h := by
      have hmem := α.mem_phaseSpace θ'
      rw [Dynamics.mem_billiardPhaseSpace_iff] at hmem ⊢
      simp only [Dynamics.billiardTimeReversal_apply]
      rw [show θ' + Real.pi + Real.pi = θ' + 2 * Real.pi by ring, γ.periodic_h]
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [Dynamics.billiardMap_add_two_pi h1 γ.periodic_h,
      Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h
        γ.radiusOfCurvature_pos hmem_tr] at htr'
    have hrev_eq : Dynamics.billiardTimeReversal (Dynamics.billiardMap γ.h (α.pα θ', θ')) =
        (α.reversedGraph θ, θ + 2 * Real.pi) := by
      rw [α.billiardMap_graph, h3]
      ext <;> [simp [Dynamics.billiardTimeReversal_apply, reversedGraph_apply];
        (simp [Dynamics.billiardTimeReversal_apply]; ring)]
    rw [hrev_eq, Dynamics.billiardMap_add_two_pi h1 γ.periodic_h] at htr'
    have hT_rev : Dynamics.billiardMap γ.h (α.reversedGraph θ, θ) =
        (α.reversedGraph (θ' - Real.pi), θ' + Real.pi) := by
      have heq_x := congrArg Prod.fst htr'
      have heq_y := congrArg Prod.snd htr'
      change (Dynamics.billiardMap γ.h (α.reversedGraph θ, θ)).1 =
        (Dynamics.billiardTimeReversal (α.pα θ', θ')).1 at heq_x
      change (Dynamics.billiardMap γ.h (α.reversedGraph θ, θ)).2 + 2 * Real.pi =
        (Dynamics.billiardTimeReversal (α.pα θ', θ')).2 + 2 * Real.pi at heq_y
      ext
      · rw [heq_x]; simp [Dynamics.billiardTimeReversal_apply, reversedGraph_apply]
      · simp only [Dynamics.billiardTimeReversal_apply] at heq_y
        change (Dynamics.billiardMap γ.h (α.reversedGraph θ, θ)).2 = θ' + Real.pi
        linarith
    have hper_rev : α.reversedGraph (θ' - Real.pi) = α.reversedGraph (θ' + Real.pi) := by
      have h := α.periodic_reversedGraph (θ' - Real.pi)
      rw [show θ' - Real.pi + 2 * Real.pi = θ' + Real.pi by ring] at h; exact h.symm
    rw [hT_rev, hper_rev]
  refine ⟨hinv_all φ, ?_⟩
  have hiter_tr : ∀ n : ℕ, ∀ w ∈ Dynamics.billiardPhaseSpace γ.h,
      (Dynamics.billiardMapInv γ.h)^[n] (Dynamics.billiardTimeReversal w) =
        ((Dynamics.billiardTimeReversal ((Dynamics.billiardMap γ.h)^[n] w)).1,
          (Dynamics.billiardTimeReversal ((Dynamics.billiardMap γ.h)^[n] w)).2 -
            n * (2 * Real.pi)) := fun n ↦ by
    induction n with
    | zero => intro w _; ext <;> simp
    | succ n ih =>
      intro w hw
      have hTn : (Dynamics.billiardMap γ.h)^[n] w ∈ Dynamics.billiardPhaseSpace γ.h := by
        clear ih
        induction n generalizing w with
        | zero => exact hw
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h
            γ.radiusOfCurvature_pos).mapsTo (ihk w hw)
      have h1_tr := Dynamics.billiardTimeReversal_billiardMap γ.contDiff_h γ.periodic_h
        γ.radiusOfCurvature_pos hTn
      rw [Function.iterate_succ_apply', ih w hw, billiardMapInv_sub_two_pi_mul_nat]
      have hinv_tr : Dynamics.billiardMapInv γ.h
          (Dynamics.billiardTimeReversal ((Dynamics.billiardMap γ.h)^[n] w)) =
          ((Dynamics.billiardTimeReversal
              (Dynamics.billiardMap γ.h ((Dynamics.billiardMap γ.h)^[n] w))).1,
            (Dynamics.billiardTimeReversal
              (Dynamics.billiardMap γ.h ((Dynamics.billiardMap γ.h)^[n] w))).2 -
              2 * Real.pi) := by
        rw [h1_tr]; ext <;> [rfl; (dsimp only; ring)]
      rw [hinv_tr, Function.iterate_succ_apply']
      ext <;> [rfl; (dsimp only; push_cast; ring)]
  have h4_inv : (Dynamics.billiardMapInv γ.h)^[4] (α.reversedGraph φ, φ + 2 * Real.pi) =
      (α.reversedGraph φ, φ - 4 * Real.pi) := by
    rw [α.reversedGraph_eq_timeReversal φ, hiter_tr 4 _ (α.mem_phaseSpace (φ + Real.pi)),
      α.four_periodic (φ + Real.pi)]
    ext <;> [simp [Dynamics.billiardTimeReversal_apply, reversedGraph_apply];
      (simp [Dynamics.billiardTimeReversal_apply]; ring)]
  have h4_inv_0 : (Dynamics.billiardMapInv γ.h)^[4] (α.reversedGraph φ, φ) =
      (α.reversedGraph φ, φ - 6 * Real.pi) := by
    have hstep_per : ∀ p₀ θ₀ : ℝ,
        (Dynamics.billiardMapInv γ.h)^[4] (p₀, θ₀ + 2 * Real.pi) =
          (((Dynamics.billiardMapInv γ.h)^[4] (p₀, θ₀)).1,
            ((Dynamics.billiardMapInv γ.h)^[4] (p₀, θ₀)).2 + 2 * Real.pi) := fun p₀ θ₀ ↦ by
      have hadd := Dynamics.billiardMapInv_add_two_pi h1 γ.periodic_h
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hadd]
    have hs := hstep_per (α.reversedGraph φ) φ; rw [h4_inv] at hs
    ext
    · exact (congrArg Prod.fst hs).symm
    · have hs2 := congrArg Prod.snd hs
      change φ - 4 * Real.pi = ((Dynamics.billiardMapInv γ.h)^[4] (α.reversedGraph φ, φ)).2 +
        2 * Real.pi at hs2
      change ((Dynamics.billiardMapInv γ.h)^[4] (α.reversedGraph φ, φ)).2 = φ - 6 * Real.pi
      linarith
  have hT4_canc : ∀ (k : ℕ) w, w ∈ Dynamics.billiardPhaseSpace γ.h →
      (Dynamics.billiardMap γ.h)^[k] ((Dynamics.billiardMapInv γ.h)^[k] w) = w := fun k ↦ by
    induction k with
    | zero => intro w _; rfl
    | succ k ih =>
      intro w hw
      have hmem_inv : Dynamics.billiardMapInv γ.h w ∈ Dynamics.billiardPhaseSpace γ.h :=
        (Dynamics.bijOn_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hw
      rw [Function.iterate_succ_apply (f := Dynamics.billiardMapInv γ.h),
        Function.iterate_succ_apply' (f := Dynamics.billiardMap γ.h),
        ih (Dynamics.billiardMapInv γ.h w) hmem_inv,
        Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h
          γ.radiusOfCurvature_pos hw]
  have hT4_eq := congrArg ((Dynamics.billiardMap γ.h)^[4]) h4_inv_0
  rw [hT4_canc 4 _ (α.reversedGraph_mem_phaseSpace φ)] at hT4_eq
  have hshift3 := iterate_four_billiardMap_add_two_pi_mul (γ := γ)
    (α.reversedGraph φ) (φ - 6 * Real.pi) 3
  rw [show φ - 6 * Real.pi + (3 : ℕ) * (2 * Real.pi) = φ by push_cast; ring, ← hT4_eq] at hshift3
  change (((Dynamics.billiardMap γ.h)^[4] (α.reversedGraph φ, φ)).1,
    ((Dynamics.billiardMap γ.h)^[4] (α.reversedGraph φ, φ)).2) =
    (α.reversedGraph φ, φ + (3 : ℕ) * (2 * Real.pi)) at hshift3
  obtain ⟨h3_fst, h3_snd⟩ := Prod.mk.inj hshift3
  exact Prod.ext h3_fst (by push_cast at h3_snd ⊢; linarith)

/-- For centrally symmetric `γ`, `α.reversedGraph φ < α.pα φ` everywhere (since `d(ψ) < π / 2`). -/
theorem reversedGraph_lt_pα {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (φ : ℝ) :
    α.reversedGraph φ < α.pα φ := by
  set ψ := α.psiOfPhi φ
  have h1 := α.angularToSymplectic_angleProfile ψ
  rw [α.phiOfPsi_psiOfPhi] at h1
  have hp1 : Dynamics.bmMomentumP (γ.h ψ) (deriv γ.h ψ) (α.angleProfile ψ) = α.pα φ := by
    simpa [Dynamics.angularToSymplectic_apply] using congrArg Prod.fst h1
  have hhd : deriv γ.h ψ =
      orthopticRadius γ * Real.cos (α.angleProfile ψ) * deriv α.angleProfile ψ := by
    have hdiff : DifferentiableAt ℝ α.angleProfile ψ :=
      ((α.contDiff_angleProfile hcs).of_le one_le_two |>.differentiable one_ne_zero) ψ
    have hd : HasDerivAt γ.h (orthopticRadius γ * Real.cos (α.angleProfile ψ) *
        deriv α.angleProfile ψ) ψ := by
      rw [show γ.h = fun x ↦ orthopticRadius γ * Real.sin (α.angleProfile x) from
        funext (α.h_eq_orthopticRadius_mul_sin hcs)]
      exact (((Real.hasDerivAt_sin (α.angleProfile ψ)).comp ψ hdiff.hasDerivAt).const_mul
        (orthopticRadius γ)).congr_deriv (by ring)
    exact hd.deriv
  have hp_pos : 0 < α.pα φ := by
    rw [← hp1, Dynamics.bmMomentumP_apply, α.h_eq_orthopticRadius_mul_sin hcs ψ, hhd]
    have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψ
    have hR := orthopticRadius_pos hcs
    have hsin : 0 < Real.sin (α.angleProfile ψ) :=
      Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2, Real.pi_pos])
    have hcos : 0 < Real.cos (α.angleProfile ψ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hd.1, Real.pi_pos], hd.2⟩
    have h1 : 0 < 1 - deriv α.angleProfile ψ := by
      linarith [(abs_lt.mp (α.abs_deriv_angleProfile_lt_one hcs ψ)).2]
    have heq : orthopticRadius γ * Real.sin (α.angleProfile ψ) * Real.cos (α.angleProfile ψ) -
        orthopticRadius γ * Real.cos (α.angleProfile ψ) * deriv α.angleProfile ψ *
          Real.sin (α.angleProfile ψ) =
        orthopticRadius γ * Real.sin (α.angleProfile ψ) * Real.cos (α.angleProfile ψ) *
          (1 - deriv α.angleProfile ψ) := by ring
    rw [heq]; positivity
  have hsum : α.reversedGraph φ + α.pα φ = 0 := by
    rw [reversedGraph_apply, α.periodic_pi_pα hcs φ]; ring
  linarith

end FourPeriodicInvariantCurve

/-! ### Part 2: The Phase-Space Region `B` and Angular Integral Bridge -/

/-- The closed angular strip `{(ψ, δ) | d(ψ) ≤ δ ∧ δ ≤ π - d(ψ)}` between `d` and `π - d`. -/
def betweenRegionAngular (d : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | d q.1 ≤ q.2 ∧ q.2 ≤ Real.pi - d q.1}

/-- Definitional unfolding of `betweenRegionAngular`. -/
theorem betweenRegionAngular_def (d : ℝ → ℝ) :
    betweenRegionAngular d = {q : ℝ × ℝ | d q.1 ≤ q.2 ∧ q.2 ≤ Real.pi - d q.1} := rfl

/-- Membership criterion for `betweenRegionAngular`. -/
@[simp, grind =]
theorem mem_betweenRegionAngular_iff {d : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ betweenRegionAngular d ↔ d q.1 ≤ q.2 ∧ q.2 ≤ Real.pi - d q.1 := Iff.rfl

/-- The closed invariant phase-space region `B` between `α` and `ᾱ` inside
`Dynamics.billiardPhaseSpace γ.h`. -/
def betweenRegion (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) : Set (ℝ × ℝ) :=
  {z ∈ Dynamics.billiardPhaseSpace γ.h | α.reversedGraph z.2 ≤ z.1 ∧ z.1 ≤ α.pα z.2}

/-- Definitional unfolding of `betweenRegion`. -/
theorem betweenRegion_def (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) :
    betweenRegion γ α =
      {z ∈ Dynamics.billiardPhaseSpace γ.h | α.reversedGraph z.2 ≤ z.1 ∧ z.1 ≤ α.pα z.2} := rfl

/-- Membership criterion for `betweenRegion`. -/
@[simp, grind =]
theorem mem_betweenRegion_iff {γ : Geometry.SupportConvexCurve}
    {α : FourPeriodicInvariantCurve γ} {z : ℝ × ℝ} :
    z ∈ betweenRegion γ α ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h ∧ α.reversedGraph z.2 ≤ z.1 ∧ z.1 ≤ α.pα z.2 := Iff.rfl

/-- `betweenRegion γ α` is contained in `Dynamics.billiardPhaseSpace γ.h`. -/
theorem betweenRegion_subset_phaseSpace (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) :
    betweenRegion γ α ⊆ Dynamics.billiardPhaseSpace γ.h := fun _ hz ↦ hz.1

/-- `betweenRegionAngular α.angleProfile` is contained in `Dynamics.angularStrip` when `γ` is
centrally symmetric. -/
theorem betweenRegionAngular_subset_angularStrip {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    betweenRegionAngular α.angleProfile ⊆ Dynamics.angularStrip := fun ⟨ψ, _⟩ hq ↦
  ⟨lt_of_lt_of_le (α.angleProfile_mem_Ioo_pi_div_two hcs ψ).1 hq.1,
    lt_of_le_of_lt hq.2 (by linarith [(α.angleProfile_mem_Ioo_pi_div_two hcs ψ).1])⟩

private lemma angularToSymplectic_graph_le_iff {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (q : ℝ × ℝ) (hq : q ∈ Dynamics.angularStrip) :
    (Dynamics.angularToSymplectic γ.h q).1 ≤ α.pα (Dynamics.angularToSymplectic γ.h q).2 ↔
      α.angleProfile q.1 ≤ q.2 := by
  set z := Dynamics.angularToSymplectic γ.h q
  set φ := z.2
  have hq_1 : q.1 = φ + q.2 := by have hs : z.2 = q.1 - q.2 := rfl; linarith
  have hz_1 : z.1 = Dynamics.bmMomentumP (γ.h (φ + q.2)) (deriv γ.h (φ + q.2)) q.2 := by
    simp [z, Dynamics.angularToSymplectic_apply, hq_1]
  set qα := Dynamics.angularOfSymplectic γ.h (α.pα φ, φ)
  obtain ⟨hqα, hqαz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos (α.mem_phaseSpace φ)
  have hqα_eq := α.angularOfSymplectic_graph φ
  have hqα_1 : qα.1 = φ + qα.2 := by
    have hs := congrArg Prod.snd hqαz
    simp only [Dynamics.angularToSymplectic_apply] at hs; linarith
  have hp_α : α.pα φ = Dynamics.bmMomentumP (γ.h (φ + qα.2)) (deriv γ.h (φ + qα.2)) qα.2 := by
    have hf := congrArg Prod.fst hqαz; simp only [Dynamics.angularToSymplectic_apply] at hf
    rw [← hqα_1]; exact hf.symm
  have hδ_iff : z.1 ≤ α.pα φ ↔ qα.2 ≤ q.2 := by
    rw [hz_1, hp_α]
    exact (fiberMomIn_strictAnti (γ := γ) φ).le_iff_ge
      (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hqα)
  have hψ_α : α.psiOfPhi φ = qα.1 := (congrArg Prod.fst hqα_eq).symm
  have hd_α : α.angleProfile (α.psiOfPhi φ) = qα.2 := (congrArg Prod.snd hqα_eq).symm
  have hsub_mon : StrictMono (fun ψ ↦ ψ - α.angleProfile ψ) := fun a b hlt ↦ by
    simp only [α.sub_angleProfile_eq]; exact α.strictMono_phiOfPsi hlt
  have hqα_sub : qα.1 - qα.2 = φ := by linarith [hqα_1]
  have hq_sub : q.1 - q.2 = φ := by linarith [hq_1]
  refine hδ_iff.trans ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have h3 := hsub_mon.monotone (show qα.1 ≤ q.1 by linarith)
    change qα.1 - α.angleProfile qα.1 ≤ q.1 - α.angleProfile q.1 at h3
    rw [← hψ_α, hd_α] at h3; linarith
  · by_contra hlt; push Not at hlt
    have h3 := hsub_mon (show q.1 < qα.1 by linarith)
    change q.1 - α.angleProfile q.1 < qα.1 - α.angleProfile qα.1 at h3
    rw [← hψ_α] at h3; rw [hd_α, hψ_α] at h3; linarith

private lemma angularToSymplectic_reversedGraph_le_iff {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric)
    (q : ℝ × ℝ) (hq : q ∈ Dynamics.angularStrip) :
    α.reversedGraph (Dynamics.angularToSymplectic γ.h q).2 ≤
        (Dynamics.angularToSymplectic γ.h q).1 ↔
      q.2 ≤ Real.pi - α.angleProfile q.1 := by
  set z := Dynamics.angularToSymplectic γ.h q
  set φ := z.2
  have hq_1 : q.1 = φ + q.2 := by have hs : z.2 = q.1 - q.2 := rfl; linarith
  have hz_1 : z.1 = Dynamics.bmMomentumP (γ.h (φ + q.2)) (deriv γ.h (φ + q.2)) q.2 := by
    simp [z, Dynamics.angularToSymplectic_apply, hq_1]
  have h_add_mono : StrictMono (fun ψ : ℝ ↦ ψ + α.angleProfile ψ) := fun a b hlt ↦ by
    dsimp only
    rw [α.add_angleProfile_eq (ψ := a), α.add_angleProfile_eq (ψ := b)]
    exact (α.strictMono_stepAngle.comp α.strictMono_phiOfPsi) hlt
  have h_add_surj : Surjective (fun ψ : ℝ ↦ ψ + α.angleProfile ψ) := by
    have heq : (fun ψ : ℝ ↦ ψ + α.angleProfile ψ) = fun ψ ↦ α.stepAngle (α.phiOfPsi ψ) :=
      funext fun ψ ↦ α.add_angleProfile_eq ψ
    rw [heq]; exact α.bijective_stepAngle.surjective.comp α.psiOfPhiHomeomorph.symm.surjective
  obtain ⟨ψβ, hψβ⟩ := h_add_surj (φ + Real.pi)
  change ψβ + α.angleProfile ψβ = φ + Real.pi at hψβ
  have h_rev_pt : Dynamics.angularToSymplectic γ.h (ψβ, Real.pi - α.angleProfile ψβ) =
      (α.reversedGraph φ, φ) := by
    have h1 := α.angularToSymplectic_pi_sub_angleProfile ψβ
    rwa [show ψβ - Real.pi + α.angleProfile ψβ = φ by linarith] at h1
  have hqβ_strip : (ψβ, Real.pi - α.angleProfile ψβ) ∈ Dynamics.angularStrip := by
    have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψβ
    exact ⟨by linarith [hd.2, Real.pi_pos], by linarith [hd.1]⟩
  have hψβ_1 : ψβ = φ + (Real.pi - α.angleProfile ψβ) := by linarith
  have hp_rev : α.reversedGraph φ =
      Dynamics.bmMomentumP (γ.h (φ + (Real.pi - α.angleProfile ψβ)))
        (deriv γ.h (φ + (Real.pi - α.angleProfile ψβ))) (Real.pi - α.angleProfile ψβ) := by
    have hf := congrArg Prod.fst h_rev_pt; simp only [Dynamics.angularToSymplectic_apply] at hf
    rw [← hψβ_1]; exact hf.symm
  have hδ_iff : α.reversedGraph φ ≤ z.1 ↔ q.2 ≤ Real.pi - α.angleProfile ψβ := by
    rw [hp_rev, hz_1]
    exact (fiberMomIn_strictAnti (γ := γ) φ).le_iff_ge
      (Ioo_subset_Icc_self hqβ_strip) (Ioo_subset_Icc_self hq)
  refine hδ_iff.trans ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have h3 := h_add_mono.monotone (show q.1 ≤ ψβ by linarith)
    change q.1 + α.angleProfile q.1 ≤ ψβ + α.angleProfile ψβ at h3
    linarith [hq_1, hψβ]
  · by_contra hlt; push Not at hlt
    have h3 := h_add_mono (show ψβ < q.1 by linarith)
    change ψβ + α.angleProfile ψβ < q.1 + α.angleProfile q.1 at h3
    linarith [hq_1, hψβ]

/-- Exact angular characterization of `betweenRegion`:
`betweenRegion γ α = Dynamics.angularToSymplectic γ.h '' betweenRegionAngular α.angleProfile`. -/
theorem betweenRegion_eq_image_angular {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    betweenRegion γ α =
      Dynamics.angularToSymplectic γ.h '' betweenRegionAngular α.angleProfile := by
  have hbij := Dynamics.bijOn_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos
  ext z; constructor
  · rintro ⟨hzU, hrev, hpα⟩
    obtain ⟨q, hq, rfl⟩ := hbij.surjOn hzU
    exact ⟨q, ⟨(angularToSymplectic_graph_le_iff α q hq).mp hpα,
      (angularToSymplectic_reversedGraph_le_iff α hcs q hq).mp hrev⟩, rfl⟩
  · rintro ⟨q, hqB, rfl⟩
    have hq := betweenRegionAngular_subset_angularStrip α hcs hqB
    exact ⟨hbij.mapsTo hq,
      (angularToSymplectic_reversedGraph_le_iff α hcs q hq).mpr hqB.2,
      (angularToSymplectic_graph_le_iff α q hq).mpr hqB.1⟩

/-- `betweenRegion γ α` is Borel measurable. -/
theorem measurableSet_betweenRegion {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : MeasurableSet (betweenRegion γ α) := by
  rw [betweenRegion_def]
  have hU := Dynamics.measurableSet_billiardPhaseSpace γ.continuous_h
  have hm1 : MeasurableSet {z : ℝ × ℝ | α.reversedGraph z.2 ≤ z.1} :=
    measurableSet_le (α.continuous_reversedGraph.comp continuous_snd).measurable
      continuous_fst.measurable
  have hm2 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ α.pα z.2} :=
    measurableSet_le continuous_fst.measurable (α.continuous_pα.comp continuous_snd).measurable
  exact hU.inter (hm1.inter hm2)

/-- `betweenRegionAngular α.angleProfile` is Borel measurable when `γ` is centrally symmetric. -/
theorem measurableSet_betweenRegionAngular {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    MeasurableSet (betweenRegionAngular α.angleProfile) := by
  rw [betweenRegionAngular_def]
  have hc := (α.contDiff_angleProfile hcs).continuous
  have hm1 : MeasurableSet {q : ℝ × ℝ | α.angleProfile q.1 ≤ q.2} :=
    measurableSet_le (hc.comp continuous_fst).measurable continuous_snd.measurable
  have hm2 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ Real.pi - α.angleProfile q.1} :=
    measurableSet_le continuous_snd.measurable
      (continuous_const.sub (hc.comp continuous_fst)).measurable
  exact hm1.inter hm2

/-- `betweenRegion γ α` is connected (`IsConnected (betweenRegion γ α)`) when `γ` is centrally
symmetric. -/
theorem isConnected_betweenRegion {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    IsConnected (betweenRegion γ α) := by
  have hc := (α.contDiff_angleProfile hcs).continuous
  let g : ℝ × ℝ → ℝ × ℝ := fun u ↦
    (u.1, (1 - u.2) * α.angleProfile u.1 + u.2 * (Real.pi - α.angleProfile u.1))
  have hg_cont : Continuous g := continuous_fst.prodMk
    (((continuous_const.sub continuous_snd).mul (hc.comp continuous_fst)).add
      (continuous_snd.mul (continuous_const.sub (hc.comp continuous_fst))))
  have himg_ang : betweenRegionAngular α.angleProfile = g '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨ψ, δ⟩; constructor
    · intro ⟨h1, h2⟩
      have hlen : 0 < Real.pi - 2 * α.angleProfile ψ := by
        linarith [(α.angleProfile_mem_Ioo_pi_div_two hcs ψ).2]
      refine ⟨(ψ, (δ - α.angleProfile ψ) / (Real.pi - 2 * α.angleProfile ψ)),
        ⟨mem_univ _, div_nonneg (sub_nonneg.mpr h1) hlen.le,
          (div_le_one hlen).mpr (by linarith)⟩, ?_⟩
      ext
      · rfl
      · dsimp only [g]
        have hne : Real.pi - 2 * α.angleProfile ψ ≠ 0 := hlen.ne'
        calc (1 - (δ - α.angleProfile ψ) / (Real.pi - 2 * α.angleProfile ψ)) * α.angleProfile ψ +
              (δ - α.angleProfile ψ) / (Real.pi - 2 * α.angleProfile ψ) *
                (Real.pi - α.angleProfile ψ)
            = α.angleProfile ψ +
                ((δ - α.angleProfile ψ) / (Real.pi - 2 * α.angleProfile ψ)) *
                  (Real.pi - 2 * α.angleProfile ψ) := by ring
          _ = α.angleProfile ψ + (δ - α.angleProfile ψ) := by rw [div_mul_cancel₀ _ hne]
          _ = δ := by ring
    · rintro ⟨⟨ψ, t⟩, ⟨_, ht⟩, heq⟩
      obtain ⟨rfl, hδ⟩ := Prod.mk.inj heq
      have hle : α.angleProfile ψ ≤ Real.pi - α.angleProfile ψ := by
        linarith [(α.angleProfile_mem_Ioo_pi_div_two hcs ψ).2]
      dsimp only [g] at hδ; rw [← hδ]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hpre_ang : IsPreconnected (betweenRegionAngular α.angleProfile) := by
    rw [himg_ang]; exact (isPreconnected_univ.prod isPreconnected_Icc).image g hg_cont.continuousOn
  have hconn_ang : IsConnected (betweenRegionAngular α.angleProfile) :=
    ⟨⟨(0, α.angleProfile 0), le_rfl,
      by linarith [(α.angleProfile_mem_Ioo_pi_div_two hcs 0).2]⟩, hpre_ang⟩
  rw [betweenRegion_eq_image_angular α hcs]
  exact hconn_ang.image _
    (Dynamics.contDiff_angularToSymplectic γ.contDiff_h).continuous.continuousOn

/-- `betweenRegion γ α` is invariant under `Dynamics.billiardMap γ.h`. -/
theorem betweenRegion_invariant {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (z : ℝ × ℝ) :
    z ∈ betweenRegion γ α ↔ Dynamics.billiardMap γ.h z ∈ betweenRegion γ α := by
  have hU_mem : z ∈ Dynamics.billiardPhaseSpace γ.h ↔
      Dynamics.billiardMap γ.h z ∈ Dynamics.billiardPhaseSpace γ.h := by
    refine ⟨fun hz ↦ (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos).mapsTo hz, fun hTz ↦ ?_⟩
    by_contra hz
    have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
        Dynamics.bmMomentumP (γ.h (z.2 + δ)) (deriv γ.h (z.2 + δ)) δ = z.1 := by
      rintro ⟨δ, hδ, hp⟩
      have himg : Dynamics.angularToSymplectic γ.h (z.2 + δ, δ) = z := by
        ext <;> [exact hp; simp [Dynamics.angularToSymplectic_apply]]
      exact hz (himg ▸ Dynamics.mapsTo_angularToSymplectic γ.contDiff_h
        γ.radiusOfCurvature_pos hδ)
    have hang : Dynamics.angularOfSymplectic γ.h z = (z.2, 0) := by
      rw [Dynamics.angularOfSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
    rw [Dynamics.billiardMap_apply, hang, Dynamics.angularToNextSymplectic_apply,
      Dynamics.mem_billiardPhaseSpace_iff] at hTz
    simp [Dynamics.bmMomentumPPrime_apply] at hTz
  have hstep_rev_bij :
      Bijective (fun φ ↦ (Dynamics.billiardMap γ.h (α.reversedGraph φ, φ)).2) := by
    refine ⟨fun φ₁ φ₂ heq ↦ ?_, fun θ ↦ ?_⟩
    · have h1 := (α.reversedGraph_invariant_and_four_periodic φ₁).1
      have h2 := (α.reversedGraph_invariant_and_four_periodic φ₂).1
      have hheq : (Dynamics.billiardMap γ.h (α.reversedGraph φ₁, φ₁)).2 =
          (Dynamics.billiardMap γ.h (α.reversedGraph φ₂, φ₂)).2 := heq
      have hT : Dynamics.billiardMap γ.h (α.reversedGraph φ₁, φ₁) =
          Dynamics.billiardMap γ.h (α.reversedGraph φ₂, φ₂) :=
        Prod.ext (by rw [h1, h2, hheq]) hheq
      exact congrArg Prod.snd ((Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h
        γ.radiusOfCurvature_pos).injOn (α.reversedGraph_mem_phaseSpace φ₁)
        (α.reversedGraph_mem_phaseSpace φ₂) hT)
    · let f_rev : ℝ → ℝ := fun φ ↦ (Dynamics.billiardMap γ.h (α.reversedGraph φ, φ)).2
      have hf_iter : ∀ n φ, (Dynamics.billiardMap γ.h)^[n] (α.reversedGraph φ, φ) =
          (α.reversedGraph (f_rev^[n] φ), f_rev^[n] φ) := fun n φ ↦ by
        induction n generalizing φ with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            show Dynamics.billiardMap γ.h (α.reversedGraph φ, φ) =
              (α.reversedGraph (f_rev φ), f_rev φ) from
              Prod.ext (α.reversedGraph_invariant_and_four_periodic φ).1 rfl, ih]
      have hf4 : ∀ φ, f_rev^[4] φ = φ + 6 * Real.pi := fun φ ↦ by
        have h4 := congrArg Prod.snd (α.reversedGraph_invariant_and_four_periodic φ).2
        rwa [hf_iter 4 φ] at h4
      refine ⟨f_rev^[3] (θ - 6 * Real.pi), ?_⟩
      change f_rev (f_rev^[3] (θ - 6 * Real.pi)) = θ
      rw [← Function.iterate_succ_apply' f_rev 3, hf4]; ring
  have hU_α := graph_phaseSpace_invariant_above α.pα α.continuous_pα α.mem_phaseSpace
    α.invariant α.bijective_stepAngle
  have hU_rev := graph_phaseSpace_invariant_above α.reversedGraph α.continuous_reversedGraph
    α.reversedGraph_mem_phaseSpace (fun φ ↦ (α.reversedGraph_invariant_and_four_periodic φ).1)
    hstep_rev_bij
  have hB_rev_iff : ∀ w ∈ Dynamics.billiardPhaseSpace γ.h,
      α.reversedGraph w.2 ≤ w.1 ↔
        α.reversedGraph (Dynamics.billiardMap γ.h w).2 ≤ (Dynamics.billiardMap γ.h w).1 := by
    intro w hw
    have heq_iff : w.1 = α.reversedGraph w.2 ↔
        (Dynamics.billiardMap γ.h w).1 = α.reversedGraph (Dynamics.billiardMap γ.h w).2 := by
      constructor
      · intro h
        have h1 := (α.reversedGraph_invariant_and_four_periodic w.2).1
        have heq : (Dynamics.billiardMap γ.h w) =
            (Dynamics.billiardMap γ.h (α.reversedGraph w.2, w.2)) :=
          congrArg (Dynamics.billiardMap γ.h) (Prod.ext h rfl)
        rw [heq]; exact h1
      · intro h
        obtain ⟨φ₀, hφ₀⟩ := hstep_rev_bij.surjective (Dynamics.billiardMap γ.h w).2
        change (Dynamics.billiardMap γ.h (α.reversedGraph φ₀, φ₀)).2 =
          (Dynamics.billiardMap γ.h w).2 at hφ₀
        have hT₀ : Dynamics.billiardMap γ.h (α.reversedGraph φ₀, φ₀) =
            Dynamics.billiardMap γ.h w :=
          Prod.ext (by rw [(α.reversedGraph_invariant_and_four_periodic φ₀).1, hφ₀, h]) hφ₀
        rw [← (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h
          γ.radiusOfCurvature_pos).injOn (α.reversedGraph_mem_phaseSpace φ₀) hw hT₀]
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (heq_iff.mp heq.symm).symm.le
      · exact ((hU_rev w hw).mp hlt).le
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (heq_iff.mpr heq.symm).symm.le
      · exact ((hU_rev w hw).mpr hlt).le
  have hB_α_iff : ∀ w ∈ Dynamics.billiardPhaseSpace γ.h,
      w.1 ≤ α.pα w.2 ↔ (Dynamics.billiardMap γ.h w).1 ≤ α.pα (Dynamics.billiardMap γ.h w).2 := by
    intro w hw; rw [← not_lt, ← not_lt]; exact not_congr (hU_α w hw)
  exact ⟨fun ⟨hz, hrev, hpα⟩ ↦ ⟨hU_mem.mp hz, (hB_rev_iff z hz).mp hrev, (hB_α_iff z hz).mp hpα⟩,
    fun ⟨hTz, hrev, hpα⟩ ↦
      ⟨hU_mem.mpr hTz, (hB_rev_iff z (hU_mem.mpr hTz)).mpr hrev,
        (hB_α_iff z (hU_mem.mpr hTz)).mpr hpα⟩⟩

/-- `2π`-periodicity of membership in `betweenRegion γ α` in the `φ` coordinate. -/
theorem betweenRegion_periodic {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (p φ : ℝ) :
    (p, φ + 2 * Real.pi) ∈ betweenRegion γ α ↔ (p, φ) ∈ betweenRegion γ α := by
  simp only [mem_betweenRegion_iff, Dynamics.mem_billiardPhaseSpace_add_two_pi γ.periodic_h]
  rw [α.periodic_reversedGraph φ, α.periodic_pα φ]

/-- The invariant curve `α.curveSet` is contained in `betweenRegion γ α`. -/
theorem curveSet_subset_betweenRegion {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    α.curveSet ⊆ betweenRegion γ α := by
  rintro ⟨p, φ⟩ hp
  rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hp; dsimp only at hp; subst hp
  exact ⟨α.mem_phaseSpace φ, (α.reversedGraph_lt_pα hcs φ).le, le_rfl⟩

/-- Period-strip integral bridge between `(p, φ)` coordinates on `betweenRegion γ α` and
`(ψ, δ)` coordinates on `betweenRegionAngular α.angleProfile` for any `2π`-periodic (in `φ`)
function `g : ℝ × ℝ → ℝ` that is integrable on the angular period strip. -/
theorem integral_strip_betweenRegion_eq_angular {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric)
    {g : ℝ × ℝ → ℝ} (hg_per : ∀ p φ, g (p, φ + 2 * Real.pi) = g (p, φ))
    (hg_int : IntegrableOn g
      (Dynamics.angularToSymplectic γ.h ''
        {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)}) volume) :
    ∫ z in {z ∈ betweenRegion γ α | z.2 ∈ Ico 0 (2 * Real.pi)}, g z =
      ∫ q in {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)},
        (γ.radiusOfCurvature q.1 * Real.sin q.2) * g (Dynamics.angularToSymplectic γ.h q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let Φ := Dynamics.angularToSymplectic γ.h
  have hΦ_per : ∀ ψ δ,
      Φ (ψ + 2 * Real.pi, δ) = ((Φ (ψ, δ)).1, (Φ (ψ, δ)).2 + 2 * Real.pi) := fun ψ δ ↦ by
    simp only [Φ, Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply,
      γ.periodic_h ψ, γ.periodic_deriv_h ψ]
    ext <;> [rfl; ring]
  have hΦ_per_neg : ∀ ψ δ,
      Φ (ψ - 2 * Real.pi, δ) = ((Φ (ψ, δ)).1, (Φ (ψ, δ)).2 - 2 * Real.pi) := fun ψ δ ↦ by
    have h := hΦ_per (ψ - 2 * Real.pi) δ
    rw [show ψ - 2 * Real.pi + 2 * Real.pi = ψ by ring] at h
    ext <;> [exact (congrArg Prod.fst h).symm;
      (have hs := congrArg Prod.snd h; dsimp at hs ⊢; linarith)]
  let Q₀ : Set (ℝ × ℝ) := {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)}
  let B₀ : Set (ℝ × ℝ) := {z ∈ betweenRegion γ α | z.2 ∈ Ico 0 (2 * Real.pi)}
  have hQ₀_meas : MeasurableSet Q₀ :=
    (measurableSet_betweenRegionAngular α hcs).inter
      (measurableSet_Ico.preimage continuous_fst.measurable)
  have hQ₀_sub : Q₀ ⊆ Dynamics.angularStrip :=
    fun q hq ↦ betweenRegionAngular_subset_angularStrip α hcs hq.1
  have h_ang_cov : ∀ {q : ℝ × ℝ}, q ∈ betweenRegionAngular α.angleProfile →
      ∀ {k : ℤ}, (q.1 + k * (2 * Real.pi), q.2) ∈ betweenRegionAngular α.angleProfile := by
    intro ⟨ψ, δ⟩ hq k; rw [mem_betweenRegionAngular_iff] at hq ⊢
    rwa [α.periodic_angleProfile.int_mul k ψ]
  have hΦ_mem_B : ∀ {q : ℝ × ℝ}, q ∈ betweenRegionAngular α.angleProfile →
      Φ q ∈ betweenRegion γ α := fun {q} hq ↦ by
    rw [betweenRegion_eq_image_angular α hcs]; exact ⟨q, hq, rfl⟩
  let A₁ : Set (ℝ × ℝ) := {z ∈ Φ '' Q₀ | z.2 ∈ Ico 0 (2 * Real.pi)}
  let A₂ : Set (ℝ × ℝ) := {z ∈ Φ '' Q₀ | z.2 ∈ Ico (-(2 * Real.pi)) 0}
  have himg_meas : MeasurableSet (Φ '' Q₀) :=
    measurable_image_of_fderivWithin hQ₀_meas
      (f' := fun q ↦ Dynamics.angularToSymplecticFDeriv γ.h q)
      (fun q _ ↦ (Dynamics.hasFDerivAt_angularToSymplectic γ.contDiff_h q).hasFDerivWithinAt)
      ((Dynamics.bijOn_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos).injOn.mono
        hQ₀_sub)
  have hA₁_meas : MeasurableSet A₁ :=
    himg_meas.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hA₂_meas : MeasurableSet A₂ :=
    himg_meas.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hunion_img : Φ '' Q₀ = A₁ ∪ A₂ := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    rcases hz with ⟨⟨ψ, δ⟩, hq, rfl⟩
    have hq_strip := hQ₀_sub hq
    have hφ_range : (Φ (ψ, δ)).2 ∈ Ioo (-Real.pi) (2 * Real.pi) := by
      simp only [Φ, Dynamics.angularToSymplectic_apply]
      exact ⟨by linarith [hq.2.1, hq_strip.2], by linarith [hq.2.2, hq_strip.1]⟩
    rcases lt_or_ge (Φ (ψ, δ)).2 0 with hlt | hge
    · right; exact ⟨⟨(ψ, δ), hq, rfl⟩, ⟨by linarith [hφ_range.1, Real.pi_pos], hlt⟩⟩
    · left; exact ⟨⟨(ψ, δ), hq, rfl⟩, ⟨hge, hφ_range.2⟩⟩
  have hdisj_img : Disjoint A₁ A₂ :=
    disjoint_left.mpr fun z h1 h2 ↦ not_lt_of_ge h1.2.1 h2.2.2
  let τ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 + 2 * Real.pi)
  have hτ_mp : MeasurePreserving τ volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (2 * Real.pi))
  have hτ_emb : MeasurableEmbedding τ :=
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight (2 * Real.pi))).measurableEmbedding
  let B₂ : Set (ℝ × ℝ) := τ '' A₂
  have hB₂_meas : MeasurableSet B₂ := hτ_emb.measurableSet_image.mpr hA₂_meas
  have hB₀_union : B₀ = A₁ ∪ B₂ := by
    ext z; constructor
    · intro hz
      have hz_img : z ∈ Φ '' betweenRegionAngular α.angleProfile := by
        rw [← betweenRegion_eq_image_angular α hcs]; exact hz.1
      rcases hz_img with ⟨⟨ψ, δ⟩, hq, hΦq⟩
      have hq_strip := betweenRegionAngular_subset_angularStrip α hcs hq
      have hψ_bnd : 0 ≤ ψ ∧ ψ < 3 * Real.pi := by
        have hs := congrArg Prod.snd hΦq; simp only [Φ, Dynamics.angularToSymplectic_apply] at hs
        have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψ
        exact ⟨by linarith [hq.1, hz.2.1, hd.1], by linarith [hq.2, hz.2.2, hd.1, hq_strip.2]⟩
      rcases lt_or_ge ψ (2 * Real.pi) with hlt | hge
      · left; exact ⟨⟨(ψ, δ), ⟨hq, ⟨hψ_bnd.1, hlt⟩⟩, hΦq⟩, hz.2⟩
      · right
        have hq' : (ψ - 2 * Real.pi, δ) ∈ Q₀ := by
          have h1 : (ψ + (-1 : ℤ) * (2 * Real.pi), δ) ∈ betweenRegionAngular α.angleProfile :=
            h_ang_cov hq
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at h1
          exact ⟨h1, ⟨by linarith, by linarith [hψ_bnd.2, Real.pi_pos]⟩⟩
        have hΦ' : Φ (ψ - 2 * Real.pi, δ) = (z.1, z.2 - 2 * Real.pi) := by
          rw [hΦ_per_neg, hΦq]
        refine ⟨(z.1, z.2 - 2 * Real.pi), ⟨⟨(ψ - 2 * Real.pi, δ), hq', hΦ'⟩,
          ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩, by ext <;> simp [τ]⟩
    · rintro (h1 | h2)
      · rcases h1.1 with ⟨q, hq, rfl⟩; exact ⟨hΦ_mem_B hq.1, h1.2⟩
      · rcases h2 with ⟨w, hwA₂, rfl⟩; rcases hwA₂.1 with ⟨q, hq, rfl⟩
        exact ⟨(betweenRegion_periodic α (Φ q).1 (Φ q).2).mpr (hΦ_mem_B hq.1),
          ⟨by linarith [hwA₂.2.1], by linarith [hwA₂.2.2]⟩⟩
  have hB₀_disj : Disjoint A₁ B₂ := by
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases hz1.1 with ⟨q₁, hq₁, hΦ₁⟩
    rcases hz2 with ⟨w, hwA₂, rfl⟩; rcases hwA₂.1 with ⟨q₂, hq₂, rfl⟩
    have hΦ₂ : Φ (q₂.1 + 2 * Real.pi, q₂.2) = τ (Φ q₂) := hΦ_per q₂.1 q₂.2
    have hq₂_mem : (q₂.1 + 2 * Real.pi, q₂.2) ∈ Dynamics.angularStrip :=
      betweenRegionAngular_subset_angularStrip α hcs (by simpa using h_ang_cov hq₂.1 (k := 1))
    have hinj := (Dynamics.bijOn_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos).injOn
      (hQ₀_sub hq₁) hq₂_mem (hΦ₁.trans hΦ₂.symm)
    have hψ_eq := congrArg Prod.fst hinj; dsimp only at hψ_eq; linarith [hq₁.2.2, hq₂.2.1]
  have hint_A₁ : IntegrableOn g A₁ volume :=
    hg_int.mono_set (by rw [hunion_img]; exact subset_union_left)
  have hint_A₂ : IntegrableOn g A₂ volume :=
    hg_int.mono_set (by rw [hunion_img]; exact subset_union_right)
  have hint_B₂ : IntegrableOn g B₂ volume := by
    change IntegrableOn g (τ '' A₂) volume
    rw [← hτ_mp.integrableOn_comp_preimage hτ_emb, hτ_emb.injective.preimage_image A₂]
    have hg_eq : (g ∘ τ) = g := funext fun w ↦ hg_per w.1 w.2
    rwa [hg_eq]
  have h_eq_B₂ : ∫ z in B₂, g z = ∫ w in A₂, g w := by
    change ∫ z in τ '' A₂, g z = ∫ w in A₂, g w
    rw [hτ_mp.setIntegral_image_emb hτ_emb g A₂]
    exact setIntegral_congr_fun hA₂_meas fun w _ ↦ hg_per w.1 w.2
  have hLHS : ∫ z in B₀, g z = ∫ z in Φ '' Q₀, g z := by
    rw [hB₀_union, setIntegral_union hB₀_disj hB₂_meas hint_A₁ hint_B₂, h_eq_B₂,
      ← setIntegral_union hdisj_img hA₂_meas hint_A₁ hint_A₂, ← hunion_img]
  rw [hLHS, Dynamics.integral_image_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos
    hQ₀_meas hQ₀_sub g]
  refine setIntegral_congr_fun hQ₀_meas fun q _ ↦ ?_
  rw [Geometry.SupportConvexCurve.radiusOfCurvature_apply]

/-! ### Part 3: Concrete Circle and Ellipse Witnesses -/

/-- The canonical `4`-periodic invariant curve on a circle of radius `r > 0`, given by
`pα(φ) ≡ r / √2`. -/
noncomputable def circleFourPeriodicCurve (r : ℝ) (hr : 0 < r) :
    FourPeriodicInvariantCurve (Geometry.SupportConvexCurve.circle r hr) where
  pα := fun _ ↦ r / Real.sqrt 2
  continuous_pα := continuous_const
  periodic_pα := fun _ ↦ rfl
  mem_phaseSpace := fun φ ↦ by
    rw [Dynamics.mem_billiardPhaseSpace_iff]
    simp only [Geometry.SupportConvexCurve.circle_h]
    have hsqrt_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < r / Real.sqrt 2 := div_pos hr (Real.sqrt_pos.mpr (by norm_num))
    have hlt : r / Real.sqrt 2 < r :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by nlinarith)
    exact ⟨by linarith, hlt⟩
  invariant := fun φ ↦ by
    set γ := Geometry.SupportConvexCurve.circle r hr
    have hq : (φ + Real.pi / 4, Real.pi / 4) ∈ Dynamics.angularStrip :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hdγ : deriv γ.h = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      change deriv (fun _ ↦ r) t = 0; exact deriv_const t r
    have hΦ : Dynamics.angularToSymplectic γ.h (φ + Real.pi / 4, Real.pi / 4) =
        (r / Real.sqrt 2, φ) := by
      ext
      · simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply, hdγ,
          Real.cos_pi_div_four, zero_mul, sub_zero]
        change r * (Real.sqrt 2 / 2) = r / Real.sqrt 2
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; nlinarith
      · simp [Dynamics.angularToSymplectic_apply]
    rw [← hΦ, Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq]
    simp only [Dynamics.angularToNextSymplectic_apply, Dynamics.bmMomentumPPrime_apply, hdγ,
      Real.cos_pi_div_four, zero_mul, add_zero]
    change r * (Real.sqrt 2 / 2) = r / Real.sqrt 2
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith
  four_periodic := fun φ ↦ by
    set γ := Geometry.SupportConvexCurve.circle r hr
    have hdγ : deriv γ.h = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      change deriv (fun _ ↦ r) t = 0; exact deriv_const t r
    have hstep : ∀ θ : ℝ, Dynamics.billiardMap γ.h (r / Real.sqrt 2, θ) =
        (r / Real.sqrt 2, θ + Real.pi / 2) := fun θ ↦ by
      have hq : (θ + Real.pi / 4, Real.pi / 4) ∈ Dynamics.angularStrip :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hΦ : Dynamics.angularToSymplectic γ.h (θ + Real.pi / 4, Real.pi / 4) =
          (r / Real.sqrt 2, θ) := by
        ext
        · simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply, hdγ,
            Real.cos_pi_div_four, zero_mul, sub_zero]
          change r * (Real.sqrt 2 / 2) = r / Real.sqrt 2
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp; nlinarith
        · simp [Dynamics.angularToSymplectic_apply]
      rw [← hΦ, Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq]
      ext
      · simp only [Dynamics.angularToNextSymplectic_apply, Dynamics.bmMomentumPPrime_apply, hdγ,
          Real.cos_pi_div_four, zero_mul, add_zero]
        change r * (Real.sqrt 2 / 2) = r / Real.sqrt 2
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; nlinarith
      · simp only [Dynamics.angularToNextSymplectic_apply]; ring
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep]
    ext <;> [rfl; ring]

private lemma ellipse_quad_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    0 < a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2 := by
  have hcs := Real.sin_sq_add_cos_sq ψ
  have hm : 0 < min (a ^ 2) (b ^ 2) := lt_min (pow_pos ha 2) (pow_pos hb 2)
  have h1 : min (a ^ 2) (b ^ 2) * Real.cos ψ ^ 2 ≤ a ^ 2 * Real.cos ψ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (a ^ 2) (b ^ 2) * Real.sin ψ ^ 2 ≤ b ^ 2 * Real.sin ψ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  nlinarith

private lemma ellipse_quad_swap_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    0 < a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2 := by
  have h := ellipse_quad_pos' ha hb (ψ + Real.pi / 2)
  rwa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq] at h

/-- Canonical angular profile `d(ψ)` for an axis-aligned ellipse with semi-axes `a, b > 0`. -/
noncomputable def ellipseD (a b : ℝ) (ψ : ℝ) : ℝ :=
  Real.arctan
    (Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
      Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2))

/-- `ellipseD a b` takes values in `(0, π / 2)` for `a, b > 0`. -/
lemma ellipseD_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    ellipseD a b ψ ∈ Ioo 0 (Real.pi / 2) := by
  rw [ellipseD]
  exact ⟨Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr (ellipse_quad_pos' ha hb ψ))
    (Real.sqrt_pos.mpr (ellipse_quad_swap_pos' ha hb ψ))), Real.arctan_lt_pi_div_two _⟩

/-- `ellipseD a b` is `C²` for `a, b > 0`. -/
lemma ellipseD_contDiff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ 2 (ellipseD a b) := by
  have hq1 : ContDiff ℝ 2 (fun ψ ↦ a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) :=
    (contDiff_const.mul (Real.contDiff_cos.pow 2)).add
      (contDiff_const.mul (Real.contDiff_sin.pow 2))
  have hq2 : ContDiff ℝ 2 (fun ψ ↦ a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2) :=
    (contDiff_const.mul (Real.contDiff_sin.pow 2)).add
      (contDiff_const.mul (Real.contDiff_cos.pow 2))
  have hs1 := hq1.sqrt fun ψ ↦ (ellipse_quad_pos' ha hb ψ).ne'
  have hs2 := hq2.sqrt fun ψ ↦ (ellipse_quad_swap_pos' ha hb ψ).ne'
  exact (hs1.div hs2 fun ψ ↦ (Real.sqrt_pos.mpr (ellipse_quad_swap_pos' ha hb ψ)).ne').arctan

private lemma ellipseD_quarter_turn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    ellipseD a b (ψ + Real.pi / 2) = Real.pi / 2 - ellipseD a b ψ := by
  simp only [ellipseD, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  have hpos : 0 < Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
      Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2) :=
    div_pos (Real.sqrt_pos.mpr (ellipse_quad_pos' ha hb ψ))
      (Real.sqrt_pos.mpr (ellipse_quad_swap_pos' ha hb ψ))
  have hinv : Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2) /
      Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) =
      (Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
        Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2))⁻¹ := (inv_div _ _).symm
  rw [hinv, Real.arctan_inv_of_pos hpos]

private lemma ellipseD_periodic_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.Periodic (ellipseD a b) Real.pi := fun ψ ↦ by
  have h1 := ellipseD_quarter_turn ha hb (ψ + Real.pi / 2)
  have h2 := ellipseD_quarter_turn ha hb ψ
  rw [show ψ + Real.pi / 2 + Real.pi / 2 = ψ + Real.pi by ring] at h1; linarith

private lemma ellipse_h_eq_R_sin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    (Geometry.SupportConvexCurve.ellipse a b ha hb).h ψ =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (ellipseD a b ψ) := by
  rw [Geometry.SupportConvexCurve.ellipse_h, ellipseD, Real.sin_arctan]
  set p : ℝ := a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2
  set q : ℝ := a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2
  have hp_pos : 0 < p := ellipse_quad_pos' ha hb ψ
  have hq_pos : 0 < q := ellipse_quad_swap_pos' ha hb ψ
  have hpq : p + q = a ^ 2 + b ^ 2 := by
    dsimp only [p, q]; linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq ψ
  have h1 : 1 + (Real.sqrt p / Real.sqrt q) ^ 2 = (a ^ 2 + b ^ 2) / q := by
    rw [div_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le]
    field_simp [hq_pos.ne']; linarith
  rw [h1, Real.sqrt_div (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)]
  have hab_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < a ^ 2 + b ^ 2)).ne'
  field_simp [hab_ne, (Real.sqrt_pos.mpr hq_pos).ne']

/-- Derivative bound `|deriv (ellipseD a b) ψ| < 1` for `a, b > 0`. -/
lemma abs_deriv_ellipseD_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    |deriv (ellipseD a b) ψ| < 1 := by
  set p : ℝ := a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2
  set q : ℝ := a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2
  have hp_pos : 0 < p := ellipse_quad_pos' ha hb ψ
  have hq_pos : 0 < q := ellipse_quad_swap_pos' ha hb ψ
  have hderiv_p : HasDerivAt (fun t ↦ a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)
      (2 * (b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ) ψ :=
    ((((Real.hasDerivAt_cos ψ).pow 2).const_mul (a ^ 2)).add
      (((Real.hasDerivAt_sin ψ).pow 2).const_mul (b ^ 2))).congr_deriv (by ring)
  have hderiv_q : HasDerivAt (fun t ↦ a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)
      (-2 * (b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ) ψ :=
    ((((Real.hasDerivAt_sin ψ).pow 2).const_mul (a ^ 2)).add
      (((Real.hasDerivAt_cos ψ).pow 2).const_mul (b ^ 2))).congr_deriv (by ring)
  have harctan := ((hderiv_p.sqrt hp_pos.ne').div
    (hderiv_q.sqrt hq_pos.ne') (Real.sqrt_pos.mpr hq_pos).ne').arctan
  have hval : deriv (ellipseD a b) ψ =
      (b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ / Real.sqrt (p * q) := by
    have h_eq_fn : ellipseD a b = (fun t ↦ Real.arctan
        (((fun y ↦ Real.sqrt (a ^ 2 * Real.cos y ^ 2 + b ^ 2 * Real.sin y ^ 2)) /
          (fun y ↦ Real.sqrt (a ^ 2 * Real.sin y ^ 2 + b ^ 2 * Real.cos y ^ 2))) t)) := rfl
    rw [h_eq_fn, harctan.deriv, Real.sqrt_mul hp_pos.le q]
    have hsp_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hsq_p : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    have hsq_q : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
    change (1 : ℝ) / (1 + (Real.sqrt p / Real.sqrt q) ^ 2) *
        ((2 * (b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ / (2 * Real.sqrt p) * Real.sqrt q -
          Real.sqrt p * (-2 * (b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ /
            (2 * Real.sqrt q))) / Real.sqrt q ^ 2) =
      (b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ / (Real.sqrt p * Real.sqrt q)
    field_simp [hsp_ne, hsq_ne]
    nlinarith [hsq_p, hsq_q]
  rw [hval, abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)),
    div_lt_one (Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos))]
  have hsq_lt : ((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ) ^ 2 < p * q := by
    have hdiff : p * q - ((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ) ^ 2 =
        a ^ 2 * b ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) ^ 2 := by dsimp only [p, q]; ring
    have hab_pos : 0 < a ^ 2 * b ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) ^ 2 := by
      rw [add_comm, Real.sin_sq_add_cos_sq ψ, one_pow, mul_one]; positivity
    linarith
  have hsq_lt2 : |((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ)| ^ 2 < (Real.sqrt (p * q)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (mul_pos hp_pos hq_pos).le]; exact hsq_lt
  exact (abs_lt_of_sq_lt_sq' hsq_lt2 (Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)).le).2

/-- Homeomorphism `ψ ↦ ψ - ellipseD a b ψ` for an axis-aligned ellipse with semi-axes `a, b > 0`. -/
noncomputable def ellipseSubHomeomorph (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ℝ ≃ₜ ℝ := by
  have hd1 := (ellipseD_contDiff ha hb).of_le one_le_two
  let f : ℝ → ℝ := fun ψ ↦ ψ - ellipseD a b ψ
  have hf_deriv : ∀ ψ : ℝ, 0 < deriv f ψ := fun ψ ↦ by
    have hd : HasDerivAt f (1 - deriv (ellipseD a b) ψ) ψ :=
      (hasDerivAt_id ψ).sub ((hd1.differentiable one_ne_zero) ψ).hasDerivAt
    rw [hd.deriv]; linarith [(abs_lt.mp (abs_deriv_ellipseD_lt_one ha hb ψ)).2]
  have hf_mono : StrictMono f := strictMono_of_deriv_pos hf_deriv
  have hf_cont : Continuous f := continuous_id.sub hd1.continuous
  have hf_top : Tendsto f atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨B + Real.pi / 2, fun ψ hψ ↦ by dsimp only [f]; linarith [(ellipseD_mem_Ioo ha hb ψ).2]⟩
  have hf_bot : Tendsto f atBot atBot := tendsto_atBot_atBot.mpr fun B ↦
    ⟨B, fun ψ hψ ↦ by dsimp only [f]; linarith [(ellipseD_mem_Ioo ha hb ψ).1]⟩
  exact (hf_mono.orderIsoOfSurjective f (hf_cont.surjective hf_top hf_bot)).toHomeomorph

private lemma ellipseSubHomeomorph_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    ellipseSubHomeomorph a b ha hb ψ = ψ - ellipseD a b ψ := rfl

private lemma deriv_ellipse_h_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    deriv (Geometry.SupportConvexCurve.ellipse a b ha hb).h t =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (ellipseD a b t) * deriv (ellipseD a b) t := by
  have hD_diff : Differentiable ℝ (ellipseD a b) :=
    ((ellipseD_contDiff ha hb).of_le one_le_two).differentiable one_ne_zero
  have hd : HasDerivAt (Geometry.SupportConvexCurve.ellipse a b ha hb).h
      (Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (ellipseD a b t) * deriv (ellipseD a b) t) t := by
    rw [show (Geometry.SupportConvexCurve.ellipse a b ha hb).h =
        fun s ↦ Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (ellipseD a b s) from
      funext (ellipse_h_eq_R_sin ha hb)]
    exact (((Real.hasDerivAt_sin (ellipseD a b t)).comp t
      (hD_diff t).hasDerivAt).const_mul (Real.sqrt (a ^ 2 + b ^ 2))).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv_ellipseD_quarter_turn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    deriv (ellipseD a b) (ψ + Real.pi / 2) = -deriv (ellipseD a b) ψ := by
  have h1 := deriv_comp_add_const (ellipseD a b) (Real.pi / 2) ψ
  rw [← h1, show (fun t ↦ ellipseD a b (t + Real.pi / 2)) =
    fun t ↦ Real.pi / 2 - ellipseD a b t from funext (ellipseD_quarter_turn ha hb),
    deriv_const_sub]

/-- The canonical `4`-periodic invariant curve on an origin-centered ellipse with semi-axes
`a, b > 0` (the confocal caustic of `4`-periodic Poncelet parallelograms). -/
noncomputable def ellipseFourPeriodicCurve (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    FourPeriodicInvariantCurve (Geometry.SupportConvexCurve.ellipse a b ha hb) where
  pα := fun φ ↦
    (Dynamics.angularToSymplectic (Geometry.SupportConvexCurve.ellipse a b ha hb).h
      ((ellipseSubHomeomorph a b ha hb).symm φ,
        ellipseD a b ((ellipseSubHomeomorph a b ha hb).symm φ))).1
  continuous_pα := by
    have hcΦ := (Dynamics.contDiff_angularToSymplectic
      (Geometry.SupportConvexCurve.ellipse a b ha hb).contDiff_h).continuous
    have hcD := (ellipseD_contDiff ha hb).continuous
    have hcInv := (ellipseSubHomeomorph a b ha hb).symm.continuous
    exact continuous_fst.comp (hcΦ.comp (hcInv.prodMk (hcD.comp hcInv)))
  periodic_pα := fun φ ↦ by
    set γ := Geometry.SupportConvexCurve.ellipse a b ha hb
    set e := ellipseSubHomeomorph a b ha hb
    have hD_per : Function.Periodic (ellipseD a b) (2 * Real.pi) := fun ψ ↦ by
      have h1 := ellipseD_periodic_pi ha hb ψ
      have h2 := ellipseD_periodic_pi ha hb (ψ + Real.pi)
      rw [show ψ + Real.pi + Real.pi = ψ + 2 * Real.pi by ring] at h2; exact h2.trans h1
    have he_per : ∀ ψ : ℝ, e (ψ + 2 * Real.pi) = e ψ + 2 * Real.pi := fun ψ ↦ by
      rw [ellipseSubHomeomorph_apply, ellipseSubHomeomorph_apply, hD_per ψ]; ring
    have hinv_per : e.symm (φ + 2 * Real.pi) = e.symm φ + 2 * Real.pi := by
      apply e.injective; rw [e.apply_symm_apply, he_per, e.apply_symm_apply]
    have hdper : Function.Periodic (deriv γ.h) (2 * Real.pi) := γ.periodic_deriv_h
    dsimp only
    rw [hinv_per, hD_per]
    simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply]
    rw [γ.periodic_h, hdper]
  mem_phaseSpace := fun φ ↦ by
    set γ := Geometry.SupportConvexCurve.ellipse a b ha hb
    set e := ellipseSubHomeomorph a b ha hb
    set ψ := e.symm φ
    have hq : (ψ, ellipseD a b ψ) ∈ Dynamics.angularStrip :=
      ⟨(ellipseD_mem_Ioo ha hb ψ).1, by linarith [(ellipseD_mem_Ioo ha hb ψ).2, Real.pi_pos]⟩
    have hmem := Dynamics.mapsTo_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq
    have hsnd : (Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).2 = φ := by
      rw [Dynamics.angularToSymplectic_apply, ← ellipseSubHomeomorph_apply ha hb ψ]
      exact e.apply_symm_apply φ
    rwa [show ((Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).1, φ) =
      Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ) from Prod.ext rfl hsnd.symm]
  invariant := fun φ ↦ by
    set γ := Geometry.SupportConvexCurve.ellipse a b ha hb
    set e := ellipseSubHomeomorph a b ha hb
    set ψ := e.symm φ
    have hq : (ψ, ellipseD a b ψ) ∈ Dynamics.angularStrip :=
      ⟨(ellipseD_mem_Ioo ha hb ψ).1, by linarith [(ellipseD_mem_Ioo ha hb ψ).2, Real.pi_pos]⟩
    have hsnd : (Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).2 = φ := by
      rw [Dynamics.angularToSymplectic_apply, ← ellipseSubHomeomorph_apply ha hb ψ]
      exact e.apply_symm_apply φ
    have hT_eq : Dynamics.billiardMap γ.h
        ((Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).1, φ) =
        Dynamics.angularToNextSymplectic γ.h (ψ, ellipseD a b ψ) := by
      rw [show ((Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).1, φ) =
        Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ) from Prod.ext rfl hsnd.symm]
      exact Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq
    rw [hT_eq]
    have hqt := ellipseD_quarter_turn ha hb ψ
    have he_next : e (ψ + Real.pi / 2) =
        (Dynamics.angularToNextSymplectic γ.h (ψ, ellipseD a b ψ)).2 := by
      rw [ellipseSubHomeomorph_apply, hqt, Dynamics.angularToNextSymplectic_apply]; dsimp; ring
    have hsymm_next : e.symm (Dynamics.angularToNextSymplectic γ.h (ψ, ellipseD a b ψ)).2 =
        ψ + Real.pi / 2 := by rw [← he_next, e.symm_apply_apply]
    rw [hsymm_next, Dynamics.angularToNextSymplectic_apply, Dynamics.angularToSymplectic_apply,
      Dynamics.bmMomentumPPrime_apply, Dynamics.bmMomentumP_apply, hqt,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      ellipse_h_eq_R_sin ha hb ψ, ellipse_h_eq_R_sin ha hb (ψ + Real.pi / 2),
      deriv_ellipse_h_eq ha hb ψ, deriv_ellipse_h_eq ha hb (ψ + Real.pi / 2),
      hqt, deriv_ellipseD_quarter_turn ha hb ψ, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    ring
  four_periodic := fun φ ↦ by
    set γ := Geometry.SupportConvexCurve.ellipse a b ha hb
    set e := ellipseSubHomeomorph a b ha hb
    have hstep : ∀ ψ : ℝ,
        Dynamics.billiardMap γ.h
          ((Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).1, e ψ) =
          ((Dynamics.angularToSymplectic γ.h
            (ψ + Real.pi / 2, ellipseD a b (ψ + Real.pi / 2))).1, e (ψ + Real.pi / 2)) := by
      intro ψ
      have hq : (ψ, ellipseD a b ψ) ∈ Dynamics.angularStrip :=
        ⟨(ellipseD_mem_Ioo ha hb ψ).1, by linarith [(ellipseD_mem_Ioo ha hb ψ).2, Real.pi_pos]⟩
      have hsnd : (Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).2 = e ψ := by
        rw [Dynamics.angularToSymplectic_apply, ellipseSubHomeomorph_apply]
      have hT_eq : Dynamics.billiardMap γ.h
          ((Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).1, e ψ) =
          Dynamics.angularToNextSymplectic γ.h (ψ, ellipseD a b ψ) := by
        rw [show ((Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ)).1, e ψ) =
          Dynamics.angularToSymplectic γ.h (ψ, ellipseD a b ψ) from Prod.ext rfl hsnd.symm]
        exact Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hq
      rw [hT_eq]
      have hqt := ellipseD_quarter_turn ha hb ψ
      have he_next : e (ψ + Real.pi / 2) =
          (Dynamics.angularToNextSymplectic γ.h (ψ, ellipseD a b ψ)).2 := by
        rw [ellipseSubHomeomorph_apply, hqt, Dynamics.angularToNextSymplectic_apply]; dsimp; ring
      have hfst_eq : (Dynamics.angularToNextSymplectic γ.h (ψ, ellipseD a b ψ)).1 =
          (Dynamics.angularToSymplectic γ.h
            (ψ + Real.pi / 2, ellipseD a b (ψ + Real.pi / 2))).1 := by
        simp only [Dynamics.angularToNextSymplectic_apply, Dynamics.angularToSymplectic_apply,
          Dynamics.bmMomentumPPrime_apply, Dynamics.bmMomentumP_apply, hqt,
          Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
        have he1 := ellipse_h_eq_R_sin ha hb ψ
        have he2 := ellipse_h_eq_R_sin ha hb (ψ + Real.pi / 2)
        have hd1 := deriv_ellipse_h_eq ha hb ψ
        have hd2 := deriv_ellipse_h_eq ha hb (ψ + Real.pi / 2)
        have hqt_d := deriv_ellipseD_quarter_turn ha hb ψ
        rw [he1, he2, hd1, hd2, hqt, hqt_d, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
        ring
      exact Prod.ext hfst_eq he_next.symm
    have hstep_n : ∀ n : ℕ, (Dynamics.billiardMap γ.h)^[n]
        ((Dynamics.angularToSymplectic γ.h (e.symm φ, ellipseD a b (e.symm φ))).1, φ) =
        ((Dynamics.angularToSymplectic γ.h
          (e.symm φ + (n : ℝ) * (Real.pi / 2),
            ellipseD a b (e.symm φ + (n : ℝ) * (Real.pi / 2)))).1,
          e (e.symm φ + (n : ℝ) * (Real.pi / 2))) := fun n ↦ by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, Function.iterate_zero_apply,
          e.apply_symm_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hstep]
        have harg : e.symm φ + (n : ℝ) * (Real.pi / 2) + Real.pi / 2 =
            e.symm φ + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) := by push_cast; ring
        rw [harg]
    rw [hstep_n 4]
    have hD_per : Function.Periodic (ellipseD a b) (2 * Real.pi) := fun ψ ↦ by
      have h1 := ellipseD_periodic_pi ha hb ψ
      have h2 := ellipseD_periodic_pi ha hb (ψ + Real.pi)
      rw [show ψ + Real.pi + Real.pi = ψ + 2 * Real.pi by ring] at h2; exact h2.trans h1
    have he_per : ∀ ψ : ℝ, e (ψ + 2 * Real.pi) = e ψ + 2 * Real.pi := fun ψ ↦ by
      rw [ellipseSubHomeomorph_apply, ellipseSubHomeomorph_apply, hD_per ψ]; ring
    have hdper : Function.Periodic (deriv γ.h) (2 * Real.pi) := γ.periodic_deriv_h
    rw [show ((4 : ℕ) : ℝ) * (Real.pi / 2) = 2 * Real.pi by norm_num; ring,
      hD_per, he_per, e.apply_symm_apply]
    ext
    · simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply]
      rw [γ.periodic_h, hdper]
    · rfl

end Papers.arxiv_2209_12743
