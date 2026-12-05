/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2212_05308.ControlSetTheory
public import Papers.arxiv_2212_05308.SpectralControl
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Maps.Strict.Basic

/-!
# Control Sets of the Autonomized Periodic Linear Control System

Formalizes the second half of Section 4 of Colonius, Santana, and Setti (`arXiv:2212.05308v1`)
under standard Lean axioms: control sets of the autonomized periodic linear control system on
`AddCircle T × E`, existence of the control set `D^a = cl R^a(0, 0) ∩ C^a(0, 0)` containing the
zero section `AddCircle T × {0}` in its interior, uniqueness among control sets with nonempty
interior via state-rescaling curves, the spectral Whitney-sum sandwich characterization of
`interior D^a` and `D^a`, the equivalence between unboundedness of `interior D^a` and
nontriviality of the center subbundle `ℰ⁰`, and a three-dimensional periodic control witness with
simultaneously nontrivial stable, center, and unstable subbundles.

## Main declarations

- `Papers.arxiv_2212_05308.IsAutonomizedControlSet`,
  `Papers.arxiv_2212_05308.isAutonomizedControlSet_iff`,
  `Papers.arxiv_2212_05308.sysReachableFrom_autonomizedTrajectory_eq`,
  `Papers.arxiv_2212_05308.sysControllableTo_autonomizedTrajectory_eq`
- `Papers.arxiv_2212_05308.autonomizedControlSet`,
  `Papers.arxiv_2212_05308.univ_prod_zero_subset_interior_autonomizedControlSet`,
  `Papers.arxiv_2212_05308.isAutonomizedControlSet_autonomizedControlSet`
- `Papers.arxiv_2212_05308.eq_autonomizedControlSet_of_interior_nonempty`,
  `Papers.arxiv_2212_05308.existsUnique_isAutonomizedControlSet_interior_nonempty`,
  `Papers.arxiv_2212_05308.closure_fiberwiseAdd_stableCoreBundle_centerUnstableBundle_eq`,
  `Papers.arxiv_2212_05308.autonomizedControlSet_spectral_sandwich`,
  `Papers.arxiv_2212_05308.not_isBounded_interior_autonomizedControlSet_iff`,
  `Papers.arxiv_2212_05308.autonomizedControlSet_characterization`
- `Papers.arxiv_2212_05308.mixed_periodic_controlSet_witness`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Definition 4.4 (, `lines 1150–1160`):
    `IsAutonomizedControlSet`, `isAutonomizedControlSet_iff`,
    `sysReachableFrom_autonomizedTrajectory_eq`, `sysControllableTo_autonomizedTrajectory_eq`.
  - Lemma 4.5 (, `lines 1164–1212`): `autonomizedControlSet`,
    `isAutonomizedControlSet_autonomizedControlSet`,
    `univ_prod_zero_subset_interior_autonomizedControlSet`.
  - Theorem 4.6 (, `\eqref{D_a2}`, `lines 1214–1331`):
    `eq_autonomizedControlSet_of_interior_nonempty`,
    `existsUnique_isAutonomizedControlSet_interior_nonempty`,
    `closure_fiberwiseAdd_stableCoreBundle_centerUnstableBundle_eq`,
    `autonomizedControlSet_spectral_sandwich`,
    `not_isBounded_interior_autonomizedControlSet_iff`,
    `not_isBounded_interior_autonomizedControlSet_iff_centerFiber_ne_bot`,
    `not_isBounded_interior_autonomizedControlSet_iff_zero_mem_floquetExponents`,
    `not_isBounded_interior_autonomizedControlSet_iff_exists_charpoly_root_norm_one`,
    `isBounded_autonomizedControlSet_iff_centerFiber_eq_bot`,
    `autonomizedControlSet_characterization`.
  - Non-vacuity witness: `mixed_periodic_controlSet_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Module Module.End Polynomial Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Control sets of the autonomized periodic linear control system -/

/-- Fiber-scaling homeomorphism `(τ, x) ↦ (τ, α • x)` on `AddCircle T × X` for `α ≠ 0`. -/
noncomputable def scaleStateHomeomorph (T : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (α : ℝ) (hα : α ≠ 0) : (AddCircle T × X) ≃ₜ (AddCircle T × X) where
  toFun p := (p.1, α • p.2)
  invFun p := (p.1, α⁻¹ • p.2)
  left_inv p := by ext <;> simp [inv_smul_smul₀ hα]
  right_inv p := by ext <;> simp [smul_inv_smul₀ hα]
  continuous_toFun := continuous_fst.prodMk (continuous_const.smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_const.smul continuous_snd)

@[simp] theorem scaleStateHomeomorph_apply (T : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (α : ℝ) (hα : α ≠ 0) (p : AddCircle T × X) :
    scaleStateHomeomorph T α hα p = (p.1, α • p.2) := by rfl

section AutonomizedControlSetDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Control set of the autonomized periodic linear control system on `AddCircle T × E` with
admissible controls in `admissibleControls U`. -/
def IsAutonomizedControlSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (D : Set (AddCircle T × E)) : Prop :=
  IsControlSet (fun t p u ↦ autonomizedTrajectory A B T p u t) (admissibleControls U) D

theorem isAutonomizedControlSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (D : Set (AddCircle T × E)) :
    IsAutonomizedControlSet A B U T D =
      IsControlSet (fun t p u ↦ autonomizedTrajectory A B T p u t) (admissibleControls U) D := by
  rfl

/-- Agreement between `sysReachableFrom` of `autonomizedTrajectory` and
`autonomizedReachableFrom`. -/
@[simp] theorem sysReachableFrom_autonomizedTrajectory_eq (A : ℝ → E →L[ℝ] E)
    (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ) [Fact (0 < T)] (p : AddCircle T × E) :
    sysReachableFrom (fun t q u ↦ autonomizedTrajectory A B T q u t) (admissibleControls U) p =
      autonomizedReachableFrom A B U T p := by
  ext q; simp [mem_sysReachableFrom_iff, mem_autonomizedReachableFrom_iff]

/-- Agreement between `sysControllableTo` of `autonomizedTrajectory` and
`autonomizedControllableTo`. -/
@[simp] theorem sysControllableTo_autonomizedTrajectory_eq (A : ℝ → E →L[ℝ] E)
    (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ) [Fact (0 < T)] (p : AddCircle T × E) :
    sysControllableTo (fun t q u ↦ autonomizedTrajectory A B T q u t) (admissibleControls U) p =
      autonomizedControllableTo A B U T p := by
  ext q; simp [mem_sysControllableTo_iff, mem_autonomizedControllableTo_iff]

/-- Explicit characterization of `IsAutonomizedControlSet`: nonemptiness, forward control
viability, mutual approximate controllability, and maximality with respect to inclusion. -/
theorem isAutonomizedControlSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {T : ℝ} [Fact (0 < T)] {D : Set (AddCircle T × E)} :
    IsAutonomizedControlSet A B U T D ↔
      D.Nonempty ∧
      (∀ p ∈ D, ∃ u ∈ admissibleControls U, ∀ t ≥ (0 : ℝ),
        autonomizedTrajectory A B T p u t ∈ D) ∧
      (∀ p ∈ D, D ⊆ closure (autonomizedReachableFrom A B U T p)) ∧
      (∀ D' : Set (AddCircle T × E), D ⊆ D' →
        (∀ p ∈ D', ∃ u ∈ admissibleControls U, ∀ t ≥ (0 : ℝ),
          autonomizedTrajectory A B T p u t ∈ D') →
        (∀ p ∈ D', D' ⊆ closure (autonomizedReachableFrom A B U T p)) → D' = D) := by
  simp only [isAutonomizedControlSet_def, isControlSet_iff,
    sysReachableFrom_autonomizedTrajectory_eq]

/-- The candidate control set `D^a = closure (R^a(0, 0)) ∩ C^a(0, 0)` around `(0, 0)` on
`AddCircle T × E`. -/
def autonomizedControlSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] : Set (AddCircle T × E) :=
  closure (autonomizedReachableFrom A B U T (0, 0)) ∩ autonomizedControllableTo A B U T (0, 0)

theorem autonomizedControlSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] :
    autonomizedControlSet A B U T =
      closure (autonomizedReachableFrom A B U T (0, 0)) ∩
        autonomizedControllableTo A B U T (0, 0) := by rfl

@[simp] theorem mem_autonomizedControlSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {T : ℝ} [Fact (0 < T)] {p : AddCircle T × E} :
    p ∈ autonomizedControlSet A B U T ↔
      p ∈ closure (autonomizedReachableFrom A B U T (0, 0)) ∧
        p ∈ autonomizedControllableTo A B U T (0, 0) := by rfl

private lemma continuous_controlTrajectory_joint_shift {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {u : ℝ → F} (hA : LocallyIntegrable A volume)
    (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume) (t : ℝ) :
    Continuous fun q : ℝ × E ↦ controlTrajectory A B q.1 q.2 u (q.1 + t) := by
  have hc0 : Continuous (controlTrajectory A B 0 (0 : E) u) := by
    rw [show controlTrajectory A B 0 (0 : E) u =
        ODE.l1VariationOfConstants A (fun s ↦ B s (u s)) 0 0
      from funext (controlTrajectory_def A B 0 0 u), continuous_iff_continuousAt]
    intro r
    have hcont := (ODE.absolutelyContinuousOnInterval_l1VariationOfConstants
      hA hBu 0 (0 : E) (r - 1) (r + 1)).continuousOn
    rw [uIcc_of_le (by linarith)] at hcont
    exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have heq : (fun q : ℝ × E ↦ controlTrajectory A B q.1 q.2 u (q.1 + t)) = fun q : ℝ × E ↦
      ODE.l1LinearPropagator A (q.1 + t) q.1 q.2 + (controlTrajectory A B 0 0 u (q.1 + t) -
        ODE.l1LinearPropagator A (q.1 + t) q.1 (controlTrajectory A B 0 0 u q.1)) := by
    ext1 ⟨s, y⟩; have hcomp := controlTrajectory_comp hA hBu 0 s (0 : E) (s + t)
    rw [controlTrajectory_eq_propagator_add_zero] at hcomp
    rw [controlTrajectory_eq_propagator_add_zero, eq_sub_of_add_eq' hcomp]
  have hst : Continuous fun q : ℝ × E ↦ q.1 + t := continuous_fst.add continuous_const
  have hprop : Continuous fun q : ℝ × E ↦ ODE.l1LinearPropagator A (q.1 + t) q.1 :=
    (ODE.continuous_l1LinearPropagator hA).comp (hst.prodMk continuous_fst)
  rw [heq]; exact (hprop.clm_apply continuous_snd).add
    ((hc0.comp hst).sub (hprop.clm_apply (hc0.comp continuous_fst)))

private lemma exists_shift_autonomizedTrajectory_coe {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (s : ℝ) (y : E) (t : ℝ)
    {u : ℝ → F} (hu : u ∈ admissibleControls U) :
    ∃ u' ∈ admissibleControls U, autonomizedTrajectory A B T ((s : AddCircle T), y) u' t =
      (phaseShift T t (s : AddCircle T), controlTrajectory A B s y u (s + t)) := by
  let s₁ : ℝ := phaseRep T (s : AddCircle T)
  obtain ⟨k, hk⟩ := coe_eq_iff_exists_int_mul_period.mp (rfl : (s : AddCircle T) = _)
  refine ⟨fun r ↦ u (r + (k : ℝ) * T), shift_mem_admissibleControls hu ((k : ℝ) * T), ?_⟩
  rw [autonomizedTrajectory_def]; dsimp only; congr 1
  rw [← controlTrajectory_add_int_mul_period hA hAper hBper k s₁ y u (s₁ + t),
    show s₁ + (k : ℝ) * T = s from hk.symm,
    show s₁ + t + (k : ℝ) * T = s + t by dsimp only [s₁] at hk ⊢; linarith]

/-- Intermediate-time step continuation for `autonomizedTrajectory` under `T`-periodicity. -/
theorem exists_step_autonomizedTrajectory {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (p : AddCircle T × E) (t₁ t : ℝ) {u : ℝ → F} (hu : u ∈ admissibleControls U) :
    ∃ u' ∈ admissibleControls U,
      autonomizedTrajectory A B T (autonomizedTrajectory A B T p u t) u' (t₁ - t) =
        autonomizedTrajectory A B T p u t₁ := by
  let s₀ := phaseRep T p.1
  let y₁ := controlTrajectory A B s₀ p.2 u (s₀ + t)
  have hp_eq : autonomizedTrajectory A B T p u t = (((s₀ + t : ℝ) : AddCircle T), y₁) := by
    rw [autonomizedTrajectory_def, phaseShift_def, ← coe_phaseRep T p.1, AddCircle.coe_add,
      coe_phaseRep]
  obtain ⟨u', hu', htraj⟩ :=
    exists_shift_autonomizedTrajectory_coe hA hAper hBper (s₀ + t) y₁ (t₁ - t) hu
  refine ⟨u', hu', ?_⟩
  rw [hp_eq, htraj, autonomizedTrajectory_def]; refine Prod.ext ?_ ?_
  · rw [phaseShift_def, ← AddCircle.coe_add, phaseShift_def, ← coe_phaseRep T p.1,
      ← AddCircle.coe_add, add_assoc, add_sub_cancel]
  · dsimp only [y₁, s₀]; rw [show phaseRep T p.1 + t + (t₁ - t) = phaseRep T p.1 + t₁ by ring]
    exact controlTrajectory_comp hA
      (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1)
      (phaseRep T p.1) (phaseRep T p.1 + t) p.2 (phaseRep T p.1 + t₁)

/-- Neighborhood control-approximation property of `autonomizedTrajectory` across the branch-cut
jump of `phaseRep` at `0 ∈ AddCircle T`. -/
theorem eventually_nhds_autonomizedTrajectory {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (p : AddCircle T × E) (t : ℝ) {u : ℝ → F} (hu : u ∈ admissibleControls U)
    {V : Set (AddCircle T × E)} (hV : V ∈ 𝓝 (autonomizedTrajectory A B T p u t)) :
    ∀ᶠ z in 𝓝 p, ∃ u' ∈ admissibleControls U, autonomizedTrajectory A B T z u' t ∈ V := by
  let s₀ : ℝ := phaseRep T p.1
  let Ψ : ℝ × E → AddCircle T × E := fun q ↦
    (phaseShift T t (q.1 : AddCircle T), controlTrajectory A B q.1 q.2 u (q.1 + t))
  have hΨ_cont : Continuous Ψ :=
    ((continuous_phaseShift T).comp
      (continuous_const.prodMk ((AddCircle.continuous_mk' T).comp continuous_fst))).prodMk
      (continuous_controlTrajectory_joint_shift hA
        (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1) t)
  have hΨ_p : Ψ (s₀, p.2) = autonomizedTrajectory A B T p u t := by
    dsimp only [Ψ, s₀]; rw [coe_phaseRep, autonomizedTrajectory_def]
  obtain ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩ :=
    mem_nhds_prod_iff.mp (hΨ_cont.continuousAt.preimage_mem_nhds (hΨ_p.symm ▸ hV))
  obtain ⟨U₁, hU₁_sub, hU₁_open, hs₀_U₁⟩ := mem_nhds_iff.mp hW₁_nhds
  obtain ⟨U₂, hU₂_sub, hU₂_open, hp₂_U₂⟩ := mem_nhds_iff.mp hW₂_nhds
  have hopen : IsOpen ((((↑) : ℝ → AddCircle T) '' U₁) ×ˢ U₂) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap U₁ hU₁_open).prod hU₂_open
  refine Filter.Eventually.mono (hopen.mem_nhds ⟨⟨s₀, hs₀_U₁, coe_phaseRep T p.1⟩, hp₂_U₂⟩) ?_
  rintro ⟨_, y⟩ ⟨⟨s, hs, rfl⟩, hy⟩
  obtain ⟨u', hu', htraj⟩ := exists_shift_autonomizedTrajectory_coe hA hAper hBper s y t hu
  have hmemV : Ψ (s, y) ∈ V := hW_sub ⟨hU₁_sub hs, hU₂_sub hy⟩
  exact ⟨u', hu', by rwa [htraj]⟩

/-- Homogeneity of `autonomizedTrajectory` under simultaneous scaling of state and control. -/
theorem autonomizedTrajectory_scale_state (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (α : ℝ) (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) :
    autonomizedTrajectory A B T (p.1, α • p.2) (α • u) t =
      ((autonomizedTrajectory A B T p u t).1, α • (autonomizedTrajectory A B T p u t).2) := by
  rw [autonomizedTrajectory_def, autonomizedTrajectory_def, controlTrajectory_smul]

end AutonomizedControlSetDefs

/-! ### 2. Control set around `(0, 0)` and zero-section interiority -/

section PointControlSet

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}

/-- Under unconstrained controllability and `0 ∈ interior U`, the zero section
`AddCircle T × {0}` lies in `interior (autonomizedControlSet A B U T)`. -/
theorem univ_prod_zero_subset_interior_autonomizedControlSet
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
      interior (autonomizedControlSet A B U T) := by
  rw [autonomizedControlSet_def, interior_inter]
  exact subset_inter
    ((univ_prod_zero_subset_interior_autonomizedReachableFrom hA hB hAper hBper hU_0 hctrl 0).trans
      (interior_mono subset_closure))
    (univ_prod_zero_subset_interior_autonomizedControllableTo hA hB hAper hBper hU_0 hctrl 0)

/-- Every point `(τ, 0)` on the zero section belongs to
`interior (autonomizedControlSet A B U T)`. -/
theorem zero_section_mem_interior_autonomizedControlSet
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) (τ : AddCircle T) :
    (τ, (0 : Euc d)) ∈ interior (autonomizedControlSet A B U T) :=
  univ_prod_zero_subset_interior_autonomizedControlSet
    hA hB hAper hBper hU_0 hctrl ⟨mem_univ τ, rfl⟩

/-- Nonemptiness of `interior (autonomizedControlSet A B U T)`. -/
theorem nonempty_interior_autonomizedControlSet
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    (interior (autonomizedControlSet A B U T)).Nonempty :=
  ⟨(0, 0), zero_section_mem_interior_autonomizedControlSet hA hB hAper hBper hU_0 hctrl 0⟩

/-- Under unconstrained controllability and `0 ∈ interior U`, `autonomizedControlSet A B U T` is
a control set of the autonomized periodic linear control system. -/
theorem isAutonomizedControlSet_autonomizedControlSet
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    IsAutonomizedControlSet A B U T (autonomizedControlSet A B U T) := by
  rw [isAutonomizedControlSet_def, autonomizedControlSet_def,
    ← sysReachableFrom_autonomizedTrajectory_eq, ← sysControllableTo_autonomizedTrajectory_eq]
  have h0_reach : ((0 : AddCircle T), (0 : Euc d)) ∈
      interior (sysReachableFrom (fun t p u ↦ autonomizedTrajectory A B T p u t)
        (admissibleControls U) (0, 0)) := by
    rw [sysReachableFrom_autonomizedTrajectory_eq]
    exact univ_prod_zero_subset_interior_autonomizedReachableFrom hA hB hAper hBper hU_0 hctrl 0
      ⟨mem_univ 0, rfl⟩
  have h0_ctrl : ((0 : AddCircle T), (0 : Euc d)) ∈
      interior (sysControllableTo (fun t p u ↦ autonomizedTrajectory A B T p u t)
        (admissibleControls U) (0, 0)) := by
    rw [sysControllableTo_autonomizedTrajectory_eq]
    exact univ_prod_zero_subset_interior_autonomizedControllableTo hA hB hAper hBper hU_0 hctrl 0
      ⟨mem_univ 0, rfl⟩
  refine isControlSet_closure_reachable_inter_controllable_of_nhds
    (fun p _ ht₁ _ _ hu₁ hu₂ ↦ exists_concat_autonomizedTrajectory hA hB hAper hBper p ht₁ hu₁ hu₂)
    (fun p t₁ t _ _ _ hu ↦ exists_step_autonomizedTrajectory hA hB hAper hBper p t₁ t hu)
    (fun p t _ _ hu _ hV ↦ eventually_nhds_autonomizedTrajectory hA hB hAper hBper p t hu hV)
    (subset_closure (interior_subset h0_reach)) h0_ctrl
    ⟨0, zero_mem_admissibleControls (interior_subset hU_0), fun t _ ↦ ?_⟩
  rw [sysReachableFrom_autonomizedTrajectory_eq, sysControllableTo_autonomizedTrajectory_eq]
  have hzero_traj : autonomizedTrajectory A B T (0, 0) 0 t = (phaseShift T t 0, 0) := by
    rw [autonomizedTrajectory_def]; ext <;> simp [controlTrajectory_zero_control]
  rw [hzero_traj]
  exact interior_subset (zero_section_mem_interior_autonomizedControlSet
    hA hB hAper hBper hU_0 hctrl (phaseShift T t 0))

end PointControlSet

/-! ### 3. Uniqueness, spectral Whitney-sum sandwich, and unboundedness equivalence -/

section UniquenessAndSpectralSandwich

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}

private lemma scaleStateHomeomorph_image_viable_and_approx (hU_conv : Convex ℝ U)
    (h0U : (0 : Euc m) ∈ U) {T : ℝ} [Fact (0 < T)] {E : Set (AddCircle T × Euc d)}
    (hE : IsAutonomizedControlSet A B U T E) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    let hS := scaleStateHomeomorph T (X := Euc d) α hα.1.ne'
    IsControlViable (fun t p u ↦ autonomizedTrajectory A B T p u t)
        (admissibleControls U) (hS '' E) ∧
      IsApproxControllableSet (fun t p u ↦ autonomizedTrajectory A B T p u t)
        (admissibleControls U) (hS '' E) := by
  intro hS; obtain ⟨_, hE_viab, hE_approx, _⟩ := isAutonomizedControlSet_iff.mp hE
  have hreach_sub (p : AddCircle T × Euc d) :
      hS '' autonomizedReachableFrom A B U T p ⊆ autonomizedReachableFrom A B U T (hS p) := by
    rintro _ ⟨q, hq, rfl⟩; rcases mem_autonomizedReachableFrom_iff.mp hq with ⟨t, ht, hqt⟩
    rcases mem_autonomizedReachableSet_iff.mp hqt with ⟨u, hu, rfl⟩
    exact mem_autonomizedReachableFrom_iff.mpr ⟨t, ht, mem_autonomizedReachableSet_iff.mpr
      ⟨α • u, smul_mem_admissibleControls hU_conv h0U hu ⟨hα.1.le, hα.2⟩,
        autonomizedTrajectory_scale_state A B T α p u t⟩⟩
  rw [isControlViable_def, isApproxControllableSet_def]; refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hpE, rfl⟩; obtain ⟨u, hu, htraj⟩ := hE_viab p hpE
    exact ⟨α • u, smul_mem_admissibleControls hU_conv h0U hu ⟨hα.1.le, hα.2⟩, fun t ht ↦
      ⟨autonomizedTrajectory A B T p u t, htraj t ht,
        (autonomizedTrajectory_scale_state A B T α p u t).symm⟩⟩
  · rintro _ ⟨p, hpE, rfl⟩; rw [sysReachableFrom_autonomizedTrajectory_eq]
    exact (image_mono (hE_approx p hpE)).trans
      ((hS.image_closure _).subset.trans (closure_mono (hreach_sub p)))

/-- Every control set `E` with nonempty interior of the autonomized periodic linear control system
coincides with `autonomizedControlSet A B U T`. -/
theorem eq_autonomizedControlSet_of_interior_nonempty
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B)
    {E : Set (AddCircle T × Euc d)} (hE : IsAutonomizedControlSet A B U T E)
    (hne : (interior E).Nonempty) : E = autonomizedControlSet A B U T := by
  classical
  let φ := fun t (p : AddCircle T × Euc d) u ↦ autonomizedTrajectory A B T p u t
  let 𝒲 := admissibleControls U
  obtain ⟨p₀, hp₀⟩ := hne
  have hex (α : Ioc (0 : ℝ) 1) : ∃ D : Set (AddCircle T × Euc d),
      scaleStateHomeomorph T α.1 α.2.1.ne' '' E ⊆ D ∧ IsControlSet φ 𝒲 D := by
    obtain ⟨hviab, happrox⟩ :=
      scaleStateHomeomorph_image_viable_and_approx hU_conv (interior_subset hU_0) hE α.2
    exact exists_isControlSet_superset ((isAutonomizedControlSet_iff.mp hE).1.image _) hviab happrox
  let D : ℝ → Set (AddCircle T × Euc d) := fun α ↦
    if α = 1 then E else if hα : α ∈ Ioc (0 : ℝ) 1 then Classical.choose (hex ⟨α, hα⟩) else ∅
  have hD_cs : ∀ α ∈ Ioc (0 : ℝ) 1, IsControlSet φ 𝒲 (D α) := fun α hα ↦ by
    dsimp only [D]; split_ifs
    · rwa [← isAutonomizedControlSet_def]
    · exact (Classical.choose_spec (hex ⟨α, hα⟩)).2
  have hD_sub : ∀ α (hα : α ∈ Ioc (0 : ℝ) 1),
      scaleStateHomeomorph T α hα.1.ne' '' E ⊆ D α := fun α hα ↦ by
    dsimp only [D]; split_ifs with h1
    · subst h1; rintro _ ⟨q, hq, rfl⟩; simpa only [scaleStateHomeomorph_apply, one_smul] using hq
    · exact (Classical.choose_spec (hex ⟨α, hα⟩)).1
  let γ : ℝ → AddCircle T × Euc d := fun α ↦ (p₀.1, α • p₀.2)
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn
  have hγ₀ : γ 0 ∈ interior (autonomizedControlSet A B U T) := by
    dsimp only [γ]; rw [zero_smul]
    exact zero_section_mem_interior_autonomizedControlSet hA hB hAper hBper hU_0 hctrl p₀.1
  have hγ_mem : ∀ α ∈ Ioc (0 : ℝ) 1, γ α ∈ interior (D α) := fun α hα ↦ by
    let hS := scaleStateHomeomorph T (X := Euc d) α hα.1.ne'
    have hmem_img : γ α ∈ hS '' interior E := ⟨p₀, hp₀, rfl⟩
    rw [hS.image_interior] at hmem_img; exact interior_mono (hD_sub α hα) hmem_img
  have htrans : ∀ x y, y ∈ sysReachableFrom φ 𝒲 x →
      sysReachableFrom φ 𝒲 y ⊆ sysReachableFrom φ 𝒲 x := fun _ _ hxy _ hyz ↦ by
    rw [sysReachableFrom_autonomizedTrajectory_eq] at hxy hyz ⊢
    exact autonomizedReachableFrom_trans hA hB hAper hBper hxy hyz
  have hD₀ : IsControlSet φ 𝒲 (autonomizedControlSet A B U T) := by
    rw [← isAutonomizedControlSet_def]
    exact isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl
  simpa only [D, ↓reduceIte] using
    IsControlSet.eq_of_continuous_curve_tendsto_interior hγ_cont hD₀ hγ₀ hD_cs hγ_mem htrans

/-- Existence and uniqueness of a control set with nonempty interior for the autonomized periodic
linear control system. -/
theorem existsUnique_isAutonomizedControlSet_interior_nonempty
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ∃! D : Set (AddCircle T × Euc d),
      IsAutonomizedControlSet A B U T D ∧ (interior D).Nonempty :=
  ⟨autonomizedControlSet A B U T,
    ⟨isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl,
      nonempty_interior_autonomizedControlSet hA hB hAper hBper hU_0 hctrl⟩,
    fun _ ⟨hD, hne⟩ ↦
      eq_autonomizedControlSet_of_interior_nonempty hA hB hAper hBper hU_conv hU_0 hctrl hD hne⟩

private lemma proj_eq_self_of_add_id {P Q : Euc d →L[ℝ] Euc d}
    (hPQ : P + Q = ContinuousLinearMap.id ℝ (Euc d)) {x : Euc d} (hQx : Q x = 0) : P x = x := by
  simpa only [add_apply, ContinuousLinearMap.id_apply, hQx, add_zero] using DFunLike.congr_fun hPQ x

/-- Topological closedness of `stableBundle A hA T hAper` in `AddCircle T × ℝ^d`. -/
theorem isClosed_stableBundle (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) : IsClosed (stableBundle A hA T hAper) := by
  have heq : stableBundle A hA T hAper =
      {p : AddCircle T × Euc d | centerUnstableProjAt A hA T hAper p.1 p.2 = 0} := by
    ext ⟨τ, x⟩; rw [mem_stableBundle_iff, ← ker_centerUnstableProjAt, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, mem_ofPred_eq]
  rw [heq]; exact isClosed_eq
    (((continuous_centerUnstableProjAt A hA T hAper).comp continuous_fst).clm_apply continuous_snd)
    continuous_const

/-- Closure commutation for the Whitney sum of `stableCoreBundle` and `centerUnstableBundle` on
`AddCircle T × ℝ^d`: `closure (𝒦⁻ ⊕ ℰ⁺,⁰) = closure 𝒦⁻ ⊕ ℰ⁺,⁰`. -/
theorem closure_fiberwiseAdd_stableCoreBundle_centerUnstableBundle_eq
    (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) :
    closure (fiberwiseAdd (stableCoreBundle A B U hA T hAper)
      (centerUnstableBundle A hA T hAper)) =
      fiberwiseAdd (closure (stableCoreBundle A B U hA T hAper))
        (centerUnstableBundle A hA T hAper) := by
  refine Subset.antisymm ?_ ?_
  · let projSt : AddCircle T × Euc d → AddCircle T × Euc d :=
      fun p ↦ (p.1, stableProjAt A hA T hAper p.1 p.2)
    have hcont : Continuous projSt := continuous_fst.prodMk
      (((continuous_stableProjAt A hA T hAper).comp continuous_fst).clm_apply continuous_snd)
    have himg : projSt '' fiberwiseAdd (stableCoreBundle A B U hA T hAper)
        (centerUnstableBundle A hA T hAper) ⊆ stableCoreBundle A B U hA T hAper := by
      rintro _ ⟨⟨σ, z⟩, hz, rfl⟩; rcases mem_fiberwiseAdd_iff.mp hz with ⟨b, c, hb_core, hc_cu, rfl⟩
      have hb_st : b ∈ stableFiber A hA T hAper σ :=
        (mem_stableCoreSlice_iff.mp (mem_stableCoreBundle_iff.mp hb_core)).2
      have hb_proj : stableProjAt A hA T hAper σ b = b :=
        proj_eq_self_of_add_id (stableProjAt_add_centerUnstableProjAt A hA T hAper σ)
          (LinearMap.mem_ker.mp (by rwa [ker_centerUnstableProjAt]))
      have hc_proj : stableProjAt A hA T hAper σ c = 0 :=
        LinearMap.mem_ker.mp (by rw [ker_stableProjAt]; exact mem_centerUnstableBundle_iff.mp hc_cu)
      dsimp only [projSt]; rw [map_add, hb_proj, hc_proj, add_zero]; exact hb_core
    rintro ⟨τ, z⟩ hz_cl
    have hsum : stableProjAt A hA T hAper τ z + centerUnstableProjAt A hA T hAper τ z = z := by
      simpa only [add_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (stableProjAt_add_centerUnstableProjAt A hA T hAper τ) z
    exact mem_fiberwiseAdd_iff.mpr ⟨_, _,
      closure_mono himg (image_closure_subset_closure_image hcont ⟨(τ, z), hz_cl, rfl⟩),
      mem_centerUnstableBundle_iff.mpr
        (range_centerUnstableProjAt A hA T hAper τ ▸ LinearMap.mem_range_self _ z), hsum⟩
  · rintro ⟨τ, z⟩ hz; rcases mem_fiberwiseAdd_iff.mp hz with ⟨b, c, hb_cl, hc_cu_b, rfl⟩
    have hc_cu : c ∈ centerUnstableFiber A hA T hAper τ := mem_centerUnstableBundle_iff.mp hc_cu_b
    let Φ : AddCircle T × Euc d → AddCircle T × Euc d :=
      fun p ↦ (p.1, p.2 + centerUnstableProjAt A hA T hAper p.1 c)
    have hΦ_cont : Continuous Φ := continuous_fst.prodMk (continuous_snd.add
      (((continuous_centerUnstableProjAt A hA T hAper).comp continuous_fst).clm_apply
        continuous_const))
    have hΦ_img : Φ '' stableCoreBundle A B U hA T hAper ⊆
        fiberwiseAdd (stableCoreBundle A B U hA T hAper) (centerUnstableBundle A hA T hAper) := by
      rintro _ ⟨⟨σ, y⟩, hy, rfl⟩
      exact mem_fiberwiseAdd_iff.mpr ⟨y, centerUnstableProjAt A hA T hAper σ c, hy,
        mem_centerUnstableBundle_iff.mpr
          (range_centerUnstableProjAt A hA T hAper σ ▸ LinearMap.mem_range_self _ c), rfl⟩
    have hc_fix : centerUnstableProjAt A hA T hAper τ c = c :=
      proj_eq_self_of_add_id
        (add_comm (stableProjAt A hA T hAper τ) _ ▸
          stableProjAt_add_centerUnstableProjAt A hA T hAper τ)
        (LinearMap.mem_ker.mp (by rwa [ker_stableProjAt]))
    have hΦ_b : Φ (τ, b) = (τ, b + c) := by dsimp only [Φ]; rw [hc_fix]
    exact hΦ_b ▸ closure_mono hΦ_img
      (image_closure_subset_closure_image hΦ_cont ⟨(τ, b), hb_cl, rfl⟩)

private lemma skewFlow_d_period_eq (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (τ : AddCircle T) (x : Euc d) :
    skewFlow A hA T hAper ((d : ℤ) * T) (τ, x) = (τ, dPeriodPropagator A hA T hAper τ x) := by
  rw [skewFlow_def, phaseShift_int_mul, Int.cast_natCast, ← dPeriodPropagator_def]

/-- Spectral Whitney-sum sandwich characterization of `interior (autonomizedControlSet A B U T)`
and `autonomizedControlSet A B U T`:
`Y(·) 𝒦⁻ ⊕ ℰ⁰ ⊕ Y(·)⁻¹ 𝒦⁺ ⊆ interior D^a ⊆ D^a ⊆ Y(·)⁻¹ (closure 𝒦⁻) ⊕ ℰ⁰ ⊕ Y(·) 𝒦⁺`. -/
theorem autonomizedControlSet_spectral_sandwich
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    fiberwiseAdd
        (fiberwiseAdd
          (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
            (stableCoreBundle A B U hA T hAper))
          (centerBundle A hA T hAper))
        (fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
          (unstableCoreBundle A B U hA T hAper)) ⊆
      interior (autonomizedControlSet A B U T) ∧
    interior (autonomizedControlSet A B U T) ⊆ autonomizedControlSet A B U T ∧
    autonomizedControlSet A B U T ⊆
      fiberwiseAdd
        (fiberwiseAdd
          (fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
            (closure (stableCoreBundle A B U hA T hAper)))
          (centerBundle A hA T hAper))
        (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
          (unstableCoreBundle A B U hA T hAper)) := by
  obtain ⟨_, hr_lower, hr_upper, _, _, _⟩ :=
    autonomizedReachableFrom_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  obtain ⟨_, hc_lower, hc_upper, _, _, _⟩ :=
    autonomizedControllableTo_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  have hY_st (τ : AddCircle T) (v : Euc d) :
      dPeriodPropagator A hA T hAper τ v ∈ stableFiber A hA T hAper τ ↔
        v ∈ stableFiber A hA T hAper τ := by
    simpa only [skewFlow_d_period_eq hA hAper, mem_stableBundle_iff] using
      skewFlow_mem_stableBundle_iff A hA T hAper ((d : ℤ) * T) (τ, v)
  have hY_un (τ : AddCircle T) (v : Euc d) :
      dPeriodPropagator A hA T hAper τ v ∈ unstableFiber A hA T hAper τ ↔
        v ∈ unstableFiber A hA T hAper τ := by
    simpa only [skewFlow_d_period_eq hA hAper, mem_unstableBundle_iff] using
      skewFlow_mem_unstableBundle_iff A hA T hAper ((d : ℤ) * T) (τ, v)
  have hY_cu (τ : AddCircle T) (v : Euc d) :
      dPeriodPropagator A hA T hAper τ v ∈ centerUnstableFiber A hA T hAper τ ↔
        v ∈ centerUnstableFiber A hA T hAper τ := by
    simpa only [skewFlow_d_period_eq hA hAper, mem_centerUnstableBundle_iff] using
      skewFlow_mem_centerUnstableBundle_iff A hA T hAper ((d : ℤ) * T) (τ, v)
  have hY_cs (τ : AddCircle T) (v : Euc d) :
      dPeriodPropagator A hA T hAper τ v ∈ centerStableFiber A hA T hAper τ ↔
        v ∈ centerStableFiber A hA T hAper τ := by
    simpa only [skewFlow_d_period_eq hA hAper, mem_centerStableBundle_iff] using
      skewFlow_mem_centerStableBundle_iff A hA T hAper ((d : ℤ) * T) (τ, v)
  refine ⟨?_, interior_subset, ?_⟩
  · rintro ⟨τ, x⟩ hx
    rcases mem_fiberwiseAdd_iff.mp hx with ⟨x_sc, x_u, hx_sc, hx_u_img, rfl⟩
    rcases mem_fiberwiseAdd_iff.mp hx_sc with ⟨x_s, x_c, hx_s_img, hx_c_b, rfl⟩
    obtain ⟨k_s, hk_s_b, rfl⟩ : ∃ k_s, (τ, k_s) ∈ stableCoreBundle A B U hA T hAper ∧
        dPeriodPropagator A hA T hAper τ k_s = x_s := mem_fiberwiseImage_iff.mp hx_s_img
    obtain ⟨k_u, hk_u_b, rfl⟩ : ∃ k_u, (τ, k_u) ∈ unstableCoreBundle A B U hA T hAper ∧
        (dPeriodPropagator A hA T hAper τ).symm k_u = x_u := mem_fiberwiseImage_iff.mp hx_u_img
    have hx_c : x_c ∈ centerFiber A hA T hAper τ := mem_centerBundle_iff.mp hx_c_b
    have hxs_st : dPeriodPropagator A hA T hAper τ k_s ∈ stableFiber A hA T hAper τ :=
      (hY_st τ k_s).mpr (mem_stableCoreSlice_iff.mp (mem_stableCoreBundle_iff.mp hk_s_b)).2
    have hxu_un : (dPeriodPropagator A hA T hAper τ).symm k_u ∈ unstableFiber A hA T hAper τ := by
      refine (hY_un τ _).mp ?_
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (mem_unstableCoreSlice_iff.mp (mem_unstableCoreBundle_iff.mp hk_u_b)).2
    rw [autonomizedControlSet_def, interior_inter]
    exact ⟨interior_mono subset_closure (hr_lower (mem_fiberwiseAdd_iff.mpr
      ⟨_, _, hx_s_img, mem_centerUnstableBundle_iff.mpr
        (centerFiber_sup_unstableFiber A hA T hAper τ ▸ Submodule.add_mem_sup hx_c hxu_un),
        (add_assoc _ _ _).symm⟩)),
      hc_lower (mem_fiberwiseAdd_iff.mpr ⟨_, _, mem_centerStableBundle_iff.mpr
        (stableFiber_sup_centerFiber A hA T hAper τ ▸ Submodule.add_mem_sup hxs_st hx_c),
        hx_u_img, rfl⟩)⟩
  · rintro ⟨τ, x⟩ hx; obtain ⟨hx_cl_r, hx_c⟩ := mem_autonomizedControlSet_iff.mp hx
    let Y := dPeriodPropagator A hA T hAper τ
    have hYx_cl : (τ, Y x) ∈ fiberwiseAdd (closure (stableCoreBundle A B U hA T hAper))
        (centerUnstableBundle A hA T hAper) := by
      rw [← closure_fiberwiseAdd_stableCoreBundle_centerUnstableBundle_eq hA hAper]
      exact closure_mono hr_upper
        (fiberwiseImage_dPeriodPropagator_closure_subset_closure_interior_reachable
          hA hB hAper hBper hU_0 hctrl (mem_fiberwiseImage_iff.mpr ⟨x, hx_cl_r, rfl⟩))
    rcases mem_fiberwiseAdd_iff.mp hYx_cl with ⟨k_s, w_cu, hk_s_cl, hw_cu_b, hYx_eq⟩
    have hYinv_ks_st : Y.symm k_s ∈ stableFiber A hA T hAper τ := by
      refine (hY_st τ _).mp ?_
      simpa only [Y, ContinuousLinearEquiv.apply_symm_apply] using mem_stableBundle_iff.mp
        (closure_minimal stableCoreBundle_subset_stableBundle (isClosed_stableBundle hA hAper)
          hk_s_cl)
    have hYinv_wcu : Y.symm w_cu ∈ centerUnstableFiber A hA T hAper τ := by
      refine (hY_cu τ _).mp ?_
      simpa only [Y, ContinuousLinearEquiv.apply_symm_apply] using
        mem_centerUnstableBundle_iff.mp hw_cu_b
    have hx_split₁ : x = Y.symm k_s + Y.symm w_cu := by rw [← map_add, hYx_eq, Y.symm_apply_apply]
    have hst_fix : stableProjAt A hA T hAper τ (Y.symm k_s) = Y.symm k_s :=
      proj_eq_self_of_add_id (stableProjAt_add_centerUnstableProjAt A hA T hAper τ)
        (LinearMap.mem_ker.mp (by rwa [ker_centerUnstableProjAt]))
    have hst_zero : stableProjAt A hA T hAper τ (Y.symm w_cu) = 0 :=
      LinearMap.mem_ker.mp (by rwa [ker_stableProjAt])
    have hst_x : stableProjAt A hA T hAper τ x = Y.symm k_s := by
      rw [hx_split₁, map_add, hst_fix, hst_zero, add_zero]
    rcases mem_fiberwiseAdd_iff.mp (hc_upper
      (fiberwiseImage_dPeriodPropagator_symm_subset_interior_controllable
        hA hB hAper hBper hU_0 hctrl
        (mem_fiberwiseImage_iff (p := (τ, Y.symm x)).mpr ⟨x, hx_c, rfl⟩))) with
      ⟨w_cs, k_u, hw_cs_b, hk_u_b, hYinvx_eq⟩
    have hY_ku_un : Y k_u ∈ unstableFiber A hA T hAper τ :=
      (hY_un τ k_u).mpr (mem_unstableCoreSlice_iff.mp (mem_unstableCoreBundle_iff.mp hk_u_b)).2
    have hY_wcs : Y w_cs ∈ centerStableFiber A hA T hAper τ :=
      (hY_cs τ w_cs).mpr (mem_centerStableBundle_iff.mp hw_cs_b)
    have hx_split₂ : x = Y w_cs + Y k_u := by rw [← map_add, hYinvx_eq, Y.apply_symm_apply]
    have hun_zero : unstableProjAt A hA T hAper τ (Y w_cs) = 0 :=
      LinearMap.mem_ker.mp (by rwa [ker_unstableProjAt])
    have hun_fix : unstableProjAt A hA T hAper τ (Y k_u) = Y k_u :=
      proj_eq_self_of_add_id
        (add_comm (centerStableProjAt A hA T hAper τ) _ ▸
          centerStableProjAt_add_unstableProjAt A hA T hAper τ)
        (LinearMap.mem_ker.mp (by rwa [ker_centerStableProjAt]))
    have hun_x : unstableProjAt A hA T hAper τ x = Y k_u := by
      rw [hx_split₂, map_add, hun_zero, hun_fix, zero_add]
    have hsum_x : stableProjAt A hA T hAper τ x + centerProjAt A hA T hAper τ x +
        unstableProjAt A hA T hAper τ x = x := by
      simpa only [add_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (stableProjAt_add_centerProjAt_add_unstableProjAt A hA T hAper τ) x
    exact mem_fiberwiseAdd_iff.mpr
      ⟨stableProjAt A hA T hAper τ x + centerProjAt A hA T hAper τ x,
      unstableProjAt A hA T hAper τ x,
      mem_fiberwiseAdd_iff.mpr ⟨stableProjAt A hA T hAper τ x, centerProjAt A hA T hAper τ x,
        mem_fiberwiseImage_iff.mpr ⟨k_s, hk_s_cl, hst_x.symm⟩,
        mem_centerBundle_iff.mpr
          (range_centerProjAt A hA T hAper τ ▸ LinearMap.mem_range_self _ x), rfl⟩,
      mem_fiberwiseImage_iff.mpr ⟨k_u, hk_u_b, hun_x.symm⟩, hsum_x⟩

private lemma isBounded_iff_isBounded_snd {T : ℝ} [Fact (0 < T)] (S : Set (AddCircle T × Euc d)) :
    Bornology.IsBounded S ↔ Bornology.IsBounded (Prod.snd '' S) :=
  ⟨fun hS ↦ by
    obtain ⟨M, hM⟩ := hS.exists_norm_le
    exact isBounded_iff_forall_norm_le.mpr
      ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact (norm_snd_le p).trans (hM p hp)⟩,
   fun hS₂ ↦ ((Bornology.IsBounded.all (Set.univ : Set (AddCircle T))).prod hS₂).subset
     fun p hp ↦ ⟨trivial, p, hp, rfl⟩⟩

private lemma isBounded_fiberwiseAdd {T : ℝ} [Fact (0 < T)]
    {S₁ S₂ : Set (AddCircle T × Euc d)} (h₁ : Bornology.IsBounded S₁)
    (h₂ : Bornology.IsBounded S₂) : Bornology.IsBounded (fiberwiseAdd S₁ S₂) := by
  rw [isBounded_iff_isBounded_snd] at h₁ h₂ ⊢
  obtain ⟨M₁, hM₁⟩ := h₁.exists_norm_le; obtain ⟨M₂, hM₂⟩ := h₂.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨⟨τ, x⟩, hx, rfl⟩; rcases mem_fiberwiseAdd_iff.mp hx with ⟨x₁, x₂, hx₁, hx₂, rfl⟩
  exact (norm_add_le x₁ x₂).trans (add_le_add (hM₁ x₁ ⟨(τ, x₁), hx₁, rfl⟩)
    (hM₂ x₂ ⟨(τ, x₂), hx₂, rfl⟩))

private lemma isBounded_fiberwiseImage_clm {T : ℝ} [Fact (0 < T)]
    {L : AddCircle T → Euc d →L[ℝ] Euc d} (hL : Continuous L)
    {S : Set (AddCircle T × Euc d)} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (fiberwiseImage (fun τ x ↦ L τ x) S) := by
  rw [isBounded_iff_isBounded_snd] at hS ⊢
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨M₀, hM₀⟩ := hS.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨max C₀ 0 * max M₀ 0, ?_⟩
  rintro _ ⟨⟨τ, y⟩, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x, (τ, x) ∈ S ∧ L τ x = y := mem_fiberwiseImage_iff.mp hy
  exact ((L τ).le_opNorm x).trans (mul_le_mul ((hC₀ τ (mem_univ τ)).trans (le_max_left C₀ 0))
    ((hM₀ x ⟨(τ, x), hx, rfl⟩).trans (le_max_left M₀ 0)) (norm_nonneg x) (le_max_right C₀ 0))

/-- When `centerFiber A hA T hAper 0 = ⊥`, `autonomizedControlSet A B U T` is bounded. -/
theorem isBounded_autonomizedControlSet_of_centerFiber_eq_bot
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) (hbot : centerFiber A hA T hAper 0 = ⊥) :
    Bornology.IsBounded (autonomizedControlSet A B U T) := by
  obtain ⟨_, _, hupper⟩ :=
    autonomizedControlSet_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  have hK_st : Bornology.IsBounded (closure (stableCoreBundle A B U hA T hAper)) :=
    ((isBounded_iff_isBounded_snd _).mpr
      (isBounded_snd_stableCoreBundle hA hB hAper hBper hU_bdd)).closure
  have hK_un : Bornology.IsBounded (unstableCoreBundle A B U hA T hAper) :=
    (isBounded_iff_isBounded_snd _).mpr
      (isBounded_snd_unstableCoreBundle hA hB hAper hBper hU_bdd (interior_subset hU_0))
  have hC_bdd : Bornology.IsBounded (centerBundle A hA T hAper) := by
    rw [isBounded_iff_isBounded_snd]; refine isBounded_iff_forall_norm_le.mpr ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : p.2 = 0 := by
      by_contra hne; exact ((centerBundle_nontrivial_iff A hA T hAper).mp ⟨p, hp, hne⟩) hbot
    simp [hp0]
  exact (isBounded_fiberwiseAdd
    (isBounded_fiberwiseAdd
      (isBounded_fiberwiseImage_clm (continuous_dPeriodPropagator_symm A hA T hAper) hK_st) hC_bdd)
    (isBounded_fiberwiseImage_clm (continuous_dPeriodPropagator A hA T hAper) hK_un)).subset hupper

/-- `interior (autonomizedControlSet A B U T)` is unbounded if and only if the center subbundle
`centerBundle A hA T hAper` contains a nonzero vector. -/
theorem not_isBounded_interior_autonomizedControlSet_iff
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ¬ Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      ∃ p ∈ centerBundle A hA T hAper, p.2 ≠ 0 := by
  refine ⟨fun hunb ↦ ?_, fun ⟨⟨τ, v⟩, hv_c, hv_ne⟩ hbdd ↦ ?_⟩
  · by_contra htriv
    have hbot : centerFiber A hA T hAper 0 = ⊥ := by
      by_contra hne; exact htriv ((centerBundle_nontrivial_iff A hA T hAper).mpr hne)
    exact hunb ((isBounded_autonomizedControlSet_of_centerFiber_eq_bot
      hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl hbot).subset interior_subset)
  · obtain ⟨hlower, _, _⟩ :=
      autonomizedControlSet_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
    obtain ⟨M₀, hM₀⟩ := ((isBounded_iff_isBounded_snd _).mp hbdd).exists_norm_le
    let M : ℝ := max M₀ 0; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let R : ℝ := (M + 1) / ‖v‖
    have hRv_int : (τ, R • v) ∈ interior (autonomizedControlSet A B U T) :=
      hlower (mem_fiberwiseAdd_iff.mpr ⟨R • v, 0, mem_fiberwiseAdd_iff.mpr ⟨0, R • v,
        mem_fiberwiseImage_iff.mpr ⟨0, mem_stableCoreBundle_iff.mpr
          (zero_mem_stableCoreSlice hA hB hAper hBper hU_0 hctrl τ), map_zero _⟩,
        mem_centerBundle_iff.mpr (Submodule.smul_mem _ R (mem_centerBundle_iff.mp hv_c)),
        zero_add _⟩,
        mem_fiberwiseImage_iff.mpr ⟨0, mem_unstableCoreBundle_iff.mpr
          (zero_mem_unstableCoreSlice hA hB hAper hBper hU_0 hctrl τ), map_zero _⟩, add_zero _⟩)
    have hle : ‖R • v‖ ≤ M := (hM₀ (R • v) ⟨(τ, R • v), hRv_int, rfl⟩).trans (le_max_left M₀ 0)
    have heq : ‖R • v‖ = M + 1 := by
      dsimp only [R]; rw [norm_smul, Real.norm_of_nonneg
        (div_nonneg (by linarith [le_max_right M₀ 0]) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    linarith

/-- Equivalence between unboundedness of `interior (autonomizedControlSet A B U T)` and
`centerFiber A hA T hAper 0 ≠ ⊥`. -/
theorem not_isBounded_interior_autonomizedControlSet_iff_centerFiber_ne_bot
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ¬ Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      centerFiber A hA T hAper 0 ≠ ⊥ :=
  (not_isBounded_interior_autonomizedControlSet_iff
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl).trans (centerBundle_nontrivial_iff A hA T hAper)

/-- Equivalence between unboundedness of `interior (autonomizedControlSet A B U T)` and `0` being
a Floquet exponent of `A`. -/
theorem not_isBounded_interior_autonomizedControlSet_iff_zero_mem_floquetExponents
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ¬ Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      (0 : ℝ) ∈ floquetExponents A hA T hAper :=
  (not_isBounded_interior_autonomizedControlSet_iff
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl).trans
    (centerBundle_nontrivial_iff_zero_mem_floquetExponents A hA T hAper)

/-- Equivalence between unboundedness of `interior (autonomizedControlSet A B U T)` and existence
of a complex characteristic root of modulus `1` of the monodromy operator at `0`. -/
theorem not_isBounded_interior_autonomizedControlSet_iff_exists_charpoly_root_norm_one
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ¬ Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      ∃ μ : ℂ, aeval μ (monodromyAt A hA T hAper 0 : Module.End ℝ (Euc d)).charpoly = 0 ∧
        ‖μ‖ = 1 :=
  (not_isBounded_interior_autonomizedControlSet_iff
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl).trans
    (centerBundle_nontrivial_iff_exists_charpoly_root_norm_one A hA T hAper)

/-- Equivalence between boundedness of `autonomizedControlSet A B U T` and triviality of
`centerFiber A hA T hAper 0`. -/
theorem isBounded_autonomizedControlSet_iff_centerFiber_eq_bot
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    Bornology.IsBounded (autonomizedControlSet A B U T) ↔ centerFiber A hA T hAper 0 = ⊥ := by
  refine ⟨fun hbdd ↦ ?_, isBounded_autonomizedControlSet_of_centerFiber_eq_bot
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl⟩
  by_contra hne
  exact (not_isBounded_interior_autonomizedControlSet_iff_centerFiber_ne_bot
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl).mpr hne (hbdd.subset interior_subset)

/-- Complete characterization of the unique control set `D^a = autonomizedControlSet A B U T`
with nonempty interior on `AddCircle T × ℝ^d`: unique existence, zero-section interiority,
spectral Whitney-sum sandwich, and unboundedness equivalence with nontrivial `ℰ⁰`. -/
theorem autonomizedControlSet_characterization
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    IsAutonomizedControlSet A B U T (autonomizedControlSet A B U T) ∧
    (∀ E : Set (AddCircle T × Euc d),
      IsAutonomizedControlSet A B U T E → (interior E).Nonempty →
        E = autonomizedControlSet A B U T) ∧
    (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
      interior (autonomizedControlSet A B U T) ∧
    fiberwiseAdd
        (fiberwiseAdd
          (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
            (stableCoreBundle A B U hA T hAper))
          (centerBundle A hA T hAper))
        (fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
          (unstableCoreBundle A B U hA T hAper)) ⊆
      interior (autonomizedControlSet A B U T) ∧
    interior (autonomizedControlSet A B U T) ⊆ autonomizedControlSet A B U T ∧
    autonomizedControlSet A B U T ⊆
      fiberwiseAdd
        (fiberwiseAdd
          (fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
            (closure (stableCoreBundle A B U hA T hAper)))
          (centerBundle A hA T hAper))
        (fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
          (unstableCoreBundle A B U hA T hAper)) ∧
    (¬ Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      ∃ p ∈ centerBundle A hA T hAper, p.2 ≠ 0) := by
  obtain ⟨hs₁, hs₂, hs₃⟩ :=
    autonomizedControlSet_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  exact ⟨isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl,
    fun _ hE hne ↦
      eq_autonomizedControlSet_of_interior_nonempty hA hB hAper hBper hU_conv hU_0 hctrl hE hne,
    univ_prod_zero_subset_interior_autonomizedControlSet hA hB hAper hBper hU_0 hctrl,
    hs₁, hs₂, hs₃,
    not_isBounded_interior_autonomizedControlSet_iff hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl⟩

end UniquenessAndSpectralSandwich

/-! ### 4. Three-dimensional mixed-spectrum non-vacuity witness -/

section MixedWitness

private lemma continuous_eq_zero_on_Icc_of_ae_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 3), f t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 3) : f t₀ = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t₀)) (|f t₀| / 2)
    (half_pos (abs_pos.mpr hne))
  let a : ℝ := max 0 (t₀ - δ / 2); let b : ℝ := min 3 (t₀ + δ / 2)
  have hab : a < b := max_lt_iff.mpr
    ⟨lt_min_iff.mpr ⟨by norm_num, by linarith [ht₀.1]⟩,
      lt_min_iff.mpr ⟨by linarith [ht₀.2], by linarith⟩⟩
  have hsub_ne : Icc a b ⊆ {t : ℝ | f t ≠ 0} ∩ Icc (0 : ℝ) 3 := fun t ht ↦ by
    refine ⟨fun hft0 ↦ ?_, (le_max_left 0 _).trans ht.1, ht.2.trans (min_le_left 3 _)⟩
    have hlt := hball (x := t) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (t₀ - δ / 2)).trans ht.1],
        by linarith [ht.2.trans (min_le_right 3 (t₀ + δ / 2))]⟩)
    rw [Real.dist_eq, hft0, zero_sub, abs_neg] at hlt; linarith [abs_nonneg (f t₀)]
  have hnull : volume ({t : ℝ | f t ≠ 0} ∩ Icc (0 : ℝ) 3) = 0 := by
    rw [← Measure.restrict_apply' (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 3))]
    exact ae_iff.mp hae
  have hvol_zero : volume (Icc a b) = 0 := measure_mono_null hsub_ne hnull
  rw [Real.volume_Icc] at hvol_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol_zero

private lemma l1LinearPropagator_const_eigenvector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A₀ : E →L[ℝ] E) {v : E} {μ : ℝ}
    (hv : A₀ v = μ • v) (t t₀ : ℝ) :
    ODE.l1LinearPropagator (fun _ ↦ A₀) t t₀ v = Real.exp (μ * (t - t₀)) • v := by
  let A : ℝ → E →L[ℝ] E := fun _ ↦ A₀
  let y : ℝ → E := fun r ↦ Real.exp (μ * (r - t₀)) • v
  have hy_cont : Continuous y :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const
  have hderiv (s : ℝ) : HasDerivAt y (A s (y s) + 0) s := by
    have hd := (((hasDerivAt_id s).sub_const t₀).const_mul μ).exp.smul_const v
    have hAy : A s (y s) + 0 = (Real.exp (μ * (s - t₀)) * (μ * 1)) • v := by
      dsimp only [A, y]; rw [add_zero, mul_one, map_smul, hv, smul_smul, mul_comm]
    exact hAy ▸ hd
  have hint_eq : ∀ r ∈ Icc (min t₀ t) (max t₀ t),
      y r = v + ∫ s in t₀..r, (A s (y s) + 0) := fun r _ ↦ by
    have hcont_d : Continuous fun s ↦ A s (y s) + (0 : E) :=
      (A₀.continuous.comp hy_cont).add continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_d.intervalIntegrable t₀ r), show y t₀ = v by simp [y], add_sub_cancel]
  have hvoc := (ODE.l1VariationOfConstants_eq_iff_eq_add_intervalIntegral
    (a := min t₀ t) (b := max t₀ t) min_le_max ⟨min_le_left _ _, le_max_left _ _⟩
    (locallyIntegrable_const A₀) (locallyIntegrable_const 0) hy_cont.continuousOn v).mp hint_eq t
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [ODE.l1VariationOfConstants_def] at hvoc
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero] using hvoc.symm

/-- Joint three-dimensional non-vacuity witness for `autonomizedControlSet_characterization` on
`d = 3, m = 1, T = 1` with `A(t) = diag(-1, 0, 1)`, `B(t) = [1, 1, 1]^T`, and
`U = Metric.closedBall 0 1`, simultaneously realizing all hypotheses, nontrivial stable, center,
and unstable fibers at every phase, and an unbounded control-set interior. -/
theorem mixed_periodic_controlSet_witness :
    let A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 0, 1])
    let B : ℝ → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ (Matrix.toEuclideanLin (Matrix.of fun _ _ ↦ (1 : ℝ))).toContinuousLinearMap
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ∃ (hA : LocallyIntegrable A volume) (hAper : Function.Periodic A 1),
      MemLp B ⊤ volume ∧ Function.Periodic B 1 ∧
      Bornology.IsBounded U ∧ Convex ℝ U ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior U ∧
      IsUnconstrainedControllable A B ∧
      IsAutonomizedControlSet A B U 1 (autonomizedControlSet A B U 1) ∧
      (∀ τ : AddCircle (1 : ℝ), stableFiber A hA 1 hAper τ ≠ ⊥) ∧
      (∀ τ : AddCircle (1 : ℝ), centerFiber A hA 1 hAper τ ≠ ⊥) ∧
      (∀ τ : AddCircle (1 : ℝ), unstableFiber A hA 1 hAper τ ≠ ⊥) ∧
      ¬ Bornology.IsBounded (interior (autonomizedControlSet A B U 1)) := by
  intro A B U _
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let A₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 0, 1])
  let B₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin (Matrix.of fun _ _ ↦ (1 : ℝ))).toContinuousLinearMap
  have hA : LocallyIntegrable A volume := locallyIntegrable_const A₀
  have hB : MemLp B ⊤ volume := memLp_top_const B₀
  have hAper : Function.Periodic A 1 := fun _ ↦ rfl
  have hBper : Function.Periodic B 1 := fun _ ↦ rfl
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_closedBall
  have hU_conv : Convex ℝ U := convex_closedBall 0 1
  have hU_0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior U :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k 1
  let lam : Fin 3 → ℝ := ![-1, 0, 1]
  have he_ne (k : Fin 3) : e k ≠ 0 := fun h ↦ by
    simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h
  have hAe (k : Fin 3) : A₀ (e k) = lam k • e k := by
    ext i; fin_cases k <;> fin_cases i <;>
      simp [A₀, e, lam, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hprop (k : Fin 3) (t t₀ : ℝ) :
      ODE.l1LinearPropagator A t t₀ (e k) = Real.exp (lam k * (t - t₀)) • e k :=
    l1LinearPropagator_const_eigenvector A₀ (hAe k) t t₀
  have hB_one : B₀ (EuclideanSpace.single 0 1) = e 0 + e 1 + e 2 := by
    ext i; fin_cases i <;> simp [B₀, e, Matrix.toLpLin_apply]
  have hctrl : IsUnconstrainedControllable A B := by
    rw [isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp
      hA hB hAper hBper zero_lt_one, linearIndependent_brunovskyRowLp_iff]
    intro c hc
    have hc' : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 3),
        c 0 * Real.exp t + c 1 + c 2 * Real.exp (-t) = 0 := by
      rw [show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at hc; refine hc.mono fun t ht ↦ ?_
      have hw := (sum_smul_brunovskyRow_eq_zero_iff A B c t).mp ht (EuclideanSpace.single 0 1)
      change ⟪c, ODE.l1LinearPropagator A 0 t (B₀ (EuclideanSpace.single 0 1))⟫_ℝ = 0 at hw
      rw [hB_one, map_add, map_add, hprop 0 0 t, hprop 1 0 t, hprop 2 0 t,
        show lam 0 * (0 - t) = t by simp [lam], show lam 1 * (0 - t) = 0 by simp [lam],
        show lam 2 * (0 - t) = -t by simp [lam], Real.exp_zero, one_smul, inner_add_right,
        inner_add_right, inner_smul_right, inner_smul_right] at hw
      have hi (k : Fin 3) : ⟪c, e k⟫_ℝ = c k := by simp [e, EuclideanSpace.inner_single_right]
      rw [hi 0, hi 1, hi 2] at hw; linarith
    have hf_cont : Continuous fun t : ℝ ↦ c 0 * Real.exp t + c 1 + c 2 * Real.exp (-t) :=
      ((continuous_const.mul Real.continuous_exp).add continuous_const).add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have h0 := continuous_eq_zero_on_Icc_of_ae_zero hf_cont hc' (t₀ := 0) ⟨by norm_num, by norm_num⟩
    have h1 := continuous_eq_zero_on_Icc_of_ae_zero hf_cont hc' (t₀ := 1) ⟨by norm_num, by norm_num⟩
    have h2 := continuous_eq_zero_on_Icc_of_ae_zero hf_cont hc' (t₀ := 2) ⟨by norm_num, by norm_num⟩
    simp only [Real.exp_zero, mul_one, neg_zero] at h0
    let r : ℝ := Real.exp 1
    have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr zero_lt_one
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    change c 0 * r + c 1 + c 2 * Real.exp (-1) = 0 at h1
    change c 0 * Real.exp 2 + c 1 + c 2 * Real.exp (-2) = 0 at h2
    rw [Real.exp_neg 1] at h1
    rw [Real.exp_neg, show Real.exp 2 = r ^ 2 by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]] at h2
    have eq1 : c 0 * r ^ 2 + c 1 * r + c 2 = 0 := by
      have hm := congrArg (· * r) h1; dsimp only at hm
      rwa [zero_mul, add_mul, add_mul, mul_assoc (c 0), ← sq, mul_assoc (c 2),
        inv_mul_cancel₀ hr_pos.ne', mul_one] at hm
    have eq2 : c 0 * r ^ 4 + c 1 * r ^ 2 + c 2 = 0 := by
      have hm := congrArg (· * r ^ 2) h2; dsimp only at hm
      rw [zero_mul, add_mul, add_mul, mul_assoc (c 2),
        inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), mul_one] at hm; nlinarith
    have hc1_rel : c 0 * (r + 1) + c 1 = 0 :=
      (mul_eq_zero.mp (show (r - 1) * (c 0 * (r + 1) + c 1) = 0 by linarith [h0, eq1])).resolve_left
        (sub_ne_zero.mpr hr_gt.ne')
    have hc2_rel : c 0 * r * (r + 1) + c 1 = 0 :=
      (mul_eq_zero.mp (show r * (r - 1) * (c 0 * r * (r + 1) + c 1) = 0 by
        calc r * (r - 1) * (c 0 * r * (r + 1) + c 1)
            = (c 0 * r ^ 4 + c 1 * r ^ 2 + c 2) - (c 0 * r ^ 2 + c 1 * r + c 2) := by ring
          _ = 0 := by rw [eq2, eq1, sub_self])).resolve_left
        (mul_ne_zero hr_pos.ne' (sub_ne_zero.mpr hr_gt.ne'))
    have hc0 : c 0 = 0 := (mul_eq_zero.mp
      (show c 0 * ((r - 1) * (r + 1)) = 0 by linarith [hc1_rel, hc2_rel])).resolve_right
      (mul_ne_zero (sub_ne_zero.mpr hr_gt.ne') (by linarith))
    have hc1 : c 1 = 0 := by rw [hc0, zero_mul, zero_add] at hc1_rel; exact hc1_rel
    have hc2 : c 2 = 0 := by linarith [h0, hc0, hc1]
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.zero_apply]; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let M₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    monodromyAt A hA 1 hAper (0 : AddCircle (1 : ℝ))
  have hM₀_eig (k : Fin 3) :
      e k ∈ realGenEigenspace (M₀ : Module.End ℝ _) ((Real.exp (lam k) : ℝ) : ℂ) ⊤ := by
    rw [realGenEigenspace_ofReal, Module.End.mem_genEigenspace]; refine ⟨1, le_top, ?_⟩
    rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      sub_eq_zero]
    change (monodromyAt A hA 1 hAper (0 : AddCircle (1 : ℝ))) (e k) = Real.exp (lam k) • e k
    rw [monodromyAt_zero, ODE.l1LinearPropagatorEquiv_apply, hprop k 1 0, sub_zero, mul_one]
  have hnorm_exp (c : ℝ) : ‖((Real.exp c : ℝ) : ℂ)‖ = Real.exp c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos c).le]
  have hst0 : stableFiber A hA 1 hAper 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨e 0, by
    rw [stableFiber_def, stableSubspace_def]
    exact modulusSubspace_mono _ (P := (· = Real.exp (lam 0)))
      (fun _ hr ↦ by rw [hr]; exact Real.exp_lt_one_iff.mpr (by simp [lam]))
      (realGenEigenspace_le_modulusSubspace _ (hnorm_exp (lam 0)) ⊤ (hM₀_eig 0)), he_ne 0⟩
  have hce0 : centerFiber A hA 1 hAper 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨e 1, by
    rw [centerFiber_def, centerSubspace_def]
    exact modulusSubspace_mono _ (P := (· = Real.exp (lam 1)))
      (fun _ hr ↦ by rw [hr]; simp [lam])
      (realGenEigenspace_le_modulusSubspace _ (hnorm_exp (lam 1)) ⊤ (hM₀_eig 1)), he_ne 1⟩
  have hun0 : unstableFiber A hA 1 hAper 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨e 2, by
    rw [unstableFiber_def, unstableSubspace_def]
    exact modulusSubspace_mono _ (P := (· = Real.exp (lam 2)))
      (fun _ hr ↦ by rw [hr]; exact Real.one_lt_exp_iff.mpr (by simp [lam]))
      (realGenEigenspace_le_modulusSubspace _ (hnorm_exp (lam 2)) ⊤ (hM₀_eig 2)), he_ne 2⟩
  refine ⟨hA, hAper, hB, hBper, hU_bdd, hU_conv, hU_0, hctrl,
    isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl,
    fun τ ↦ ?_, fun τ ↦ (centerFiber_ne_bot_iff A hA 1 hAper τ).mpr hce0, fun τ ↦ ?_,
    (not_isBounded_interior_autonomizedControlSet_iff_centerFiber_ne_bot
      hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl).mpr hce0⟩
  · induction τ using QuotientAddGroup.induction_on with | H s =>
      rw [stableFiber_coe_eq_map]
      exact mt (Submodule.map_eq_bot_iff
        (e := (ODE.l1LinearPropagatorEquiv A hA s 0).toLinearEquiv)).mp hst0
  · induction τ using QuotientAddGroup.induction_on with | H s =>
      rw [unstableFiber_coe_eq_map]
      exact mt (Submodule.map_eq_bot_iff
        (e := (ODE.l1LinearPropagatorEquiv A hA s 0).toLinearEquiv)).mp hun0

end MixedWitness

end Papers.arxiv_2212_05308
