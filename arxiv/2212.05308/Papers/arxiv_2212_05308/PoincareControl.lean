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

public import Papers.arxiv_2212_05308.ControlSet
public import Papers.arxiv_2212_05308.PoincareFlow

import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Poincaré Sphere Conjugacy and Equator-Trace Characterization of the Control Set

Formalizes the remainder of Section 5 of Colonius, Santana, and Setti (`arXiv:2212.05308v1`)
under standard Lean axioms:

1. **Autonomized system on `AddCircle T × poincareUpperHemisphere d` and conjugacy preservation**
   (Proposition 5.2): defines `poincareUpperAutonomizedTrajectory` via `phaseShift` and
   `poincareUpperTrajectory`, proves the topological conjugacy identity
   `poincareHomeomorph_autonomized_conj`, deduces image preservation of reachable, controllable,
   and control sets, and defines `poincareControlSet` (`D_P^a = e_P(D^a)`).
2. **Equator intersection and uniqueness on the Poincaré sphere** (Theorem 5.3): proves that
   the closures of the reachable and controllable set interiors from/to `(0, poincareNorthPole d)`
   meet the equator bundle in the closures of the center-unstable and center-stable subbundles,
   respectively; proves unique existence of `poincareControlSet` as a control set with nonempty
   interior on `AddCircle T × poincareUpperHemisphere d`; proves its equator trace equals the
   equator trace of `centerBundle`; and establishes the equivalence between boundedness of
   `interior (autonomizedControlSet ...)` and closure containment in the open upper-hemisphere
   bundle.

## Main declarations

- `Papers.arxiv_2212_05308.poincareUpperAutonomizedTrajectory`,
  `Papers.arxiv_2212_05308.poincareHomeomorph_autonomized_conj`,
  `Papers.arxiv_2212_05308.image_autonomizedReachableFrom_poincareHomeomorph`,
  `Papers.arxiv_2212_05308.image_autonomizedControllableTo_poincareHomeomorph`,
  `Papers.arxiv_2212_05308.isControlSet_poincareUpper_image_iff`,
  `Papers.arxiv_2212_05308.isControlSet_poincareUpper_iff`,
  `Papers.arxiv_2212_05308.poincareControlSet`,
  `Papers.arxiv_2212_05308.poincareControlSet_eq_closure_reachable_inter_controllable`
- `Papers.arxiv_2212_05308.closure_poincareEmbed_interior_reachable_inter_equator`,
  `Papers.arxiv_2212_05308.closure_interior_poincareUpper_reachable_inter_equator`,
  `Papers.arxiv_2212_05308.closure_poincareEmbed_interior_controllable_inter_equator`,
  `Papers.arxiv_2212_05308.closure_interior_poincareUpper_controllable_inter_equator`,
  `Papers.arxiv_2212_05308.existsUnique_isControlSet_poincareUpper_interior_nonempty`,
  `Papers.arxiv_2212_05308.closure_interior_poincareControlSet_inter_equator`,
  `Papers.arxiv_2212_05308.isBounded_interior_autonomizedControlSet_iff_closure_subset`,
  `Papers.arxiv_2212_05308.poincareControlSet_characterization`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 5 (`lines 1576–1649`), Proposition 5.2:
    `poincareUpperAutonomizedTrajectory`, `poincareHomeomorph_autonomized_conj`,
    `image_autonomizedReachableFrom_poincareHomeomorph`,
    `image_autonomizedControllableTo_poincareHomeomorph`,
    `isControlSet_poincareUpper_image_iff`, `isControlSet_poincareUpper_iff`.
  - Section 5 (`lines 1651–1730`), Theorem 5.3:
    `poincareControlSet`, `poincareControlSet_eq_closure_reachable_inter_controllable`,
    `closure_poincareEmbed_interior_reachable_inter_equator`,
    `closure_interior_poincareUpper_reachable_inter_equator`,
    `closure_poincareEmbed_interior_controllable_inter_equator`,
    `closure_interior_poincareUpper_controllable_inter_equator`,
    `existsUnique_isControlSet_poincareUpper_interior_nonempty`,
    `closure_interior_poincareControlSet_inter_equator`,
    `isBounded_interior_autonomizedControlSet_iff_closure_subset`,
    `poincareControlSet_characterization`.
  - Note on Remark 5.4 (, `lines 1732–1755`): descriptive topological-dynamics
    remarks on chain recurrent components on the projective bundle and sphere equator; the Morse
    decomposition / chain-recurrent-component equivalence itself cites Colonius–Kliemann [ColK14]
    rather than proving a separate numbered theorem here, while the underlying equator skew-flow
    conjugacy `equatorHomeomorph_sphereSkewFlow_coe` is proved in `PoincareFlow.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal Topology

/-! ### 1. Autonomized control system on `AddCircle T × poincareUpperHemisphere d` (Prop. 5.2) -/

section PoincareConjugacy

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
  (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)

/-- Autonomized trajectory on `AddCircle T × poincareUpperHemisphere d` induced by the projected
control system on the Poincaré sphere. -/
noncomputable def poincareUpperAutonomizedTrajectory (T : ℝ) [Fact (0 < T)] (t : ℝ)
    (q : AddCircle T × poincareUpperHemisphere d) (u : ℝ → Euc m) :
    AddCircle T × poincareUpperHemisphere d := by
  classical
  exact if hu : MemLp u ⊤ volume then
    (phaseShift T t q.1,
      poincareUpperTrajectory A B hA hB (phaseRep T q.1) q.2 u hu (t + phaseRep T q.1))
  else q

theorem poincareUpperAutonomizedTrajectory_def (T : ℝ) [Fact (0 < T)] (t : ℝ)
    (q : AddCircle T × poincareUpperHemisphere d) (u : ℝ → Euc m) :
    poincareUpperAutonomizedTrajectory A B hA hB T t q u =
      @dite _ (MemLp u ⊤ volume) (Classical.propDecidable _)
        (fun hu ↦ (phaseShift T t q.1,
          poincareUpperTrajectory A B hA hB (phaseRep T q.1) q.2 u hu (t + phaseRep T q.1)))
        (fun _ ↦ q) := by
  rfl

@[simp] theorem poincareUpperAutonomizedTrajectory_of_memLp (T : ℝ) [Fact (0 < T)] (t : ℝ)
    (q : AddCircle T × poincareUpperHemisphere d) {u : ℝ → Euc m} (hu : MemLp u ⊤ volume) :
    poincareUpperAutonomizedTrajectory A B hA hB T t q u =
      (phaseShift T t q.1,
        poincareUpperTrajectory A B hA hB (phaseRep T q.1) q.2 u hu (t + phaseRep T q.1)) := by
  classical
  rw [poincareUpperAutonomizedTrajectory_def]
  exact dite_eq_left_of_eq_true (eq_true hu)

@[simp] theorem poincareUpperAutonomizedTrajectory_zero (T : ℝ) [Fact (0 < T)]
    (q : AddCircle T × poincareUpperHemisphere d) (u : ℝ → Euc m) :
    poincareUpperAutonomizedTrajectory A B hA hB T 0 q u = q := by
  classical
  by_cases hu : MemLp u ⊤ volume
  · rw [poincareUpperAutonomizedTrajectory_of_memLp A B hA hB T 0 q hu]
    ext <;> simp [zero_add]
  · rw [poincareUpperAutonomizedTrajectory_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

/-- **Proposition 5.2(i)** (global conjugacy identity): `poincareHomeomorph T d` conjugates
`autonomizedTrajectory` on `AddCircle T × ℝ^d` to `poincareUpperAutonomizedTrajectory` on
`AddCircle T × poincareUpperHemisphere d` for all `u ∈ L^∞` (in particular all
`u ∈ admissibleControls U`). -/
theorem poincareHomeomorph_autonomized_conj (T : ℝ) [Fact (0 < T)] (t : ℝ)
    (p : AddCircle T × Euc d) {u : ℝ → Euc m} (hu : MemLp u ⊤ volume) :
    poincareHomeomorph T d (autonomizedTrajectory A B T p u t) =
      poincareUpperAutonomizedTrajectory A B hA hB T t (poincareHomeomorph T d p) u := by
  rw [autonomizedTrajectory_def, poincareUpperAutonomizedTrajectory_of_memLp A B hA hB T t _ hu]
  simp only [poincareHomeomorph_apply, add_comm (phaseRep T p.1) t,
    poincareUpperTrajectory_poincarePointHomeomorph]

private lemma poincareHomeomorph_conj_admissible (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    ∀ t ≥ (0 : ℝ), ∀ p : AddCircle T × Euc d, ∀ u ∈ admissibleControls U,
      poincareHomeomorph T d (autonomizedTrajectory A B T p u t) =
        poincareUpperAutonomizedTrajectory A B hA hB T t (poincareHomeomorph T d p) u :=
  fun t _ p _ hu ↦ poincareHomeomorph_autonomized_conj A B hA hB T t p
    (mem_admissibleControls_iff.mp hu).1

/-- Image of `autonomizedReachableFrom A B U T p` under `poincareHomeomorph T d` is the forward
reachable set of `poincareUpperAutonomizedTrajectory` from `poincareHomeomorph T d p`. -/
theorem image_autonomizedReachableFrom_poincareHomeomorph (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)]
    (p : AddCircle T × Euc d) :
    poincareHomeomorph T d '' autonomizedReachableFrom A B U T p =
      sysReachableFrom (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U)
        (poincareHomeomorph T d p) := by
  rw [← sysReachableFrom_autonomizedTrajectory_eq]
  exact image_sysReachableFrom_homeomorph (poincareHomeomorph T d)
    (poincareHomeomorph_conj_admissible A B hA hB U T) p

/-- Image of `autonomizedControllableTo A B U T p` under `poincareHomeomorph T d` is the
controllable set of `poincareUpperAutonomizedTrajectory` to `poincareHomeomorph T d p`. -/
theorem image_autonomizedControllableTo_poincareHomeomorph (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)]
    (p : AddCircle T × Euc d) :
    poincareHomeomorph T d '' autonomizedControllableTo A B U T p =
      sysControllableTo (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U)
        (poincareHomeomorph T d p) := by
  rw [← sysControllableTo_autonomizedTrajectory_eq]
  exact image_sysControllableTo_homeomorph (poincareHomeomorph T d)
    (poincareHomeomorph_conj_admissible A B hA hB U T) p

/-- Control-set preservation under `poincareHomeomorph T d` (Proposition 5.2). -/
theorem isControlSet_poincareUpper_image_iff (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)]
    {D : Set (AddCircle T × Euc d)} :
    IsControlSet (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U)
        (poincareHomeomorph T d '' D) ↔
      IsAutonomizedControlSet A B U T D := by
  rw [isAutonomizedControlSet_def]
  exact isControlSet_image_homeomorph_iff (poincareHomeomorph T d)
    (poincareHomeomorph_conj_admissible A B hA hB U T)

/-- Pullback characterization of control sets on `AddCircle T × poincareUpperHemisphere d`. -/
theorem isControlSet_poincareUpper_iff (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)]
    {E : Set (AddCircle T × poincareUpperHemisphere d)} :
    IsControlSet (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U) E ↔
      IsAutonomizedControlSet A B U T ((poincareHomeomorph T d).symm '' E) := by
  have himg : poincareHomeomorph T d '' ((poincareHomeomorph T d).symm '' E) = E := by
    ext q; simp only [Set.mem_image, exists_exists_and_eq_and, Homeomorph.apply_symm_apply,
      exists_eq_right]
  conv_lhs => rw [← himg]
  exact isControlSet_poincareUpper_image_iff A B hA hB U T

/-- The canonical control set `D_P^a = e_P(D^a)` on `AddCircle T × poincareUpperHemisphere d`. -/
noncomputable def poincareControlSet (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    Set (AddCircle T × poincareUpperHemisphere d) :=
  poincareHomeomorph T d '' autonomizedControlSet A B U T

theorem poincareControlSet_def (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    poincareControlSet A B U T =
      poincareHomeomorph T d '' autonomizedControlSet A B U T := by rfl

@[simp] theorem mem_poincareControlSet_iff {U : Set (Euc m)} {T : ℝ} [Fact (0 < T)]
    {q : AddCircle T × poincareUpperHemisphere d} :
    q ∈ poincareControlSet A B U T ↔
      (poincareHomeomorph T d).symm q ∈ autonomizedControlSet A B U T := by
  rw [poincareControlSet_def, Set.mem_image]
  exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ by simpa using hp,
    fun hq ↦ ⟨_, hq, (poincareHomeomorph T d).apply_symm_apply q⟩⟩

/-- Interior preservation `interior D_P^a = e_P(interior D^a)`. -/
theorem interior_poincareControlSet_eq (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    interior (poincareControlSet A B U T) =
      poincareHomeomorph T d '' interior (autonomizedControlSet A B U T) := by
  rw [poincareControlSet_def, ← (poincareHomeomorph T d).image_interior]

/-- Representation `D_P^a = cl R_P^a(0, northPole) ∩ C_P^a(0, northPole)` in
`AddCircle T × poincareUpperHemisphere d`. -/
theorem poincareControlSet_eq_closure_reachable_inter_controllable (U : Set (Euc m)) (T : ℝ)
    [Fact (0 < T)] :
    poincareControlSet A B U T =
      closure (sysReachableFrom (poincareUpperAutonomizedTrajectory A B hA hB T)
          (admissibleControls U) (0, poincareNorthPole d)) ∩
        sysControllableTo (poincareUpperAutonomizedTrajectory A B hA hB T)
          (admissibleControls U) (0, poincareNorthPole d) := by
  rw [poincareControlSet_def, autonomizedControlSet_def,
    Set.image_inter (poincareHomeomorph T d).injective, (poincareHomeomorph T d).image_closure,
    image_autonomizedReachableFrom_poincareHomeomorph A B hA hB,
    image_autonomizedControllableTo_poincareHomeomorph A B hA hB, poincareHomeomorph_zero]

end PoincareConjugacy

/-! ### 2. Equator intersections and control-set characterization (Theorem 5.3) -/

section Theorem5_3

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
variable {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}

private lemma poincareEmbed_image_eq_prodMap_val_image (T : ℝ) (d : ℕ)
    (S : Set (AddCircle T × Euc d)) :
    poincareEmbed T d '' S =
      Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
        (poincareHomeomorph T d '' S) := by
  rw [poincareEmbed_eq_comp, Set.image_comp]

private lemma interior_sysReachableFrom_poincareUpper_eq (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    interior (sysReachableFrom (poincareUpperAutonomizedTrajectory A B hA hB T)
        (admissibleControls U) (0, poincareNorthPole d)) =
      poincareHomeomorph T d '' interior (autonomizedReachableFrom A B U T (0, 0)) := by
  rw [← poincareHomeomorph_zero T d, ← image_autonomizedReachableFrom_poincareHomeomorph,
    ← (poincareHomeomorph T d).image_interior]

private lemma interior_sysControllableTo_poincareUpper_eq (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    interior (sysControllableTo (poincareUpperAutonomizedTrajectory A B hA hB T)
        (admissibleControls U) (0, poincareNorthPole d)) =
      poincareHomeomorph T d '' interior (autonomizedControllableTo A B U T (0, 0)) := by
  rw [← poincareHomeomorph_zero T d, ← image_autonomizedControllableTo_poincareHomeomorph,
    ← (poincareHomeomorph T d).image_interior]

private lemma isBounded_fiberwiseImage_clm' {T : ℝ} [Fact (0 < T)]
    {L : AddCircle T → Euc d →L[ℝ] Euc d} (hL : Continuous L)
    {S : Set (AddCircle T × Euc d)} (hS : ∃ M : ℝ, ∀ p ∈ S, ‖p.2‖ ≤ M) :
    ∃ M : ℝ, ∀ τ x, (τ, x) ∈ fiberwiseImage (fun τ v ↦ L τ v) S → ‖x‖ ≤ M := by
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨M₀, hM₀⟩ := hS
  refine ⟨max C₀ 0 * max M₀ 0, fun τ x hx ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, (τ, v) ∈ S ∧ L τ v = x := mem_fiberwiseImage_iff.mp hx
  exact ((L τ).le_opNorm v).trans (mul_le_mul ((hC₀ τ (mem_univ τ)).trans (le_max_left C₀ 0))
    ((hM₀ (τ, v) hv).trans (le_max_left M₀ 0)) (norm_nonneg v) (le_max_right C₀ 0))

private lemma closure_stableCoreBundle_snd_le (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (hU_bdd : Bornology.IsBounded U) :
    ∃ M : ℝ, ∀ p ∈ closure (stableCoreBundle A B U hA T hAper), ‖p.2‖ ≤ M := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_stableCoreSlice hA hB hAper hBper hU_bdd
  refine ⟨M, fun p hp ↦ ?_⟩
  have hcl : IsClosed {q : AddCircle T × Euc d | ‖q.2‖ ≤ M} :=
    isClosed_le (continuous_norm.comp continuous_snd) continuous_const
  exact closure_minimal (fun q hq ↦ hM q.1 q.2 (mem_stableCoreBundle_iff.mp hq)) hcl hp

private lemma unstableCoreBundle_snd_le (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (hU_bdd : Bornology.IsBounded U) (h0 : (0 : Euc m) ∈ U) :
    ∃ M : ℝ, ∀ p ∈ unstableCoreBundle A B U hA T hAper, ‖p.2‖ ≤ M := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_unstableCoreSlice hA hB hAper hBper hU_bdd h0
  exact ⟨M, fun p hp ↦ hM p.1 p.2 (mem_unstableCoreBundle_iff.mp hp)⟩

private lemma centerUnstableBundle_eq_fiberBundleSet (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) :
    centerUnstableBundle A hA T hAper =
      fiberBundleSet (fun τ ↦ (centerUnstableFiber A hA T hAper τ : Set (Euc d))) := by
  ext ⟨τ, x⟩; simp [mem_centerUnstableBundle_iff, mem_fiberBundleSet_iff]

private lemma centerStableBundle_eq_fiberBundleSet (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) :
    centerStableBundle A hA T hAper =
      fiberBundleSet (fun τ ↦ (centerStableFiber A hA T hAper τ : Set (Euc d))) := by
  ext ⟨τ, x⟩; simp [mem_centerStableBundle_iff, mem_fiberBundleSet_iff]

private lemma centerBundle_eq_fiberBundleSet (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) :
    centerBundle A hA T hAper =
      fiberBundleSet (fun τ ↦ (centerFiber A hA T hAper τ : Set (Euc d))) := by
  ext ⟨τ, x⟩; simp [mem_centerBundle_iff, mem_fiberBundleSet_iff]

/-- **Theorem 5.3(i)** (reachable-set equator intersection, Poincaré-embedding form):
`closure (e_P(int R^a(0, 0))) ∩ (S¹ × S^{d,0}) = closure (e_P(ℰ^{+,0})) ∩ (S¹ × S^{d,0})`. -/
theorem closure_poincareEmbed_interior_reachable_inter_equator
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    closure (poincareEmbed T d '' interior (autonomizedReachableFrom A B U T (0, 0))) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerUnstableBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d) := by
  obtain ⟨_, _, hr_upper, hcu_sub, _, M, _, hM⟩ :=
    autonomizedReachableFrom_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  rw [centerUnstableBundle_eq_fiberBundleSet hA hAper] at hcu_sub hr_upper ⊢
  exact closure_poincareEmbed_inter_equator_eq_of_fiberwiseAdd_bounded
    (centerUnstableFiber A hA T hAper) (stableCoreSlice A B U hA T hAper)
    (interior (autonomizedReachableFrom A B U T (0, 0))) ⟨M, hM⟩ hcu_sub
    (by simpa only [stableCoreBundle_def] using hr_upper)

/-- **Theorem 5.3(i)** (reachable-set equator intersection, upper-hemisphere control-system form):
the closure in `AddCircle T × PoincareSphere d` of the interior of the reachable set from
`(0, poincareNorthPole d)` on `AddCircle T × poincareUpperHemisphere d` intersects the equator
bundle in `closure (poincareEmbed T d '' centerUnstableBundle ...) ∩ (S¹ × S^{d,0})`. -/
theorem closure_interior_poincareUpper_reachable_inter_equator
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    closure (Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
        interior (sysReachableFrom (poincareUpperAutonomizedTrajectory A B hA hB T)
          (admissibleControls U) (0, poincareNorthPole d))) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerUnstableBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d) := by
  rw [interior_sysReachableFrom_poincareUpper_eq hA hB U T,
    ← poincareEmbed_image_eq_prodMap_val_image]
  exact closure_poincareEmbed_interior_reachable_inter_equator
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl

/-- **Theorem 5.3(i)** (controllable-set equator intersection, Poincaré-embedding form):
`closure (e_P(int C^a(0, 0))) ∩ (S¹ × S^{d,0}) = closure (e_P(ℰ^{-,0})) ∩ (S¹ × S^{d,0})`. -/
theorem closure_poincareEmbed_interior_controllable_inter_equator
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    closure (poincareEmbed T d '' interior (autonomizedControllableTo A B U T (0, 0))) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerStableBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d) := by
  obtain ⟨_, _, hc_upper, hcs_sub, _, M, _, hM⟩ :=
    autonomizedControllableTo_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  have hupper : interior (autonomizedControllableTo A B U T (0, 0)) ⊆
      fiberwiseAdd (fiberBundleSet (unstableCoreSlice A B U hA T hAper))
        (fiberBundleSet (fun τ ↦ (centerStableFiber A hA T hAper τ : Set (Euc d)))) := by
    intro p hp
    rcases mem_fiberwiseAdd_iff.mp (hc_upper hp) with ⟨x₁, x₂, hx₁, hx₂, hxsum⟩
    refine mem_fiberwiseAdd_iff.mpr
      ⟨x₂, x₁, mem_fiberBundleSet_iff.mpr (mem_unstableCoreBundle_iff.mp hx₂), ?_, ?_⟩
    · simpa [mem_fiberBundleSet_iff] using mem_centerStableBundle_iff.mp hx₁
    · exact add_comm x₂ x₁ ▸ hxsum
  rw [centerStableBundle_eq_fiberBundleSet hA hAper] at hcs_sub ⊢
  exact closure_poincareEmbed_inter_equator_eq_of_fiberwiseAdd_bounded
    (centerStableFiber A hA T hAper) (unstableCoreSlice A B U hA T hAper)
    (interior (autonomizedControllableTo A B U T (0, 0))) ⟨M, hM⟩ hcs_sub hupper

/-- **Theorem 5.3(i)** (controllable-set equator intersection, upper-hemisphere control-system
form): the closure in `AddCircle T × PoincareSphere d` of the interior of the controllable set to
`(0, poincareNorthPole d)` on `AddCircle T × poincareUpperHemisphere d` intersects the equator
bundle in `closure (poincareEmbed T d '' centerStableBundle ...) ∩ (S¹ × S^{d,0})`. -/
theorem closure_interior_poincareUpper_controllable_inter_equator
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    closure (Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
        interior (sysControllableTo (poincareUpperAutonomizedTrajectory A B hA hB T)
          (admissibleControls U) (0, poincareNorthPole d))) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerStableBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d) := by
  rw [interior_sysControllableTo_poincareUpper_eq hA hB U T,
    ← poincareEmbed_image_eq_prodMap_val_image]
  exact closure_poincareEmbed_interior_controllable_inter_equator
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl

/-- **Theorem 5.3(ii)** (existence and uniqueness of control set with nonempty interior on
`AddCircle T × poincareUpperHemisphere d`): `poincareControlSet A B U T` (`D_P^a = e_P(D^a)`)
is the unique control set with nonempty interior of the induced system on the upper hemisphere. -/
theorem existsUnique_isControlSet_poincareUpper_interior_nonempty
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    ∃! D_P : Set (AddCircle T × poincareUpperHemisphere d),
      IsControlSet (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U) D_P ∧
        (interior D_P).Nonempty := by
  have hconj := poincareHomeomorph_conj_admissible A B hA hB U T
  have hcs : IsControlSet (fun t p u ↦ autonomizedTrajectory A B T p u t)
      (admissibleControls U) (autonomizedControlSet A B U T) := by
    rw [← isAutonomizedControlSet_def]
    exact isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl
  have hint : (interior (autonomizedControlSet A B U T)).Nonempty :=
    nonempty_interior_autonomizedControlSet hA hB hAper hBper hU_0 hctrl
  have huniq : ∀ E : Set (AddCircle T × Euc d),
      IsControlSet (fun t p u ↦ autonomizedTrajectory A B T p u t) (admissibleControls U) E →
      (interior E).Nonempty → E = autonomizedControlSet A B U T := fun E hE hEint ↦
    eq_autonomizedControlSet_of_interior_nonempty hA hB hAper hBper hU_conv hU_0 hctrl
      ((isAutonomizedControlSet_def A B U T E).mpr hE) hEint
  obtain ⟨hP, -, hPint, hPuniq⟩ :=
    isControlSet_image_homeomorph_unique (poincareHomeomorph T d) hconj hcs hint huniq
  exact ⟨poincareControlSet A B U T, ⟨hP, hPint⟩, fun E ⟨hE, hEint⟩ ↦ hPuniq E hE hEint⟩

/-- **Theorem 5.3(ii)** (equator intersection of `poincareControlSet`):
`closure (int D_P^a) ∩ (S¹ × S^{d,0}) = closure (e_P(ℰ⁰)) ∩ (S¹ × S^{d,0})` in
`AddCircle T × PoincareSphere d`. -/
theorem closure_interior_poincareControlSet_inter_equator
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    closure (Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
        interior (poincareControlSet A B U T)) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d) := by
  rw [interior_poincareControlSet_eq, ← poincareEmbed_image_eq_prodMap_val_image]
  obtain ⟨hs_lower, hs_int, hs_upper⟩ :=
    autonomizedControlSet_spectral_sandwich hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  have hce_sub : fiberBundleSet (fun τ ↦ (centerFiber A hA T hAper τ : Set (Euc d))) ⊆
      interior (autonomizedControlSet A B U T) := fun ⟨τ, z⟩ hz ↦ by
    refine hs_lower (mem_fiberwiseAdd_iff.mpr ⟨z, 0, mem_fiberwiseAdd_iff.mpr
      ⟨0, z, mem_fiberwiseImage_iff.mpr ⟨0, mem_stableCoreBundle_iff.mpr
        (zero_mem_stableCoreSlice hA hB hAper hBper hU_0 hctrl τ), map_zero _⟩,
        mem_centerBundle_iff.mpr (mem_fiberBundleSet_iff.mp hz), zero_add z⟩,
      mem_fiberwiseImage_iff.mpr ⟨0, mem_unstableCoreBundle_iff.mpr
        (zero_mem_unstableCoreSlice hA hB hAper hBper hU_0 hctrl τ), map_zero _⟩, add_zero z⟩)
  let B₁ : Set (AddCircle T × Euc d) :=
    fiberwiseImage (fun τ x ↦ (dPeriodPropagator A hA T hAper τ).symm x)
      (closure (stableCoreBundle A B U hA T hAper))
  let B₂ : Set (AddCircle T × Euc d) :=
    fiberwiseImage (fun τ x ↦ dPeriodPropagator A hA T hAper τ x)
      (unstableCoreBundle A B U hA T hAper)
  let Bsum : AddCircle T → Set (Euc d) := fun τ ↦ {z | (τ, z) ∈ fiberwiseAdd B₁ B₂}
  have hB₁_bdd : ∃ M₁ : ℝ, ∀ τ x, (τ, x) ∈ B₁ → ‖x‖ ≤ M₁ :=
    isBounded_fiberwiseImage_clm' (continuous_dPeriodPropagator_symm A hA T hAper)
      (closure_stableCoreBundle_snd_le hA hB hAper hBper hU_bdd)
  have hB₂_bdd : ∃ M₂ : ℝ, ∀ τ x, (τ, x) ∈ B₂ → ‖x‖ ≤ M₂ :=
    isBounded_fiberwiseImage_clm' (continuous_dPeriodPropagator A hA T hAper)
      (unstableCoreBundle_snd_le hA hB hAper hBper hU_bdd (interior_subset hU_0))
  have hBsum_bdd : ∃ M : ℝ, ∀ τ z, z ∈ Bsum τ → ‖z‖ ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hB₁_bdd; obtain ⟨M₂, hM₂⟩ := hB₂_bdd
    refine ⟨M₁ + M₂, fun τ z hz ↦ ?_⟩
    rcases mem_fiberwiseAdd_iff.mp hz with ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    exact (norm_add_le x₁ x₂).trans (add_le_add (hM₁ τ x₁ hx₁) (hM₂ τ x₂ hx₂))
  have hupper : interior (autonomizedControlSet A B U T) ⊆
      fiberwiseAdd (fiberBundleSet Bsum)
        (fiberBundleSet (fun τ ↦ (centerFiber A hA T hAper τ : Set (Euc d)))) := by
    intro ⟨τ, x⟩ hx
    rcases mem_fiberwiseAdd_iff.mp (hs_upper (hs_int hx)) with ⟨x_sc, x_u, hx_sc, hx_u, hxsum⟩
    rcases mem_fiberwiseAdd_iff.mp hx_sc with ⟨x_s, x_c, hx_s, hx_c, hscsum⟩
    refine mem_fiberwiseAdd_iff.mpr ⟨x_s + x_u, x_c, mem_fiberBundleSet_iff.mpr
      (mem_fiberwiseAdd_iff.mpr ⟨x_s, x_u, hx_s, hx_u, rfl⟩),
      mem_fiberBundleSet_iff.mpr (mem_centerBundle_iff.mp hx_c), ?_⟩
    have h1 : x_s + x_c = x_sc := hscsum
    have h2 : x_sc + x_u = x := hxsum
    rw [← h2, ← h1]; abel_nf
  rw [centerBundle_eq_fiberBundleSet hA hAper]
  exact closure_poincareEmbed_inter_equator_eq_of_fiberwiseAdd_bounded
    (centerFiber A hA T hAper) Bsum (interior (autonomizedControlSet A B U T))
    hBsum_bdd hce_sub hupper

/-- **Theorem 5.3(ii)** (boundedness equivalence): `interior (autonomizedControlSet A B U T)` is
bounded in `AddCircle T × ℝ^d` if and only if the closure of `interior (poincareControlSet ...)`
in `AddCircle T × PoincareSphere d` stays in the open upper-hemisphere bundle. -/
theorem isBounded_interior_autonomizedControlSet_iff_closure_subset
    (U : Set (Euc m)) (T : ℝ) [Fact (0 < T)] :
    Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      closure (Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
          interior (poincareControlSet A B U T)) ⊆
        Set.univ ×ˢ (poincareUpperHemisphere d : Set (PoincareSphere d)) := by
  rw [interior_poincareControlSet_eq, ← poincareEmbed_image_eq_prodMap_val_image]
  exact isBounded_iff_closure_poincareEmbed_subset_upperHemisphere _

/-- **Theorem 5.3** (combined master statement): parts (i) and (ii) for the induced system on
`AddCircle T × poincareUpperHemisphere d`, including equator traces of reachable, controllable, and
control sets, unique existence of `poincareControlSet`, and the boundedness characterization. -/
theorem poincareControlSet_characterization
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    (closure (poincareEmbed T d '' interior (autonomizedReachableFrom A B U T (0, 0))) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerUnstableBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d)) ∧
    (closure (poincareEmbed T d '' interior (autonomizedControllableTo A B U T (0, 0))) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerStableBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d)) ∧
    IsControlSet (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U)
      (poincareControlSet A B U T) ∧
    (∀ D_P : Set (AddCircle T × poincareUpperHemisphere d),
      IsControlSet (poincareUpperAutonomizedTrajectory A B hA hB T) (admissibleControls U) D_P →
      (interior D_P).Nonempty → D_P = poincareControlSet A B U T) ∧
    (closure (Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
        interior (poincareControlSet A B U T)) ∩
        (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d '' centerBundle A hA T hAper) ∩
        (Set.univ ×ˢ poincareEquator d)) ∧
    (Bornology.IsBounded (interior (autonomizedControlSet A B U T)) ↔
      closure (Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ''
          interior (poincareControlSet A B U T)) ⊆
        Set.univ ×ˢ (poincareUpperHemisphere d : Set (PoincareSphere d))) := by
  obtain ⟨D_P, hD_P, huniq⟩ := existsUnique_isControlSet_poincareUpper_interior_nonempty
    hA hB hAper hBper hU_conv hU_0 hctrl
  have hP_eq : D_P = poincareControlSet A B U T :=
    (huniq (poincareControlSet A B U T)
      ⟨(isControlSet_poincareUpper_image_iff A B hA hB U T).mpr
        (isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl),
        by rw [interior_poincareControlSet_eq]
           exact (nonempty_interior_autonomizedControlSet
             hA hB hAper hBper hU_0 hctrl).image _⟩).symm
  subst hP_eq
  exact ⟨closure_poincareEmbed_interior_reachable_inter_equator
      hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl,
    closure_poincareEmbed_interior_controllable_inter_equator
      hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl,
    hD_P.1, fun E hE hEint ↦ huniq E ⟨hE, hEint⟩,
    closure_interior_poincareControlSet_inter_equator hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl,
    isBounded_interior_autonomizedControlSet_iff_closure_subset U T⟩

end Theorem5_3

end Papers.arxiv_2212_05308
