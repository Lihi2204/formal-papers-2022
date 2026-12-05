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

public import Papers.arxiv_2212_05308.FloquetFlow
public import Papers.arxiv_2212_05308.PeriodicLinear

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Strict.Basic

/-!
# Period-Union Reachable Sets and the Autonomized Periodic Linear Control System

Formalizes Proposition 2.6 and the Section 3 autonomized control system of Colonius, Santana, and
Setti (`arXiv:2212.05308v1`) under standard Lean axioms: period-indexed unions of reachable and
controllable sets, uniform open balls over `d` periods under unconstrained controllability,
openness and convexity of period unions, the autonomized control system on `AddCircle T × E` and
its time-reversed counterpart, characterizations of autonomized reachable and controllable sets,
and interiority of the zero section `AddCircle T × {0}`.

## Main declarations

- `Papers.arxiv_2212_05308.reachablePeriodUnion`,
  `Papers.arxiv_2212_05308.controllablePeriodUnion`,
  `Papers.arxiv_2212_05308.exists_uniform_ball_subset_reachableSet_d_period`,
  `Papers.arxiv_2212_05308.reachable_and_controllable_periodUnion_properties`
- `Papers.arxiv_2212_05308.phaseRep`, `Papers.arxiv_2212_05308.autonomizedTrajectory`,
  `Papers.arxiv_2212_05308.exists_concat_autonomizedTrajectory`,
  `Papers.arxiv_2212_05308.autonomizedReachableSet`,
  `Papers.arxiv_2212_05308.autonomizedControllableSet`,
  `Papers.arxiv_2212_05308.autonomizedReachableFrom`,
  `Papers.arxiv_2212_05308.autonomizedControllableTo`,
  `Papers.arxiv_2212_05308.reversedAutonomizedTrajectory`,
  `Papers.arxiv_2212_05308.reversedAutonomizedReachableSet`
- `Papers.arxiv_2212_05308.autonomizedReachableSet_eq`,
  `Papers.arxiv_2212_05308.autonomizedControllableSet_eq`,
  `Papers.arxiv_2212_05308.autonomizedReachableFrom_zero_eq`,
  `Papers.arxiv_2212_05308.autonomizedControllableTo_zero_eq`,
  `Papers.arxiv_2212_05308.autonomizedReachableFrom_zero_eq_univ_prod_iff`,
  `Papers.arxiv_2212_05308.univ_prod_zero_subset_interior_autonomized`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Proposition 2.6 (, `lines 400–495`): `reachablePeriodUnion`,
    `controllablePeriodUnion`, `exists_uniform_ball_subset_reachableSet_d_period`,
    `exists_uniform_ball_subset_controllableSet_d_period`, `isOpen_reachablePeriodUnion_self`,
    `isOpen_controllablePeriodUnion_self`, `reachablePeriodUnion_subset_interior_zero`,
    `controllablePeriodUnion_subset_interior_zero`,
    `reachable_and_controllable_periodUnion_properties`.
  - Section 3 (`\eqref{aug1}`, `\eqref{aug2}`, `lines 596–638`): `phaseRep`,
    `autonomizedTrajectory`, `exists_concat_autonomizedTrajectory`, `autonomizedReachableSet`,
    `autonomizedControllableSet`, `autonomizedReachableFrom`, `autonomizedControllableTo`,
    `reversedAutonomizedTrajectory`, `reversedAutonomizedReachableSet`,
    `reversedAutonomizedReachableSet_eq_autonomizedControllableSet`,
    `autonomizedControllableTo_eq_neg_fst_image_reversed`.
  - Lemma 3.3 (, `lines 640–679`): `autonomizedReachableSet_eq`,
    `autonomizedReachableSet_coe_eq`, `autonomizedControllableSet_eq`,
    `autonomizedControllableSet_coe_eq`, `autonomizedReachableFrom_zero_eq`,
    `autonomizedControllableTo_zero_eq`,
    `autonomizedControllableTo_zero_eq_controllablePeriodUnion`,
    `autonomizedReachableFrom_zero_eq_univ_prod_iff`.
  - Lemma 3.4 (, `lines 683–742`):
    `univ_prod_zero_subset_interior_autonomizedReachableFrom`,
    `univ_prod_zero_subset_interior_autonomizedControllableTo`,
    `univ_prod_zero_subset_interior_autonomized`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Period-union reachable and controllable sets -/

section PeriodUnionGeneral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma controllableSet_sub_eq_reversed_reachableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (U : Set F) (μ t s : ℝ) (x : E) :
    controllableSet A B U (μ - t) (μ - s) x =
      reachableSet (reversedA μ A) (reversedB μ B) U t s x := by
  ext y; simp only [mem_controllableSet_iff, mem_reachableSet_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨fun ξ ↦ u (μ - ξ), reflect_mem_admissibleControls hu μ, ?_⟩,
    fun ⟨v, hv, h⟩ ↦ ?_⟩
  · have hBu := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1
    rw [← h, controlTrajectory_reversed hA B μ s _ u t,
      controlTrajectory_comp hA hBu (μ - t) (μ - s) y (μ - t), controlTrajectory_self]
  · let u : ℝ → F := fun ξ ↦ v (μ - ξ)
    have hu : u ∈ admissibleControls U := reflect_mem_admissibleControls hv μ
    have hBu := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1
    have hv_eq : v = fun ξ ↦ u (μ - ξ) := by ext1 ξ; simp [u]
    refine ⟨u, hu, ?_⟩
    rw [← h, hv_eq, controlTrajectory_reversed hA B μ s x u t,
      controlTrajectory_comp hA hBu (μ - s) (μ - t) x (μ - s), controlTrajectory_self]

private lemma controlTrajectory_piecewise_Iic_left {c : ℝ} [DecidablePred (· ∈ Iic c)]
    (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) {t₀ t : ℝ} (ht₀t : t₀ ≤ t) (htc : t ≤ c)
    (x₀ : E) (u₁ u₂ : ℝ → F) :
    controlTrajectory A B t₀ x₀ ((Iic c).piecewise u₁ u₂) t = controlTrajectory A B t₀ x₀ u₁ t := by
  refine controlTrajectory_congr_ae x₀ ?_
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht₀t]
  exact Filter.Eventually.of_forall fun _ hs ↦ Set.piecewise_eq_of_mem _ _ _ (hs.2.trans htc)

private lemma controlTrajectory_piecewise_Iic_right {c : ℝ} [DecidablePred (· ∈ Iic c)]
    (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) {t₀ t : ℝ} (hct₀ : c ≤ t₀) (ht₀t : t₀ ≤ t)
    (x₀ : E) (u₁ u₂ : ℝ → F) :
    controlTrajectory A B t₀ x₀ ((Iic c).piecewise u₁ u₂) t = controlTrajectory A B t₀ x₀ u₂ t := by
  refine controlTrajectory_congr_ae x₀ ?_
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht₀t]
  exact Filter.Eventually.of_forall fun _ hs ↦
    Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr (hct₀.trans_lt hs.1))

/-- Invariance of `controllableSet` under simultaneous integer-period shifts of `t` and `t₀`. -/
theorem controllableSet_eq_add_int_mul_period {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (k : ℤ) (t t₀ : ℝ) (x : E) :
    controllableSet A B U t t₀ x = controllableSet A B U (t + k * T) (t₀ + k * T) x := by
  ext y; simp only [mem_controllableSet_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨fun s ↦ u (s + -(k * T)), shift_mem_admissibleControls hu (-(k * T)),
      ?_⟩, fun ⟨u, hu, h⟩ ↦ ⟨fun s ↦ u (s + k * T), shift_mem_admissibleControls hu (k * T),
      (controlTrajectory_add_int_mul_period hA hAper hBper k t y u t₀).symm.trans h⟩⟩
  rw [← h, controlTrajectory_add_int_mul_period hA hAper hBper k t y _ t₀]; congr 1; ext1 s; simp

/-- Invariance of `controllableSet` under simultaneous natural-period shifts of `t` and `t₀`. -/
theorem controllableSet_eq_add_nat_mul_period {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (k : ℕ) (t t₀ : ℝ) (x : E) :
    controllableSet A B U t t₀ x = controllableSet A B U (t + k * T) (t₀ + k * T) x := by
  simpa only [Int.cast_natCast] using
    controllableSet_eq_add_int_mul_period hA hAper hBper U (k : ℤ) t t₀ x

/-- Time-reversal identity centered at `0` equating `controllableSet A B U (-t) (-s) x` with the
forward reachable set of `(reversedA 0 A, reversedB 0 B)` from `(s, x)` at time `t`. -/
theorem controllableSet_neg_eq_reversedZero_reachableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (U : Set F) (t s : ℝ) (x : E) :
    controllableSet A B U (-t) (-s) x = reachableSet (reversedA 0 A) (reversedB 0 B) U t s x := by
  simpa only [zero_sub] using controllableSet_sub_eq_reversed_reachableSet hA hB U 0 t s x

/-- Prepending zero control on `[0, τ]` embeds `reachableSet A B U r τ 0` into
`reachableSet A B U r 0 0` whenever `0 ≤ τ ≤ r` and `0 ∈ U`. -/
theorem reachableSet_self_subset_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (h0 : (0 : F) ∈ U) {τ r : ℝ}
    (hτ : 0 ≤ τ) (hτr : τ ≤ r) : reachableSet A B U r τ 0 ⊆ reachableSet A B U r 0 0 := by
  classical
  intro x hx; rcases mem_reachableSet_iff.mp hx with ⟨u, hu, rfl⟩
  let v : ℝ → F := (Iic τ).piecewise 0 u
  have hv : v ∈ admissibleControls U :=
    piecewise_mem_admissibleControls measurableSet_Iic (zero_mem_admissibleControls h0) hu
  refine mem_reachableSet_iff.mpr ⟨v, hv, ?_⟩
  rw [← controlTrajectory_comp hA
      (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hv).1) 0 τ 0 r,
    controlTrajectory_piecewise_Iic_left A B hτ le_rfl 0 0 u,
    show controlTrajectory A B 0 0 0 τ = (0 : E) by simp,
    controlTrajectory_piecewise_Iic_right A B le_rfl hτr 0 0 u]

/-- Prepending zero control on `[0, T]` embeds `reachableSet A B U t 0 0` into
`reachableSet A B U (t + T) 0 0` for `0 ≤ t`, `0 ≤ T`, and `T`-periodic `(A, B)`. -/
theorem reachableSet_subset_add_period_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 ≤ T) (h0 : (0 : F) ∈ U)
    {t : ℝ} (ht : 0 ≤ t) : reachableSet A B U t 0 0 ⊆ reachableSet A B U (t + T) 0 0 := by
  rw [reachableSet_eq_add_int_mul_period hA hAper hBper U 1 t 0 0, Int.cast_one, one_mul, zero_add]
  exact reachableSet_self_subset_zero hA hB h0 hT (by linarith)

/-- Period-indexed union `⋃ k : ℕ, reachableSet A B U (k * T + τ) t₀ 0` of zero-state reachable
sets. -/
def reachablePeriodUnion (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T τ t₀ : ℝ) : Set E :=
  ⋃ k : ℕ, reachableSet A B U ((k : ℝ) * T + τ) t₀ 0

theorem reachablePeriodUnion_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T τ t₀ : ℝ) :
    reachablePeriodUnion A B U T τ t₀ = ⋃ k : ℕ, reachableSet A B U ((k : ℝ) * T + τ) t₀ 0 := by rfl

@[simp] theorem mem_reachablePeriodUnion_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {T τ t₀ : ℝ} {y : E} : y ∈ reachablePeriodUnion A B U T τ t₀ ↔
      ∃ k : ℕ, y ∈ reachableSet A B U ((k : ℝ) * T + τ) t₀ 0 := mem_iUnion

/-- Period-indexed union `⋃ (k : ℕ) (_ : -k * T + τ ≤ t₀), controllableSet A B U (-k * T + τ) t₀ 0`
of zero-target controllable sets at times `-k * T + τ ≤ t₀`. -/
def controllablePeriodUnion (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (T τ t₀ : ℝ) : Set E :=
  ⋃ (k : ℕ) (_ : -(k : ℝ) * T + τ ≤ t₀), controllableSet A B U (-(k : ℝ) * T + τ) t₀ 0

theorem controllablePeriodUnion_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (T τ t₀ : ℝ) : controllablePeriodUnion A B U T τ t₀ =
      ⋃ (k : ℕ) (_ : -(k : ℝ) * T + τ ≤ t₀), controllableSet A B U (-(k : ℝ) * T + τ) t₀ 0 := by rfl

@[simp] theorem mem_controllablePeriodUnion_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {T τ t₀ : ℝ} {y : E} : y ∈ controllablePeriodUnion A B U T τ t₀ ↔
      ∃ k : ℕ, -(k : ℝ) * T + τ ≤ t₀ ∧ y ∈ controllableSet A B U (-(k : ℝ) * T + τ) t₀ 0 := by
  simp [controllablePeriodUnion_def]

/-- At `t₀ = τ` with `0 ≤ T`, the time bound `-k * T + τ ≤ τ` holds for all `k : ℕ`. -/
theorem controllablePeriodUnion_self (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) : controllablePeriodUnion A B U T τ τ =
      ⋃ k : ℕ, controllableSet A B U (-(k : ℝ) * T + τ) τ 0 := by
  ext y; simp only [mem_controllablePeriodUnion_iff, mem_iUnion]
  exact exists_congr fun k ↦ and_iff_right (by linarith [mul_nonneg (Nat.cast_nonneg k) hT])

/-- At `t₀ = 0` with `0 < T`, `τ ∈ [0, T]`, and `0 ∈ U`, `controllablePeriodUnion A B U T τ 0` is
the union over `k ≥ 1` of `controllableSet A B U (-k * T + τ) 0 0`. -/
theorem controllablePeriodUnion_zero_eq_ge_one (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) {U : Set F}
    {T τ : ℝ} (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (h0 : (0 : F) ∈ U) :
    controllablePeriodUnion A B U T τ 0 =
      ⋃ (k : ℕ) (_ : 1 ≤ k), controllableSet A B U (-(k : ℝ) * T + τ) 0 0 := by
  ext y; simp only [mem_controllablePeriodUnion_iff, mem_iUnion, exists_prop]
  refine ⟨fun ⟨k, hk_le, hy⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hτ0 : τ = 0 := le_antisymm (by simpa using hk_le) hτ.1
      subst hτ0; rcases mem_controllableSet_iff.mp hy with ⟨u, _, hu_eq⟩
      rw [Nat.cast_zero, neg_zero, zero_mul, add_zero, controlTrajectory_self] at hu_eq; subst hu_eq
      exact ⟨1, le_rfl, mem_controllableSet_iff.mpr ⟨0, zero_mem_admissibleControls h0, by simp⟩⟩
    · exact ⟨k, hk_pos, hy⟩
  · exact ⟨k, by nlinarith [hτ.2, (show (1 : ℝ) ≤ k by exact_mod_cast hk)], hy⟩

/-- Period-shifted form of `controllablePeriodUnion A B U T τ 0` over `k ≥ 1` as
`⋃ k ≥ 1, controllableSet A B U τ (k * T) 0`. -/
theorem controllablePeriodUnion_zero_eq_ge_one_shift {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T τ : ℝ} (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) {U : Set F} (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (h0 : (0 : F) ∈ U) :
    controllablePeriodUnion A B U T τ 0 =
      ⋃ (k : ℕ) (_ : 1 ≤ k), controllableSet A B U τ ((k : ℝ) * T) 0 := by
  rw [controllablePeriodUnion_zero_eq_ge_one A B hT hτ h0]
  refine iUnion_congr fun k ↦ iUnion_congr fun _ ↦ ?_
  rw [controllableSet_eq_add_nat_mul_period hA hAper hBper U k (-(k : ℝ) * T + τ) 0 0]
  congr 1 <;> ring

/-- Time-reversal duality at `μ = 0` for `controllablePeriodUnion A B U T τ 0`. -/
theorem controllablePeriodUnion_zero_eq_reversedZero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {U : Set F} {T τ : ℝ}
    (hT : 0 < T) (hτ : τ ∈ Icc 0 T) (h0 : (0 : F) ∈ U) :
    controllablePeriodUnion A B U T τ 0 =
      reachablePeriodUnion (reversedA 0 A) (reversedB 0 B) U T (T - τ) 0 := by
  rw [controllablePeriodUnion_zero_eq_ge_one A B hT hτ h0]
  ext y; simp only [mem_iUnion, exists_prop, mem_reachablePeriodUnion_iff]
  refine ⟨fun ⟨k, hk, hy⟩ ↦ ⟨k - 1, ?_⟩, fun ⟨m, hy⟩ ↦ ⟨m + 1, Nat.succ_le_succ m.zero_le, ?_⟩⟩
  · have htime : -(k : ℝ) * T + τ = -(((k - 1 : ℕ) : ℝ) * T + (T - τ)) := by
      have hkR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
      rw [← hkR]; ring
    rwa [htime, ← neg_zero, controllableSet_neg_eq_reversedZero_reachableSet hA hB] at hy
  · have htime : -((m + 1 : ℕ) : ℝ) * T + τ = -((m : ℝ) * T + (T - τ)) := by push_cast; ring
    rwa [htime, ← neg_zero, controllableSet_neg_eq_reversedZero_reachableSet hA hB]

/-- Time-reversal duality at `μ = 0` for `controllablePeriodUnion A B U T τ τ`. -/
theorem controllablePeriodUnion_self_eq_reversedZero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (U : Set F) (hT : 0 ≤ T) (τ : ℝ) : controllablePeriodUnion A B U T τ τ =
      reachablePeriodUnion (reversedA 0 A) (reversedB 0 B) U T (T - τ) (T - τ) := by
  rw [controllablePeriodUnion_self A B U hT τ, reachablePeriodUnion_def]
  refine iUnion_congr fun k ↦ ?_
  have h1 : controllableSet A B U (-(k : ℝ) * T + τ) τ 0 =
      controllableSet A B U (-((k : ℝ) * T - τ)) (-(-τ)) 0 := by congr 1 <;> ring
  rw [h1, controllableSet_neg_eq_reversedZero_reachableSet hA hB,
    reachableSet_eq_add_int_mul_period (locallyIntegrable_reversedA hA 0)
      (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) U 1 ((k : ℝ) * T - τ) (-τ) 0]
  congr 1 <;> push_cast <;> ring

/-- Inclusion `reachablePeriodUnion A B U T τ τ ⊆ reachablePeriodUnion A B U T τ 0` when
`0 ≤ T`, `0 ≤ τ`, and `0 ∈ U`. -/
theorem reachablePeriodUnion_self_subset_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 ≤ τ) (h0 : (0 : F) ∈ U) :
    reachablePeriodUnion A B U T τ τ ⊆ reachablePeriodUnion A B U T τ 0 :=
  iUnion_mono fun k ↦ reachableSet_self_subset_zero hA hB h0 hτ
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) hT))

omit [CompleteSpace E] in
private lemma convex_iUnion_of_monotone {S : ℕ → Set E} (hmono : Monotone S)
    (hconv : ∀ k, Convex ℝ (S k)) : Convex ℝ (⋃ k : ℕ, S k) := by
  intro x hx y hy a b ha hb hab; rw [mem_iUnion] at hx hy ⊢
  rcases hx with ⟨k₁, hx₁⟩; rcases hy with ⟨k₂, hy₂⟩
  exact ⟨max k₁ k₂, hconv _ (hmono (le_max_left ..) hx₁) (hmono (le_max_right ..) hy₂) ha hb hab⟩

/-- Convexity of `reachablePeriodUnion A B U T τ τ` when `U` is convex and `0 ∈ U`. -/
theorem convex_reachablePeriodUnion_self {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU : Convex ℝ U) (h0 : (0 : F) ∈ U) (τ : ℝ) : Convex ℝ (reachablePeriodUnion A B U T τ τ) :=
  convex_iUnion_of_monotone (monotone_reachableSet_nat_mul_add hA hB hAper hBper h0 τ)
    fun k ↦ convex_reachableSet hA hB hU ((k : ℝ) * T + τ) τ 0

/-- Convexity of `controllablePeriodUnion A B U T τ τ` when `0 ≤ T`, `U` is convex, and `0 ∈ U`. -/
theorem convex_controllablePeriodUnion_self {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 ≤ T)
    (hU : Convex ℝ U) (h0 : (0 : F) ∈ U) (τ : ℝ) :
    Convex ℝ (controllablePeriodUnion A B U T τ τ) := by
  rw [controllablePeriodUnion_self_eq_reversedZero hA hB hAper hBper U hT τ]
  exact convex_reachablePeriodUnion_self (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0)
    (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hU h0 (T - τ)

/-- Convexity of `reachablePeriodUnion A B U T τ 0` when `0 ≤ T`, `0 ≤ τ`, `U` is convex, and
`0 ∈ U`. -/
theorem convex_reachablePeriodUnion_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hU : Convex ℝ U) (h0 : (0 : F) ∈ U) : Convex ℝ (reachablePeriodUnion A B U T τ 0) := by
  refine convex_iUnion_of_monotone (monotone_nat_of_le_succ fun k ↦ ?_)
    fun k ↦ convex_reachableSet hA hB hU ((k : ℝ) * T + τ) 0 0
  have heq : ((k + 1 : ℕ) : ℝ) * T + τ = ((k : ℝ) * T + τ) + T := by push_cast; ring
  exact heq ▸ reachableSet_subset_add_period_zero hA hB hAper hBper hT h0
    (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hT) hτ)

/-- Convexity of `interior (reachablePeriodUnion A B U T τ 0)` when `0 ≤ T`, `0 ≤ τ`, `U` is
convex, and `0 ∈ U`. -/
theorem convex_interior_reachablePeriodUnion_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hU : Convex ℝ U) (h0 : (0 : F) ∈ U) :
    Convex ℝ (interior (reachablePeriodUnion A B U T τ 0)) :=
  (convex_reachablePeriodUnion_zero hA hB hAper hBper hT hτ hU h0).interior

/-- Convexity of `controllablePeriodUnion A B U T τ 0` for `0 < T`, `τ ∈ [0, T]`, convex `U`, and
`0 ∈ U`. -/
theorem convex_controllablePeriodUnion_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) (hτ : τ ∈ Icc 0 T)
    (hU : Convex ℝ U) (h0 : (0 : F) ∈ U) : Convex ℝ (controllablePeriodUnion A B U T τ 0) := by
  rw [controllablePeriodUnion_zero_eq_reversedZero hA hB hT hτ h0]
  exact convex_reachablePeriodUnion_zero (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0)
    (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hT.le (sub_nonneg.mpr hτ.2) hU h0

/-- Convexity of `interior (controllablePeriodUnion A B U T τ 0)` for `0 < T`, `τ ∈ [0, T]`,
convex `U`, and `0 ∈ U`. -/
theorem convex_interior_controllablePeriodUnion_zero {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) (hτ : τ ∈ Icc 0 T)
    (hU : Convex ℝ U) (h0 : (0 : F) ∈ U) :
    Convex ℝ (interior (controllablePeriodUnion A B U T τ 0)) :=
  (convex_controllablePeriodUnion_zero hA hB hAper hBper hT hτ hU h0).interior

end PeriodUnionGeneral

/-! ### 2. Uniform open balls and openness of period unions -/

section UniformBallAndOpenness

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

private lemma continuous_controlTrajectory_time {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {u : ℝ → F} (hA : LocallyIntegrable A volume)
    (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume) (t₀ : ℝ) (x₀ : E) :
    Continuous (controlTrajectory A B t₀ x₀ u) := by
  rw [show controlTrajectory A B t₀ x₀ u = ODE.l1VariationOfConstants A (fun s ↦ B s (u s)) t₀ x₀
    from funext (controlTrajectory_def A B t₀ x₀ u), continuous_iff_continuousAt]
  intro t
  have hcont := (ODE.absolutelyContinuousOnInterval_l1VariationOfConstants
    hA hBu t₀ x₀ (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (by linarith)] at hcont
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma continuous_controlTrajectory_zero_shift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {u : ℝ → F} (hA : LocallyIntegrable A volume)
    (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume) (L : ℝ) :
    Continuous fun τ : ℝ ↦ controlTrajectory A B τ 0 u (L + τ) := by
  have heq : (fun τ : ℝ ↦ controlTrajectory A B τ 0 u (L + τ)) = fun τ : ℝ ↦
      controlTrajectory A B 0 0 u (L + τ) -
        ODE.l1LinearPropagator A (L + τ) τ (controlTrajectory A B 0 0 u τ) := funext fun τ ↦ by
    have hcomp := controlTrajectory_comp hA hBu 0 τ (0 : E) (L + τ)
    rw [controlTrajectory_eq_propagator_add_zero] at hcomp; exact eq_sub_of_add_eq' hcomp
  have hcL : Continuous fun t : ℝ ↦ L + t := (continuous_const (y := L)).add continuous_id
  have hc0 := continuous_controlTrajectory_time hA hBu 0 (0 : E)
  rw [heq]; exact (hc0.comp hcL).sub
    (((ODE.continuous_l1LinearPropagator hA).comp (hcL.prodMk continuous_id)).clm_apply hc0)

private lemma memLp_finset_sum_smul {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {v : ι → ℝ → F} (hv : ∀ i ∈ s, MemLp (v i) ⊤ volume) (c : ι → ℝ) :
    MemLp (∑ i ∈ s, c i • v i) ⊤ volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]; exact ((hv j (Finset.mem_insert_self j s)).const_smul (c j)).add
      (ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))

private lemma controlTrajectory_zero_finset_sum {ι E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (s : Finset ι) {v : ι → ℝ → F}
    (hv : ∀ i ∈ s, MemLp (v i) ⊤ volume) (c : ι → ℝ) (t₀ t : ℝ) :
    controlTrajectory A B t₀ 0 (∑ i ∈ s, c i • v i) t =
      ∑ i ∈ s, c i • controlTrajectory A B t₀ 0 (v i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hvj := (hv j (Finset.mem_insert_self j s)).const_smul (c j)
    have hvs := memLp_finset_sum_smul s (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)) c
    have hadd := controlTrajectory_add hA (locallyIntegrable_clm_apply hB hvj)
      (locallyIntegrable_clm_apply hB hvs) t₀ (0 : E) 0 t
    have hsm := controlTrajectory_smul A B (c j) t₀ (0 : E) (v j) t
    rw [add_zero] at hadd; rw [smul_zero] at hsm
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hadd, hsm,
      ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)]

private lemma continuous_sum_finset {ι X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs, Pi.add_def] using
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ae_norm_le_lpNorm' {F : Type*} [NormedAddCommGroup F]
    (w : Lp F ⊤ (volume : Measure ℝ)) : ∀ᵐ t ∂volume, ‖(w : ℝ → F) t‖ ≤ ‖w‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (w : ℝ → F)) (μ := volume)] with t ht
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg ((w : ℝ → F) t)), ofReal_norm]
  exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top
    (eLpNorm_exponent_top (Lp.memLp w).aestronglyMeasurable ▸ ht)

/-- Under unconstrained controllability and `0 ∈ interior U`, a single non-empty open ball around
`0` is contained in `reachableSet A B U (d * T + τ) τ 0` uniformly for all phases `τ : ℝ`. -/
theorem exists_uniform_ball_subset_reachableSet_d_period
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    ∃ ε > 0, ∀ τ : ℝ, Metric.ball (0 : Euc d) ε ⊆ reachableSet A B U ((d : ℝ) * T + τ) τ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ mem_reachableSet_iff.mpr
      ⟨0, zero_mem_admissibleControls (interior_subset hU_0), Subsingleton.elim _ _⟩⟩
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hU_0)
  have hsurj := (isUnconstrainedControllable_iff_forall_Icc hA hB hAper hBper hT).mp hctrl
  have hloc : ∀ p : Icc (0 : ℝ) T, ∃ W : Set ℝ, IsOpen W ∧ (p : ℝ) ∈ W ∧
      ∃ ε > 0, ∀ τ ∈ W, Metric.ball (0 : Euc d) ε ⊆ reachableSet A B U ((d : ℝ) * T + τ) τ 0 := by
    rintro ⟨τ₀, hτ₀⟩
    choose v hv_lp hv_eq using fun i : Fin d ↦ hsurj 0 (EuclideanSpace.single i 1) τ₀ hτ₀
    let L (τ : ℝ) : Euc d →L[ℝ] Euc d := ∑ i : Fin d, ContinuousLinearMap.smulRight
      (EuclideanSpace.proj i) (controlTrajectory A B τ 0 (v i) ((d : ℝ) * T + τ))
    have hL_cont : Continuous L := continuous_sum_finset Finset.univ fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d) (EuclideanSpace.proj i)).continuous.comp
        (continuous_controlTrajectory_zero_shift hA
          (locallyIntegrable_clm_apply hB (hv_lp i)) ((d : ℝ) * T))
    have hL_apply (τ : ℝ) (c : Euc d) :
        L τ c = ∑ i : Fin d, c.ofLp i • controlTrajectory A B τ 0 (v i) ((d : ℝ) * T + τ) := by
      dsimp only [L]; rw [sum_apply]; rfl
    have hL_τ₀ : L τ₀ = 1 := by
      ext c j; rw [hL_apply, one_apply_eq_self]; simp only [hv_eq]
      exact congrArg (fun x : Euc d ↦ x.ofLp j) (by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr c)
    let W : Set ℝ := {τ : ℝ | ‖(1 : Euc d →L[ℝ] Euc d) - L τ‖ < 1 / 2}
    let Mv : ℝ := 1 + ∑ i : Fin d, ‖(hv_lp i).toLp (v i)‖
    have hMv : 0 < Mv := by
      dsimp only [Mv]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg ((hv_lp i).toLp (v i))]
    refine ⟨W, isOpen_lt (continuous_const.sub hL_cont).norm continuous_const, by simp [W, hL_τ₀],
      δ / (2 * Mv), div_pos hδ (by positivity), fun τ hτW y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    let R : Euc d →L[ℝ] Euc d := 1 - L τ
    have hR : ‖R‖ < 1 / 2 := hτW
    have hunit : IsUnit (1 - R) := isUnit_one_sub_of_norm_lt_one (by linarith)
    let c : Euc d := ((hunit.unit⁻¹ : (Euc d →L[ℝ] Euc d)ˣ) : Euc d →L[ℝ] Euc d) y
    have hLc : L τ c = y := by
      have h1R : 1 - R = L τ := sub_sub_cancel 1 (L τ)
      calc L τ c = ((1 - R) * (hunit.unit⁻¹ : (Euc d →L[ℝ] Euc d)ˣ)) y := by rw [← h1R]; rfl
        _ = y := by rw [IsUnit.mul_val_inv]; rfl
    have hc_norm : ‖c‖ ≤ 2 * ‖y‖ := by
      have hcy : c - R c = y := by change (1 - R) c = y; rwa [sub_sub_cancel]
      have htri : ‖c‖ ≤ ‖y‖ + ‖R c‖ := by
        calc ‖c‖ = ‖y + R c‖ := by rw [← hcy, sub_add_cancel]
          _ ≤ ‖y‖ + ‖R c‖ := norm_add_le y (R c)
      linarith [(R.le_opNorm c).trans (mul_le_mul_of_nonneg_right hR.le (norm_nonneg c))]
    let u : ℝ → Euc m := ∑ i : Fin d, c.ofLp i • v i
    have hall : ∀ᵐ t ∂volume, ∀ i : Fin d, ‖v i t‖ ≤ ‖(hv_lp i).toLp (v i)‖ := by
      rw [ae_all_iff]; intro i
      filter_upwards [(hv_lp i).coeFn_toLp, ae_norm_le_lpNorm' ((hv_lp i).toLp (v i))]
        with t h1 h2 using h1 ▸ h2
    have hu_mem : u ∈ admissibleControls U := by
      refine mem_admissibleControls_iff.mpr
        ⟨memLp_finset_sum_smul Finset.univ (fun i _ ↦ hv_lp i) c.ofLp, ?_⟩
      filter_upwards [hall] with t ht
      apply hballU; rw [Metric.mem_ball, dist_zero_right]
      have hcoord (i : Fin d) : |c.ofLp i| ≤ 2 * ‖y‖ :=
        (Real.norm_eq_abs (c.ofLp i) ▸ PiLp.norm_apply_le c i).trans hc_norm
      have hsum_le : ‖u t‖ ≤ (2 * ‖y‖) * ∑ i : Fin d, ‖(hv_lp i).toLp (v i)‖ := by
        calc ‖u t‖ = ‖∑ i : Fin d, c.ofLp i • v i t‖ := by simp [u, Finset.sum_apply]
          _ ≤ ∑ i : Fin d, ‖c.ofLp i • v i t‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin d, (2 * ‖y‖) * ‖(hv_lp i).toLp (v i)‖ := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hcoord i) (ht i) (norm_nonneg _) (by positivity)
          _ = (2 * ‖y‖) * ∑ i : Fin d, ‖(hv_lp i).toLp (v i)‖ := (Finset.mul_sum ..).symm
      have hMv_le : (2 * ‖y‖) * ∑ i : Fin d, ‖(hv_lp i).toLp (v i)‖ ≤ ‖y‖ * (2 * Mv) := by
        have hle : ∑ i : Fin d, ‖(hv_lp i).toLp (v i)‖ ≤ Mv := by dsimp only [Mv]; linarith
        linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * ‖y‖ by positivity)]
      exact (hsum_le.trans hMv_le).trans_lt ((lt_div_iff₀ (by positivity)).mp hy)
    refine mem_reachableSet_iff.mpr ⟨u, hu_mem, ?_⟩
    rw [← hLc, hL_apply]
    exact controlTrajectory_zero_finset_sum hA hB Finset.univ (fun i _ ↦ hv_lp i) c.ofLp τ _
  choose W hW_open hmemW εf hεf_pos hεf_sub using hloc
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover W hW_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hmemW ⟨x, hx⟩⟩
  obtain ⟨p₀, hp₀, _⟩ := mem_iUnion₂.mp (hS_cov (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T))
  have hS_ne : S.Nonempty := ⟨p₀, hp₀⟩
  refine ⟨S.inf' hS_ne εf, (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ hεf_pos p, fun τ ↦ ?_⟩
  let k : ℤ := ⌊τ / T⌋; let τ' : ℝ := τ - (k : ℝ) * T
  have hτ'_mem : τ' ∈ Icc 0 T := ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (τ / T))),
    by dsimp only [τ', k]; linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (τ / T))]⟩
  obtain ⟨p, hpS, hτ'W⟩ := mem_iUnion₂.mp (hS_cov hτ'_mem)
  have hshift := reachableSet_eq_add_int_mul_period hA hAper hBper U k ((d : ℝ) * T + τ') τ' 0
  rw [show ((d : ℝ) * T + τ') + (k : ℝ) * T = (d : ℝ) * T + τ by dsimp only [τ']; ring,
    sub_add_cancel τ ((k : ℝ) * T)] at hshift
  exact hshift ▸ (Metric.ball_subset_ball (Finset.inf'_le εf hpS)).trans (hεf_sub p τ' hτ'W)

/-- Under unconstrained controllability and `0 ∈ interior U`, a single non-empty open ball around
`0` is contained in `controllableSet A B U (-d * T + τ) τ 0` uniformly for all phases `τ : ℝ`. -/
theorem exists_uniform_ball_subset_controllableSet_d_period
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    ∃ ε > 0, ∀ τ : ℝ, Metric.ball (0 : Euc d) ε ⊆ controllableSet A B U (-(d : ℝ) * T + τ) τ 0 := by
  obtain ⟨ε, hε, hball⟩ := exists_uniform_ball_subset_reachableSet_d_period
    (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0) hT (periodic_reversedA hAper 0)
    (periodic_reversedB hBper 0) hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper hT 0).mpr hctrl)
  refine ⟨ε, hε, fun τ ↦ ?_⟩; have h := hball (-τ)
  rwa [← controllableSet_neg_eq_reversedZero_reachableSet hA hB, neg_neg,
    show -((d : ℝ) * T + -τ) = -(d : ℝ) * T + τ by ring] at h

/-- Openness of `reachablePeriodUnion A B U T τ τ` under unconstrained controllability and
`0 ∈ interior U`. -/
theorem isOpen_reachablePeriodUnion_self
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) (τ : ℝ) :
    IsOpen (reachablePeriodUnion A B U T τ τ) := by
  obtain ⟨ε, hε, hball⟩ :=
    exists_uniform_ball_subset_reachableSet_d_period hA hB hT hAper hBper hU_0 hctrl
  rw [isOpen_iff_forall_mem_open]; intro x hx
  rcases mem_reachablePeriodUnion_iff.mp hx with ⟨k, hxk⟩
  let Φ : Euc d ≃L[ℝ] Euc d := ODE.l1LinearPropagatorEquiv A hA ((k : ℝ) * T + τ) τ
  refine ⟨(x + ·) '' (Φ '' Metric.ball 0 ε), ?_,
    isOpenMap_add_left x _ (Φ.toHomeomorph.isOpenMap _ Metric.isOpen_ball),
    ⟨0, ⟨0, Metric.mem_ball_self hε, map_zero Φ⟩, add_zero x⟩⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact mem_reachablePeriodUnion_iff.mpr ⟨k + d,
    ODE.l1LinearPropagatorEquiv_apply A hA ((k : ℝ) * T + τ) τ y ▸
      add_propagator_mem_reachableSet hA hB hAper hBper hxk (hball τ hy)⟩

/-- Openness of `controllablePeriodUnion A B U T τ τ` under unconstrained controllability and
`0 ∈ interior U`. -/
theorem isOpen_controllablePeriodUnion_self
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) (τ : ℝ) :
    IsOpen (controllablePeriodUnion A B U T τ τ) := by
  rw [controllablePeriodUnion_self_eq_reversedZero hA hB hAper hBper U hT.le τ]
  exact isOpen_reachablePeriodUnion_self (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0)
    hT (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper hT 0).mpr hctrl) (T - τ)

/-- Inclusion `reachablePeriodUnion A B U T τ τ ⊆ interior (reachablePeriodUnion A B U T τ 0)` for
`0 ≤ τ` under unconstrained controllability and `0 ∈ interior U`. -/
theorem reachablePeriodUnion_subset_interior_zero
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hτ : 0 ≤ τ)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    reachablePeriodUnion A B U T τ τ ⊆ interior (reachablePeriodUnion A B U T τ 0) :=
  interior_maximal (reachablePeriodUnion_self_subset_zero hA hB hT.le hτ (interior_subset hU_0))
    (isOpen_reachablePeriodUnion_self hA hB hT hAper hBper hU_0 hctrl τ)

/-- Inclusion `controllablePeriodUnion A B U T τ τ ⊆ interior (controllablePeriodUnion A B U T τ 0)`
for `τ ∈ [0, T]` under unconstrained controllability and `0 ∈ interior U`. -/
theorem controllablePeriodUnion_subset_interior_zero
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hτ : τ ∈ Icc 0 T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    controllablePeriodUnion A B U T τ τ ⊆ interior (controllablePeriodUnion A B U T τ 0) := by
  rw [controllablePeriodUnion_self_eq_reversedZero hA hB hAper hBper U hT.le τ,
    controllablePeriodUnion_zero_eq_reversedZero hA hB hT hτ (interior_subset hU_0)]
  exact reachablePeriodUnion_subset_interior_zero (locallyIntegrable_reversedA hA 0)
    (memLp_reversedB hB 0) hT (periodic_reversedA hAper 0) (periodic_reversedB hBper 0)
    (sub_nonneg.mpr hτ.2) hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper hT 0).mpr hctrl)

/-- Combined convexity, open-ball, openness, and interior-inclusion properties of `d`-period and
period-union reachable and controllable sets for `τ ∈ [0, T]`. -/
theorem reachable_and_controllable_periodUnion_properties
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T τ : ℝ} (hT : 0 < T)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hτ : τ ∈ Icc 0 T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) :
    Convex ℝ (reachableSet A B U ((d : ℝ) * T + τ) τ 0) ∧
      Convex ℝ (controllableSet A B U (-(d : ℝ) * T + τ) τ 0) ∧
      (∃ ε > 0, Metric.ball (0 : Euc d) ε ⊆ reachableSet A B U ((d : ℝ) * T + τ) τ 0 ∧
        Metric.ball (0 : Euc d) ε ⊆ controllableSet A B U (-(d : ℝ) * T + τ) τ 0) ∧
      Convex ℝ (reachablePeriodUnion A B U T τ τ) ∧ IsOpen (reachablePeriodUnion A B U T τ τ) ∧
      Convex ℝ (controllablePeriodUnion A B U T τ τ) ∧
      IsOpen (controllablePeriodUnion A B U T τ τ) ∧
      Convex ℝ (reachablePeriodUnion A B U T τ 0) ∧
      Convex ℝ (interior (reachablePeriodUnion A B U T τ 0)) ∧
      Convex ℝ (controllablePeriodUnion A B U T τ 0) ∧
      Convex ℝ (interior (controllablePeriodUnion A B U T τ 0)) ∧
      reachablePeriodUnion A B U T τ τ ⊆ interior (reachablePeriodUnion A B U T τ 0) ∧
      controllablePeriodUnion A B U T τ τ ⊆ interior (controllablePeriodUnion A B U T τ 0) := by
  have h0U : (0 : Euc m) ∈ U := interior_subset hU_0
  obtain ⟨ε₁, hε₁, hb₁⟩ :=
    exists_uniform_ball_subset_reachableSet_d_period hA hB hT hAper hBper hU_0 hctrl
  obtain ⟨ε₂, hε₂, hb₂⟩ :=
    exists_uniform_ball_subset_controllableSet_d_period hA hB hT hAper hBper hU_0 hctrl
  exact ⟨convex_reachableSet hA hB hU_conv _ _ 0, convex_controllableSet hA hB hU_conv _ _ 0,
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (Metric.ball_subset_ball (min_le_left ..)).trans (hb₁ τ),
      (Metric.ball_subset_ball (min_le_right ..)).trans (hb₂ τ)⟩,
    convex_reachablePeriodUnion_self hA hB hAper hBper hU_conv h0U τ,
    isOpen_reachablePeriodUnion_self hA hB hT hAper hBper hU_0 hctrl τ,
    convex_controllablePeriodUnion_self hA hB hAper hBper hT.le hU_conv h0U τ,
    isOpen_controllablePeriodUnion_self hA hB hT hAper hBper hU_0 hctrl τ,
    convex_reachablePeriodUnion_zero hA hB hAper hBper hT.le hτ.1 hU_conv h0U,
    convex_interior_reachablePeriodUnion_zero hA hB hAper hBper hT.le hτ.1 hU_conv h0U,
    convex_controllablePeriodUnion_zero hA hB hAper hBper hT hτ hU_conv h0U,
    convex_interior_controllablePeriodUnion_zero hA hB hAper hBper hT hτ hU_conv h0U,
    reachablePeriodUnion_subset_interior_zero hA hB hT hAper hBper hτ.1 hU_0 hctrl,
    controllablePeriodUnion_subset_interior_zero hA hB hT hAper hBper hτ hU_0 hctrl⟩

end UniformBallAndOpenness

/-! ### 3. Canonical phase representative and autonomized control system -/

section PhaseRep

/-- Canonical phase representative in `[0, T)` of an element of `AddCircle T`. -/
noncomputable def phaseRep (T : ℝ) [Fact (0 < T)] (τ : AddCircle T) : ℝ :=
  (AddCircle.equivIco T 0 τ).1

theorem phaseRep_def (T : ℝ) [Fact (0 < T)] (τ : AddCircle T) :
    phaseRep T τ = (AddCircle.equivIco T 0 τ).1 := by rfl

/-- `phaseRep T τ` lies in `Ico 0 T`. -/
theorem phaseRep_mem_Ico (T : ℝ) [Fact (0 < T)] (τ : AddCircle T) : phaseRep T τ ∈ Ico 0 T := by
  simpa only [phaseRep_def, zero_add] using (AddCircle.equivIco T 0 τ).2

/-- `phaseRep T τ` lies in `Icc 0 T`. -/
theorem phaseRep_mem_Icc (T : ℝ) [Fact (0 < T)] (τ : AddCircle T) : phaseRep T τ ∈ Icc 0 T :=
  Ico_subset_Icc_self (phaseRep_mem_Ico T τ)

@[simp] theorem coe_phaseRep (T : ℝ) [Fact (0 < T)] (τ : AddCircle T) :
    (phaseRep T τ : AddCircle T) = τ := AddCircle.coe_equivIco

@[simp] theorem phaseRep_coe_of_mem {T : ℝ} [Fact (0 < T)] {s : ℝ} (hs : s ∈ Ico 0 T) :
    phaseRep T (s : AddCircle T) = s :=
  AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hs)

@[simp] theorem phaseRep_zero (T : ℝ) [Fact (0 < T)] : phaseRep T 0 = 0 := by
  simpa only [AddCircle.coe_zero] using phaseRep_coe_of_mem (left_mem_Ico.mpr (Fact.out : 0 < T))

/-- Real numbers projecting to `τ : AddCircle T` differ from `phaseRep T τ` by an integer multiple
of `T`. -/
theorem coe_eq_iff_exists_int_mul_period {T : ℝ} [Fact (0 < T)] {s : ℝ} {τ : AddCircle T} :
    (s : AddCircle T) = τ ↔ ∃ k : ℤ, s = phaseRep T τ + (k : ℝ) * T := by
  conv_lhs => rw [← coe_phaseRep T τ]
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun k ↦ ?_; rw [zsmul_eq_mul]; constructor <;> intro h <;> linarith

end PhaseRep

section AutonomizedDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Trajectory `t ↦ (phaseShift T t p.1, controlTrajectory A B (phaseRep T p.1) p.2 u (...))` of
the autonomized periodic linear control system on `AddCircle T × E`. -/
noncomputable def autonomizedTrajectory (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) : AddCircle T × E :=
  (phaseShift T t p.1, controlTrajectory A B (phaseRep T p.1) p.2 u (phaseRep T p.1 + t))

theorem autonomizedTrajectory_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ) [Fact (0 < T)]
    (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) : autonomizedTrajectory A B T p u t =
      (phaseShift T t p.1, controlTrajectory A B (phaseRep T p.1) p.2 u (phaseRep T p.1 + t)) := by
  rfl

@[simp] theorem autonomizedTrajectory_fst (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) :
    (autonomizedTrajectory A B T p u t).1 = phaseShift T t p.1 := by rfl

@[simp] theorem autonomizedTrajectory_snd (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) :
    (autonomizedTrajectory A B T p u t).2 =
      controlTrajectory A B (phaseRep T p.1) p.2 u (phaseRep T p.1 + t) := by rfl

@[simp] theorem autonomizedTrajectory_zero (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) : autonomizedTrajectory A B T p u 0 = p := by
  ext <;> simp [autonomizedTrajectory_def]

/-- Under zero control, `autonomizedTrajectory` coincides with the homogeneous `skewFlow`. -/
theorem autonomizedTrajectory_zero_control {A : ℝ → E →L[ℝ] E} (B : ℝ → F →L[ℝ] E)
    (hA : LocallyIntegrable A volume) (T : ℝ) [Fact (0 < T)] (hAper : Function.Periodic A T)
    (p : AddCircle T × E) (t : ℝ) :
    autonomizedTrajectory A B T p 0 t = skewFlow A hA T hAper t p := by
  rw [skewFlow_eq_equivIco, autonomizedTrajectory_def, ← phaseRep_def,
    controlTrajectory_zero_control, add_comm]

/-- Continuity of `x ↦ autonomizedTrajectory A B T (τ, x) u t` for fixed `(τ, u, t)`. -/
theorem continuous_autonomizedTrajectory_state (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (T : ℝ) [Fact (0 < T)] (τ : AddCircle T) (u : ℝ → F) (t : ℝ) :
    Continuous fun x : E ↦ autonomizedTrajectory A B T (τ, x) u t := by
  simp only [autonomizedTrajectory_def]; refine continuous_const.prodMk ?_
  rw [show (fun x : E ↦ controlTrajectory A B (phaseRep T τ) x u (phaseRep T τ + t)) = fun x : E ↦
    ODE.l1LinearPropagator A (phaseRep T τ + t) (phaseRep T τ) x +
      controlTrajectory A B (phaseRep T τ) 0 u (phaseRep T τ + t) from
    funext fun x ↦ controlTrajectory_eq_propagator_add_zero A B _ x u _]
  exact (ODE.l1LinearPropagator A _ _).continuous.add continuous_const

/-- Continuity of `t ↦ autonomizedTrajectory A B T p u t` when `A` and `t ↦ B t (u t)` are locally
integrable. -/
theorem continuous_autonomizedTrajectory_time {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {u : ℝ → F}
    (hA : LocallyIntegrable A volume) (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume)
    (T : ℝ) [Fact (0 < T)] (p : AddCircle T × E) : Continuous (autonomizedTrajectory A B T p u) :=
  ((continuous_phaseShift T).comp (continuous_id.prodMk continuous_const)).prodMk
    ((continuous_controlTrajectory_time hA hBu (phaseRep T p.1) p.2).comp
      ((continuous_const (y := phaseRep T p.1)).add continuous_id))

/-- Semigroup concatenation of two admissible trajectories of `autonomizedTrajectory` for
`T`-periodic `(A, B)`. -/
theorem exists_concat_autonomizedTrajectory {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (p : AddCircle T × E) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) {u₁ u₂ : ℝ → F} (hu₁ : u₁ ∈ admissibleControls U)
    (hu₂ : u₂ ∈ admissibleControls U) : ∃ v ∈ admissibleControls U,
      (∀ t ∈ Icc 0 t₁, autonomizedTrajectory A B T p v t = autonomizedTrajectory A B T p u₁ t) ∧
      (∀ t ≥ 0, autonomizedTrajectory A B T p v (t₁ + t) =
        autonomizedTrajectory A B T (autonomizedTrajectory A B T p u₁ t₁) u₂ t) := by
  classical
  let q := autonomizedTrajectory A B T p u₁ t₁
  let s₀ := phaseRep T p.1; let s₁ := phaseRep T q.1
  have hp1 : (s₀ : AddCircle T) = p.1 := coe_phaseRep T p.1
  have hcoe : ((s₀ + t₁ : ℝ) : AddCircle T) = q.1 := by
    change ((s₀ + t₁ : ℝ) : AddCircle T) = phaseShift T t₁ p.1
    rw [phaseShift_def, ← hp1, AddCircle.coe_add]
  obtain ⟨k, hk⟩ := coe_eq_iff_exists_int_mul_period.mp hcoe
  let v : ℝ → F := (Iic (s₀ + t₁)).piecewise u₁ (fun s ↦ u₂ (s + -((k : ℝ) * T)))
  have hv : v ∈ admissibleControls U := piecewise_mem_admissibleControls measurableSet_Iic hu₁
    (shift_mem_admissibleControls hu₂ (-((k : ℝ) * T)))
  have hfirst : ∀ t ∈ Icc 0 t₁,
      autonomizedTrajectory A B T p v t = autonomizedTrajectory A B T p u₁ t := fun t ht ↦
    Prod.ext rfl (controlTrajectory_piecewise_Iic_left A B
      (le_add_of_nonneg_right ht.1) (add_le_add_right ht.2 s₀) p.2 u₁ _)
  refine ⟨v, hv, hfirst, fun t ht ↦ Prod.ext ?_ ?_⟩
  · rw [autonomizedTrajectory_fst, autonomizedTrajectory_fst, autonomizedTrajectory_fst,
      add_comm t₁ t, phaseShift_add]
  · change controlTrajectory A B s₀ p.2 v (s₀ + (t₁ + t)) =
      controlTrajectory A B s₁ q.2 u₂ (s₁ + t)
    rw [← add_assoc s₀ t₁ t, ← controlTrajectory_comp hA
        (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hv).1) s₀ (s₀ + t₁) p.2
        (s₀ + t₁ + t),
      show controlTrajectory A B s₀ p.2 v (s₀ + t₁) = q.2 from
        congrArg Prod.snd (hfirst t₁ ⟨ht₁, le_rfl⟩),
      controlTrajectory_piecewise_Iic_right A B le_rfl (le_add_of_nonneg_right ht) q.2 u₁ _,
      show s₀ + t₁ + t = (s₁ + t) + (k : ℝ) * T by dsimp only [s₁]; linarith,
      show s₀ + t₁ = s₁ + (k : ℝ) * T from hk,
      controlTrajectory_add_int_mul_period hA hAper hBper k s₁ q.2 _ (s₁ + t)]
    congr 1; ext1 s; simp

/-- Reachable set at time `t` from `p` for the autonomized system on `AddCircle T × E`. -/
def autonomizedReachableSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : Set (AddCircle T × E) :=
  {q | ∃ u ∈ admissibleControls U, autonomizedTrajectory A B T p u t = q}

theorem autonomizedReachableSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : autonomizedReachableSet A B U T t p =
      {q | ∃ u ∈ admissibleControls U, autonomizedTrajectory A B T p u t = q} := by rfl

@[simp] theorem mem_autonomizedReachableSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {T : ℝ} [Fact (0 < T)] {t : ℝ} {p q : AddCircle T × E} :
    q ∈ autonomizedReachableSet A B U T t p ↔
      ∃ u ∈ admissibleControls U, autonomizedTrajectory A B T p u t = q := by rfl

/-- Controllable set at duration `t` to target `p` for the autonomized system on
`AddCircle T × E`. -/
def autonomizedControllableSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : Set (AddCircle T × E) :=
  {q | ∃ u ∈ admissibleControls U, autonomizedTrajectory A B T q u t = p}

theorem autonomizedControllableSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : autonomizedControllableSet A B U T t p =
      {q | ∃ u ∈ admissibleControls U, autonomizedTrajectory A B T q u t = p} := by rfl

@[simp] theorem mem_autonomizedControllableSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} {T : ℝ} [Fact (0 < T)] {t : ℝ} {p q : AddCircle T × E} :
    q ∈ autonomizedControllableSet A B U T t p ↔
      ∃ u ∈ admissibleControls U, autonomizedTrajectory A B T q u t = p := by rfl

/-- Forward-time reachable set `⋃ t ≥ 0, autonomizedReachableSet A B U T t p` on
`AddCircle T × E`. -/
def autonomizedReachableFrom (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) : Set (AddCircle T × E) :=
  ⋃ t ≥ (0 : ℝ), autonomizedReachableSet A B U T t p

theorem autonomizedReachableFrom_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) :
    autonomizedReachableFrom A B U T p = ⋃ t ≥ (0 : ℝ), autonomizedReachableSet A B U T t p := by
  rfl

@[simp] theorem mem_autonomizedReachableFrom_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} {T : ℝ} [Fact (0 < T)] {p q : AddCircle T × E} :
    q ∈ autonomizedReachableFrom A B U T p ↔
      ∃ t ≥ (0 : ℝ), q ∈ autonomizedReachableSet A B U T t p := by
  simp [autonomizedReachableFrom_def]

/-- Controllable set `⋃ t ≥ 0, autonomizedControllableSet A B U T t p` on `AddCircle T × E`. -/
def autonomizedControllableTo (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) : Set (AddCircle T × E) :=
  ⋃ t ≥ (0 : ℝ), autonomizedControllableSet A B U T t p

theorem autonomizedControllableTo_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) : autonomizedControllableTo A B U T p =
      ⋃ t ≥ (0 : ℝ), autonomizedControllableSet A B U T t p := by rfl

@[simp] theorem mem_autonomizedControllableTo_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} {T : ℝ} [Fact (0 < T)] {p q : AddCircle T × E} :
    q ∈ autonomizedControllableTo A B U T p ↔
      ∃ t ≥ (0 : ℝ), q ∈ autonomizedControllableSet A B U T t p := by
  simp [autonomizedControllableTo_def]

/-- Transitivity of `autonomizedReachableFrom` for `T`-periodic `(A, B)`. -/
theorem autonomizedReachableFrom_trans {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) {p q r : AddCircle T × E}
    (hpq : q ∈ autonomizedReachableFrom A B U T p) (hqr : r ∈ autonomizedReachableFrom A B U T q) :
    r ∈ autonomizedReachableFrom A B U T p := by
  rcases mem_autonomizedReachableFrom_iff.mp hpq with ⟨t₁, ht₁, u₁, hu₁, rfl⟩
  rcases mem_autonomizedReachableFrom_iff.mp hqr with ⟨t₂, ht₂, u₂, hu₂, rfl⟩
  obtain ⟨v, hv, _, hconcat⟩ :=
    exists_concat_autonomizedTrajectory hA hB hAper hBper p ht₁ hu₁ hu₂
  exact mem_autonomizedReachableFrom_iff.mpr ⟨t₁ + t₂, add_nonneg ht₁ ht₂, v, hv, hconcat t₂ ht₂⟩

/-- Trajectory of the time-reversed autonomized system `τ'(t) = -1 mod T`,
`y'(t) = -A(τ(t)) y(t) - B(τ(t)) u(t)` starting from `p` at `t = 0`. -/
noncomputable def reversedAutonomizedTrajectory (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) : AddCircle T × E :=
  (phaseShift T (-t) p.1,
    controlTrajectory (reversedA (phaseRep T p.1) A) (reversedB (phaseRep T p.1) B) 0 p.2 u t)

theorem reversedAutonomizedTrajectory_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) :
    reversedAutonomizedTrajectory A B T p u t = (phaseShift T (-t) p.1,
      controlTrajectory (reversedA (phaseRep T p.1) A) (reversedB (phaseRep T p.1) B) 0 p.2 u t) :=
  by rfl

@[simp] theorem reversedAutonomizedTrajectory_fst (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) :
    (reversedAutonomizedTrajectory A B T p u t).1 = phaseShift T (-t) p.1 := by rfl

@[simp] theorem reversedAutonomizedTrajectory_snd (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) (t : ℝ) :
    (reversedAutonomizedTrajectory A B T p u t).2 =
      controlTrajectory (reversedA (phaseRep T p.1) A) (reversedB (phaseRep T p.1) B) 0 p.2 u t :=
  by rfl

@[simp] theorem reversedAutonomizedTrajectory_zero (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (T : ℝ)
    [Fact (0 < T)] (p : AddCircle T × E) (u : ℝ → F) :
    reversedAutonomizedTrajectory A B T p u 0 = p := by
  ext <;> simp [reversedAutonomizedTrajectory_def]

/-- Reachable set at time `t` from `p` for the time-reversed autonomized system on
`AddCircle T × E`. -/
def reversedAutonomizedReachableSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : Set (AddCircle T × E) :=
  {q | ∃ u ∈ admissibleControls U, reversedAutonomizedTrajectory A B T p u t = q}

theorem reversedAutonomizedReachableSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (T : ℝ) [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) :
    reversedAutonomizedReachableSet A B U T t p =
      {q | ∃ u ∈ admissibleControls U, reversedAutonomizedTrajectory A B T p u t = q} := by rfl

@[simp] theorem mem_reversedAutonomizedReachableSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} {T : ℝ} [Fact (0 < T)] {t : ℝ} {p q : AddCircle T × E} :
    q ∈ reversedAutonomizedReachableSet A B U T t p ↔
      ∃ u ∈ admissibleControls U, reversedAutonomizedTrajectory A B T p u t = q := by rfl

end AutonomizedDefs

/-! ### 4. Characterizations of autonomized sets and zero-section interiority -/

section AutonomizedCharacterizations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma reachableSet_add_of_coe_eq {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) {s : ℝ} {τ : AddCircle T}
    (hs : (s : AddCircle T) = τ) (t : ℝ) (x : E) :
    reachableSet A B U (s + t) s x = reachableSet A B U (phaseRep T τ + t) (phaseRep T τ) x := by
  obtain ⟨k, rfl⟩ := coe_eq_iff_exists_int_mul_period.mp hs
  rw [reachableSet_eq_add_int_mul_period hA hAper hBper U k (phaseRep T τ + t) (phaseRep T τ) x]
  congr 1; ring

private lemma controllableSet_add_of_coe_eq {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) {s : ℝ} {τ : AddCircle T}
    (hs : (s : AddCircle T) = τ) (t : ℝ) (x : E) :
    controllableSet A B U s (s + t) x =
      controllableSet A B U (phaseRep T τ) (phaseRep T τ + t) x := by
  obtain ⟨k, rfl⟩ := coe_eq_iff_exists_int_mul_period.mp hs
  rw [controllableSet_eq_add_int_mul_period hA hAper hBper U k (phaseRep T τ) (phaseRep T τ + t) x]
  congr 1; ring

/-- Fiberwise description of `autonomizedReachableSet` in terms of `phaseShift` and
`reachableSet`. -/
theorem autonomizedReachableSet_eq (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : autonomizedReachableSet A B U T t p =
      {q | q.1 = phaseShift T t p.1 ∧
        q.2 ∈ reachableSet A B U (phaseRep T p.1 + t) (phaseRep T p.1) p.2} := by
  ext ⟨σ, y⟩
  simp only [mem_autonomizedReachableSet_iff, autonomizedTrajectory_def, Prod.mk.injEq,
    mem_ofPred_eq, mem_reachableSet_iff]
  exact ⟨fun ⟨u, hu, h1, h2⟩ ↦ ⟨h1.symm, u, hu, h2⟩, fun ⟨h1, u, hu, h2⟩ ↦ ⟨u, hu, h1.symm, h2⟩⟩

/-- Lift-independent fiberwise description of `autonomizedReachableSet` at `((s : AddCircle T), x)`
for `T`-periodic `(A, B)`. -/
theorem autonomizedReachableSet_coe_eq {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (t s : ℝ) (x : E) :
    autonomizedReachableSet A B U T t ((s : AddCircle T), x) =
      {q | q.1 = ((s + t : ℝ) : AddCircle T) ∧ q.2 ∈ reachableSet A B U (s + t) s x} := by
  rw [autonomizedReachableSet_eq]; ext ⟨σ, y⟩
  simp only [mem_ofPred_eq, phaseShift_coe, add_comm t s]
  rw [reachableSet_add_of_coe_eq hA hAper hBper U (rfl : (s : AddCircle T) = _) t x]

/-- Fiberwise description of `autonomizedControllableSet` in terms of `phaseShift` and
`controllableSet`. -/
theorem autonomizedControllableSet_eq (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (T : ℝ)
    [Fact (0 < T)] (t : ℝ) (p : AddCircle T × E) : autonomizedControllableSet A B U T t p =
      {q | phaseShift T t q.1 = p.1 ∧
        q.2 ∈ controllableSet A B U (phaseRep T q.1) (phaseRep T q.1 + t) p.2} := by
  rcases p with ⟨τ, x⟩; ext ⟨σ, y⟩
  simp only [mem_autonomizedControllableSet_iff, autonomizedTrajectory_def, Prod.mk.injEq,
    mem_ofPred_eq, mem_controllableSet_iff]
  exact ⟨fun ⟨u, hu, h1, h2⟩ ↦ ⟨h1, u, hu, h2⟩, fun ⟨h1, u, hu, h2⟩ ↦ ⟨u, hu, h1, h2⟩⟩

/-- Lift-independent membership characterization for `autonomizedControllableSet` at
`((s : AddCircle T), y)` for `T`-periodic `(A, B)`. -/
theorem autonomizedControllableSet_coe_eq {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (t s : ℝ) (y : E) (p : AddCircle T × E) :
    ((s : AddCircle T), y) ∈ autonomizedControllableSet A B U T t p ↔
      ((s + t : ℝ) : AddCircle T) = p.1 ∧ y ∈ controllableSet A B U s (s + t) p.2 := by
  rw [autonomizedControllableSet_eq, mem_ofPred_eq, phaseShift_coe, add_comm t s,
    controllableSet_add_of_coe_eq hA hAper hBper U (rfl : (s : AddCircle T) = _) t p.2]

/-- Equality of the reachable set `reversedAutonomizedReachableSet A B U T t p` of the
time-reversed autonomized system with `autonomizedControllableSet A B U T t p`. -/
theorem reversedAutonomizedReachableSet_eq_autonomizedControllableSet
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (t : ℝ) (p : AddCircle T × E) :
    reversedAutonomizedReachableSet A B U T t p = autonomizedControllableSet A B U T t p := by
  let s₀ := phaseRep T p.1; have hs₀_coe : (s₀ : AddCircle T) = p.1 := coe_phaseRep T p.1
  ext ⟨σ, y⟩
  rw [mem_reversedAutonomizedReachableSet_iff, autonomizedControllableSet_eq, mem_ofPred_eq]
  have hphase : phaseShift T (-t) p.1 = σ ↔ phaseShift T t σ = p.1 := by
    rw [phaseShift_def, phaseShift_def, AddCircle.coe_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact eq_comm
  have hcoe_σ (h : phaseShift T t σ = p.1) : ((s₀ - t : ℝ) : AddCircle T) = σ := by
    have h' := hphase.mpr h
    rwa [phaseShift_def, ← hs₀_coe, AddCircle.coe_neg, ← sub_eq_add_neg, ← AddCircle.coe_sub] at h'
  have hrev_eq : controllableSet A B U (s₀ - t) s₀ p.2 =
      reachableSet (reversedA s₀ A) (reversedB s₀ B) U t 0 p.2 := by
    simpa only [sub_zero] using controllableSet_sub_eq_reversed_reachableSet hA hB U s₀ t 0 p.2
  refine ⟨fun ⟨u, hu, htraj⟩ ↦ ?_, fun ⟨hph, hy⟩ ↦ ?_⟩
  · rw [reversedAutonomizedTrajectory_def, Prod.mk.injEq] at htraj
    refine ⟨hphase.mp htraj.1, ?_⟩
    rw [← controllableSet_add_of_coe_eq hA hAper hBper U (hcoe_σ (hphase.mp htraj.1)) t p.2,
      sub_add_cancel, hrev_eq]
    exact mem_reachableSet_iff.mpr ⟨u, hu, htraj.2⟩
  · rw [← controllableSet_add_of_coe_eq hA hAper hBper U (hcoe_σ hph) t p.2, sub_add_cancel,
      hrev_eq] at hy
    rcases mem_reachableSet_iff.mp hy with ⟨u, hu, hy_eq⟩
    exact ⟨u, hu, Prod.ext (hphase.mpr hph) hy_eq⟩

/-- Phase-negation duality between `autonomizedControllableSet` of `(A, B)` and
`autonomizedReachableSet` of `(reversedA 0 A, reversedB 0 B)`. -/
theorem mem_autonomizedControllableSet_iff_neg_fst_mem_reversed
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (t : ℝ) (p q : AddCircle T × E) :
    q ∈ autonomizedControllableSet A B U T t p ↔
      (-q.1, q.2) ∈ autonomizedReachableSet (reversedA 0 A) (reversedB 0 B) U T t (-p.1, p.2) := by
  rw [autonomizedControllableSet_eq, autonomizedReachableSet_eq, mem_ofPred_eq, mem_ofPred_eq]
  let r := phaseRep T (-p.1)
  have hphase : phaseShift T t q.1 = p.1 ↔ -q.1 = phaseShift T t (-p.1) := by
    rw [phaseShift_def, phaseShift_def]; constructor <;> intro h
    · rw [← h]; abel
    · calc q.1 + (t : AddCircle T) = -(-q.1) + (t : AddCircle T) := by rw [neg_neg]
        _ = -(-p.1 + (t : AddCircle T)) + (t : AddCircle T) := by rw [h]
        _ = p.1 := by abel
  have h_imp (hph : phaseShift T t q.1 = p.1) :
      q.2 ∈ controllableSet A B U (phaseRep T q.1) (phaseRep T q.1 + t) p.2 ↔
        q.2 ∈ reachableSet (reversedA 0 A) (reversedB 0 B) U (r + t) r p.2 := by
    have hr : (r : AddCircle T) = -p.1 := coe_phaseRep T (-p.1)
    have hrt : ((r + t : ℝ) : AddCircle T) = -q.1 := by
      rw [hphase.mp hph, phaseShift_def, ← hr, AddCircle.coe_add]
    have hcoe_q : ((-(r + t) : ℝ) : AddCircle T) = q.1 := by
      simpa only [AddCircle.coe_neg, neg_neg] using congrArg Neg.neg hrt
    rw [← controllableSet_add_of_coe_eq hA hAper hBper U hcoe_q t p.2,
      show -(r + t) + t = -r by ring, controllableSet_neg_eq_reversedZero_reachableSet hA hB]
  exact ⟨fun ⟨hp, hq⟩ ↦ ⟨hphase.mp hp, (h_imp hp).mp hq⟩,
    fun ⟨hp, hq⟩ ↦ ⟨hphase.mpr hp, (h_imp (hphase.mpr hp)).mpr hq⟩⟩

/-- Phase-negation duality between `autonomizedControllableTo` of `(A, B)` and
`autonomizedReachableFrom` of `(reversedA 0 A, reversedB 0 B)`. -/
theorem mem_autonomizedControllableTo_iff_neg_fst_mem_reversed
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (p q : AddCircle T × E) :
    q ∈ autonomizedControllableTo A B U T p ↔
      (-q.1, q.2) ∈ autonomizedReachableFrom (reversedA 0 A) (reversedB 0 B) U T (-p.1, p.2) := by
  simp only [mem_autonomizedControllableTo_iff, mem_autonomizedReachableFrom_iff]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦
    mem_autonomizedControllableSet_iff_neg_fst_mem_reversed hA hB hAper hBper U t p q

/-- Image representation of `autonomizedControllableTo` under the involution `(τ, x) ↦ (-τ, x)`. -/
theorem autonomizedControllableTo_eq_neg_fst_image_reversed
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (p : AddCircle T × E) :
    autonomizedControllableTo A B U T p = (Prod.map Neg.neg (id : E → E)) ''
      autonomizedReachableFrom (reversedA 0 A) (reversedB 0 B) U T (-p.1, p.2) := by
  ext ⟨τ, x⟩
  rw [mem_autonomizedControllableTo_iff_neg_fst_mem_reversed hA hB hAper hBper U p (τ, x),
    mem_image]
  refine ⟨fun h ↦ ⟨(-τ, x), h, by simp [Prod.map]⟩, fun ⟨⟨σ, y⟩, h, hEq⟩ ↦ ?_⟩
  simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
  simpa only [neg_neg] using h

/-- Topological interior duality between `autonomizedControllableTo` and
`autonomizedReachableFrom (reversedA 0 A) (reversedB 0 B)` via `(τ, x) ↦ (-τ, x)`. -/
theorem mem_interior_autonomizedControllableTo_iff_reversed
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (U : Set F) (p q : AddCircle T × E) :
    q ∈ interior (autonomizedControllableTo A B U T p) ↔ (-q.1, q.2) ∈
      interior (autonomizedReachableFrom (reversedA 0 A) (reversedB 0 B) U T (-p.1, p.2)) := by
  let h : (AddCircle T × E) ≃ₜ (AddCircle T × E) :=
    (Homeomorph.neg (AddCircle T)).prodCongr (Homeomorph.refl E)
  have h_eq : (h : AddCircle T × E → AddCircle T × E) = Prod.map Neg.neg id := by
    ext ⟨σ, y⟩ <;> rfl
  rw [autonomizedControllableTo_eq_neg_fst_image_reversed hA hB hAper hBper U p, ← h_eq,
    ← h.image_interior]
  rcases q with ⟨τ, x⟩; rw [mem_image]
  refine ⟨fun ⟨⟨σ, y⟩, hmem, hEq⟩ ↦ ?_,
    fun hmem ↦ ⟨(-τ, x), hmem, by change (- -τ, x) = (τ, x); simp⟩⟩
  change (-σ, y) = (τ, x) at hEq; rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
  simpa only [neg_neg] using hmem

/-- Transitivity of `autonomizedControllableTo` for `T`-periodic `(A, B)`. -/
theorem autonomizedControllableTo_trans {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) {p q r : AddCircle T × E}
    (hqp : q ∈ autonomizedControllableTo A B U T p)
    (hrq : r ∈ autonomizedControllableTo A B U T q) :
    r ∈ autonomizedControllableTo A B U T p := by
  rw [mem_autonomizedControllableTo_iff_neg_fst_mem_reversed hA hB hAper hBper U] at hqp hrq ⊢
  exact autonomizedReachableFrom_trans (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0)
    (periodic_reversedA hAper 0) (periodic_reversedB hBper 0) hqp hrq

/-- Characterization of `autonomizedReachableFrom A B U T (0, 0)` in terms of
`reachablePeriodUnion`. -/
theorem autonomizedReachableFrom_zero_eq (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (T : ℝ) [Fact (0 < T)] : autonomizedReachableFrom A B U T (0, 0) =
      {p | p.2 ∈ reachablePeriodUnion A B U T (phaseRep T p.1) 0} := by
  have hT : 0 < T := Fact.out; ext ⟨τ, x⟩
  simp only [mem_autonomizedReachableFrom_iff, autonomizedReachableSet_eq, mem_ofPred_eq,
    phaseRep_zero, zero_add, phaseShift_def, mem_reachablePeriodUnion_iff]
  refine ⟨fun ⟨t, ht, hph, hx⟩ ↦ ?_, fun ⟨k, hx⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := coe_eq_iff_exists_int_mul_period.mp (by simpa only [zero_add] using hph.symm)
    have hk_nonneg : 0 ≤ k := by
      have hkR : (-1 : ℝ) < (k : ℝ) := by nlinarith [(phaseRep_mem_Ico T τ).2]
      exact_mod_cast (show (-1 : ℤ) < k by exact_mod_cast hkR)
    lift k to ℕ using hk_nonneg
    exact ⟨k, by simpa only [Int.cast_natCast, add_comm (phaseRep T τ)] using hx⟩
  · refine ⟨(k : ℝ) * T + phaseRep T τ,
      add_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le) (phaseRep_mem_Ico T τ).1, ?_, hx⟩
    rw [AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero,
      zero_add, coe_phaseRep]

/-- Membership in `autonomizedReachableFrom A B U T (0, 0)` via `reachablePeriodUnion`. -/
theorem mem_autonomizedReachableFrom_zero_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} {T : ℝ} [Fact (0 < T)] {p : AddCircle T × E} :
    p ∈ autonomizedReachableFrom A B U T (0, 0) ↔
      p.2 ∈ reachablePeriodUnion A B U T (phaseRep T p.1) 0 := by
  rw [autonomizedReachableFrom_zero_eq]; rfl

/-- Characterization of `autonomizedControllableTo A B U T (0, 0)` over integer multiples `k * T`
with `k ≥ 1` when `0 ∈ U`. -/
theorem autonomizedControllableTo_zero_eq (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) {U : Set F}
    (T : ℝ) [Fact (0 < T)] (h0 : (0 : F) ∈ U) : autonomizedControllableTo A B U T (0, 0) =
      {p | ∃ k : ℕ, 1 ≤ k ∧ p.2 ∈ controllableSet A B U (phaseRep T p.1) ((k : ℝ) * T) 0} := by
  have hT : 0 < T := Fact.out; ext ⟨τ, x⟩
  simp only [mem_autonomizedControllableTo_iff, autonomizedControllableSet_eq, mem_ofPred_eq]
  refine ⟨fun ⟨t, ht, hph, hx⟩ ↦ ?_, fun ⟨k, hk, hx⟩ ↦ ?_⟩
  · let s := phaseRep T τ; have hs_mem := phaseRep_mem_Ico T τ
    have hs_coe : (s : AddCircle T) = τ := coe_phaseRep T τ
    have hcoe : ((s + t : ℝ) : AddCircle T) = 0 := by
      rw [← hph, phaseShift_def, ← hs_coe, AddCircle.coe_add]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff T).mp hcoe; rw [zsmul_eq_mul] at hk
    have hk_nonneg : 0 ≤ k := by
      exact_mod_cast (nonneg_of_mul_nonneg_left (by linarith [hs_mem.1]) hT : (0 : ℝ) ≤ k)
    lift k to ℕ using hk_nonneg; rw [Int.cast_natCast] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.cast_zero, zero_mul] at hk
      have hs0 : phaseRep T τ = 0 := le_antisymm (by dsimp only [s] at hk; linarith [ht]) hs_mem.1
      have ht0 : t = 0 := le_antisymm (by dsimp only [s] at hk; linarith [hs_mem.1]) ht
      rw [hs0, ht0, add_zero] at hx; rcases mem_controllableSet_iff.mp hx with ⟨_, _, hx_eq⟩
      rw [controlTrajectory_self] at hx_eq; subst hx_eq
      exact ⟨1, le_rfl, mem_controllableSet_iff.mpr
        ⟨0, zero_mem_admissibleControls h0, by rw [hs0]; simp⟩⟩
    · exact ⟨k, hk_pos, hk.symm ▸ hx⟩
  · let s := phaseRep T τ; have hs_coe : (s : AddCircle T) = τ := coe_phaseRep T τ
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    let t := (k : ℝ) * T - s; have hst : s + t = (k : ℝ) * T := add_sub_cancel s ((k : ℝ) * T)
    refine ⟨t, by dsimp only [t]; nlinarith [(phaseRep_mem_Ico T τ).2], ?_, hst.symm ▸ hx⟩
    rw [phaseShift_def, ← hs_coe, ← AddCircle.coe_add]; change ((s + t : ℝ) : AddCircle T) = 0
    rw [hst, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]

/-- Characterization of `autonomizedControllableTo A B U T (0, 0)` via `controllablePeriodUnion`
for `T`-periodic `(A, B)` when `0 ∈ U`. -/
theorem autonomizedControllableTo_zero_eq_controllablePeriodUnion
    {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} (hA : LocallyIntegrable A volume) {T : ℝ}
    [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    {U : Set F} (h0 : (0 : F) ∈ U) : autonomizedControllableTo A B U T (0, 0) =
      {p | p.2 ∈ controllablePeriodUnion A B U T (phaseRep T p.1) 0} := by
  rw [autonomizedControllableTo_zero_eq A B T h0]; ext ⟨τ, x⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, controllablePeriodUnion_zero_eq_ge_one_shift hA hAper hBper
    (Fact.out : 0 < T) (phaseRep_mem_Icc T τ) h0]
  simp only [mem_iUnion, exists_prop]

/-- Product-set criterion: `autonomizedReachableFrom A B U T (0, 0) = Set.univ ×ˢ X` if and only if
every fiber `reachablePeriodUnion A B U T (phaseRep T τ) 0` equals `X`. -/
theorem autonomizedReachableFrom_zero_eq_univ_prod_iff (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (U : Set F) (T : ℝ) [Fact (0 < T)] (X : Set E) :
    autonomizedReachableFrom A B U T (0, 0) = Set.univ ×ˢ X ↔
      ∀ τ : AddCircle T, reachablePeriodUnion A B U T (phaseRep T τ) 0 = X := by
  rw [Set.ext_iff]; simp only [Prod.forall, mem_autonomizedReachableFrom_zero_iff, mem_prod,
    mem_univ, true_and, Set.ext_iff]

end AutonomizedCharacterizations

section ZeroSectionInterior

variable {d m : ℕ}
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-- Under unconstrained controllability and `0 ∈ interior U`, the zero section
`AddCircle T × {0}` is contained in `interior (autonomizedReachableFrom A B U T (τ, 0))` for every
initial phase `τ : AddCircle T`. -/
theorem univ_prod_zero_subset_interior_autonomizedReachableFrom
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B)
    (τ : AddCircle T) : (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
      interior (autonomizedReachableFrom A B U T (τ, 0)) := by
  have hT : 0 < T := Fact.out; have h0U : (0 : Euc m) ∈ U := interior_subset hU_0
  let sτ := phaseRep T τ; have hsτ_coe : (sτ : AddCircle T) = τ := coe_phaseRep T τ
  have hsτ : sτ ∈ Ico 0 T := phaseRep_mem_Ico T τ
  obtain ⟨ε, hε, hball⟩ :=
    exists_uniform_ball_subset_reachableSet_d_period hA hB hT hAper hBper hU_0 hctrl
  let t₁ : ℝ := (d : ℝ) * T + sτ; let t₂ (r : ℝ) : ℝ := ((d + 1 : ℕ) : ℝ) * T + r
  have ht₁_ge : sτ ≤ t₁ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) hT.le)
  have hcoast : ∀ r ≥ (0 : ℝ), ∀ y ∈ reachableSet A B U t₁ sτ 0,
      ODE.l1LinearPropagator A (t₂ r) t₁ y ∈ reachableSet A B U (t₂ r) sτ 0 := by
    classical
    intro r hr y hy; rcases mem_reachableSet_iff.mp hy with ⟨u, hu, rfl⟩
    let v : ℝ → Euc m := (Iic t₁).piecewise u 0
    have hv : v ∈ admissibleControls U :=
      piecewise_mem_admissibleControls measurableSet_Iic hu (zero_mem_admissibleControls h0U)
    have ht₁₂ : t₁ ≤ t₂ r := by dsimp only [t₁, t₂]; push_cast; linarith [hsτ.2]
    refine mem_reachableSet_iff.mpr ⟨v, hv, ?_⟩
    rw [← controlTrajectory_comp hA
        (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hv).1) sτ t₁ 0 (t₂ r),
      controlTrajectory_piecewise_Iic_left A B ht₁_ge le_rfl 0 u 0,
      controlTrajectory_piecewise_Iic_right A B le_rfl ht₁₂ _ u 0, controlTrajectory_zero_control]
  let g : ℝ → Euc d →L[ℝ] Euc d := fun r ↦ ODE.l1LinearPropagator A t₁ (t₂ r)
  have hg_cont : Continuous g := (ODE.continuous_l1LinearPropagator_right hA t₁).comp
    ((continuous_const (y := ((d + 1 : ℕ) : ℝ) * T)).add continuous_id)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc 0 (2 * T)))
  let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hunif : ∀ r ∈ Icc 0 (2 * T),
      Metric.ball (0 : Euc d) (ε / M') ⊆ reachableSet A B U (t₂ r) sτ 0 := by
    intro r hr z hz; rw [Metric.mem_ball, dist_zero_right] at hz
    let y : Euc d := g r z
    have hy_norm : ‖y‖ < ε := by
      have hgM' : ‖g r‖ ≤ M' := (hM r hr).trans (le_max_left M 1)
      exact (((g r).le_opNorm z).trans (mul_le_mul_of_nonneg_right hgM' (norm_nonneg z))).trans_lt
        (mul_comm ‖z‖ M' ▸ (lt_div_iff₀ hM'_pos).mp hz)
    have hz_eq : ODE.l1LinearPropagator A (t₂ r) t₁ y = z := by
      dsimp only [y, g]; rw [← ContinuousLinearMap.comp_apply,
        ODE.l1LinearPropagator_inv hA (t₂ r) t₁, one_apply_eq_self]
    exact hz_eq ▸ hcoast r hr.1 y (hball sτ (by rwa [Metric.mem_ball, dist_zero_right]))
  rintro ⟨σ₀, x₀⟩ ⟨_, rfl⟩
  let V : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' Ioo 0 (2 * T)
  have hσ₀_V : σ₀ ∈ V := ⟨phaseRep T σ₀ + T, ⟨by linarith [(phaseRep_mem_Ico T σ₀).1],
    by linarith [(phaseRep_mem_Ico T σ₀).2]⟩,
    by rw [AddCircle.coe_add, coe_phaseRep, AddCircle.coe_period, add_zero]⟩
  rw [mem_interior]; refine ⟨V ×ˢ Metric.ball 0 (ε / M'), ?_,
    (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo).prod Metric.isOpen_ball,
    ⟨hσ₀_V, Metric.mem_ball_self (div_pos hε hM'_pos)⟩⟩
  rintro ⟨_, z⟩ ⟨⟨r, hr, rfl⟩, hz⟩
  let t : ℝ := t₂ r - sτ; have hst : sτ + t = t₂ r := add_sub_cancel sτ (t₂ r)
  refine mem_autonomizedReachableFrom_iff.mpr
    ⟨t, by dsimp only [t, t₂]; push_cast; linarith [hsτ.2, hr.1], ?_⟩
  rw [autonomizedReachableSet_eq, mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rw [phaseShift_def, ← hsτ_coe, ← AddCircle.coe_add]
    change ((r : AddCircle T) = ((sτ + t : ℝ) : AddCircle T))
    rw [hst, show t₂ r = ((d + 1 : ℕ) : ℝ) * T + r from rfl, AddCircle.coe_add, ← nsmul_eq_mul,
      AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, zero_add]
  · change z ∈ reachableSet A B U (sτ + t) sτ 0
    exact hst ▸ hunif r (Ioo_subset_Icc_self hr) hz

/-- Under unconstrained controllability and `0 ∈ interior U`, the zero section
`AddCircle T × {0}` is contained in `interior (autonomizedControllableTo A B U T (τ, 0))` for every
target phase `τ : AddCircle T`. -/
theorem univ_prod_zero_subset_interior_autonomizedControllableTo
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B)
    (τ : AddCircle T) : (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
      interior (autonomizedControllableTo A B U T (τ, 0)) := by
  have hT : 0 < T := Fact.out; rintro ⟨σ₀, x₀⟩ ⟨_, rfl⟩
  rw [mem_interior_autonomizedControllableTo_iff_reversed hA hB hAper hBper U (τ, 0) (σ₀, 0)]
  exact univ_prod_zero_subset_interior_autonomizedReachableFrom
    (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0) (periodic_reversedA hAper 0)
    (periodic_reversedB hBper 0) hU_0
    ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper hT 0).mpr hctrl) (-τ)
    ⟨mem_univ (-σ₀), rfl⟩

/-- Under unconstrained controllability and `0 ∈ interior U`, the zero section
`AddCircle T × {0}` lies in both `interior (autonomizedReachableFrom A B U T (τ, 0))` and
`interior (autonomizedControllableTo A B U T (τ, 0))` for every `τ : AddCircle T`. -/
theorem univ_prod_zero_subset_interior_autonomized
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)]
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B)
    (τ : AddCircle T) : (Set.univ : Set (AddCircle T)) ×ˢ {(0 : Euc d)} ⊆
      interior (autonomizedReachableFrom A B U T (τ, 0)) ∩
        interior (autonomizedControllableTo A B U T (τ, 0)) :=
  subset_inter
    (univ_prod_zero_subset_interior_autonomizedReachableFrom hA hB hAper hBper hU_0 hctrl τ)
    (univ_prod_zero_subset_interior_autonomizedControllableTo hA hB hAper hBper hU_0 hctrl τ)

end ZeroSectionInterior

end Papers.arxiv_2212_05308
