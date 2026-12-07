module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Bounds
public import Papers.arxiv_2203_02283.CoveringsBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complement-Duality Helpers for `T_{4,4}(8) ≤ 36` (`arXiv:2203.02283`)

This helper module establishes multiset double-counting, small dual `(4,4)` packing bounds
(`f(4) ≤ 3`, `f(5) ≤ 7`, `f(6) ≤ 14`), the extremal `f(6) = 14` partition structure, `Fin 6`
triple/pair decompositions, and Case AB of `f(7) ≤ 23` used by
`Papers.arxiv_2203_02283.CoveringsPacking448`.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. General Multiset Double Counting & Complement Duality -/

/-- Number of sets in `C` contained in `Q`. -/
def subCount {α : Type*} [DecidableEq α] (C : Multiset (Finset α)) (Q : Finset α) : ℕ :=
  (C.filter fun T ↦ T ⊆ Q).card

/-- Complement multiset `{U \ E | E ∈ C}` on `Fin m`. -/
def dualPacking {m : ℕ} (C : Multiset (Finset (Fin m))) : Multiset (Finset (Fin m)) :=
  C.map fun E ↦ Finset.univ \ E

lemma dualPacking_def {m : ℕ} (C : Multiset (Finset (Fin m))) :
    dualPacking C = C.map fun E ↦ Finset.univ \ E := by unfold dualPacking; rfl

lemma sdiff_univ_subset_iff {m : ℕ} (E Q : Finset (Fin m)) :
    Finset.univ \ E ⊆ Q ↔ Finset.univ \ Q ⊆ E := by
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun h x hx ↦ by_contra fun he ↦ hx (h he),
    fun h x hx ↦ by_contra fun hq ↦ hx (h hq)⟩

lemma card_dualPacking {m : ℕ} (C : Multiset (Finset (Fin m))) :
    (dualPacking C).card = C.card := by
  simp [dualPacking]

lemma card_mem_dualPacking {m k : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : ∀ E ∈ C, E.card = k) {T : Finset (Fin m)} (hT : T ∈ dualPacking C) :
    T.card = m - k := by
  rcases Multiset.mem_map.mp hT with ⟨E, hE, rfl⟩
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hC E hE]

lemma subCount_def {α : Type*} [DecidableEq α] (C : Multiset (Finset α)) (Q : Finset α) :
    subCount C Q = (C.filter fun T ↦ T ⊆ Q).card := by rw [subCount]

lemma subCount_dualPacking {m : ℕ} (C : Multiset (Finset (Fin m))) (Q : Finset (Fin m)) :
    subCount (dualPacking C) Q = coverCount C (Finset.univ \ Q) := by
  rw [subCount, coverCount_def, dualPacking, Multiset.filter_map]
  simp only [Multiset.card_map]
  congr 1
  ext E
  simp only [Function.comp_apply, sdiff_univ_subset_iff]

lemma sum_filter_card_eq_sum_map {α β : Type*} (C : Multiset β)
    (S : Finset α) (R : α → β → Prop) [DecidableRel R] :
    ∑ x ∈ S, (C.filter fun T ↦ R x T).card =
      (C.map fun T ↦ (S.filter fun x ↦ R x T).card).sum := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    have hstep : ∀ x ∈ S, ((E ::ₘ M).filter fun T ↦ R x T).card =
        (if R x E then 1 else 0) + (M.filter fun T ↦ R x T).card := fun x _ ↦ by
      rw [Multiset.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]

private lemma sum_map_const_nat {α : Type*} (C : Multiset α) (c : ℕ) :
    (C.map fun _ ↦ c).sum = c * C.card := by
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-! ### 2. Small Dual `(4,4)` Bounds (`f(4) ≤ 3`, `f(5) ≤ 7`, `f(6) ≤ 14`) -/

/-- A multiset `D` of `3`-subsets of `U` in which every `4`-subset contains at most `3` sets. -/
def IsDual44 {α : Type*} [DecidableEq α] (U : Finset α)
    (D : Multiset (Finset α)) : Prop :=
  (∀ T ∈ D, T ⊆ U ∧ T.card = 3) ∧ (∀ Q ⊆ U, Q.card = 4 → subCount D Q ≤ 3)

lemma isDual44_iff {α : Type*} [DecidableEq α] {U : Finset α} {D : Multiset (Finset α)} :
    IsDual44 U D ↔ (∀ T ∈ D, T ⊆ U ∧ T.card = 3) ∧ (∀ Q ⊆ U, Q.card = 4 → subCount D Q ≤ 3) := by
  unfold IsDual44; rfl

lemma isDual44_mem {α : Type*} [DecidableEq α] {U : Finset α} {D : Multiset (Finset α)}
    (hD : IsDual44 U D) {T : Finset α} (hT : T ∈ D) : T ⊆ U ∧ T.card = 3 := by
  unfold IsDual44 at hD; exact hD.1 T hT

lemma isDual44_subCount {α : Type*} [DecidableEq α] {U : Finset α} {D : Multiset (Finset α)}
    (hD : IsDual44 U D) {Q : Finset α} (hQ : Q ⊆ U) (hQc : Q.card = 4) :
    subCount D Q ≤ 3 := by
  unfold IsDual44 at hD; exact hD.2 Q hQ hQc

lemma isDual44_erase {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (hD : IsDual44 U D) (v : α) :
    IsDual44 (U.erase v) (D.filter fun T ↦ v ∉ T) := by
  refine ⟨fun T hT ↦ ?_, fun Q hQsub hQc ↦ ?_⟩
  · rcases Multiset.mem_filter.mp hT with ⟨hTD, hvT⟩
    exact ⟨Finset.subset_erase.mpr ⟨(hD.1 T hTD).1, hvT⟩, (hD.1 T hTD).2⟩
  · calc subCount (D.filter fun T ↦ v ∉ T) Q
        ≤ subCount D Q :=
          Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ _))
      _ ≤ 3 := hD.2 Q (hQsub.trans (Finset.erase_subset v U)) hQc

lemma dual44_delete_sum {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (_hU : 4 ≤ U.card) (hD : IsDual44 U D) :
    (U.card - 3) * D.card = ∑ v ∈ U, (D.filter fun T ↦ v ∉ T).card := by
  rw [sum_filter_card_eq_sum_map]
  have hcon : D.map (fun T ↦ (U.filter fun v ↦ v ∉ T).card) = D.map (fun _ ↦ U.card - 3) := by
    refine Multiset.map_congr rfl fun T hT ↦ ?_
    rcases hD.1 T hT with ⟨hTU, hTc⟩
    have hdiff : (U \ T).card = U.card - 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTU, hTc]
    simpa [Finset.sdiff_eq_filter] using hdiff
  rw [hcon, sum_map_const_nat]

lemma dual44_le_3_of_card_eq_4 {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (hU : U.card = 4) (hD : IsDual44 U D) : D.card ≤ 3 := by
  have hsub : D.card ≤ subCount D U := by
    rw [subCount]
    have hfe : D.filter (fun T ↦ T ⊆ U) = D :=
      Multiset.filter_eq_self.mpr fun T hT ↦ (hD.1 T hT).1
    rw [hfe]
  exact hsub.trans (hD.2 U Subset.rfl hU)

lemma dual44_le_7_of_card_eq_5 {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (hU : U.card = 5) (hD : IsDual44 U D) : D.card ≤ 7 := by
  have hsum := dual44_delete_sum (by omega : 4 ≤ U.card) hD
  have hle : ∑ v ∈ U, (D.filter fun T ↦ v ∉ T).card ≤ ∑ _v ∈ U, 3 :=
    Finset.sum_le_sum fun v hv ↦
      dual44_le_3_of_card_eq_4 (by rw [Finset.card_erase_of_mem hv, hU]) (isDual44_erase hD v)
  simp only [Finset.sum_const, hU, smul_eq_mul] at hle
  rw [hU] at hsum
  omega

lemma dual44_le_14_of_card_eq_6 {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (hU : U.card = 6) (hD : IsDual44 U D) : D.card ≤ 14 := by
  have hsum := dual44_delete_sum (by omega : 4 ≤ U.card) hD
  have hle : ∑ v ∈ U, (D.filter fun T ↦ v ∉ T).card ≤ ∑ _v ∈ U, 7 :=
    Finset.sum_le_sum fun v hv ↦
      dual44_le_7_of_card_eq_5 (by rw [Finset.card_erase_of_mem hv, hU]) (isDual44_erase hD v)
  simp only [Finset.sum_const, hU, smul_eq_mul] at hle
  rw [hU] at hsum
  omega

lemma subCount_eq_sum_count {α : Type*} [DecidableEq α] {k : ℕ}
    {U : Finset α} {D : Multiset (Finset α)}
    (hD : ∀ T ∈ D, T ⊆ U ∧ T.card = k) {Q : Finset α} (_hQU : Q ⊆ U) :
    subCount D Q = ∑ T ∈ Q.powersetCard k, D.count T := by
  classical
  induction D using Multiset.induction_on with
  | empty => simp [subCount]
  | cons E M ih =>
    have hE := hD E (Multiset.mem_cons_self E M)
    have hM : ∀ T ∈ M, T ⊆ U ∧ T.card = k := fun T hT ↦ hD T (Multiset.mem_cons_of_mem hT)
    rw [subCount, Multiset.filter_cons]
    have ih' := ih hM
    rw [subCount] at ih'
    have hstep : ∑ T ∈ Q.powersetCard k, (E ::ₘ M).count T =
        (if E ∈ Q.powersetCard k then 1 else 0) + ∑ T ∈ Q.powersetCard k, M.count T := by
      have hc : ∀ T ∈ Q.powersetCard k,
          (E ::ₘ M).count T = (if E = T then 1 else 0) + M.count T := fun T _ ↦ by
        rw [Multiset.count_cons]
        by_cases hET : E = T
        · simp [hET, Nat.add_comm]
        · have hTE : T ≠ E := Ne.symm hET
          simp [hET, hTE]
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
      congr 1
      by_cases hEQ : E ∈ Q.powersetCard k
      · simp only [hEQ, ↓reduceIte]
        rw [Finset.sum_eq_single E
          (fun T _ hTE ↦ by simp only [Ne.symm hTE, ↓reduceIte])
          (fun h ↦ False.elim (h hEQ))]
        simp
      · simp only [hEQ, ↓reduceIte]
        rw [Finset.sum_eq_zero fun T hT ↦ by
          have hne : E ≠ T := fun h ↦ hEQ (h ▸ hT)
          simp only [hne, ↓reduceIte]]
    have hiff : E ⊆ Q ↔ E ∈ Q.powersetCard k := by
      rw [Finset.mem_powersetCard]; exact ⟨fun h ↦ ⟨h, hE.2⟩, fun h ↦ h.1⟩
    split_ifs with hEQ
    · have hEQ' : E ∈ Q.powersetCard k := hiff.mp hEQ
      rw [Multiset.card_add, Multiset.card_singleton, ih', hstep]
      simp only [hEQ', ↓reduceIte]
    · have hEQ' : E ∉ Q.powersetCard k := fun h ↦ hEQ (hiff.mpr h)
      rw [Multiset.card_add, Multiset.card_zero, zero_add, ih', hstep]
      simp only [hEQ', ↓reduceIte, zero_add]

lemma card_filter_mem_eq_sum_count {α : Type*} [DecidableEq α] {k : ℕ}
    {U : Finset α} {D : Multiset (Finset α)} (hD : ∀ T ∈ D, T ⊆ U ∧ T.card = k) (x : α) :
    (D.filter fun T ↦ x ∈ T).card = ∑ T ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T), D.count T := by
  classical
  induction D using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    have hE := hD E (Multiset.mem_cons_self E M)
    have ih' := ih fun T hT ↦ hD T (Multiset.mem_cons_of_mem hT)
    rw [Multiset.filter_cons]
    have hstep : ∑ T ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T), (E ::ₘ M).count T =
        (if E ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T) then 1 else 0) +
          ∑ T ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T), M.count T := by
      have hc : ∀ T ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T),
          (E ::ₘ M).count T = (if E = T then 1 else 0) + M.count T := fun T _ ↦ by
        rw [Multiset.count_cons]
        by_cases hET : E = T
        · simp [hET, Nat.add_comm]
        · have hTE : T ≠ E := Ne.symm hET
          simp [hET, hTE]
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
      congr 1
      by_cases hEm : E ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T)
      · simp only [hEm, ↓reduceIte]
        rw [Finset.sum_eq_single E
          (fun T _ hTE ↦ by simp only [Ne.symm hTE, ↓reduceIte])
          (fun h ↦ False.elim (h hEm))]
        simp
      · simp only [hEm, ↓reduceIte]
        rw [Finset.sum_eq_zero fun T hT ↦ by
          have hne : E ≠ T := fun h ↦ hEm (h ▸ hT)
          simp only [hne, ↓reduceIte]]
    have hiff : x ∈ E ↔ E ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨fun hx ↦ ⟨hE, hx⟩, fun h ↦ h.2⟩
    split_ifs with hxE
    · have hEm : E ∈ (U.powersetCard k).filter (fun T ↦ x ∈ T) := hiff.mp hxE
      rw [Multiset.card_add, Multiset.card_singleton, ih', hstep]
      simp only [hEm, ↓reduceIte]
    · have hEm : E ∉ (U.powersetCard k).filter (fun T ↦ x ∈ T) := fun h ↦ hxE (hiff.mpr h)
      rw [Multiset.card_add, Multiset.card_zero, zero_add, ih', hstep]
      simp only [hEm, ↓reduceIte, zero_add]

/-! ### 3. Extremal `f(6) = 14` Structure -/

lemma dual44_card6_structure {α : Type*} [DecidableEq α] {U : Finset α}
    {A : Multiset (Finset α)} (hU : U.card = 6) (hA : IsDual44 U A) (hAc : A.card = 14) :
    ∃ a₀ a₁ b₀ b₁ c₀ c₁ : α,
      [a₀, a₁, b₀, b₁, c₀, c₁].Nodup ∧ U = {a₀, a₁, b₀, b₁, c₀, c₁} ∧
      (∀ x ∈ U, (A.filter fun T ↦ x ∈ T).card = 7) ∧
      (∀ Q ⊆ U, Q.card = 4 →
        subCount A Q = if Q = {b₀, b₁, c₀, c₁} ∨ Q = {a₀, a₁, c₀, c₁} ∨
          Q = {a₀, a₁, b₀, b₁} then 2 else 3) := by
  let Q4 := U.powersetCard 4
  let u : Finset α → ℕ := fun Q ↦ 3 - subCount A Q
  have hQ4c : Q4.card = 15 := by rw [Finset.card_powersetCard, hU]; decide
  have hQ4_sum : ∑ Q ∈ Q4, subCount A Q = 3 * A.card := by
    simp_rw [subCount]
    rw [sum_filter_card_eq_sum_map]
    have hcon : A.map (fun T ↦ (Q4.filter fun Q ↦ T ⊆ Q).card) = A.map (fun _ ↦ 3) := by
      refine Multiset.map_congr rfl fun T hT ↦ ?_
      rcases hA.1 T hT with ⟨hTU, hTc⟩
      have hbij : (Q4.filter fun Q ↦ T ⊆ Q).card = ((U \ T).powersetCard 1).card := by
        refine Finset.card_bij (fun Q _ ↦ Q \ T) ?_ ?_ ?_
        · intro Q hQ
          rcases Finset.mem_filter.mp hQ with ⟨hQQ4, hTQ⟩
          rcases Finset.mem_powersetCard.mp hQQ4 with ⟨hQU, hQc⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hQU Subset.rfl, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTQ, hQc, hTc]
        · intro Q₁ hQ₁ Q₂ hQ₂ heq
          calc Q₁ = (Q₁ \ T) ∪ T := (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hQ₁).2).symm
            _ = (Q₂ \ T) ∪ T := by rw [heq]
            _ = Q₂ := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hQ₂).2
        · intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
          have hdisj : Disjoint S T := disjoint_sdiff_self_left.mono_left hSU
          exact ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset (hSU.trans Finset.sdiff_subset) hTU,
              by rw [Finset.card_union_of_disjoint hdisj, hSc, hTc]⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hTU,
        hU, hTc]
      decide
    rw [hcon, sum_map_const_nat]
  have hsum_u : ∑ Q ∈ Q4, u Q = 3 := by
    have hadd : ∑ Q ∈ Q4, (u Q + subCount A Q) = ∑ _Q ∈ Q4, 3 := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have hs := hA.2 Q (Finset.mem_powersetCard.mp hQ).1 (Finset.mem_powersetCard.mp hQ).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hQ4c, smul_eq_mul, hQ4_sum, hAc] at hadd
    omega
  have hx_sum : ∀ x ∈ U, ∑ Q ∈ Q4.filter (fun Q ↦ x ∉ Q), u Q =
      2 * (A.filter fun T ↦ x ∈ T).card - 13 ∧ 1 ≤ ∑ Q ∈ Q4.filter (fun Q ↦ x ∉ Q), u Q :=
    fun x hx ↦ by
      let Ux := U.erase x
      have hUxc : Ux.card = 5 := by rw [Finset.card_erase_of_mem hx, hU]
      have hQ4x : Q4.filter (fun Q ↦ x ∉ Q) = Ux.powersetCard 4 := by
        ext Q
        simp only [Q4, Ux, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
      have hQ4xc : (Q4.filter (fun Q ↦ x ∉ Q)).card = 5 := by
        rw [hQ4x, Finset.card_powersetCard, hUxc]; decide
      have hsub_sum : ∑ Q ∈ Ux.powersetCard 4, subCount A Q =
          2 * (A.card - (A.filter fun T ↦ x ∈ T).card) := by
        simp_rw [subCount]
        have hfe : ∀ Q ∈ Ux.powersetCard 4,
            (A.filter fun T ↦ T ⊆ Q).card = ((A.filter fun T ↦ x ∉ T).filter fun T ↦ T ⊆ Q).card :=
          fun Q hQ ↦ by
            have hxQ : x ∉ Q := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hQ).1).2
            congr 1; rw [Multiset.filter_filter]
            refine Multiset.filter_congr fun T _ ↦ ?_
            exact ⟨fun h ↦ ⟨h, fun hxT ↦ hxQ (h hxT)⟩, fun h ↦ h.1⟩
        rw [Finset.sum_congr rfl hfe, sum_filter_card_eq_sum_map]
        have hcon : (A.filter fun T ↦ x ∉ T).map
            (fun T ↦ ((Ux.powersetCard 4).filter fun Q ↦ T ⊆ Q).card) =
            (A.filter fun T ↦ x ∉ T).map (fun _ ↦ 2) := by
          refine Multiset.map_congr rfl fun T hT ↦ ?_
          rcases Multiset.mem_filter.mp hT with ⟨hTA, hxT⟩
          rcases hA.1 T hTA with ⟨hTU, hTc⟩
          have hTUx : T ⊆ Ux := Finset.subset_erase.mpr ⟨hTU, hxT⟩
          have hbij : ((Ux.powersetCard 4).filter fun Q ↦ T ⊆ Q).card =
              ((Ux \ T).powersetCard 1).card := by
            refine Finset.card_bij (fun Q _ ↦ Q \ T) ?_ ?_ ?_
            · intro Q hQ
              rcases Finset.mem_filter.mp hQ with ⟨hQUx, hTQ⟩
              rcases Finset.mem_powersetCard.mp hQUx with ⟨hQU, hQc⟩
              refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hQU Subset.rfl, ?_⟩
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTQ, hQc, hTc]
            · intro Q₁ hQ₁ Q₂ hQ₂ heq
              calc Q₁ = (Q₁ \ T) ∪ T :=
                    (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hQ₁).2).symm
                _ = (Q₂ \ T) ∪ T := by rw [heq]
                _ = Q₂ := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hQ₂).2
            · intro S hS
              rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
              have hdisj : Disjoint S T := disjoint_sdiff_self_left.mono_left hSU
              exact ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.union_subset (hSU.trans Finset.sdiff_subset) hTUx,
                  by rw [Finset.card_union_of_disjoint hdisj, hSc, hTc]⟩,
                Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
          rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hTUx,
            hUxc, hTc]
          decide
        rw [hcon, sum_map_const_nat]
        have hfa := congrArg Multiset.card (Multiset.filter_add_not (fun T ↦ x ∈ T) A)
        rw [Multiset.card_add] at hfa
        congr 1; omega
      have hadd : ∑ Q ∈ Q4.filter (fun Q ↦ x ∉ Q), (u Q + subCount A Q) =
          ∑ _Q ∈ Q4.filter (fun Q ↦ x ∉ Q), 3 := by
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        have hQQ4 := (Finset.mem_filter.mp hQ).1
        have hs := hA.2 Q (Finset.mem_powersetCard.mp hQQ4).1 (Finset.mem_powersetCard.mp hQQ4).2
        dsimp [u]; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, hQ4xc, smul_eq_mul, hQ4x, hsub_sum, hAc] at hadd
      have hle14 : (A.filter fun T ↦ x ∈ T).card ≤ 14 := by
        rw [← hAc]; exact Multiset.card_le_card (Multiset.filter_le _ _)
      rw [← hQ4x] at hadd
      omega
  have hu_le1 : ∀ Q ∈ Q4, u Q ≤ 1 := fun Q₀ hQ₀ ↦ by
    by_contra hgt1
    have hu₀ : 2 ≤ u Q₀ := by omega
    have hQ₀U : Q₀ ⊆ U := (Finset.mem_powersetCard.mp hQ₀).1
    have hQ₀c : Q₀.card = 4 := (Finset.mem_powersetCard.mp hQ₀).2
    have hsum_rem : ∑ Q ∈ Q4.erase Q₀, u Q ≤ 1 := by
      have := Finset.add_sum_erase Q4 u hQ₀
      omega
    have hsum_Q₀ : 4 ≤ ∑ x ∈ Q₀, ∑ Q ∈ Q4.erase Q₀, if x ∉ Q then u Q else 0 := by
      have hstep : ∀ x ∈ Q₀, 1 ≤ ∑ Q ∈ Q4.erase Q₀, if x ∉ Q then u Q else 0 := fun x hx ↦ by
        have h1 := (hx_sum x (hQ₀U hx)).2
        have hfe : (Q4.filter fun Q ↦ x ∉ Q) ⊆ (Q4.erase Q₀).filter (fun Q ↦ x ∉ Q) :=
          fun Q hQ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_filter.mp hQ).2 (heq ▸ hx),
              (Finset.mem_filter.mp hQ).1⟩, (Finset.mem_filter.mp hQ).2⟩
        rw [← Finset.sum_filter]
        exact h1.trans (Finset.sum_le_sum_of_subset hfe)
      calc 4 = ∑ _x ∈ Q₀, 1 := by rw [Finset.sum_const, hQ₀c, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ Q₀, ∑ Q ∈ Q4.erase Q₀, if x ∉ Q then u Q else 0 := Finset.sum_le_sum hstep
    rw [Finset.sum_comm] at hsum_Q₀
    have hbound : ∑ Q ∈ Q4.erase Q₀, ∑ x ∈ Q₀, (if x ∉ Q then u Q else 0) ≤
        ∑ Q ∈ Q4.erase Q₀, 2 * u Q := by
      refine Finset.sum_le_sum fun Q hQ ↦ ?_
      have hQQ4 := Finset.mem_of_mem_erase hQ
      have hQU := (Finset.mem_powersetCard.mp hQQ4).1
      have hQc := (Finset.mem_powersetCard.mp hQQ4).2
      have hnotc : (Q₀.filter fun x ↦ x ∉ Q).card ≤ 2 := by
        have hsub : Q₀.filter (fun x ↦ x ∉ Q) ⊆ U \ Q := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨hQ₀U (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
        have hdiff : (U \ Q).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQU, hU, hQc]
        exact (Finset.card_le_card hsub).trans_eq hdiff
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hnotc
    rw [← Finset.mul_sum] at hbound
    omega
  let badQ := Q4.filter fun Q ↦ u Q = 1
  have hbadQ_card : badQ.card = 3 := by
    rw [← Finset.sum_filter_add_sum_filter_not Q4 (fun Q ↦ u Q = 1)] at hsum_u
    have h1 : ∑ Q ∈ badQ, u Q = badQ.card := by
      rw [Finset.sum_congr rfl fun Q hQ ↦ (Finset.mem_filter.mp hQ).2]; simp [badQ]
    have h0 : ∑ Q ∈ Q4.filter (fun Q ↦ ¬ u Q = 1), u Q = 0 :=
      Finset.sum_eq_zero fun Q hQ ↦ by
        have hle1 := hu_le1 Q (Finset.mem_filter.mp hQ).1
        have hne1 := (Finset.mem_filter.mp hQ).2
        omega
    change ∑ Q ∈ badQ, u Q + ∑ Q ∈ Q4.filter (fun Q ↦ ¬ u Q = 1), u Q = 3 at hsum_u
    omega
  have hx_bad : ∀ x ∈ U, (badQ.filter fun Q ↦ x ∉ Q).card =
      ∑ Q ∈ Q4.filter (fun Q ↦ x ∉ Q), u Q := fun x _ ↦ by
    have hfe : (Q4.filter fun Q ↦ x ∉ Q).filter (fun Q ↦ u Q = 1) = badQ.filter fun Q ↦ x ∉ Q := by
      ext Q; simp only [badQ, Finset.mem_filter]; exact and_right_comm
    have hsplit := Finset.sum_filter_add_sum_filter_not (Q4.filter fun Q ↦ x ∉ Q) (fun Q ↦ u Q = 1)
      (f := u)
    have h1 : ∑ Q ∈ (Q4.filter fun Q ↦ x ∉ Q).filter (fun Q ↦ u Q = 1), u Q =
        (badQ.filter fun Q ↦ x ∉ Q).card := by
      rw [Finset.sum_congr rfl fun Q hQ ↦ (Finset.mem_filter.mp hQ).2, hfe]
      simp
    have h0 : ∑ Q ∈ (Q4.filter fun Q ↦ x ∉ Q).filter (fun Q ↦ ¬ u Q = 1), u Q = 0 :=
      Finset.sum_eq_zero fun Q hQ ↦ by
        have hle1 := hu_le1 Q (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
        have hne1 := (Finset.mem_filter.mp hQ).2
        omega
    omega
  have hsum_badx : ∑ x ∈ U, (badQ.filter fun Q ↦ x ∉ Q).card = 6 := by
    have hrew : ∀ x ∈ U, (badQ.filter fun Q ↦ x ∉ Q).card =
        ∑ Q ∈ badQ, if x ∉ Q then 1 else 0 := fun x _ ↦ Finset.card_filter _ _
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hstep : ∀ Q ∈ badQ, ∑ x ∈ U, (if x ∉ Q then 1 else 0) = 2 := fun Q hQ ↦ by
      have hQQ4 := (Finset.mem_filter.mp hQ).1
      have hQU := (Finset.mem_powersetCard.mp hQQ4).1
      have hQc := (Finset.mem_powersetCard.mp hQQ4).2
      rw [← Finset.card_filter]
      have hfe : U.filter (fun x ↦ x ∉ Q) = U \ Q := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
      rw [hfe, Finset.card_sdiff, Finset.inter_eq_left.mpr hQU, hU, hQc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, hbadQ_card, smul_eq_mul]
  have hx_bad_one : ∀ x ∈ U, (badQ.filter fun Q ↦ x ∉ Q).card = 1 := fun x hx ↦ by
    by_contra hne1
    have hge1 : 1 ≤ (badQ.filter fun Q ↦ x ∉ Q).card := (hx_bad x hx) ▸ (hx_sum x hx).2
    have hge2 : 2 ≤ (badQ.filter fun Q ↦ x ∉ Q).card := by omega
    have hge_tot : 7 ≤ ∑ y ∈ U, (badQ.filter fun Q ↦ y ∉ Q).card := by
      rw [← Finset.add_sum_erase U (fun y ↦ (badQ.filter fun Q ↦ y ∉ Q).card) hx]
      have hrest : 5 ≤ ∑ y ∈ U.erase x, (badQ.filter fun Q ↦ y ∉ Q).card := by
        calc 5 = ∑ _y ∈ U.erase x, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hx, hU, smul_eq_mul, mul_one]
          _ ≤ ∑ y ∈ U.erase x, (badQ.filter fun Q ↦ y ∉ Q).card :=
            Finset.sum_le_sum fun y hy ↦ (hx_bad y (Finset.mem_of_mem_erase hy)) ▸
              (hx_sum y (Finset.mem_of_mem_erase hy)).2
      omega
    omega
  have hd_seven : ∀ x ∈ U, (A.filter fun T ↦ x ∈ T).card = 7 := fun x hx ↦ by
    have h1 := hx_bad_one x hx
    have h2 := hx_bad x hx
    have h3 := (hx_sum x hx).1
    have hle14 : (A.filter fun T ↦ x ∈ T).card ≤ 14 := by
      rw [← hAc]; exact Multiset.card_le_card (Multiset.filter_le _ _)
    omega
  have hbadQ_ne : badQ.Nonempty := Finset.card_pos.mp (by omega)
  rcases hbadQ_ne with ⟨Q₀, hQ₀⟩
  have hQ₀Q4 := (Finset.mem_filter.mp hQ₀).1
  have hQ₀U := (Finset.mem_powersetCard.mp hQ₀Q4).1
  have hQ₀c := (Finset.mem_powersetCard.mp hQ₀Q4).2
  have hP₀c : (U \ Q₀).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ₀U, hU, hQ₀c]
  rcases Finset.card_eq_two.mp hP₀c with ⟨a₀, a₁, ha₀₁, hP₀eq⟩
  have ha₀U : a₀ ∈ U := (Finset.mem_sdiff.mp (by rw [hP₀eq]; simp : a₀ ∈ U \ Q₀)).1
  have ha₁U : a₁ ∈ U := (Finset.mem_sdiff.mp (by rw [hP₀eq]; simp : a₁ ∈ U \ Q₀)).1
  have ha₀nQ₀ : a₀ ∉ Q₀ := (Finset.mem_sdiff.mp (by rw [hP₀eq]; simp : a₀ ∈ U \ Q₀)).2
  have ha₁nQ₀ : a₁ ∉ Q₀ := (Finset.mem_sdiff.mp (by rw [hP₀eq]; simp : a₁ ∈ U \ Q₀)).2
  rcases Finset.card_pos.mp (by rw [hQ₀c]; omega) with ⟨x₁, hx₁Q₀⟩
  have hx₁U : x₁ ∈ U := hQ₀U hx₁Q₀
  have hx₁_bad : (badQ.filter fun Q ↦ x₁ ∉ Q).card = 1 := hx_bad_one x₁ hx₁U
  rcases Finset.card_eq_one.mp hx₁_bad with ⟨Q₁, hQ₁⟩
  have hQ₁mem : Q₁ ∈ badQ.filter (fun Q ↦ x₁ ∉ Q) := by rw [hQ₁]; simp
  have hQ₁bad := (Finset.mem_filter.mp hQ₁mem).1
  have hx₁nQ₁ := (Finset.mem_filter.mp hQ₁mem).2
  have hQ₁Q4 := (Finset.mem_filter.mp hQ₁bad).1
  have hQ₁U := (Finset.mem_powersetCard.mp hQ₁Q4).1
  have hQ₁c := (Finset.mem_powersetCard.mp hQ₁Q4).2
  have hQ₁ne₀ : Q₁ ≠ Q₀ := fun h ↦ hx₁nQ₁ (h ▸ hx₁Q₀)
  have hP₁c : (U \ Q₁).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ₁U, hU, hQ₁c]
  rcases Finset.card_eq_two.mp hP₁c with ⟨b₀, b₁, hb₀₁, hP₁eq⟩
  have hb₀U : b₀ ∈ U := (Finset.mem_sdiff.mp (by rw [hP₁eq]; simp : b₀ ∈ U \ Q₁)).1
  have hb₁U : b₁ ∈ U := (Finset.mem_sdiff.mp (by rw [hP₁eq]; simp : b₁ ∈ U \ Q₁)).1
  have hb₀nQ₁ : b₀ ∉ Q₁ := (Finset.mem_sdiff.mp (by rw [hP₁eq]; simp : b₀ ∈ U \ Q₁)).2
  have hb₁nQ₁ : b₁ ∉ Q₁ := (Finset.mem_sdiff.mp (by rw [hP₁eq]; simp : b₁ ∈ U \ Q₁)).2
  have huniq_miss : ∀ Q ∈ badQ, ∀ Q' ∈ badQ, ∀ z ∈ U, z ∉ Q → z ∉ Q' → Q = Q' :=
    fun Q hQ Q' hQ' z hz hzQ hzQ' ↦ by
      rcases Finset.card_eq_one.mp (hx_bad_one z hz) with ⟨W₀, hW₀⟩
      have h1 : Q ∈ ({W₀} : Finset _) := hW₀ ▸ Finset.mem_filter.mpr ⟨hQ, hzQ⟩
      have h2 : Q' ∈ ({W₀} : Finset _) := hW₀ ▸ Finset.mem_filter.mpr ⟨hQ', hzQ'⟩
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ hQ₁ne₀ (huniq_miss Q₁ hQ₁bad Q₀ hQ₀ a₀ ha₀U (h ▸ hb₀nQ₁) ha₀nQ₀)
  have ha₀b₁ : a₀ ≠ b₁ := fun h ↦ hQ₁ne₀ (huniq_miss Q₁ hQ₁bad Q₀ hQ₀ a₀ ha₀U (h ▸ hb₁nQ₁) ha₀nQ₀)
  have ha₁b₀ : a₁ ≠ b₀ := fun h ↦ hQ₁ne₀ (huniq_miss Q₁ hQ₁bad Q₀ hQ₀ a₁ ha₁U (h ▸ hb₀nQ₁) ha₁nQ₀)
  have ha₁b₁ : a₁ ≠ b₁ := fun h ↦ hQ₁ne₀ (huniq_miss Q₁ hQ₁bad Q₀ hQ₀ a₁ ha₁U (h ▸ hb₁nQ₁) ha₁nQ₀)
  have hQ₂_rem : (badQ \ {Q₀, Q₁}).card = 1 := by
    have hsub : {Q₀, Q₁} ⊆ badQ := fun Q hQ ↦ by
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact hQ₀
      · rw [Finset.mem_singleton.mp hQ]; exact hQ₁bad
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hbadQ_card,
      Finset.card_pair hQ₁ne₀.symm]
  rcases Finset.card_eq_one.mp hQ₂_rem with ⟨Q₂, hQ₂⟩
  have hQ₂mem : Q₂ ∈ badQ \ {Q₀, Q₁} := by rw [hQ₂]; simp
  have hQ₂bad := (Finset.mem_sdiff.mp hQ₂mem).1
  have hQ₂not01 := (Finset.mem_sdiff.mp hQ₂mem).2
  have hQ₂ne₀ : Q₂ ≠ Q₀ := fun h ↦ hQ₂not01 (h ▸ Finset.mem_insert_self _ _)
  have hQ₂ne₁ : Q₂ ≠ Q₁ :=
    fun h ↦ hQ₂not01 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hQ₂Q4 := (Finset.mem_filter.mp hQ₂bad).1
  have hQ₂U := (Finset.mem_powersetCard.mp hQ₂Q4).1
  have hQ₂c := (Finset.mem_powersetCard.mp hQ₂Q4).2
  have hP₂c : (U \ Q₂).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ₂U, hU, hQ₂c]
  rcases Finset.card_eq_two.mp hP₂c with ⟨c₀, c₁, hc₀₁, hP₂eq⟩
  have hc₀U : c₀ ∈ U := (Finset.mem_sdiff.mp (by rw [hP₂eq]; simp : c₀ ∈ U \ Q₂)).1
  have hc₁U : c₁ ∈ U := (Finset.mem_sdiff.mp (by rw [hP₂eq]; simp : c₁ ∈ U \ Q₂)).1
  have hc₀nQ₂ : c₀ ∉ Q₂ := (Finset.mem_sdiff.mp (by rw [hP₂eq]; simp : c₀ ∈ U \ Q₂)).2
  have hc₁nQ₂ : c₁ ∉ Q₂ := (Finset.mem_sdiff.mp (by rw [hP₂eq]; simp : c₁ ∈ U \ Q₂)).2
  have ha₀c₀ : a₀ ≠ c₀ := fun h ↦ hQ₂ne₀ (huniq_miss Q₂ hQ₂bad Q₀ hQ₀ a₀ ha₀U (h ▸ hc₀nQ₂) ha₀nQ₀)
  have ha₀c₁ : a₀ ≠ c₁ := fun h ↦ hQ₂ne₀ (huniq_miss Q₂ hQ₂bad Q₀ hQ₀ a₀ ha₀U (h ▸ hc₁nQ₂) ha₀nQ₀)
  have ha₁c₀ : a₁ ≠ c₀ := fun h ↦ hQ₂ne₀ (huniq_miss Q₂ hQ₂bad Q₀ hQ₀ a₁ ha₁U (h ▸ hc₀nQ₂) ha₁nQ₀)
  have ha₁c₁ : a₁ ≠ c₁ := fun h ↦ hQ₂ne₀ (huniq_miss Q₂ hQ₂bad Q₀ hQ₀ a₁ ha₁U (h ▸ hc₁nQ₂) ha₁nQ₀)
  have hb₀c₀ : b₀ ≠ c₀ :=
    fun h ↦ hQ₂ne₁ (huniq_miss Q₂ hQ₂bad Q₁ hQ₁bad b₀ hb₀U (h ▸ hc₀nQ₂) hb₀nQ₁)
  have hb₀c₁ : b₀ ≠ c₁ :=
    fun h ↦ hQ₂ne₁ (huniq_miss Q₂ hQ₂bad Q₁ hQ₁bad b₀ hb₀U (h ▸ hc₁nQ₂) hb₀nQ₁)
  have hb₁c₀ : b₁ ≠ c₀ :=
    fun h ↦ hQ₂ne₁ (huniq_miss Q₂ hQ₂bad Q₁ hQ₁bad b₁ hb₁U (h ▸ hc₀nQ₂) hb₁nQ₁)
  have hb₁c₁ : b₁ ≠ c₁ :=
    fun h ↦ hQ₂ne₁ (huniq_miss Q₂ hQ₂bad Q₁ hQ₁bad b₁ hb₁U (h ▸ hc₁nQ₂) hb₁nQ₁)
  have hnodup : [a₀, a₁, b₀, b₁, c₀, c₁].Nodup := by
    simp [ha₀₁, ha₀b₀, ha₀b₁, ha₀c₀, ha₀c₁, ha₁b₀, ha₁b₁, ha₁c₀, ha₁c₁,
      hb₀₁, hb₀c₀, hb₀c₁, hb₁c₀, hb₁c₁, hc₀₁]
  have hUeq : U = {a₀, a₁, b₀, b₁, c₀, c₁} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha₀U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha₁U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hb₀U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hb₁U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hc₀U
      rw [Finset.mem_singleton.mp hx]; exact hc₁U
    · have hc6 : ({a₀, a₁, b₀, b₁, c₀, c₁} : Finset α).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [ha₀₁, ha₀b₀, ha₀b₁, ha₀c₀, ha₀c₁]),
          Finset.card_insert_of_notMem (by simp [ha₁b₀, ha₁b₁, ha₁c₀, ha₁c₁]),
          Finset.card_insert_of_notMem (by simp [hb₀₁, hb₀c₀, hb₀c₁]),
          Finset.card_insert_of_notMem (by simp [hb₁c₀, hb₁c₁]), Finset.card_pair hc₀₁]
      rw [hU, hc6]
  have hQ₀eq : Q₀ = {b₀, b₁, c₀, c₁} := by
    have hc4 : ({b₀, b₁, c₀, c₁} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hb₀₁, hb₀c₀, hb₀c₁]),
        Finset.card_insert_of_notMem (by simp [hb₁c₀, hb₁c₁]), Finset.card_pair hc₀₁]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hQ₀c, hc4])).symm
    intro x hx
    have hxU : x ∈ U := by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hb₀U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hb₁U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hc₀U
      rw [Finset.mem_singleton.mp hx]; exact hc₁U
    by_contra hxn
    have hxP₀ : x ∈ U \ Q₀ := Finset.mem_sdiff.mpr ⟨hxU, hxn⟩
    rw [hP₀eq] at hxP₀
    rcases Finset.mem_insert.mp hxP₀ with rfl | hxP₀
    · simp [ha₀b₀, ha₀b₁, ha₀c₀, ha₀c₁] at hx
    · rw [Finset.mem_singleton.mp hxP₀] at hx
      simp [ha₁b₀, ha₁b₁, ha₁c₀, ha₁c₁] at hx
  have hQ₁eq : Q₁ = {a₀, a₁, c₀, c₁} := by
    have hc4 : ({a₀, a₁, c₀, c₁} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₀₁, ha₀c₀, ha₀c₁]),
        Finset.card_insert_of_notMem (by simp [ha₁c₀, ha₁c₁]), Finset.card_pair hc₀₁]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hQ₁c, hc4])).symm
    intro x hx
    have hxU : x ∈ U := by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha₀U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha₁U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hc₀U
      rw [Finset.mem_singleton.mp hx]; exact hc₁U
    by_contra hxn
    have hxP₁ : x ∈ U \ Q₁ := Finset.mem_sdiff.mpr ⟨hxU, hxn⟩
    rw [hP₁eq] at hxP₁
    rcases Finset.mem_insert.mp hxP₁ with rfl | hxP₁
    · simp [ha₀b₀.symm, ha₁b₀.symm, hb₀c₀, hb₀c₁] at hx
    · rw [Finset.mem_singleton.mp hxP₁] at hx
      simp [ha₀b₁.symm, ha₁b₁.symm, hb₁c₀, hb₁c₁] at hx
  have hQ₂eq : Q₂ = {a₀, a₁, b₀, b₁} := by
    have hc4 : ({a₀, a₁, b₀, b₁} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₀₁, ha₀b₀, ha₀b₁]),
        Finset.card_insert_of_notMem (by simp [ha₁b₀, ha₁b₁]), Finset.card_pair hb₀₁]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hQ₂c, hc4])).symm
    intro x hx
    have hxU : x ∈ U := by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha₀U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha₁U
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact hb₀U
      rw [Finset.mem_singleton.mp hx]; exact hb₁U
    by_contra hxn
    have hxP₂ : x ∈ U \ Q₂ := Finset.mem_sdiff.mpr ⟨hxU, hxn⟩
    rw [hP₂eq] at hxP₂
    rcases Finset.mem_insert.mp hxP₂ with rfl | hxP₂
    · simp [ha₀c₀.symm, ha₁c₀.symm, hb₀c₀.symm, hb₁c₀.symm] at hx
    · rw [Finset.mem_singleton.mp hxP₂] at hx
      simp [ha₀c₁.symm, ha₁c₁.symm, hb₀c₁.symm, hb₁c₁.symm] at hx
  have hbadQ_eq : badQ = {Q₀, Q₁, Q₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ; · exact hQ₀
      rcases Finset.mem_insert.mp hQ with rfl | hQ; · exact hQ₁bad
      rw [Finset.mem_singleton.mp hQ]; exact hQ₂bad
    · rw [Finset.card_insert_of_notMem (by simp [hQ₁ne₀.symm, hQ₂ne₀.symm]),
        Finset.card_insert_of_notMem (by simp [hQ₂ne₁.symm]), Finset.card_singleton, hbadQ_card]
  refine ⟨a₀, a₁, b₀, b₁, c₀, c₁, hnodup, hUeq, hd_seven, fun Q hQU hQc ↦ ?_⟩
  have hQQ4 : Q ∈ Q4 := Finset.mem_powersetCard.mpr ⟨hQU, hQc⟩
  have hsub_le : subCount A Q ≤ 3 := hA.2 Q hQU hQc
  split_ifs with hbad
  · have hQbad : Q ∈ badQ := by
      rw [hbadQ_eq, hQ₀eq, hQ₁eq, hQ₂eq]
      rcases hbad with rfl | rfl | rfl <;> simp
    have hu1 : u Q = 1 := (Finset.mem_filter.mp hQbad).2
    dsimp [u] at hu1; omega
  · have hQn : Q ∉ badQ := fun hQbad ↦ by
      rw [hbadQ_eq, hQ₀eq, hQ₁eq, hQ₂eq] at hQbad
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQbad
      exact hbad hQbad
    have hu_ne1 : u Q ≠ 1 := fun h ↦ hQn (Finset.mem_filter.mpr ⟨hQQ4, h⟩)
    have hu_le : u Q ≤ 1 := hu_le1 Q hQQ4
    dsimp [u] at hu_ne1 hu_le; omega

/-! ### 4. Small Subsets, `Fin 6` Decompositions, and Case AB -/

lemma subCount_triple_of_card2 {α : Type*} [DecidableEq α] {U : Finset α}
    {B : Multiset (Finset α)} (hB : ∀ E ∈ B, E ⊆ U ∧ E.card = 2)
    {x y z : α} (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    subCount B {x, y, z} = B.count {x, y} + B.count {x, z} + B.count {y, z} := by
  have hsub : {x, y, z} ⊆ U := Finset.insert_subset_iff.mpr
    ⟨hxU, Finset.insert_subset_iff.mpr ⟨hyU, Finset.singleton_subset_iff.mpr hzU⟩⟩
  rw [subCount_eq_sum_count hB hsub]
  have h12 : ({x, y} : Finset α) ≠ {x, z} := fun h ↦ by
    have hzmem : z ∈ ({x, y} : Finset α) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp [hxz.symm, hyz.symm] at hzmem
  have h13 : ({x, y} : Finset α) ≠ {y, z} := fun h ↦ by
    have hzmem : z ∈ ({x, y} : Finset α) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp [hxz.symm, hyz.symm] at hzmem
  have h23 : ({x, z} : Finset α) ≠ {y, z} := fun h ↦ by
    have hymem : y ∈ ({x, z} : Finset α) := h ▸ Finset.mem_insert_self _ _
    simp [hxy.symm, hyz] at hymem
  have hp : ({x, y, z} : Finset α).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl <;> simp
      rcases Finset.mem_insert.mp hE with rfl | hE
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxz⟩
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl <;> simp
      · rw [Finset.mem_singleton.mp hE]
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hyz⟩
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl <;> simp
    · have hcs : ({x, y, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      rw [Finset.card_powersetCard, hcs,
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      decide
  rw [hp, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  omega

lemma subCount_quad_of_card3 {α : Type*} [DecidableEq α] {U : Finset α}
    {A : Multiset (Finset α)} (hA : ∀ T ∈ A, T ⊆ U ∧ T.card = 3)
    {w x y z : α} (hwU : w ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    subCount A {w, x, y, z} =
      A.count {w, x, y} + A.count {w, x, z} + A.count {w, y, z} + A.count {x, y, z} := by
  have hsub : {w, x, y, z} ⊆ U := Finset.insert_subset_iff.mpr ⟨hwU,
    Finset.insert_subset_iff.mpr ⟨hxU, Finset.insert_subset_iff.mpr
      ⟨hyU, Finset.singleton_subset_iff.mpr hzU⟩⟩⟩
  rw [subCount_eq_sum_count hA hsub]
  have h12 : ({w, x, y} : Finset α) ≠ {w, x, z} := fun h ↦ by
    have hz : z ∈ ({w, x, y} : Finset α) := h ▸ by simp
    simp [hwz.symm, hxz.symm, hyz.symm] at hz
  have h13 : ({w, x, y} : Finset α) ≠ {w, y, z} := fun h ↦ by
    have hz : z ∈ ({w, x, y} : Finset α) := h ▸ by simp
    simp [hwz.symm, hxz.symm, hyz.symm] at hz
  have h14 : ({w, x, y} : Finset α) ≠ {x, y, z} := fun h ↦ by
    have hz : z ∈ ({w, x, y} : Finset α) := h ▸ by simp
    simp [hwz.symm, hxz.symm, hyz.symm] at hz
  have h23 : ({w, x, z} : Finset α) ≠ {w, y, z} := fun h ↦ by
    have hy : y ∈ ({w, x, z} : Finset α) := h ▸ by simp
    simp [hwy.symm, hxy.symm, hyz] at hy
  have h24 : ({w, x, z} : Finset α) ≠ {x, y, z} := fun h ↦ by
    have hy : y ∈ ({w, x, z} : Finset α) := h ▸ by simp
    simp [hwy.symm, hxy.symm, hyz] at hy
  have h34 : ({w, y, z} : Finset α) ≠ {x, y, z} := fun h ↦ by
    have hx : x ∈ ({w, y, z} : Finset α) := h ▸ by simp
    simp [hwx.symm, hxy, hxz] at hx
  have hp : ({w, x, y, z} : Finset α).powersetCard 3 =
      {{w, x, y}, {w, x, z}, {w, y, z}, {x, y, z}} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · refine Finset.mem_powersetCard.mpr ⟨fun t ht ↦ ?_, by
          rw [Finset.card_insert_of_notMem (by simp [hwx, hwy]), Finset.card_pair hxy]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl <;> simp
      rcases Finset.mem_insert.mp hT with rfl | hT
      · refine Finset.mem_powersetCard.mpr ⟨fun t ht ↦ ?_, by
          rw [Finset.card_insert_of_notMem (by simp [hwx, hwz]), Finset.card_pair hxz]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl <;> simp
      rcases Finset.mem_insert.mp hT with rfl | hT
      · refine Finset.mem_powersetCard.mpr ⟨fun t ht ↦ ?_, by
          rw [Finset.card_insert_of_notMem (by simp [hwy, hwz]), Finset.card_pair hyz]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl <;> simp
      · rw [Finset.mem_singleton.mp hT]
        refine Finset.mem_powersetCard.mpr ⟨fun t ht ↦ ?_, by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl <;> simp
    · have hcs : ({w, x, y, z} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hwx, hwy, hwz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      rw [Finset.card_powersetCard, hcs,
        Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
      decide
  rw [hp, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
  omega

private lemma powersetCard_image_of_injective {α β : Type*} [DecidableEq β]
    {S : Finset α} {v : α → β} (hv : Function.Injective v) (k : ℕ) :
    (S.image v).powersetCard k = (S.powersetCard k).image (Finset.image v) := by
  classical
  ext T
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨hTsub, hTc⟩
    rcases Finset.subset_image_iff.mp hTsub with ⟨Q, hQS, rfl⟩
    exact ⟨Q, ⟨hQS, (Finset.card_image_of_injective Q hv).symm.trans hTc⟩, rfl⟩
  · rintro ⟨Q, ⟨hQS, hQc⟩, rfl⟩
    exact ⟨Finset.image_subset_image hQS, (Finset.card_image_of_injective Q hv).trans hQc⟩

private lemma nodup_iff_injective_fin6 {α : Type*} {a b c d e f : α} :
    [a, b, c, d, e, f].Nodup ↔
      Function.Injective (![a, b, c, d, e, f] : Fin 6 → α) := by
  constructor
  · intro hnd i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
      ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | rfl
      | exact False.elim (h01 hij) | exact False.elim (h01 hij.symm)
      | exact False.elim (h02 hij) | exact False.elim (h02 hij.symm)
      | exact False.elim (h03 hij) | exact False.elim (h03 hij.symm)
      | exact False.elim (h04 hij) | exact False.elim (h04 hij.symm)
      | exact False.elim (h05 hij) | exact False.elim (h05 hij.symm)
      | exact False.elim (h12 hij) | exact False.elim (h12 hij.symm)
      | exact False.elim (h13 hij) | exact False.elim (h13 hij.symm)
      | exact False.elim (h14 hij) | exact False.elim (h14 hij.symm)
      | exact False.elim (h15 hij) | exact False.elim (h15 hij.symm)
      | exact False.elim (h23 hij) | exact False.elim (h23 hij.symm)
      | exact False.elim (h24 hij) | exact False.elim (h24 hij.symm)
      | exact False.elim (h25 hij) | exact False.elim (h25 hij.symm)
      | exact False.elim (h34 hij) | exact False.elim (h34 hij.symm)
      | exact False.elim (h35 hij) | exact False.elim (h35 hij.symm)
      | exact False.elim (h45 hij) | exact False.elim (h45 hij.symm)
  · intro hinj
    have hne : ∀ i j : Fin 6, i ≠ j → ![a, b, c, d, e, f] i ≠ ![a, b, c, d, e, f] j :=
      fun i j hij h ↦ hij (hinj h)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide),
      hne 0 5 (by decide)⟩, ⟨hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide),
      hne 1 5 (by decide)⟩, ⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide)⟩,
      ⟨hne 3 4 (by decide), hne 3 5 (by decide)⟩, hne 4 5 (by decide)⟩

lemma sum_pairs_fin6 {α : Type*} [DecidableEq α] {U : Finset α}
    {B : Multiset (Finset α)} (hB : ∀ E ∈ B, E ⊆ U ∧ E.card = 2)
    {x₀ x₁ y₀ y₁ z₀ z₁ : α} (hnd : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup)
    (hUeq : U = {x₀, x₁, y₀, y₁, z₀, z₁}) :
    B.card =
      B.count {x₀, x₁} + B.count {y₀, y₁} + B.count {z₀, z₁} +
      B.count {x₀, y₀} + B.count {x₀, y₁} + B.count {x₁, y₀} + B.count {x₁, y₁} +
      B.count {x₀, z₀} + B.count {x₀, z₁} + B.count {x₁, z₀} + B.count {x₁, z₁} +
      B.count {y₀, z₀} + B.count {y₀, z₁} + B.count {y₁, z₀} + B.count {y₁, z₁} := by
  let v : Fin 6 → α := ![x₀, x₁, y₀, y₁, z₀, z₁]
  have hv : Function.Injective v := nodup_iff_injective_fin6.mp hnd
  have hv0 : v 0 = x₀ := rfl
  have hv1 : v 1 = x₁ := rfl
  have hv2 : v 2 = y₀ := rfl
  have hv3 : v 3 = y₁ := rfl
  have hv4 : v 4 = z₀ := rfl
  have hv5 : v 5 = z₁ := rfl
  have hUim : U = Finset.univ.image v := by
    rw [hUeq]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hsub := subCount_eq_sum_count hB (Subset.rfl : U ⊆ U)
  have hall : subCount B U = B.card := by
    rw [subCount, Multiset.filter_eq_self.mpr fun E hE ↦ (hB E hE).1]
  rw [hall, hUim, powersetCard_image_of_injective hv,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective hv h)] at hsub
  let L : List (Finset (Fin 6)) :=
    [{0, 1}, {2, 3}, {4, 5}, {0, 2}, {0, 3}, {1, 2}, {1, 3},
     {0, 4}, {0, 5}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}]
  have hLnd : L.Nodup := by decide
  have hLeq : (Finset.univ : Finset (Fin 6)).powersetCard 2 = L.toFinset := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro S hS
      rw [List.mem_toFinset] at hS
      have hc : ∀ Q ∈ L, Q.card = 2 := by decide
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc S hS⟩
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hLnd]
      decide
  rw [hsub, hLeq, List.sum_toFinset _ hLnd]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.image_insert, Finset.image_singleton, hv0, hv1, hv2, hv3, hv4, hv5, add_zero]
  simp only [add_assoc]

lemma triple_decomp_fin6 {α : Type*} [DecidableEq α] {U : Finset α}
    {A : Multiset (Finset α)} (hA : ∀ T ∈ A, T ⊆ U ∧ T.card = 3)
    {x₀ x₁ y₀ y₁ z₀ z₁ : α} (hnd : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup)
    (hUeq : U = {x₀, x₁, y₀, y₁, z₀, z₁}) :
    A.card =
      (A.count {x₀, x₁, y₀} + A.count {x₀, x₁, y₁}) +
      (A.count {x₀, x₁, z₀} + A.count {x₀, x₁, z₁}) +
      (A.count {y₀, y₁, x₀} + A.count {y₀, y₁, x₁}) +
      (A.count {y₀, y₁, z₀} + A.count {y₀, y₁, z₁}) +
      (A.count {z₀, z₁, x₀} + A.count {z₀, z₁, x₁}) +
      (A.count {z₀, z₁, y₀} + A.count {z₀, z₁, y₁}) +
      (A.count {x₀, y₀, z₀} + A.count {x₀, y₀, z₁} + A.count {x₀, y₁, z₀} +
       A.count {x₀, y₁, z₁} + A.count {x₁, y₀, z₀} + A.count {x₁, y₀, z₁} +
       A.count {x₁, y₁, z₀} + A.count {x₁, y₁, z₁}) ∧
    (A.filter fun T ↦ x₀ ∈ T).card =
      (A.count {x₀, x₁, y₀} + A.count {x₀, x₁, y₁} +
       A.count {x₀, x₁, z₀} + A.count {x₀, x₁, z₁}) +
      A.count {y₀, y₁, x₀} + A.count {z₀, z₁, x₀} +
      (A.count {x₀, y₀, z₀} + A.count {x₀, y₀, z₁} +
       A.count {x₀, y₁, z₀} + A.count {x₀, y₁, z₁}) ∧
    (A.filter fun T ↦ x₁ ∈ T).card =
      (A.count {x₀, x₁, y₀} + A.count {x₀, x₁, y₁} +
       A.count {x₀, x₁, z₀} + A.count {x₀, x₁, z₁}) +
      A.count {y₀, y₁, x₁} + A.count {z₀, z₁, x₁} +
      (A.count {x₁, y₀, z₀} + A.count {x₁, y₀, z₁} +
       A.count {x₁, y₁, z₀} + A.count {x₁, y₁, z₁}) := by
  let v : Fin 6 → α := ![x₀, x₁, y₀, y₁, z₀, z₁]
  have hv : Function.Injective v := nodup_iff_injective_fin6.mp hnd
  have hv0 : v 0 = x₀ := rfl
  have hv1 : v 1 = x₁ := rfl
  have hv2 : v 2 = y₀ := rfl
  have hv3 : v 3 = y₁ := rfl
  have hv4 : v 4 = z₀ := rfl
  have hv5 : v 5 = z₁ := rfl
  have hUim : U = Finset.univ.image v := by
    rw [hUeq]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  let Lall : List (Finset (Fin 6)) :=
    [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {2, 3, 0}, {2, 3, 1},
     {2, 3, 4}, {2, 3, 5}, {4, 5, 0}, {4, 5, 1}, {4, 5, 2}, {4, 5, 3},
     {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5},
     {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}]
  let L0 : List (Finset (Fin 6)) :=
    [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {2, 3, 0}, {4, 5, 0},
     {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}]
  let L1 : List (Finset (Fin 6)) :=
    [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {2, 3, 1}, {4, 5, 1},
     {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}]
  have hndA : Lall.Nodup := by decide
  have hnd0 : L0.Nodup := by decide
  have hnd1 : L1.Nodup := by decide
  have heqA : (Finset.univ : Finset (Fin 6)).powersetCard 3 = Lall.toFinset := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro S hS
      rw [List.mem_toFinset] at hS
      have hc : ∀ Q ∈ Lall, Q.card = 3 := by decide
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc S hS⟩
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hndA]
      decide
  have hP0c :
      (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun Q ↦ (0 : Fin 6) ∈ Q)).card =
        10 := by
    have hbij :
        (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun Q ↦ (0 : Fin 6) ∈ Q)).card =
          ((Finset.univ.erase (0 : Fin 6)).powersetCard 2).card := by
      refine Finset.card_bij (fun Q _ ↦ Q.erase 0) ?_ ?_ ?_
      · intro Q hQ
        rcases Finset.mem_filter.mp hQ with ⟨hQ3, h0Q⟩
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase _ (Finset.mem_powersetCard.mp hQ3).1, ?_⟩
        rw [Finset.card_erase_of_mem h0Q, (Finset.mem_powersetCard.mp hQ3).2]
      · intro Q₁ hQ₁ Q₂ hQ₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hQ₁).2, heq,
          Finset.insert_erase (Finset.mem_filter.mp hQ₂).2]
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hSc⟩
        have h0S : (0 : Fin 6) ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
        exact ⟨insert 0 S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem h0S, hSc]⟩,
          Finset.mem_insert_self _ _⟩, Finset.erase_insert h0S⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have hP1c :
      (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun Q ↦ (1 : Fin 6) ∈ Q)).card =
        10 := by
    have hbij :
        (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun Q ↦ (1 : Fin 6) ∈ Q)).card =
          ((Finset.univ.erase (1 : Fin 6)).powersetCard 2).card := by
      refine Finset.card_bij (fun Q _ ↦ Q.erase 1) ?_ ?_ ?_
      · intro Q hQ
        rcases Finset.mem_filter.mp hQ with ⟨hQ3, h1Q⟩
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase _ (Finset.mem_powersetCard.mp hQ3).1, ?_⟩
        rw [Finset.card_erase_of_mem h1Q, (Finset.mem_powersetCard.mp hQ3).2]
      · intro Q₁ hQ₁ Q₂ hQ₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hQ₁).2, heq,
          Finset.insert_erase (Finset.mem_filter.mp hQ₂).2]
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hSc⟩
        have h1S : (1 : Fin 6) ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
        exact ⟨insert 1 S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem h1S, hSc]⟩,
          Finset.mem_insert_self _ _⟩, Finset.erase_insert h1S⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have heq0 : ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun Q ↦ (0 : Fin 6) ∈ Q) =
      L0.toFinset := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro S hS
      rw [List.mem_toFinset] at hS
      have hc : ∀ Q ∈ L0, Q.card = 3 ∧ (0 : Fin 6) ∈ Q := by decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hc S hS).1⟩,
        (hc S hS).2⟩
    · rw [hP0c, List.toFinset_card_of_nodup hnd0]; dsimp [L0]; decide
  have heq1 : ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun Q ↦ (1 : Fin 6) ∈ Q) =
      L1.toFinset := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro S hS
      rw [List.mem_toFinset] at hS
      have hc : ∀ Q ∈ L1, Q.card = 3 ∧ (1 : Fin 6) ∈ Q := by decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hc S hS).1⟩,
        (hc S hS).2⟩
    · rw [hP1c, List.toFinset_card_of_nodup hnd1]; dsimp [L1]; decide
  refine ⟨?_, ?_, ?_⟩
  · have hsub := subCount_eq_sum_count hA (Subset.rfl : U ⊆ U)
    have hall : subCount A U = A.card := by
      rw [subCount, Multiset.filter_eq_self.mpr fun T hT ↦ (hA T hT).1]
    rw [hall, hUim, powersetCard_image_of_injective hv,
      Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective hv h),
      heqA, List.sum_toFinset _ hndA] at hsub
    rw [hsub]
    simp only [Lall, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.image_insert, Finset.image_singleton, hv0, hv1, hv2, hv3, hv4, hv5, add_zero]
    simp only [add_assoc]
  · rw [card_filter_mem_eq_sum_count hA x₀, hUim, powersetCard_image_of_injective hv]
    have hf : ((Finset.univ.powersetCard 3).image (Finset.image v)).filter (fun T ↦ v 0 ∈ T) =
        ((Finset.univ.powersetCard 3).filter (fun Q ↦ (0 : Fin 6) ∈ Q)).image
          (Finset.image v) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hv0m⟩
        rcases Finset.mem_image.mp hv0m with ⟨j, hjQ, hj0⟩
        exact ⟨Q, ⟨hQ, hv hj0 ▸ hjQ⟩, rfl⟩
      · rintro ⟨Q, ⟨hQ, h0Q⟩, rfl⟩
        exact ⟨⟨Q, hQ, rfl⟩, Finset.mem_image_of_mem v h0Q⟩
    change ∑ T ∈ ((Finset.univ.powersetCard 3).image (Finset.image v)).filter
        (fun T ↦ v 0 ∈ T), A.count T = _
    rw [hf, Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective hv h),
      heq0, List.sum_toFinset _ hnd0]
    simp only [L0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.image_insert, Finset.image_singleton, hv0, hv1, hv2, hv3, hv4, hv5, add_zero]
    simp only [add_assoc]
  · rw [card_filter_mem_eq_sum_count hA x₁, hUim, powersetCard_image_of_injective hv]
    have hf : ((Finset.univ.powersetCard 3).image (Finset.image v)).filter (fun T ↦ v 1 ∈ T) =
        ((Finset.univ.powersetCard 3).filter (fun Q ↦ (1 : Fin 6) ∈ Q)).image
          (Finset.image v) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hv1m⟩
        rcases Finset.mem_image.mp hv1m with ⟨j, hjQ, hj1⟩
        exact ⟨Q, ⟨hQ, hv hj1 ▸ hjQ⟩, rfl⟩
      · rintro ⟨Q, ⟨hQ, h1Q⟩, rfl⟩
        exact ⟨⟨Q, hQ, rfl⟩, Finset.mem_image_of_mem v h1Q⟩
    change ∑ T ∈ ((Finset.univ.powersetCard 3).image (Finset.image v)).filter
        (fun T ↦ v 1 ∈ T), A.count T = _
    rw [hf, Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective hv h),
      heq1, List.sum_toFinset _ hnd1]
    simp only [L1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.image_insert, Finset.image_singleton, hv0, hv1, hv2, hv3, hv4, hv5, add_zero]
    simp only [add_assoc]

private lemma case_AB_m1_m1_m0_absurd {α : Type*} [DecidableEq α] {U : Finset α}
    {A B : Multiset (Finset α)} (hA : IsDual44 U A) (hB : ∀ E ∈ B, E ⊆ U ∧ E.card = 2)
    (hAB : ∀ T ⊆ U, T.card = 3 → subCount B T + subCount A T ≤ 3)
    {x₀ x₁ y₀ y₁ z₀ z₁ : α} (hnd : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup)
    (hUeq : U = {x₀, x₁, y₀, y₁, z₀, z₁})
    (haP2x0 : A.count {z₀, z₁, x₀} = 1) (haP2x1 : A.count {z₀, z₁, x₁} = 1)
    (haP2y0 : A.count {z₀, z₁, y₀} = 0) (haP2y1 : A.count {z₀, z₁, y₁} = 0)
    (hq_other : ∀ x ∈ ({x₀, x₁} : Finset α), ∀ y ∈ ({y₀, y₁} : Finset α),
      subCount A {x, y, z₀, z₁} = 3)
    (hm0 : B.count {x₀, x₁} = 1) (hm1 : B.count {y₀, y₁} = 1) (hm2 : B.count {z₀, z₁} = 0)
    (hb00 : B.count {x₀, x₁} + B.count {x₀, y₀} + B.count {x₁, y₀} = 2)
    (hb01 : B.count {x₀, x₁} + B.count {x₀, y₁} + B.count {x₁, y₁} = 2)
    (hb10 : B.count {y₀, y₁} + B.count {y₀, z₀} + B.count {y₁, z₀} = 2)
    (hb11 : B.count {y₀, y₁} + B.count {y₀, z₁} + B.count {y₁, z₁} = 2)
    (hb20 : B.count {z₀, z₁} + B.count {x₀, z₀} + B.count {x₀, z₁} = 2)
    (hb21 : B.count {z₀, z₁} + B.count {x₁, z₀} + B.count {x₁, z₁} = 2) : False := by
  have hx₀U : x₀ ∈ U := by rw [hUeq]; simp
  have hx₁U : x₁ ∈ U := by rw [hUeq]; simp
  have hy₀U : y₀ ∈ U := by rw [hUeq]; simp
  have hy₁U : y₁ ∈ U := by rw [hUeq]; simp
  have hz₀U : z₀ ∈ U := by rw [hUeq]; simp
  have hz₁U : z₁ ∈ U := by rw [hUeq]; simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hx₀₁, hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩,
    ⟨hx₁y₀, hx₁y₁, hx₁z₀, hx₁z₁⟩, ⟨hy₀₁, hy₀z₀, hy₀z₁⟩, ⟨hy₁z₀, hy₁z₁⟩, hz₀₁⟩
  have hT3 : ∀ p q r : α, p ∈ U → q ∈ U → r ∈ U → p ≠ q → p ≠ r → q ≠ r →
      subCount B {p, q, r} + A.count {p, q, r} ≤ 3 := fun p q r hp hq hr hpq hpr hqr ↦ by
    have hsub : {p, q, r} ⊆ U := Finset.insert_subset_iff.mpr
      ⟨hp, Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩⟩
    have hc : ({p, q, r} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    have hle := hAB {p, q, r} hsub hc
    have ha : A.count {p, q, r} ≤ subCount A {p, q, r} := by
      rw [subCount_eq_sum_count hA.1 hsub]
      exact Finset.single_le_sum (f := fun T ↦ A.count T) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_powersetCard.mpr ⟨Subset.rfl, hc⟩)
    omega
  have step : ∀ y : α, y ∈ ({y₀, y₁} : Finset α) →
      y ≠ x₀ → y ≠ x₁ → y ≠ z₀ → y ≠ z₁ →
      B.count {y, z₀} + B.count {y, z₁} = 0 := fun y hy hyx₀ hyx₁ hyz₀ hyz₁ ↦ by
    have hyU : y ∈ U := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hy₀U
      · rw [Finset.mem_singleton.mp hy]; exact hy₁U
    have haPy : A.count {z₀, z₁, y} = 0 := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact haP2y0
      · rw [Finset.mem_singleton.mp hy]; exact haP2y1
    have hq0 := hq_other x₀ (Finset.mem_insert_self _ _) y hy
    have hq1 := hq_other x₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) y hy
    rw [subCount_quad_of_card3 hA.1 hx₀U hyU hz₀U hz₁U hyx₀.symm hx₀z₀ hx₀z₁ hyz₀ hyz₁ hz₀₁] at hq0
    rw [subCount_quad_of_card3 hA.1 hx₁U hyU hz₀U hz₁U hyx₁.symm hx₁z₀ hx₁z₁ hyz₀ hyz₁ hz₀₁] at hq1
    have ht00 := hT3 x₀ y z₀ hx₀U hyU hz₀U hyx₀.symm hx₀z₀ hyz₀
    have ht01 := hT3 x₀ y z₁ hx₀U hyU hz₁U hyx₀.symm hx₀z₁ hyz₁
    have ht10 := hT3 x₁ y z₀ hx₁U hyU hz₀U hyx₁.symm hx₁z₀ hyz₀
    have ht11 := hT3 x₁ y z₁ hx₁U hyU hz₁U hyx₁.symm hx₁z₁ hyz₁
    rw [subCount_triple_of_card2 hB hx₀U hyU hz₀U hyx₀.symm hx₀z₀ hyz₀] at ht00
    rw [subCount_triple_of_card2 hB hx₀U hyU hz₁U hyx₀.symm hx₀z₁ hyz₁] at ht01
    rw [subCount_triple_of_card2 hB hx₁U hyU hz₀U hyx₁.symm hx₁z₀ hyz₀] at ht10
    rw [subCount_triple_of_card2 hB hx₁U hyU hz₁U hyx₁.symm hx₁z₁ hyz₁] at ht11
    have heq_0 : ({x₀, z₀, z₁} : Finset α) = {z₀, z₁, x₀} := by
      rw [Finset.insert_comm x₀ z₀]; congr 1; exact Finset.pair_comm x₀ z₁
    have heq_1 : ({x₁, z₀, z₁} : Finset α) = {z₀, z₁, x₁} := by
      rw [Finset.insert_comm x₁ z₀]; congr 1; exact Finset.pair_comm x₁ z₁
    have heq_y : ({y, z₀, z₁} : Finset α) = {z₀, z₁, y} := by
      rw [Finset.insert_comm y z₀]; congr 1; exact Finset.pair_comm y z₁
    rw [heq_0, heq_y, haP2x0, haPy] at hq0
    rw [heq_1, heq_y, haP2x1, haPy] at hq1
    have hby : B.count {x₀, y} + B.count {x₁, y} = 1 := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      · rw [Finset.mem_singleton.mp hy]; omega
    rcases (show B.count {x₀, y} ≥ 1 ∨ B.count {x₁, y} ≥ 1 by omega) with hge | hge
    · omega
    · omega
  have hs0 := step y₀ (Finset.mem_insert_self _ _) (Ne.symm hx₀y₀) (Ne.symm hx₁y₀) hy₀z₀ hy₀z₁
  have hs1 := step y₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Ne.symm hx₀y₁) (Ne.symm hx₁y₁) hy₁z₀ hy₁z₁
  omega

private lemma case_AB_nat_arith
    {Bcard d₀ d₁ d₂ c₀₀ c₀₁ c₁₀ c₁₁ e₀₀ e₀₁ e₁₀ e₁₁ f₀₀ f₀₁ f₁₀ f₁₁
      m₀₀₀ m₀₀₁ m₀₁₀ m₀₁₁ m₁₀₀ m₁₀₁ m₁₁₀ m₁₁₁ : ℕ}
    (hBge : 10 ≤ Bcard)
    (hBc : Bcard = d₀ + d₁ + d₂ + c₀₀ + c₀₁ + c₁₀ + c₁₁ +
      e₀₀ + e₀₁ + e₁₀ + e₁₁ + f₀₀ + f₀₁ + f₁₀ + f₁₁)
    (hmidsum : m₀₀₀ + m₀₀₁ + m₀₁₀ + m₀₁₁ + m₁₀₀ + m₁₀₁ + m₁₁₀ + m₁₁₁ = 8)
    (hb00 : d₀ + c₀₀ + c₁₀ + 1 ≤ 3) (hb01 : d₀ + c₀₁ + c₁₁ + 1 ≤ 3)
    (hb10 : d₁ + f₀₀ + f₁₀ + 1 ≤ 3) (hb11 : d₁ + f₀₁ + f₁₁ + 1 ≤ 3)
    (hb20 : d₂ + e₀₀ + e₀₁ + 1 ≤ 3) (hb21 : d₂ + e₁₀ + e₁₁ + 1 ≤ 3)
    (hm00 : c₀₀ + e₀₀ + f₀₀ + m₀₀₀ ≤ 3) (hm01 : c₀₀ + e₀₁ + f₀₁ + m₀₀₁ ≤ 3)
    (hm10 : c₀₁ + e₀₀ + f₁₀ + m₀₁₀ ≤ 3) (hm11 : c₀₁ + e₀₁ + f₁₁ + m₀₁₁ ≤ 3)
    (hm20 : c₁₀ + e₁₀ + f₀₀ + m₁₀₀ ≤ 3) (hm21 : c₁₀ + e₁₁ + f₀₁ + m₁₀₁ ≤ 3)
    (hm30 : c₁₁ + e₁₀ + f₁₀ + m₁₁₀ ≤ 3) (hm31 : c₁₁ + e₁₁ + f₁₁ + m₁₁₁ ≤ 3)
    (ha00 : d₀ + e₀₀ + e₁₀ ≤ 3) (ha01 : d₀ + e₀₁ + e₁₁ ≤ 3)
    (ha10 : d₁ + c₀₀ + c₀₁ ≤ 3) (ha11 : d₁ + c₁₀ + c₁₁ ≤ 3)
    (ha20 : d₂ + f₀₀ + f₀₁ ≤ 3) (ha21 : d₂ + f₁₀ + f₁₁ ≤ 3) :
    (d₀ + c₀₀ + c₁₀ = 2 ∧ d₀ + c₀₁ + c₁₁ = 2 ∧
     d₁ + f₀₀ + f₁₀ = 2 ∧ d₁ + f₀₁ + f₁₁ = 2 ∧
     d₂ + e₀₀ + e₀₁ = 2 ∧ d₂ + e₁₀ + e₁₁ = 2) ∧
    ((d₀ = 1 ∧ d₁ = 1 ∧ d₂ = 0) ∨
     (d₁ = 1 ∧ d₂ = 1 ∧ d₀ = 0) ∨
     (d₂ = 1 ∧ d₀ = 1 ∧ d₁ = 0)) := by
  let msum := m₀₀₀ + m₀₀₁ + m₀₁₀ + m₀₁₁ + m₁₀₀ + m₁₀₁ + m₁₁₀ + m₁₁₁
  let cross := c₀₀ + c₀₁ + c₁₀ + c₁₁ + e₀₀ + e₀₁ + e₁₀ + e₁₁ + f₀₀ + f₀₁ + f₁₀ + f₁₁
  let D := d₀ + d₁ + d₂
  have hm_sum_le :
      (c₀₀ + e₀₀ + f₀₀ + m₀₀₀) + (c₀₀ + e₀₁ + f₀₁ + m₀₀₁) +
      (c₀₁ + e₀₀ + f₁₀ + m₀₁₀) + (c₀₁ + e₀₁ + f₁₁ + m₀₁₁) +
      (c₁₀ + e₁₀ + f₀₀ + m₁₀₀) + (c₁₀ + e₁₁ + f₀₁ + m₁₀₁) +
      (c₁₁ + e₁₀ + f₁₀ + m₁₁₀) + (c₁₁ + e₁₁ + f₁₁ + m₁₁₁) ≤ 24 := by
    clear * - hm00 hm01 hm10 hm11 hm20 hm21 hm30 hm31
    omega
  have hm_id :
      (c₀₀ + e₀₀ + f₀₀ + m₀₀₀) + (c₀₀ + e₀₁ + f₀₁ + m₀₀₁) +
      (c₀₁ + e₀₀ + f₁₀ + m₀₁₀) + (c₀₁ + e₀₁ + f₁₁ + m₀₁₁) +
      (c₁₀ + e₁₀ + f₀₀ + m₁₀₀) + (c₁₀ + e₁₁ + f₀₁ + m₁₀₁) +
      (c₁₁ + e₁₀ + f₁₀ + m₁₁₀) + (c₁₁ + e₁₁ + f₁₁ + m₁₁₁) = 2 * cross + msum := by
    dsimp [cross, msum]; ring
  have hcross_le : cross ≤ 8 := by
    have hms : msum = 8 := hmidsum
    clear * - hm_sum_le hm_id hms; omega
  let b00 := d₀ + c₀₀ + c₁₀
  let b01 := d₀ + c₀₁ + c₁₁
  let b10 := d₁ + f₀₀ + f₁₀
  let b11 := d₁ + f₀₁ + f₁₁
  let b20 := d₂ + e₀₀ + e₀₁
  let b21 := d₂ + e₁₀ + e₁₁
  have hb_sum_le : b00 + b01 + b10 + b11 + b20 + b21 ≤ 12 := by
    dsimp [b00, b01, b10, b11, b20, b21]
    clear * - hb00 hb01 hb10 hb11 hb20 hb21; omega
  have hb_id : b00 + b01 + b10 + b11 + b20 + b21 = 2 * D + cross := by
    dsimp [b00, b01, b10, b11, b20, b21, D, cross]; ring
  have hB_eq : Bcard = D + cross := by
    dsimp [D, cross]; rw [hBc]; ring
  have hm_tot : D = 2 := by
    clear * - hBge hB_eq hcross_le hb_sum_le hb_id; omega
  have hb_sum_eq : b00 + b01 + b10 + b11 + b20 + b21 = 12 := by
    clear * - hBge hB_eq hcross_le hb_sum_le hb_id; omega
  have h1 : b00 = 2 := by
    have h0 : b00 ≤ 2 := by dsimp [b00]; exact Nat.le_of_add_le_add_right hb00
    have h1' : b01 ≤ 2 := by dsimp [b01]; exact Nat.le_of_add_le_add_right hb01
    have h2 : b10 ≤ 2 := by dsimp [b10]; exact Nat.le_of_add_le_add_right hb10
    have h3 : b11 ≤ 2 := by dsimp [b11]; exact Nat.le_of_add_le_add_right hb11
    have h4 : b20 ≤ 2 := by dsimp [b20]; exact Nat.le_of_add_le_add_right hb20
    have h5 : b21 ≤ 2 := by dsimp [b21]; exact Nat.le_of_add_le_add_right hb21
    clear * - hb_sum_eq h0 h1' h2 h3 h4 h5; omega
  have h2 : b01 = 2 := by
    have h0 : b00 ≤ 2 := by dsimp [b00]; exact Nat.le_of_add_le_add_right hb00
    have h1' : b01 ≤ 2 := by dsimp [b01]; exact Nat.le_of_add_le_add_right hb01
    have h2' : b10 ≤ 2 := by dsimp [b10]; exact Nat.le_of_add_le_add_right hb10
    have h3 : b11 ≤ 2 := by dsimp [b11]; exact Nat.le_of_add_le_add_right hb11
    have h4 : b20 ≤ 2 := by dsimp [b20]; exact Nat.le_of_add_le_add_right hb20
    have h5 : b21 ≤ 2 := by dsimp [b21]; exact Nat.le_of_add_le_add_right hb21
    clear * - hb_sum_eq h0 h1' h2' h3 h4 h5; omega
  have h3 : b10 = 2 := by
    have h0 : b00 ≤ 2 := by dsimp [b00]; exact Nat.le_of_add_le_add_right hb00
    have h1' : b01 ≤ 2 := by dsimp [b01]; exact Nat.le_of_add_le_add_right hb01
    have h2' : b10 ≤ 2 := by dsimp [b10]; exact Nat.le_of_add_le_add_right hb10
    have h3' : b11 ≤ 2 := by dsimp [b11]; exact Nat.le_of_add_le_add_right hb11
    have h4 : b20 ≤ 2 := by dsimp [b20]; exact Nat.le_of_add_le_add_right hb20
    have h5 : b21 ≤ 2 := by dsimp [b21]; exact Nat.le_of_add_le_add_right hb21
    clear * - hb_sum_eq h0 h1' h2' h3' h4 h5; omega
  have h4 : b11 = 2 := by
    have h0 : b00 ≤ 2 := by dsimp [b00]; exact Nat.le_of_add_le_add_right hb00
    have h1' : b01 ≤ 2 := by dsimp [b01]; exact Nat.le_of_add_le_add_right hb01
    have h2' : b10 ≤ 2 := by dsimp [b10]; exact Nat.le_of_add_le_add_right hb10
    have h3' : b11 ≤ 2 := by dsimp [b11]; exact Nat.le_of_add_le_add_right hb11
    have h4' : b20 ≤ 2 := by dsimp [b20]; exact Nat.le_of_add_le_add_right hb20
    have h5 : b21 ≤ 2 := by dsimp [b21]; exact Nat.le_of_add_le_add_right hb21
    clear * - hb_sum_eq h0 h1' h2' h3' h4' h5; omega
  have h5 : b20 = 2 := by
    have h0 : b00 ≤ 2 := by dsimp [b00]; exact Nat.le_of_add_le_add_right hb00
    have h1' : b01 ≤ 2 := by dsimp [b01]; exact Nat.le_of_add_le_add_right hb01
    have h2' : b10 ≤ 2 := by dsimp [b10]; exact Nat.le_of_add_le_add_right hb10
    have h3' : b11 ≤ 2 := by dsimp [b11]; exact Nat.le_of_add_le_add_right hb11
    have h4' : b20 ≤ 2 := by dsimp [b20]; exact Nat.le_of_add_le_add_right hb20
    have h5' : b21 ≤ 2 := by dsimp [b21]; exact Nat.le_of_add_le_add_right hb21
    clear * - hb_sum_eq h0 h1' h2' h3' h4' h5'; omega
  have h6 : b21 = 2 := by
    have h0 : b00 ≤ 2 := by dsimp [b00]; exact Nat.le_of_add_le_add_right hb00
    have h1' : b01 ≤ 2 := by dsimp [b01]; exact Nat.le_of_add_le_add_right hb01
    have h2' : b10 ≤ 2 := by dsimp [b10]; exact Nat.le_of_add_le_add_right hb10
    have h3' : b11 ≤ 2 := by dsimp [b11]; exact Nat.le_of_add_le_add_right hb11
    have h4' : b20 ≤ 2 := by dsimp [b20]; exact Nat.le_of_add_le_add_right hb20
    have h5' : b21 ≤ 2 := by dsimp [b21]; exact Nat.le_of_add_le_add_right hb21
    clear * - hb_sum_eq h0 h1' h2' h3' h4' h5'; omega
  have hm0_le1 : d₀ ≤ 1 := by
    let sE := e₀₀ + e₀₁ + e₁₀ + e₁₁
    have hha : 2 * d₀ + sE ≤ 6 := by dsimp [sE]; clear * - ha00 ha01; omega
    have hhb : 2 * d₂ + sE = 4 := by dsimp [sE]; dsimp [b20, b21] at h5 h6; clear * - h5 h6; omega
    have hD : d₀ + d₁ + d₂ = 2 := hm_tot
    clear * - hha hhb hD; omega
  have hm1_le1 : d₁ ≤ 1 := by
    let sC := c₀₀ + c₀₁ + c₁₀ + c₁₁
    have hha : 2 * d₁ + sC ≤ 6 := by dsimp [sC]; clear * - ha10 ha11; omega
    have hhb : 2 * d₀ + sC = 4 := by dsimp [sC]; dsimp [b00, b01] at h1 h2; clear * - h1 h2; omega
    have hD : d₀ + d₁ + d₂ = 2 := hm_tot
    clear * - hha hhb hD; omega
  have hm2_le1 : d₂ ≤ 1 := by
    let sF := f₀₀ + f₀₁ + f₁₀ + f₁₁
    have hha : 2 * d₂ + sF ≤ 6 := by dsimp [sF]; clear * - ha20 ha21; omega
    have hhb : 2 * d₁ + sF = 4 := by dsimp [sF]; dsimp [b10, b11] at h3 h4; clear * - h3 h4; omega
    have hD : d₀ + d₁ + d₂ = 2 := hm_tot
    clear * - hha hhb hD; omega
  have hD : d₀ + d₁ + d₂ = 2 := hm_tot
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
  clear * - hm0_le1 hm1_le1 hm2_le1 hD
  omega

lemma case_AB_B_le_9 {α : Type*} [DecidableEq α] {U : Finset α}
    {A B : Multiset (Finset α)} (hA : IsDual44 U A) (hAc : A.card = 14)
    (hB : ∀ E ∈ B, E ⊆ U ∧ E.card = 2)
    (hAB : ∀ T ⊆ U, T.card = 3 → subCount B T + subCount A T ≤ 3)
    {x₀ x₁ y₀ y₁ z₀ z₁ : α} (hnd : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup)
    (hUeq : U = {x₀, x₁, y₀, y₁, z₀, z₁})
    (haP0y0 : A.count {x₀, x₁, y₀} = 1) (haP0y1 : A.count {x₀, x₁, y₁} = 1)
    (haP0z0 : A.count {x₀, x₁, z₀} = 0) (haP0z1 : A.count {x₀, x₁, z₁} = 0)
    (haP1x0 : A.count {y₀, y₁, x₀} = 0) (haP1x1 : A.count {y₀, y₁, x₁} = 0)
    (haP1z0 : A.count {y₀, y₁, z₀} = 1) (haP1z1 : A.count {y₀, y₁, z₁} = 1)
    (haP2x0 : A.count {z₀, z₁, x₀} = 1) (haP2x1 : A.count {z₀, z₁, x₁} = 1)
    (haP2y0 : A.count {z₀, z₁, y₀} = 0) (haP2y1 : A.count {z₀, z₁, y₁} = 0)
    (hq_other : ∀ Q ⊆ U, Q.card = 4 →
      Q ≠ {y₀, y₁, z₀, z₁} → Q ≠ {x₀, x₁, z₀, z₁} → Q ≠ {x₀, x₁, y₀, y₁} →
      subCount A Q = 3) :
    B.card ≤ 9 := by
  by_contra hgt9
  have hBge : 10 ≤ B.card := by omega
  have hx₀U : x₀ ∈ U := by rw [hUeq]; simp
  have hx₁U : x₁ ∈ U := by rw [hUeq]; simp
  have hy₀U : y₀ ∈ U := by rw [hUeq]; simp
  have hy₁U : y₁ ∈ U := by rw [hUeq]; simp
  have hz₀U : z₀ ∈ U := by rw [hUeq]; simp
  have hz₁U : z₁ ∈ U := by rw [hUeq]; simp
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨hx₀₁, hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩,
    ⟨hx₁y₀, hx₁y₁, hx₁z₀, hx₁z₁⟩, ⟨hy₀₁, hy₀z₀, hy₀z₁⟩, ⟨hy₁z₀, hy₁z₁⟩, hz₀₁⟩
  have hBc := sum_pairs_fin6 hB hnd hUeq
  have hAc' := (triple_decomp_fin6 hA.1 hnd hUeq).1
  rw [hAc, haP0y0, haP0y1, haP0z0, haP0z1, haP1x0, haP1x1, haP1z0, haP1z1,
    haP2x0, haP2x1, haP2y0, haP2y1] at hAc'
  have ha_mid_sum : A.count {x₀, y₀, z₀} + A.count {x₀, y₀, z₁} + A.count {x₀, y₁, z₀} +
      A.count {x₀, y₁, z₁} + A.count {x₁, y₀, z₀} + A.count {x₁, y₀, z₁} +
      A.count {x₁, y₁, z₀} + A.count {x₁, y₁, z₁} = 8 := by omega
  have hT3 : ∀ p q r : α, p ∈ U → q ∈ U → r ∈ U → p ≠ q → p ≠ r → q ≠ r →
      subCount B {p, q, r} + A.count {p, q, r} ≤ 3 := fun p q r hp hq hr hpq hpr hqr ↦ by
    have hsub : {p, q, r} ⊆ U := Finset.insert_subset_iff.mpr
      ⟨hp, Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩⟩
    have hc : ({p, q, r} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    have hle := hAB {p, q, r} hsub hc
    have ha : A.count {p, q, r} ≤ subCount A {p, q, r} := by
      rw [subCount_eq_sum_count hA.1 hsub]
      exact Finset.single_le_sum (f := fun T ↦ A.count T) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_powersetCard.mpr ⟨Subset.rfl, hc⟩)
    omega
  have hb00 := hT3 x₀ x₁ y₀ hx₀U hx₁U hy₀U hx₀₁ hx₀y₀ hx₁y₀
  have hb01 := hT3 x₀ x₁ y₁ hx₀U hx₁U hy₁U hx₀₁ hx₀y₁ hx₁y₁
  have hb10 := hT3 y₀ y₁ z₀ hy₀U hy₁U hz₀U hy₀₁ hy₀z₀ hy₁z₀
  have hb11 := hT3 y₀ y₁ z₁ hy₀U hy₁U hz₁U hy₀₁ hy₀z₁ hy₁z₁
  have hb20 := hT3 z₀ z₁ x₀ hz₀U hz₁U hx₀U hz₀₁ (Ne.symm hx₀z₀) (Ne.symm hx₀z₁)
  have hb21 := hT3 z₀ z₁ x₁ hz₀U hz₁U hx₁U hz₀₁ (Ne.symm hx₁z₀) (Ne.symm hx₁z₁)
  rw [subCount_triple_of_card2 hB hx₀U hx₁U hy₀U hx₀₁ hx₀y₀ hx₁y₀, haP0y0] at hb00
  rw [subCount_triple_of_card2 hB hx₀U hx₁U hy₁U hx₀₁ hx₀y₁ hx₁y₁, haP0y1] at hb01
  rw [subCount_triple_of_card2 hB hy₀U hy₁U hz₀U hy₀₁ hy₀z₀ hy₁z₀, haP1z0] at hb10
  rw [subCount_triple_of_card2 hB hy₀U hy₁U hz₁U hy₀₁ hy₀z₁ hy₁z₁, haP1z1] at hb11
  rw [subCount_triple_of_card2 hB hz₀U hz₁U hx₀U hz₀₁ (Ne.symm hx₀z₀) (Ne.symm hx₀z₁), haP2x0]
    at hb20
  rw [subCount_triple_of_card2 hB hz₀U hz₁U hx₁U hz₀₁ (Ne.symm hx₁z₀) (Ne.symm hx₁z₁), haP2x1]
    at hb21
  have hm_00 := hT3 x₀ y₀ z₀ hx₀U hy₀U hz₀U hx₀y₀ hx₀z₀ hy₀z₀
  have hm_01 := hT3 x₀ y₀ z₁ hx₀U hy₀U hz₁U hx₀y₀ hx₀z₁ hy₀z₁
  have hm_10 := hT3 x₀ y₁ z₀ hx₀U hy₁U hz₀U hx₀y₁ hx₀z₀ hy₁z₀
  have hm_11 := hT3 x₀ y₁ z₁ hx₀U hy₁U hz₁U hx₀y₁ hx₀z₁ hy₁z₁
  have hm_20 := hT3 x₁ y₀ z₀ hx₁U hy₀U hz₀U hx₁y₀ hx₁z₀ hy₀z₀
  have hm_21 := hT3 x₁ y₀ z₁ hx₁U hy₀U hz₁U hx₁y₀ hx₁z₁ hy₀z₁
  have hm_30 := hT3 x₁ y₁ z₀ hx₁U hy₁U hz₀U hx₁y₁ hx₁z₀ hy₁z₀
  have hm_31 := hT3 x₁ y₁ z₁ hx₁U hy₁U hz₁U hx₁y₁ hx₁z₁ hy₁z₁
  rw [subCount_triple_of_card2 hB hx₀U hy₀U hz₀U hx₀y₀ hx₀z₀ hy₀z₀] at hm_00
  rw [subCount_triple_of_card2 hB hx₀U hy₀U hz₁U hx₀y₀ hx₀z₁ hy₀z₁] at hm_01
  rw [subCount_triple_of_card2 hB hx₀U hy₁U hz₀U hx₀y₁ hx₀z₀ hy₁z₀] at hm_10
  rw [subCount_triple_of_card2 hB hx₀U hy₁U hz₁U hx₀y₁ hx₀z₁ hy₁z₁] at hm_11
  rw [subCount_triple_of_card2 hB hx₁U hy₀U hz₀U hx₁y₀ hx₁z₀ hy₀z₀] at hm_20
  rw [subCount_triple_of_card2 hB hx₁U hy₀U hz₁U hx₁y₀ hx₁z₁ hy₀z₁] at hm_21
  rw [subCount_triple_of_card2 hB hx₁U hy₁U hz₀U hx₁y₁ hx₁z₀ hy₁z₀] at hm_30
  rw [subCount_triple_of_card2 hB hx₁U hy₁U hz₁U hx₁y₁ hx₁z₁ hy₁z₁] at hm_31
  rw [Finset.pair_comm z₀ x₀, Finset.pair_comm z₁ x₀] at hb20
  rw [Finset.pair_comm z₀ x₁, Finset.pair_comm z₁ x₁] at hb21
  have ha00 := hT3 x₀ x₁ z₀ hx₀U hx₁U hz₀U hx₀₁ hx₀z₀ hx₁z₀
  have ha01 := hT3 x₀ x₁ z₁ hx₀U hx₁U hz₁U hx₀₁ hx₀z₁ hx₁z₁
  have ha10 := hT3 y₀ y₁ x₀ hy₀U hy₁U hx₀U hy₀₁ (Ne.symm hx₀y₀) (Ne.symm hx₀y₁)
  have ha11 := hT3 y₀ y₁ x₁ hy₀U hy₁U hx₁U hy₀₁ (Ne.symm hx₁y₀) (Ne.symm hx₁y₁)
  have ha20 := hT3 z₀ z₁ y₀ hz₀U hz₁U hy₀U hz₀₁ (Ne.symm hy₀z₀) (Ne.symm hy₀z₁)
  have ha21 := hT3 z₀ z₁ y₁ hz₀U hz₁U hy₁U hz₀₁ (Ne.symm hy₁z₀) (Ne.symm hy₁z₁)
  rw [subCount_triple_of_card2 hB hx₀U hx₁U hz₀U hx₀₁ hx₀z₀ hx₁z₀] at ha00
  rw [subCount_triple_of_card2 hB hx₀U hx₁U hz₁U hx₀₁ hx₀z₁ hx₁z₁] at ha01
  rw [subCount_triple_of_card2 hB hy₀U hy₁U hx₀U hy₀₁ (Ne.symm hx₀y₀) (Ne.symm hx₀y₁)] at ha10
  rw [subCount_triple_of_card2 hB hy₀U hy₁U hx₁U hy₀₁ (Ne.symm hx₁y₀) (Ne.symm hx₁y₁)] at ha11
  rw [subCount_triple_of_card2 hB hz₀U hz₁U hy₀U hz₀₁ (Ne.symm hy₀z₀) (Ne.symm hy₀z₁)] at ha20
  rw [subCount_triple_of_card2 hB hz₀U hz₁U hy₁U hz₀₁ (Ne.symm hy₁z₀) (Ne.symm hy₁z₁)] at ha21
  rw [Finset.pair_comm y₀ x₀, Finset.pair_comm y₁ x₀] at ha10
  rw [Finset.pair_comm y₀ x₁, Finset.pair_comm y₁ x₁] at ha11
  rw [Finset.pair_comm z₀ y₀, Finset.pair_comm z₁ y₀] at ha20
  rw [Finset.pair_comm z₀ y₁, Finset.pair_comm z₁ y₁] at ha21
  have h1a : B.count {x₀, x₁} + B.count {x₀, z₀} + B.count {x₁, z₀} ≤ 3 :=
    Nat.le_trans (Nat.le_add_right _ _) ha00
  have h2a : B.count {x₀, x₁} + B.count {x₀, z₁} + B.count {x₁, z₁} ≤ 3 :=
    Nat.le_trans (Nat.le_add_right _ _) ha01
  have h3a : B.count {y₀, y₁} + B.count {x₀, y₀} + B.count {x₀, y₁} ≤ 3 :=
    Nat.le_trans (Nat.le_add_right _ _) ha10
  have h4a : B.count {y₀, y₁} + B.count {x₁, y₀} + B.count {x₁, y₁} ≤ 3 :=
    Nat.le_trans (Nat.le_add_right _ _) ha11
  have h5a : B.count {z₀, z₁} + B.count {y₀, z₀} + B.count {y₀, z₁} ≤ 3 :=
    Nat.le_trans (Nat.le_add_right _ _) ha20
  have h6a : B.count {z₀, z₁} + B.count {y₁, z₀} + B.count {y₁, z₁} ≤ 3 :=
    Nat.le_trans (Nat.le_add_right _ _) ha21
  obtain ⟨⟨hb00_eq, hb01_eq, hb10_eq, hb11_eq, hb20_eq, hb21_eq⟩, hcases⟩ :=
    case_AB_nat_arith hBge hBc ha_mid_sum hb00 hb01 hb10 hb11 hb20 hb21
      hm_00 hm_01 hm_10 hm_11 hm_20 hm_21 hm_30 hm_31 h1a h2a h3a h4a h5a h6a
  have hq3 : ∀ {p₀ p₁ q₀ q₁ r₀ r₁ : α},
      [p₀, p₁, q₀, q₁, r₀, r₁].Nodup → U = {p₀, p₁, q₀, q₁, r₀, r₁} →
      (∀ Q ⊆ U, Q.card = 4 →
        Q ≠ {q₀, q₁, r₀, r₁} → Q ≠ {p₀, p₁, r₀, r₁} → Q ≠ {p₀, p₁, q₀, q₁} →
        subCount A Q = 3) →
      ∀ x ∈ ({p₀, p₁} : Finset α), ∀ y ∈ ({q₀, q₁} : Finset α),
        subCount A {x, y, r₀, r₁} = 3 := by
    intro p₀ p₁ q₀ q₁ r₀ r₁ hndp hUp hqp x hx y hy
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndp
    rcases hndp with ⟨⟨hp₀₁, hp₀q₀, hp₀q₁, hp₀r₀, hp₀r₁⟩,
      ⟨hp₁q₀, hp₁q₁, hp₁r₀, hp₁r₁⟩, ⟨hq₀₁, hq₀r₀, hq₀r₁⟩, ⟨hq₁r₀, hq₁r₁⟩, hr₀₁⟩
    have hxy : x ≠ y := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hp₀q₀
        · rw [Finset.mem_singleton.mp hy]; exact hp₀q₁
      · rw [Finset.mem_singleton.mp hx]
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hp₁q₀
        · rw [Finset.mem_singleton.mp hy]; exact hp₁q₁
    have hxr₀ : x ≠ r₀ := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp₀r₀
      · rw [Finset.mem_singleton.mp hx]; exact hp₁r₀
    have hxr₁ : x ≠ r₁ := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp₀r₁
      · rw [Finset.mem_singleton.mp hx]; exact hp₁r₁
    have hyr₀ : y ≠ r₀ := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hq₀r₀
      · rw [Finset.mem_singleton.mp hy]; exact hq₁r₀
    have hyr₁ : y ≠ r₁ := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hq₀r₁
      · rw [Finset.mem_singleton.mp hy]; exact hq₁r₁
    have hQsub : ({x, y, r₀, r₁} : Finset α) ⊆ U := by
      rw [hUp]; intro t ht
      have hxU : x ∈ ({p₀, p₁, q₀, q₁, r₀, r₁} : Finset α) := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · rw [Finset.mem_singleton.mp hx]; simp
      have hyU : y ∈ ({p₀, p₁, q₀, q₁, r₀, r₁} : Finset α) := by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simp
        · rw [Finset.mem_singleton.mp hy]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hxU
      · exact hyU
      · simp
      · simp
    have hQc : ({x, y, r₀, r₁} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxr₀, hxr₁]),
        Finset.card_insert_of_notMem (by simp [hyr₀, hyr₁]), Finset.card_pair hr₀₁]
    refine hqp {x, y, r₀, r₁} hQsub hQc ?_ ?_ ?_
    · intro h
      have hmem : x ∈ ({q₀, q₁, r₀, r₁} : Finset α) := h ▸ by simp
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [hp₀q₀, hp₀q₁, hp₀r₀, hp₀r₁] at hmem
      · rw [Finset.mem_singleton.mp hx] at hmem
        simp [hp₁q₀, hp₁q₁, hp₁r₀, hp₁r₁] at hmem
    · intro h
      have hmem : y ∈ ({p₀, p₁, r₀, r₁} : Finset α) := h ▸ by simp
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp [Ne.symm hp₀q₀, Ne.symm hp₁q₀, hq₀r₀, hq₀r₁] at hmem
      · rw [Finset.mem_singleton.mp hy] at hmem
        simp [Ne.symm hp₀q₁, Ne.symm hp₁q₁, hq₁r₀, hq₁r₁] at hmem
    · intro h
      have hmem : r₀ ∈ ({p₀, p₁, q₀, q₁} : Finset α) := h ▸ by simp
      simp [Ne.symm hp₀r₀, Ne.symm hp₁r₀, Ne.symm hq₀r₀, Ne.symm hq₁r₀] at hmem
  rcases hcases with
    ⟨hm0, hm1, hm2⟩ | ⟨hm1, hm2, hm0⟩ | ⟨hm2, hm0, hm1⟩
  · exact case_AB_m1_m1_m0_absurd hA hB hAB hnd hUeq haP2x0 haP2x1 haP2y0 haP2y1
      (hq3 hnd hUeq hq_other) hm0 hm1 hm2 hb00_eq hb01_eq hb10_eq hb11_eq hb20_eq hb21_eq
  · have hnd1 : [y₀, y₁, z₀, z₁, x₀, x₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hy₀₁, hy₀z₀, hy₀z₁, Ne.symm hx₀y₀, Ne.symm hx₁y₀⟩,
        ⟨hy₁z₀, hy₁z₁, Ne.symm hx₀y₁, Ne.symm hx₁y₁⟩,
        ⟨hz₀₁, Ne.symm hx₀z₀, Ne.symm hx₁z₀⟩, ⟨Ne.symm hx₀z₁, Ne.symm hx₁z₁⟩, hx₀₁⟩
    have hU1 : U = {y₀, y₁, z₀, z₁, x₀, x₁} := by
      rw [hUeq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    have hq1 : ∀ Q ⊆ U, Q.card = 4 → Q ≠ {z₀, z₁, x₀, x₁} → Q ≠ {y₀, y₁, x₀, x₁} →
        Q ≠ {y₀, y₁, z₀, z₁} → subCount A Q = 3 := fun Q hQU hQc h1 h2 h3 ↦ by
      refine hq_other Q hQU hQc h3 ?_ ?_
      · intro h; apply h1; rw [h]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · intro h; apply h2; rw [h]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    refine case_AB_m1_m1_m0_absurd hA hB hAB hnd1 hU1 haP0y0 haP0y1 haP0z0 haP0z1
      (hq3 hnd1 hU1 hq1) hm1 hm2 hm0 hb10_eq hb11_eq ?_ ?_ ?_ ?_
    · rw [Finset.pair_comm x₀ z₀, Finset.pair_comm x₀ z₁] at hb20_eq; exact hb20_eq
    · rw [Finset.pair_comm x₁ z₀, Finset.pair_comm x₁ z₁] at hb21_eq; exact hb21_eq
    · rw [Finset.pair_comm x₀ y₀, Finset.pair_comm x₁ y₀] at hb00_eq; exact hb00_eq
    · rw [Finset.pair_comm x₀ y₁, Finset.pair_comm x₁ y₁] at hb01_eq; exact hb01_eq
  · have hnd2 : [z₀, z₁, x₀, x₁, y₀, y₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hz₀₁, Ne.symm hx₀z₀, Ne.symm hx₁z₀, Ne.symm hy₀z₀, Ne.symm hy₁z₀⟩,
        ⟨Ne.symm hx₀z₁, Ne.symm hx₁z₁, Ne.symm hy₀z₁, Ne.symm hy₁z₁⟩,
        ⟨hx₀₁, hx₀y₀, hx₀y₁⟩, ⟨hx₁y₀, hx₁y₁⟩, hy₀₁⟩
    have hU2 : U = {z₀, z₁, x₀, x₁, y₀, y₁} := by
      rw [hUeq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    have hq2 : ∀ Q ⊆ U, Q.card = 4 → Q ≠ {x₀, x₁, y₀, y₁} → Q ≠ {z₀, z₁, y₀, y₁} →
        Q ≠ {z₀, z₁, x₀, x₁} → subCount A Q = 3 := fun Q hQU hQc h1 h2 h3 ↦ by
      refine hq_other Q hQU hQc ?_ ?_ h1
      · intro h; apply h2; rw [h]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · intro h; apply h3; rw [h]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    refine case_AB_m1_m1_m0_absurd hA hB hAB hnd2 hU2 haP1z0 haP1z1 haP1x0 haP1x1
      (hq3 hnd2 hU2 hq2) hm2 hm0 hm1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Finset.pair_comm x₀ z₀, Finset.pair_comm x₀ z₁] at hb20_eq; exact hb20_eq
    · rw [Finset.pair_comm x₁ z₀, Finset.pair_comm x₁ z₁] at hb21_eq; exact hb21_eq
    · exact hb00_eq
    · exact hb01_eq
    · rw [Finset.pair_comm y₀ z₀, Finset.pair_comm y₁ z₀] at hb10_eq; exact hb10_eq
    · rw [Finset.pair_comm y₀ z₁, Finset.pair_comm y₁ z₁] at hb11_eq; exact hb11_eq

end Papers.arxiv_2203_02283
