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
# Upper Bounds and Exact Packing Numbers (`arXiv:2203.02283`)

This module proves the remaining upper bounds for Table 1 packing numbers from Section 2.1 of
Jeremy Tan, *An attack on Zarankiewicz's problem through SAT solving* (`arXiv:2203.02283`), under
standard Lean axioms:

1. `packingNumber_3_3_7_le`: `T_{3,3}(7) ≤ 15` via complement counting.
2. `packingNumber_3_3_11_le`: `T_{3,3}(11) ≤ 80` via slack parity on 3-subsets.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. General Multiset Double Counting & Complement Duality -/

private def subCount {m : ℕ} (C : Multiset (Finset (Fin m))) (Q : Finset (Fin m)) : ℕ :=
  (C.filter fun T ↦ T ⊆ Q).card

private def dualPacking {m : ℕ} (C : Multiset (Finset (Fin m))) : Multiset (Finset (Fin m)) :=
  C.map fun E ↦ Finset.univ \ E

private lemma sdiff_univ_subset_iff {m : ℕ} (E Q : Finset (Fin m)) :
    Finset.univ \ E ⊆ Q ↔ Finset.univ \ Q ⊆ E := by
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun h x hx ↦ by_contra fun he ↦ hx (h he),
    fun h x hx ↦ by_contra fun hq ↦ hx (h hq)⟩

private lemma card_dualPacking {m : ℕ} (C : Multiset (Finset (Fin m))) :
    (dualPacking C).card = C.card := by
  simp [dualPacking]

private lemma card_mem_dualPacking {m k : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : ∀ E ∈ C, E.card = k) {T : Finset (Fin m)} (hT : T ∈ dualPacking C) :
    T.card = m - k := by
  rcases Multiset.mem_map.mp hT with ⟨E, hE, rfl⟩
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hC E hE]

private lemma subCount_dualPacking {m : ℕ} (C : Multiset (Finset (Fin m))) (Q : Finset (Fin m)) :
    subCount (dualPacking C) Q = coverCount C (Finset.univ \ Q) := by
  rw [subCount, coverCount_def, dualPacking, Multiset.filter_map]
  simp only [Multiset.card_map]
  congr 1
  ext E
  simp only [Function.comp_apply, sdiff_univ_subset_iff]

private lemma sum_filter_card_eq_sum_map {α : Type*} {m : ℕ} (C : Multiset (Finset (Fin m)))
    (S : Finset α) (R : α → Finset (Fin m) → Prop) [DecidableRel R] :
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

private lemma sum_map_le_card_of_le_one {α : Type*} (M : Multiset α) (f : α → ℕ)
    (hf : ∀ x ∈ M, f x ≤ 1) : (M.map f).sum ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := hf a (Multiset.mem_cons_self a N)
    have h2 := ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    omega

private lemma sum_map_filter_swap {α β : Type*} (M : Multiset α) (N : Multiset β)
    (R : α → β → Prop) [DecidableRel R] :
    (M.map fun a ↦ (N.filter fun b ↦ R a b).card).sum =
      (N.map fun b ↦ (M.filter fun a ↦ R a b).card).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [Multiset.map_const', Multiset.sum_replicate]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    clear ih
    have hstep : (N.map fun b ↦ ((a ::ₘ M).filter fun x ↦ R x b).card).sum =
        (N.filter fun b ↦ R a b).card + (N.map fun b ↦ (M.filter fun x ↦ R x b).card).sum := by
      induction N using Multiset.induction_on with
      | empty => simp
      | cons b N ihN =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ihN]
        have hfb : ((a ::ₘ M).filter fun x ↦ R x b).card =
            (if R a b then 1 else 0) + (M.filter fun x ↦ R x b).card := by
          rw [Multiset.filter_cons]
          by_cases hab : R a b <;> simp [hab, Nat.add_comm]
        have hfn : ((b ::ₘ N).filter fun b ↦ R a b).card =
            (if R a b then 1 else 0) + (N.filter fun b ↦ R a b).card := by
          rw [Multiset.filter_cons]
          by_cases hab : R a b <;> simp [hab, Nat.add_comm]
        rw [hfb, hfn]
        omega
    exact hstep.symm

private lemma sum_filter_ite_eq_mul_filter_card {α : Type*} (C : Multiset α)
    (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (C.map fun x ↦ if P x then c else 0).sum = c * (C.filter P).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
      ring
    · simp [ha]

/-! ### 2. Exact Upper Bound `T_{3,3}(7) ≤ 15` -/

private lemma card_dual_3_3_7_le {D : Multiset (Finset (Fin 7))}
    (hsz : ∀ T ∈ D, T.card = 3)
    (hsub : ∀ Q : Finset (Fin 7), Q.card = 4 → subCount D Q ≤ 2) :
    D.card ≤ 15 := by
  let A : Fin 7 → Multiset (Finset (Fin 7)) := fun v ↦ D.filter fun T ↦ v ∉ T
  let B : Fin 7 → Multiset (Finset (Fin 7)) := fun v ↦ D.filter fun T ↦ v ∈ T
  have hsplit : ∀ v : Fin 7, (A v).card + (B v).card = D.card := fun v ↦ by
    have hfa := congrArg Multiset.card (Multiset.filter_add_not (fun T : Finset (Fin 7) ↦ v ∉ T) D)
    simp only [Multiset.card_add, not_not] at hfa
    exact hfa
  have hsumA : ∑ v : Fin 7, (A v).card = 4 * D.card := by
    change ∑ v ∈ Finset.univ, (D.filter fun T ↦ v ∉ T).card = 4 * D.card
    rw [sum_filter_card_eq_sum_map]
    have hcon : D.map (fun T ↦ (Finset.univ.filter fun v : Fin 7 ↦ v ∉ T).card) =
        D.map (fun _ ↦ 4) := by
      refine Multiset.map_congr rfl fun T hT ↦ ?_
      have hcard : (Finset.univ \ T).card = 4 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hsz T hT]
      simpa [Finset.sdiff_eq_filter] using hcard
    rw [hcon, sum_map_const_nat]
  by_cases hall : ∀ v : Fin 7, (A v).card ≤ 9
  · have hle : ∑ v : Fin 7, (A v).card ≤ 63 := by
      calc
        ∑ v : Fin 7, (A v).card ≤ ∑ _v : Fin 7, 9 := Finset.sum_le_sum fun v _ ↦ hall v
        _ = 63 := by simp
    omega
  · push Not at hall
    rcases hall with ⟨v, hv⟩
    let U : Finset (Fin 7) := Finset.univ.erase v
    let Q4 := U.powersetCard 4
    have hUcard : U.card = 6 := by simp [U]
    have hQ4card : Q4.card = 15 := by
      rw [Finset.card_powersetCard, hUcard]; decide
    have hAv_sub : ∀ T ∈ A v, T ⊆ U ∧ T.card = 3 := fun T hT ↦ by
      rw [Multiset.mem_filter] at hT
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hT.2 (hxv ▸ hx), Finset.mem_univ x⟩,
        hsz T hT.1⟩
    have hAv_sum : ∑ Q ∈ Q4, subCount (A v) Q = 3 * (A v).card := by
      simp_rw [subCount]
      rw [sum_filter_card_eq_sum_map]
      have hcon : (A v).map (fun T ↦ (Q4.filter fun Q ↦ T ⊆ Q).card) =
          (A v).map (fun _ ↦ 3) := by
        refine Multiset.map_congr rfl fun T hT ↦ ?_
        rcases hAv_sub T hT with ⟨hTU, hTcard⟩
        have hbij : (Q4.filter fun Q ↦ T ⊆ Q).card = ((U \ T).powersetCard 1).card := by
          refine Finset.card_bij (fun Q _ ↦ Q \ T) ?_ ?_ ?_
          · intro Q hQ
            rcases Finset.mem_filter.mp hQ with ⟨hQQ4, hTQ⟩
            rcases Finset.mem_powersetCard.mp hQQ4 with ⟨hQU, hQc⟩
            refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hQU Subset.rfl, ?_⟩
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTQ, hQc, hTcard]
          · intro Q₁ hQ₁ Q₂ hQ₂ heq
            have hT₁ := (Finset.mem_filter.mp hQ₁).2
            have hT₂ := (Finset.mem_filter.mp hQ₂).2
            calc
              Q₁ = (Q₁ \ T) ∪ T := (Finset.sdiff_union_of_subset hT₁).symm
              _ = (Q₂ \ T) ∪ T := by rw [heq]
              _ = Q₂ := Finset.sdiff_union_of_subset hT₂
          · intro S hS
            rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
            have hdisj : Disjoint S T := disjoint_sdiff_self_left.mono_left hSU
            refine ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
              Finset.subset_union_right⟩, ?_⟩
            · exact Finset.union_subset (hSU.trans Finset.sdiff_subset) hTU
            · rw [Finset.card_union_of_disjoint hdisj, hSc, hTcard]
            · exact Finset.union_sdiff_cancel_right hdisj
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hTU,
          hUcard, hTcard]
        decide
      rw [hcon, sum_map_const_nat]
    have hAv_le : ∀ Q ∈ Q4, subCount (A v) Q ≤ 2 := fun Q hQ ↦ by
      have hQc := (Finset.mem_powersetCard.mp hQ).2
      calc
        subCount (A v) Q ≤ subCount D Q := Multiset.card_le_card (Multiset.filter_le_filter _
          (Multiset.filter_le _ _))
        _ ≤ 2 := hsub Q hQc
    have hAv_upper : 3 * (A v).card ≤ 30 := by
      rw [← hAv_sum]
      calc
        ∑ Q ∈ Q4, subCount (A v) Q ≤ ∑ _Q ∈ Q4, 2 := Finset.sum_le_sum hAv_le
        _ = 30 := by rw [Finset.sum_const, hQ4card, smul_eq_mul]
    have hAv_eq : (A v).card = 10 := by omega
    have hQ4_eq : ∀ Q ∈ Q4, subCount (A v) Q = 2 := by
      have hsum_eq : ∑ Q ∈ Q4, subCount (A v) Q = ∑ _Q ∈ Q4, 2 := by
        rw [hAv_sum, hAv_eq, Finset.sum_const, hQ4card, smul_eq_mul]
      exact fun Q hQ ↦ (Finset.sum_eq_sum_iff_of_le hAv_le).mp hsum_eq Q hQ
    let d₁ : Fin 7 → ℕ := fun x ↦ ((A v).filter fun T ↦ x ∈ T).card
    have hd₁ : ∀ x ∈ U, d₁ x = 5 := fun x hxU ↦ by
      let Ux := U.erase x
      have hUxc : Ux.card = 5 := by rw [Finset.card_erase_of_mem hxU, hUcard]
      have hsum_y : ∑ y ∈ Ux, subCount (A v) (Ux.erase y) = 10 := by
        have hstep : ∀ y ∈ Ux, subCount (A v) (Ux.erase y) = 2 := fun y hy ↦ by
          refine hQ4_eq _ (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
          · exact (Finset.erase_subset y Ux).trans (Finset.erase_subset x U)
          · rw [Finset.card_erase_of_mem hy, hUxc]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, hUxc, smul_eq_mul]
      have hswap : ∑ y ∈ Ux, subCount (A v) (Ux.erase y) =
          2 * ((A v).card - d₁ x) := by
        have hsub_eq : ∀ y ∈ Ux, subCount (A v) (Ux.erase y) =
            ((A v).filter fun T ↦ x ∉ T ∧ y ∉ T).card := fun y hy ↦ by
          rw [subCount]
          congr 1
          refine Multiset.filter_congr fun T hT ↦ ?_
          have hTU := (hAv_sub T hT).1
          constructor
          · intro hsub
            exact ⟨fun hxT ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub hxT)).2).1 rfl,
              fun hyT ↦ (Finset.mem_erase.mp (hsub hyT)).1 rfl⟩
          · rintro ⟨hxT, hyT⟩ z hzT
            refine Finset.mem_erase.mpr ⟨fun hzy ↦ hyT (hzy ▸ hzT),
              Finset.mem_erase.mpr ⟨fun hzx ↦ hxT (hzx ▸ hzT), hTU hzT⟩⟩
        rw [Finset.sum_congr rfl hsub_eq]
        have hsplitx : ((A v).filter fun T ↦ x ∉ T).card = (A v).card - d₁ x := by
          have hfa := congrArg Multiset.card (Multiset.filter_add_not (fun T ↦ x ∈ T) (A v))
          rw [Multiset.card_add] at hfa
          have hd₁x : d₁ x = ((A v).filter fun T ↦ x ∈ T).card := rfl
          omega
        rw [← hsplitx]
        have hfilt : ∀ y ∈ Ux, ((A v).filter fun T ↦ x ∉ T ∧ y ∉ T).card =
            (((A v).filter fun T ↦ x ∉ T).filter fun T ↦ y ∉ T).card := fun y _ ↦ by
          have hfe : ((A v).filter fun T ↦ x ∉ T ∧ y ∉ T) =
              ((A v).filter fun T ↦ x ∉ T).filter fun T ↦ y ∉ T := by
            rw [Multiset.filter_filter (p := fun T ↦ y ∉ T) (q := fun T ↦ x ∉ T)]
            exact Multiset.filter_congr fun T _ ↦ and_comm
          exact congrArg Multiset.card hfe
        rw [Finset.sum_congr rfl hfilt, sum_filter_card_eq_sum_map]
        have hcon : ((A v).filter fun T ↦ x ∉ T).map (fun T ↦ (Ux.filter fun y ↦ y ∉ T).card) =
            ((A v).filter fun T ↦ x ∉ T).map (fun _ ↦ 2) := by
          refine Multiset.map_congr rfl fun T hT ↦ ?_
          rcases Multiset.mem_filter.mp hT with ⟨hTA, hxT⟩
          rcases hAv_sub T hTA with ⟨hTU, hTc⟩
          have hTUx : T ⊆ Ux := Finset.subset_erase.mpr ⟨hTU, hxT⟩
          have hdiff : (Ux \ T).card = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTUx, hUxc, hTc]
          simpa [Finset.sdiff_eq_filter] using hdiff
        rw [hcon, sum_map_const_nat]
      omega
    let d₂ : Fin 7 → Fin 7 → ℕ := fun x y ↦ ((A v).filter fun T ↦ x ∈ T ∧ y ∈ T).card
    have hd₂ : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → d₂ x y = 2 := fun x hxU y hyU hxy ↦ by
      have hQxy : subCount (A v) ((U.erase x).erase y) = 2 := by
        refine hQ4_eq _ (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
        · exact (Finset.erase_subset y _).trans (Finset.erase_subset x U)
        · have hyUx : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
          rw [Finset.card_erase_of_mem hyUx, Finset.card_erase_of_mem hxU, hUcard]
      have hie : ∀ M : Multiset (Finset (Fin 7)),
          (∀ T ∈ M, T ⊆ U) →
          M.card + (M.filter fun T ↦ x ∈ T ∧ y ∈ T).card =
            (M.filter fun T ↦ x ∈ T).card + (M.filter fun T ↦ y ∈ T).card +
              (M.filter fun T ↦ T ⊆ (U.erase x).erase y).card := fun M hMU ↦ by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons E N ih =>
          have hEU := hMU E (Multiset.mem_cons_self E N)
          have hNU : ∀ T ∈ N, T ⊆ U := fun T hT ↦ hMU T (Multiset.mem_cons_of_mem hT)
          have hsub : E ⊆ (U.erase x).erase y ↔ x ∉ E ∧ y ∉ E := by
            constructor
            · intro h
              exact ⟨fun hx ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (h hx)).2).1 rfl,
                fun hy ↦ (Finset.mem_erase.mp (h hy)).1 rfl⟩
            · rintro ⟨hx, hy⟩ z hz
              exact Finset.mem_erase.mpr ⟨fun hzy ↦ hy (hzy ▸ hz),
                Finset.mem_erase.mpr ⟨fun hzx ↦ hx (hzx ▸ hz), hEU hz⟩⟩
          simp only [Multiset.card_cons, Multiset.filter_cons, hsub]
          have := ih hNU
          by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;>
            simp [hx, hy] <;> omega
      have := hie (A v) (fun T hT ↦ (hAv_sub T hT).1)
      have hx5 := hd₁ x hxU
      have hy5 := hd₁ y hyU
      dsimp [d₁, d₂, subCount] at *
      omega
    have hBv_bound : 2 * (B v).card ≤ 10 := by
      have hstep : ∀ T ∈ A v, subCount (B v) (insert v T) ≤ 1 := fun T hT ↦ by
        have hQcard : (insert v T).card = 4 := by
          have hvT : v ∉ T := (Multiset.mem_filter.mp hT).2
          rw [Finset.card_insert_of_notMem hvT, (hAv_sub T hT).2]
        have htot := hsub (insert v T) hQcard
        have hdisj : A v + B v = D := by
          have := Multiset.filter_add_not (fun T : Finset (Fin 7) ↦ v ∉ T) D
          simpa only [not_not, A, B] using this
        have hsum_sub : subCount (A v) (insert v T) + subCount (B v) (insert v T) =
            subCount D (insert v T) := by
          rw [subCount, subCount, subCount, ← Multiset.card_add, ← Multiset.filter_add, hdisj]
        have hge1 : 1 ≤ subCount (A v) (insert v T) := by
          rw [subCount, Nat.one_le_iff_ne_zero]
          intro hzero
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hzero
          exact hzero T hT (Finset.subset_insert v T)
        omega
      have hsum_rhs : ((A v).map fun T ↦ subCount (B v) (insert v T)).sum ≤ 10 :=
        (sum_map_le_card_of_le_one (A v) (fun T ↦ subCount (B v) (insert v T))
          hstep).trans_eq hAv_eq
      have hswap : ((A v).map fun T ↦ subCount (B v) (insert v T)).sum = 2 * (B v).card := by
        rw [show ((A v).map fun T ↦ subCount (B v) (insert v T)).sum =
            ((A v).map fun T ↦ ((B v).filter fun E ↦ E ⊆ insert v T).card).sum from rfl]
        rw [sum_map_filter_swap (A v) (B v) (fun T E ↦ E ⊆ insert v T)]
        have hcon : (B v).map (fun E ↦ ((A v).filter fun T ↦ E ⊆ insert v T).card) =
            (B v).map (fun _ ↦ 2) := by
          refine Multiset.map_congr rfl fun E hE ↦ ?_
          rcases Multiset.mem_filter.mp hE with ⟨hED, hvE⟩
          have hEcard : E.card = 3 := hsz E hED
          have hEev : (E.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvE, hEcard]
          rcases Finset.card_eq_two.mp hEev with ⟨x, y, hxy, hEq⟩
          have hxU : x ∈ U := by
            have hxE : x ∈ E.erase v := by rw [hEq]; simp
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxE).1, Finset.mem_univ x⟩
          have hyU : y ∈ U := by
            have hyE : y ∈ E.erase v := by rw [hEq]; simp
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyE).1, Finset.mem_univ y⟩
          have hsub_iff : ∀ T ∈ A v, (E ⊆ insert v T ↔ x ∈ T ∧ y ∈ T) := fun T hT ↦ by
            have hvT : v ∉ T := (Multiset.mem_filter.mp hT).2
            constructor
            · intro hsub
              have hx := hsub (Finset.mem_of_mem_erase (by rw [hEq]; simp : x ∈ E.erase v))
              have hy := hsub (Finset.mem_of_mem_erase (by rw [hEq]; simp : y ∈ E.erase v))
              exact ⟨(Finset.mem_insert.mp hx).resolve_left (Finset.mem_erase.mp hxU).1,
                (Finset.mem_insert.mp hy).resolve_left (Finset.mem_erase.mp hyU).1⟩
            · rintro ⟨hxT, hyT⟩ z hzE
              by_cases hzv : z = v
              · exact hzv ▸ Finset.mem_insert_self v T
              · have hzEv : z ∈ E.erase v := Finset.mem_erase.mpr ⟨hzv, hzE⟩
                rw [hEq] at hzEv
                rcases Finset.mem_insert.mp hzEv with rfl | hz2
                · exact Finset.mem_insert_of_mem hxT
                · rw [Finset.mem_singleton.mp hz2]
                  exact Finset.mem_insert_of_mem hyT
          have hfilt_eq : ((A v).filter fun T ↦ E ⊆ insert v T) =
              ((A v).filter fun T ↦ x ∈ T ∧ y ∈ T) :=
            Multiset.filter_congr hsub_iff
          rw [hfilt_eq]
          exact hd₂ x hxU y hyU hxy
        rw [hcon, sum_map_const_nat]
      omega
    have := hsplit v
    omega

/-- Exact upper bound `T_{3,3}(7) ≤ 15`. -/
theorem packingNumber_3_3_7_le : packingNumber 3 3 7 ≤ 15 := by
  rw [packingNumber_le_iff]
  intro C hC
  rw [isPacking_iff] at hC
  rw [← card_dualPacking C]
  refine card_dual_3_3_7_le ?_ ?_
  · intro T hT
    exact card_mem_dualPacking hC.1 hT
  · intro Q hQ
    rw [subCount_dualPacking]
    exact hC.2 (Finset.univ \ Q) (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hQ])

/-! ### 3. Exact Upper Bound `T_{3,3}(11) ≤ 80` -/

private lemma sum_coverCount_fin11_mem {C : Multiset (Finset (Fin 11))}
    (hC : ∀ E ∈ C, E.card = 4) (v : Fin 11) :
    ∑ S ∈ ((Finset.univ : Finset (Fin 11)).powersetCard 3).filter (fun S ↦ v ∈ S),
        coverCount C S = 3 * (C.filter fun E ↦ v ∈ E).card := by
  let S3v := ((Finset.univ : Finset (Fin 11)).powersetCard 3).filter (fun S ↦ v ∈ S)
  simp_rw [coverCount_def]
  rw [sum_filter_card_eq_sum_map]
  have hcon : C.map (fun E ↦ (S3v.filter fun S ↦ S ⊆ E).card) =
      (C.map fun E ↦ if v ∈ E then 3 else 0) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    by_cases hv : v ∈ E
    · simp only [hv, ↓reduceIte]
      have hbij : (S3v.filter fun S ↦ S ⊆ E).card = ((E.erase v).powersetCard 2).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS3v, hSE⟩
          rcases Finset.mem_filter.mp hSS3v with ⟨hSS3, hvS⟩
          have hSc := (Finset.mem_powersetCard.mp hSS3).2
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hSE, ?_⟩
          rw [Finset.card_erase_of_mem hvS, hSc]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2
          calc
            S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [heq]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRE, hRc⟩
          have hvR : v ∉ R := fun h ↦ (Finset.mem_erase.mp (hRE h)).1 rfl
          refine ⟨insert v R, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v R⟩,
            Finset.insert_subset_iff.mpr ⟨hv, hRE.trans (Finset.erase_subset v E)⟩⟩,
            Finset.erase_insert hvR⟩
          rw [Finset.card_insert_of_notMem hvR, hRc]
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv, hC E hE]
      decide
    · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hSE
      exact hv (hSE (Finset.mem_filter.mp hS).2)
  rw [hcon, sum_filter_ite_eq_mul_filter_card]

private lemma sum_coverCount_fin11_pair {C : Multiset (Finset (Fin 11))}
    (hC : ∀ E ∈ C, E.card = 4) {v w : Fin 11} (hvw : v ≠ w) :
    ∑ S ∈ ((Finset.univ : Finset (Fin 11)).powersetCard 3).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        coverCount C S = 2 * (C.filter fun E ↦ v ∈ E ∧ w ∈ E).card := by
  let S3vw := ((Finset.univ : Finset (Fin 11)).powersetCard 3).filter (fun S ↦ v ∈ S ∧ w ∈ S)
  simp_rw [coverCount_def]
  rw [sum_filter_card_eq_sum_map]
  have hcon : C.map (fun E ↦ (S3vw.filter fun S ↦ S ⊆ E).card) =
      (C.map fun E ↦ if v ∈ E ∧ w ∈ E then 2 else 0) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    by_cases hvwE : v ∈ E ∧ w ∈ E
    · simp only [hvwE]
      have hbij : (S3vw.filter fun S ↦ S ⊆ E).card =
          (((E.erase v).erase w).powersetCard 1).card := by
        refine Finset.card_bij (fun S _ ↦ (S.erase v).erase w) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS3vw, hSE⟩
          rcases Finset.mem_filter.mp hSS3vw with ⟨hSS3, hvS, hwS⟩
          have hSc := (Finset.mem_powersetCard.mp hSS3).2
          have hwSv : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩
          refine Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase w (Finset.erase_subset_erase v hSE), ?_⟩
          rw [Finset.card_erase_of_mem hwSv, Finset.card_erase_of_mem hvS, hSc]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2.1
          have hw₁ := Finset.mem_erase.mpr ⟨hvw.symm,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2.2⟩
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2.1
          have hw₂ := Finset.mem_erase.mpr ⟨hvw.symm,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2.2⟩
          have h1 : S₁.erase v = S₂.erase v := by
            calc
              S₁.erase v = insert w ((S₁.erase v).erase w) := (Finset.insert_erase hw₁).symm
              _ = insert w ((S₂.erase v).erase w) := by rw [heq]
              _ = S₂.erase v := Finset.insert_erase hw₂
          calc
            S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [h1]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRE, hRc⟩
          have hvR : v ∉ R := fun h ↦
            (Finset.mem_erase.mp (Finset.erase_subset w (E.erase v) (hRE h))).1 rfl
          have hwR : w ∉ R := fun h ↦ (Finset.mem_erase.mp (hRE h)).1 rfl
          refine ⟨insert v (insert w R), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              ⟨Finset.mem_insert_self v _, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩⟩,
            Finset.insert_subset_iff.mpr ⟨hvwE.1, Finset.insert_subset_iff.mpr ⟨hvwE.2,
              hRE.trans ((Finset.erase_subset w _).trans (Finset.erase_subset v E))⟩⟩⟩, ?_⟩
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hwR, hRc]
            simp [hvw, hvR]
          · rw [Finset.erase_insert, Finset.erase_insert hwR]
            simp [hvw, hvR]
      rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hvwE.2⟩),
        Finset.card_erase_of_mem hvwE.1, hC E hE]
      decide
    · simp only [hvwE, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hSE
      exact hvwE ⟨hSE (Finset.mem_filter.mp hS).2.1, hSE (Finset.mem_filter.mp hS).2.2⟩
  rw [hcon, sum_filter_ite_eq_mul_filter_card]

private lemma sum_coverCount_fin11_all {C : Multiset (Finset (Fin 11))}
    (hC : ∀ E ∈ C, E.card = 4) :
    ∑ S ∈ (Finset.univ : Finset (Fin 11)).powersetCard 3, coverCount C S = 4 * C.card := by
  let S3 := (Finset.univ : Finset (Fin 11)).powersetCard 3
  simp_rw [coverCount_def]
  rw [sum_filter_card_eq_sum_map]
  have hcon : C.map (fun E ↦ (S3.filter fun S ↦ S ⊆ E).card) = C.map (fun _ ↦ 4) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    have heq : S3.filter (fun S ↦ S ⊆ E) = E.powersetCard 3 := by
      ext S
      simp only [S3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    rw [heq, Finset.card_powersetCard, hC E hE]
    decide
  rw [hcon, sum_map_const_nat]

private lemma sum_u_filter_eq_card {α : Type*} (F : Finset α) (u : α → ℕ) (hu : ∀ x ∈ F, u x ≤ 1) :
    ∑ x ∈ F, u x = (F.filter fun x ↦ u x = 1).card := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x ↦ u x = 1)]
  have h1 : ∑ x ∈ F.filter (fun x ↦ u x = 1), u x = (F.filter fun x ↦ u x = 1).card := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2]
    simp
  have h0 : ∑ x ∈ F.filter (fun x ↦ u x ≠ 1), u x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hle1 := hu x (Finset.mem_filter.mp hx).1
      have hne1 := (Finset.mem_filter.mp hx).2
      omega
  rw [h1, h0, add_zero]

/-- Exact upper bound `T_{3,3}(11) ≤ 80` via slack parity on 3-subsets. -/
theorem packingNumber_3_3_11_le : packingNumber 3 3 11 ≤ 80 := by
  rw [packingNumber_le_iff]
  intro C hC
  by_contra hgt
  push Not at hgt
  have hle82 : C.card ≤ 82 :=
    (card_le_packingNumber_of_isPacking hC).trans
      ((packingNumber_upper_bound (a := 3) (b := 3) (m := 11) (by omega)).trans (by decide))
  rw [isPacking_iff] at hC
  let S3 : Finset (Finset (Fin 11)) := Finset.univ.powersetCard 3
  let u : Finset (Fin 11) → ℕ := fun S ↦ 2 - coverCount C S
  have hS3card : S3.card = 165 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hu_le2 : ∀ S ∈ S3, u S ≤ 2 := fun S _ ↦ Nat.sub_le _ _
  have hsum_u : ∑ S ∈ S3, u S = 330 - 4 * C.card := by
    have hadd : ∑ S ∈ S3, (u S + coverCount C S) = ∑ _S ∈ S3, 2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcc := hC.2 S (Finset.mem_powersetCard.mp hS).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hS3card, smul_eq_mul,
      sum_coverCount_fin11_all hC.1] at hadd
    omega
  have hsum_div3 : ∀ v : Fin 11, 3 ∣ ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S := fun v ↦ by
    let S3v := S3.filter (fun S ↦ v ∈ S)
    have hS3vcard : S3v.card = 45 := by
      have hbij : S3v.card = ((Finset.univ.erase v : Finset (Fin 11)).powersetCard 2).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS3, hvS⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ S),
            by rw [Finset.card_erase_of_mem hvS, (Finset.mem_powersetCard.mp hSS3).2]⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp hS₁).2
          have hv₂ := (Finset.mem_filter.mp hS₂).2
          calc S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [heq]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRc⟩
          have hvR : v ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
          exact ⟨insert v R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvR, hRc]⟩,
            Finset.mem_insert_self v R⟩, Finset.erase_insert hvR⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      decide
    have hadd : ∑ S ∈ S3v, (u S + coverCount C S) = ∑ _S ∈ S3v, 2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcc := hC.2 S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hS3vcard, smul_eq_mul] at hadd
    dsimp [S3v] at hadd
    rw [sum_coverCount_fin11_mem hC.1 v] at hadd
    have hdv : (C.filter fun E ↦ v ∈ E).card ≤ 30 := by omega
    exact ⟨30 - (C.filter fun E ↦ v ∈ E).card, by omega⟩
  have hsum_div2 : ∀ v w : Fin 11, v ≠ w →
      2 ∣ ∑ S ∈ S3.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S := fun v w hvw ↦ by
    let S3vw := S3.filter (fun S ↦ v ∈ S ∧ w ∈ S)
    have hS3vwcard : S3vw.card = 9 := by
      have hbij : S3vw.card =
          (((Finset.univ.erase v).erase w : Finset (Fin 11)).powersetCard 1).card := by
        refine Finset.card_bij (fun S _ ↦ (S.erase v).erase w) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS3, hvS, hwS⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase w
            (Finset.erase_subset_erase v (Finset.subset_univ S)), ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩),
            Finset.card_erase_of_mem hvS, (Finset.mem_powersetCard.mp hSS3).2]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp hS₁).2.1
          have hw₁ := Finset.mem_erase.mpr ⟨hvw.symm, (Finset.mem_filter.mp hS₁).2.2⟩
          have hv₂ := (Finset.mem_filter.mp hS₂).2.1
          have hw₂ := Finset.mem_erase.mpr ⟨hvw.symm, (Finset.mem_filter.mp hS₂).2.2⟩
          have h1 : S₁.erase v = S₂.erase v := by
            calc S₁.erase v = insert w ((S₁.erase v).erase w) := (Finset.insert_erase hw₁).symm
              _ = insert w ((S₂.erase v).erase w) := by rw [heq]
              _ = S₂.erase v := Finset.insert_erase hw₂
          calc S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [h1]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRc⟩
          have hvR : v ∉ R := fun h ↦
            (Finset.mem_erase.mp (Finset.erase_subset w _ (hRsub h))).1 rfl
          have hwR : w ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
          exact ⟨insert v (insert w R), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem (by simp [hvw, hvR]),
                Finset.card_insert_of_notMem hwR, hRc]⟩,
            ⟨Finset.mem_insert_self v _, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩⟩,
            by rw [Finset.erase_insert (by simp [hvw, hvR]), Finset.erase_insert hwR]⟩
      rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      decide
    have hadd : ∑ S ∈ S3vw, (u S + coverCount C S) = ∑ _S ∈ S3vw, 2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcc := hC.2 S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hS3vwcard, smul_eq_mul] at hadd
    dsimp [S3vw] at hadd
    rw [sum_coverCount_fin11_pair hC.1 hvw] at hadd
    have hdvw : (C.filter fun E ↦ v ∈ E ∧ w ∈ E).card ≤ 9 := by omega
    exact ⟨9 - (C.filter fun E ↦ v ∈ E ∧ w ∈ E).card, by omega⟩
  have hsum_deg_le : ∀ v : Fin 11, ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S ≤ ∑ S ∈ S3, u S :=
    fun v ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases h82 : C.card = 82
  · have h2 : ∑ S ∈ S3, u S = 2 := by rw [hsum_u, h82]
    have hpos : ∃ S₀ ∈ S3, 0 < u S₀ := by
      by_contra hzero
      push Not at hzero
      have hz : ∑ S ∈ S3, u S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
      omega
    rcases hpos with ⟨S₀, hS₀, hu₀⟩
    have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp hS₀).2]; omega)
    rcases hS₀ne with ⟨v, hv⟩
    have hv_le : ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S ≤ 2 := (hsum_deg_le v).trans_eq h2
    have hv_ge : 1 ≤ ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S :=
      (Nat.succ_le_of_lt hu₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hS₀, hv⟩))
    rcases hsum_div3 v with ⟨k, hk⟩
    omega
  · have h81 : C.card = 81 := by omega
    have h6 : ∑ S ∈ S3, u S = 6 := by rw [hsum_u, h81]
    have hdeg_le3 : ∀ v : Fin 11, ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S ≤ 3 := fun v ↦ by
      have hle6 : ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S ≤ 6 := (hsum_deg_le v).trans_eq h6
      rcases hsum_div3 v with ⟨k, hk⟩
      by_contra hgt3
      have hv6 : ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S = 6 := by omega
      have hzero_out : ∀ S ∈ S3, v ∉ S → u S = 0 := fun S hS hvS ↦ by
        by_contra huS
        have hsum_ge7 : 7 ≤ ∑ T ∈ S3, u T := by
          have hsub : insert S (S3.filter fun T ↦ v ∈ T) ⊆ S3 :=
            Finset.insert_subset_iff.mpr ⟨hS, Finset.filter_subset _ _⟩
          have hns : S ∉ S3.filter (fun T ↦ v ∈ T) := fun h ↦ hvS (Finset.mem_filter.mp h).2
          calc 7 ≤ u S + ∑ T ∈ S3.filter (fun T ↦ v ∈ T), u T := by omega
            _ = ∑ T ∈ insert S (S3.filter fun T ↦ v ∈ T), u T :=
              (Finset.sum_insert hns).symm
            _ ≤ ∑ T ∈ S3, u T := Finset.sum_le_sum_of_subset hsub
        omega
      have hpos : ∃ S₀ ∈ S3, 0 < u S₀ := by
        by_contra hzero
        push Not at hzero
        have hz : ∑ S ∈ S3, u S = 0 :=
          Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
        omega
      rcases hpos with ⟨S₀, hS₀, hu₀⟩
      have hvS₀ : v ∈ S₀ := by_contra fun hn ↦ by have := hzero_out S₀ hS₀ hn; omega
      have hS₀card : S₀.card = 3 := (Finset.mem_powersetCard.mp hS₀).2
      have hS₀ev : (S₀.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvS₀, hS₀card]
      rcases Finset.card_eq_two.mp hS₀ev with ⟨w, z, hwz, hS₀eq⟩
      have hwS₀ : w ∈ S₀ := Finset.mem_of_mem_erase (by rw [hS₀eq]; simp)
      have hzS₀ : z ∈ S₀ := Finset.mem_of_mem_erase (by rw [hS₀eq]; simp)
      have hvw : v ≠ w := fun h ↦
        (Finset.mem_erase.mp (by rw [hS₀eq]; simp : w ∈ S₀.erase v)).1 h.symm
      have hvz : v ≠ z := fun h ↦
        (Finset.mem_erase.mp (by rw [hS₀eq]; simp : z ∈ S₀.erase v)).1 h.symm
      have hw6 : ∑ S ∈ S3.filter (fun S ↦ w ∈ S), u S = 6 := by
        have heq_vw : ∑ S ∈ S3.filter (fun S ↦ w ∈ S), u S =
            ∑ S ∈ S3.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S := by
          rw [← Finset.sum_filter_add_sum_filter_not (S3.filter (fun S ↦ w ∈ S)) (fun S ↦ v ∈ S)]
          have hz_term : ∑ S ∈ (S3.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∉ S), u S = 0 :=
            Finset.sum_eq_zero fun S hS ↦
              hzero_out S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
                (Finset.mem_filter.mp hS).2
          have hf : (S3.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∈ S) =
              S3.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by
            rw [Finset.filter_filter]
            exact Finset.filter_congr fun S _ ↦ and_comm
          rw [hz_term, add_zero, hf]
        have hpos_vw : 1 ≤ ∑ S ∈ S3.filter (fun S ↦ w ∈ S), u S :=
          (Nat.succ_le_of_lt hu₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨hS₀, hwS₀⟩))
        have hle_vw : ∑ S ∈ S3.filter (fun S ↦ w ∈ S), u S ≤ 6 := (hsum_deg_le w).trans_eq h6
        rcases hsum_div3 w with ⟨kw, hkw⟩
        rcases hsum_div2 v w hvw with ⟨kv, hkv⟩
        rw [heq_vw] at hkw
        omega
      have hz6 : ∑ S ∈ S3.filter (fun S ↦ z ∈ S), u S = 6 := by
        have heq_vz : ∑ S ∈ S3.filter (fun S ↦ z ∈ S), u S =
            ∑ S ∈ S3.filter (fun S ↦ v ∈ S ∧ z ∈ S), u S := by
          rw [← Finset.sum_filter_add_sum_filter_not (S3.filter (fun S ↦ z ∈ S)) (fun S ↦ v ∈ S)]
          have hz_term : ∑ S ∈ (S3.filter (fun S ↦ z ∈ S)).filter (fun S ↦ v ∉ S), u S = 0 :=
            Finset.sum_eq_zero fun S hS ↦
              hzero_out S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
                (Finset.mem_filter.mp hS).2
          have hf : (S3.filter (fun S ↦ z ∈ S)).filter (fun S ↦ v ∈ S) =
              S3.filter (fun S ↦ v ∈ S ∧ z ∈ S) := by
            rw [Finset.filter_filter]
            exact Finset.filter_congr fun S _ ↦ and_comm
          rw [hz_term, add_zero, hf]
        have hpos_vz : 1 ≤ ∑ S ∈ S3.filter (fun S ↦ z ∈ S), u S :=
          (Nat.succ_le_of_lt hu₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨hS₀, hzS₀⟩))
        have hle_vz : ∑ S ∈ S3.filter (fun S ↦ z ∈ S), u S ≤ 6 := (hsum_deg_le z).trans_eq h6
        rcases hsum_div3 z with ⟨kz, hkz⟩
        rcases hsum_div2 v z hvz with ⟨kv, hkv⟩
        rw [heq_vz] at hkz
        omega
      have hall_in_S₀ : ∀ S ∈ S3, u S > 0 → S = S₀ := fun S hS huS ↦ by
        have hvS : v ∈ S := by_contra fun hn ↦ by have := hzero_out S hS hn; omega
        have hwS : w ∈ S := by
          by_contra hnw
          have hsum7 : 7 ≤ ∑ T ∈ S3, u T := by
            have hns : S ∉ S3.filter (fun T ↦ w ∈ T) := fun h ↦ hnw (Finset.mem_filter.mp h).2
            calc 7 ≤ u S + ∑ T ∈ S3.filter (fun T ↦ w ∈ T), u T := by omega
              _ = ∑ T ∈ insert S (S3.filter fun T ↦ w ∈ T), u T :=
                (Finset.sum_insert (f := u) hns).symm
              _ ≤ ∑ T ∈ S3, u T := Finset.sum_le_sum_of_subset
                (Finset.insert_subset_iff.mpr ⟨hS, Finset.filter_subset _ _⟩)
          omega
        have hzS : z ∈ S := by
          by_contra hnz
          have hsum7 : 7 ≤ ∑ T ∈ S3, u T := by
            have hns : S ∉ S3.filter (fun T ↦ z ∈ T) := fun h ↦ hnz (Finset.mem_filter.mp h).2
            calc 7 ≤ u S + ∑ T ∈ S3.filter (fun T ↦ z ∈ T), u T := by omega
              _ = ∑ T ∈ insert S (S3.filter fun T ↦ z ∈ T), u T :=
                (Finset.sum_insert (f := u) hns).symm
              _ ≤ ∑ T ∈ S3, u T := Finset.sum_le_sum_of_subset
                (Finset.insert_subset_iff.mpr ⟨hS, Finset.filter_subset _ _⟩)
          omega
        have hS₀sub : S₀ ⊆ S := fun x hx ↦ by
          by_cases hxv : x = v
          · exact hxv ▸ hvS
          · have hxev : x ∈ S₀.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
            rw [hS₀eq] at hxev
            rcases Finset.mem_insert.mp hxev with rfl | hx2
            · exact hwS
            · rw [Finset.mem_singleton.mp hx2]; exact hzS
        exact (Finset.eq_of_subset_of_card_le hS₀sub
          (by rw [hS₀card, (Finset.mem_powersetCard.mp hS).2])).symm
      have hsum_eq_uS₀ : ∑ S ∈ S3, u S = u S₀ := by
        rw [← Finset.add_sum_erase S3 u hS₀]
        have hz_rest : ∑ S ∈ S3.erase S₀, u S = 0 := Finset.sum_eq_zero fun S hS ↦ by
          by_contra hne
          have := hall_in_S₀ S (Finset.mem_of_mem_erase hS) (Nat.pos_of_ne_zero hne)
          exact (Finset.mem_erase.mp hS).1 this
        omega
      have := hu_le2 S₀ hS₀
      omega
    have hdeg_eq03 : ∀ v : Fin 11,
        ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S = 0 ∨
          ∑ S ∈ S3.filter (fun S ↦ v ∈ S), u S = 3 := fun v ↦ by
      rcases hsum_div3 v with ⟨k, hk⟩
      have := hdeg_le3 v
      omega
    have hu_le1 : ∀ S ∈ S3, u S ≤ 1 := fun S hS ↦ by
      by_contra hgt1
      have hu2 : u S = 2 := by have := hu_le2 S hS; omega
      have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hSne with ⟨v, hvS⟩
      have hv_ge2 : 2 ≤ ∑ T ∈ S3.filter (fun T ↦ v ∈ T), u T :=
        hu2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hS, hvS⟩)
      have hv3 : ∑ T ∈ S3.filter (fun T ↦ v ∈ T), u T = 3 := by
        rcases hdeg_eq03 v with h0 | h3 <;> omega
      have hrest : ∑ T ∈ (S3.filter (fun T ↦ v ∈ T)).erase S, u T = 1 := by
        have hmem : S ∈ S3.filter (fun T ↦ v ∈ T) := Finset.mem_filter.mpr ⟨hS, hvS⟩
        have := Finset.add_sum_erase (S3.filter (fun T ↦ v ∈ T)) u hmem
        omega
      have hex : ∃ T ∈ (S3.filter (fun T ↦ v ∈ T)).erase S, u T = 1 := by
        by_contra hnone
        have h0 : ∑ T ∈ (S3.filter (fun T ↦ v ∈ T)).erase S, u T = 0 :=
          Finset.sum_eq_zero fun T hT ↦ by
            have hle1 : u T ≤ 1 := by
              have := Finset.single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) hT
              omega
            by_contra hne
            exact hnone ⟨T, hT, by omega⟩
        omega
      rcases hex with ⟨T, hT, huT⟩
      have hTne : T ≠ S := (Finset.mem_erase.mp hT).1
      have hTS3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)).1
      have hvT := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)).2
      have hTc : T.card = 3 := (Finset.mem_powersetCard.mp hTS3).2
      have hnot_sub : ¬ T ⊆ S := fun hsub ↦ hTne (Finset.eq_of_subset_of_card_le hsub (by omega))
      rcases Finset.not_subset.mp hnot_sub with ⟨x, hxT, hxnS⟩
      have hvx : v ≠ x := fun h ↦ hxnS (h ▸ hvS)
      have hsum_vx_le1 : ∑ R ∈ S3.filter (fun R ↦ v ∈ R ∧ x ∈ R), u R ≤ 1 := by
        have hsub_vx : S3.filter (fun R ↦ v ∈ R ∧ x ∈ R) ⊆ (S3.filter (fun R ↦ v ∈ R)).erase S :=
          fun R hR ↦ Finset.mem_erase.mpr ⟨fun hRS ↦ hxnS (hRS ▸ (Finset.mem_filter.mp hR).2.2),
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, (Finset.mem_filter.mp hR).2.1⟩⟩
        exact (Finset.sum_le_sum_of_subset hsub_vx).trans_eq hrest
      have hsum_vx_ge1 : 1 ≤ ∑ R ∈ S3.filter (fun R ↦ v ∈ R ∧ x ∈ R), u R :=
        huT ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hTS3, hvT, hxT⟩)
      rcases hsum_div2 v x hvx with ⟨k, hk⟩
      omega
    let supp := S3.filter (fun S ↦ u S = 1)
    have hsupp_card : supp.card = 6 := by
      have heq := sum_u_filter_eq_card S3 u hu_le1
      dsimp [supp]
      omega
    have hsupp_deg : ∀ v : Fin 11, (supp.filter (fun S ↦ v ∈ S)).card = 0 ∨
        (supp.filter (fun S ↦ v ∈ S)).card = 3 := fun v ↦ by
      have hsum_v := sum_u_filter_eq_card (S3.filter (fun S ↦ v ∈ S)) u
        fun S hS ↦ hu_le1 S (Finset.mem_filter.mp hS).1
      have hfeq : (S3.filter (fun S ↦ v ∈ S)).filter (fun S ↦ u S = 1) =
          supp.filter (fun S ↦ v ∈ S) := by
        ext S
        exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩,
          fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩,
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩⟩
      rw [hfeq] at hsum_v
      rcases hdeg_eq03 v with h | h <;> omega
    have hsupp_pair : ∀ v w : Fin 11, v ≠ w →
        2 ∣ (supp.filter (fun S ↦ v ∈ S ∧ w ∈ S)).card := fun v w hvw ↦ by
      have hsum_vw := sum_u_filter_eq_card (S3.filter (fun S ↦ v ∈ S ∧ w ∈ S)) u
        fun S hS ↦ hu_le1 S (Finset.mem_filter.mp hS).1
      have hfeq : (S3.filter (fun S ↦ v ∈ S ∧ w ∈ S)).filter (fun S ↦ u S = 1) =
          supp.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by
        ext S
        exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩,
          fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩,
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩⟩
      rw [hfeq] at hsum_vw
      rw [← hsum_vw]
      exact hsum_div2 v w hvw
    have hsupp_ne : supp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hsupp_ne with ⟨T₁, hT₁⟩
    have hT₁c : T₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).2
    rcases Finset.card_eq_three.mp hT₁c with ⟨v, a, b, hva, hvb, hab, hT₁eq⟩
    have hvT₁ : v ∈ T₁ := by rw [hT₁eq]; simp
    have haT₁ : a ∈ T₁ := by rw [hT₁eq]; simp
    have hbT₁ : b ∈ T₁ := by rw [hT₁eq]; simp
    have hv3 : (supp.filter (fun S ↦ v ∈ S)).card = 3 := by
      have hpos : 0 < (supp.filter (fun S ↦ v ∈ S)).card :=
        Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, hvT₁⟩⟩
      rcases hsupp_deg v with h0 | h3 <;> omega
    have hva_even : 2 ≤ (supp.filter (fun S ↦ v ∈ S ∧ a ∈ S)).card := by
      have hpos : 1 ≤ (supp.filter (fun S ↦ v ∈ S ∧ a ∈ S)).card :=
        Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, hvT₁, haT₁⟩⟩
      rcases hsupp_pair v a hva with ⟨k, hk⟩; omega
    have hvb_even : 2 ≤ (supp.filter (fun S ↦ v ∈ S ∧ b ∈ S)).card := by
      have hpos : 1 ≤ (supp.filter (fun S ↦ v ∈ S ∧ b ∈ S)).card :=
        Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, hvT₁, hbT₁⟩⟩
      rcases hsupp_pair v b hvb with ⟨k, hk⟩; omega
    have hex_T₂ : ∃ T₂ ∈ (supp.filter (fun S ↦ v ∈ S ∧ a ∈ S)).erase T₁, True := by
      have hpos : 0 < ((supp.filter (fun S ↦ v ∈ S ∧ a ∈ S)).erase T₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hT₁, hvT₁, haT₁⟩)]; omega
      rcases Finset.card_pos.mp hpos with ⟨T₂, hT₂⟩
      exact ⟨T₂, hT₂, trivial⟩
    rcases hex_T₂ with ⟨T₂, hT₂, _⟩
    have hT₂ne₁ : T₂ ≠ T₁ := (Finset.mem_erase.mp hT₂).1
    have hT₂supp : T₂ ∈ supp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₂)).1
    have hvT₂ : v ∈ T₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₂)).2.1
    have haT₂ : a ∈ T₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₂)).2.2
    have hT₂c : T₂.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂supp).1).2
    have hbnotT₂ : b ∉ T₂ := fun hbT₂ ↦ by
      have : T₁ ⊆ T₂ := by
        rw [hT₁eq]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvT₂
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact haT₂
          · rw [Finset.mem_singleton.mp hx]; exact hbT₂
      exact hT₂ne₁ (Finset.eq_of_subset_of_card_le this (by omega)).symm
    have hT₂va_c : ((T₂.erase v).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hva.symm, haT₂⟩),
        Finset.card_erase_of_mem hvT₂, hT₂c]
    rcases Finset.card_eq_one.mp hT₂va_c with ⟨c, hc⟩
    have hcT₂ : c ∈ T₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hc]; simp))
    have hvc : v ≠ c := fun h ↦
      (Finset.mem_erase.mp
        (Finset.mem_of_mem_erase (by rw [hc]; simp : c ∈ (T₂.erase v).erase a))).1 h.symm
    have hac : a ≠ c := fun h ↦
      (Finset.mem_erase.mp (by rw [hc]; simp : c ∈ (T₂.erase v).erase a)).1 h.symm
    have hbc : b ≠ c := fun h ↦ hbnotT₂ (h ▸ hcT₂)
    have hT₂eq : T₂ = {v, a, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hT₂c]; simp [hva, hvc, hac])).symm
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hvT₂
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haT₂
        · rw [Finset.mem_singleton.mp hx]; exact hcT₂
    have hex_T₃ : ∃ T₃ ∈ (supp.filter (fun S ↦ v ∈ S ∧ b ∈ S)).erase T₁, True := by
      have hpos : 0 < ((supp.filter (fun S ↦ v ∈ S ∧ b ∈ S)).erase T₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hT₁, hvT₁, hbT₁⟩)]; omega
      rcases Finset.card_pos.mp hpos with ⟨T₃, hT₃⟩
      exact ⟨T₃, hT₃, trivial⟩
    rcases hex_T₃ with ⟨T₃, hT₃, _⟩
    have hT₃ne₁ : T₃ ≠ T₁ := (Finset.mem_erase.mp hT₃).1
    have hT₃supp : T₃ ∈ supp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₃)).1
    have hvT₃ : v ∈ T₃ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₃)).2.1
    have hbT₃ : b ∈ T₃ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₃)).2.2
    have hT₃ne₂ : T₃ ≠ T₂ := fun h ↦ hbnotT₂ (h ▸ hbT₃)
    have hsupp_v_eq : supp.filter (fun S ↦ v ∈ S) = {T₁, T₂, T₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact Finset.mem_filter.mpr ⟨hT₁, hvT₁⟩
        · rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₂supp, hvT₂⟩
          · rw [Finset.mem_singleton.mp hS]
            exact Finset.mem_filter.mpr ⟨hT₃supp, hvT₃⟩
      · rw [Finset.card_insert_of_notMem (by simp [hT₂ne₁.symm, hT₃ne₁.symm]),
          Finset.card_insert_of_notMem (by simp [hT₃ne₂.symm]), Finset.card_singleton, hv3]
    have hcT₃ : c ∈ T₃ := by
      have hpos : 1 ≤ (supp.filter (fun S ↦ v ∈ S ∧ c ∈ S)).card :=
        Finset.card_pos.mpr ⟨T₂, Finset.mem_filter.mpr ⟨hT₂supp, hvT₂, hcT₂⟩⟩
      have heven : 2 ≤ (supp.filter (fun S ↦ v ∈ S ∧ c ∈ S)).card := by
        rcases hsupp_pair v c hvc with ⟨k, hk⟩; omega
      have hsub : supp.filter (fun S ↦ v ∈ S ∧ c ∈ S) ⊆ {T₁, T₂, T₃} := by
        rw [← hsupp_v_eq]
        exact fun S hS ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1⟩
      have hcnT₁ : c ∉ T₁ := fun hc1 ↦ by
        rw [hT₁eq] at hc1
        simp [hvc.symm, hac.symm, hbc.symm] at hc1
      have hnotT₁ : T₁ ∉ supp.filter (fun S ↦ v ∈ S ∧ c ∈ S) := fun h ↦
        hcnT₁ (Finset.mem_filter.mp h).2.2
      by_contra hcnT₃
      have hsub2 : supp.filter (fun S ↦ v ∈ S ∧ c ∈ S) ⊆ {T₂} := fun S hS ↦ by
        have hmem := hsub hS
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · exact False.elim (hnotT₁ hS)
        · rcases Finset.mem_insert.mp hmem with rfl | hmem
          · simp
          · rw [Finset.mem_singleton.mp hmem] at hS
            exact False.elim (hcnT₃ (Finset.mem_filter.mp hS).2.2)
      have hle1 : (supp.filter (fun S ↦ v ∈ S ∧ c ∈ S)).card ≤ ({T₂} : Finset _).card :=
        Finset.card_le_card hsub2
      rw [Finset.card_singleton] at hle1
      omega
    have hT₃c : T₃.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₃supp).1).2
    have hT₃eq : T₃ = {v, b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hT₃c]; simp [hvb, hvc, hbc])).symm
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hvT₃
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbT₃
        · rw [Finset.mem_singleton.mp hx]; exact hcT₃
    have ha3 : (supp.filter (fun S ↦ a ∈ S)).card = 3 := by
      have hge2 : 2 ≤ (supp.filter (fun S ↦ a ∈ S)).card := by
        have hsub : {T₁, T₂} ⊆ supp.filter (fun S ↦ a ∈ S) := fun S hS ↦ by
          rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₁, haT₁⟩
          · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨hT₂supp, haT₂⟩
        calc 2 = ({T₁, T₂} : Finset _).card := by
              rw [Finset.card_insert_of_notMem (by simp [hT₂ne₁.symm]), Finset.card_singleton]
          _ ≤ (supp.filter (fun S ↦ a ∈ S)).card := Finset.card_le_card hsub
      rcases hsupp_deg a with h0 | h3 <;> omega
    have hab_even : 2 ≤ (supp.filter (fun S ↦ a ∈ S ∧ b ∈ S)).card := by
      have hpos : 1 ≤ (supp.filter (fun S ↦ a ∈ S ∧ b ∈ S)).card :=
        Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, haT₁, hbT₁⟩⟩
      rcases hsupp_pair a b hab with ⟨k, hk⟩; omega
    have hex_T₄ : ∃ T₄ ∈ (supp.filter (fun S ↦ a ∈ S ∧ b ∈ S)).erase T₁, True := by
      have hpos : 0 < ((supp.filter (fun S ↦ a ∈ S ∧ b ∈ S)).erase T₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hT₁, haT₁, hbT₁⟩)]; omega
      rcases Finset.card_pos.mp hpos with ⟨T₄, hT₄⟩
      exact ⟨T₄, hT₄, trivial⟩
    rcases hex_T₄ with ⟨T₄, hT₄, _⟩
    have hT₄ne₁ : T₄ ≠ T₁ := (Finset.mem_erase.mp hT₄).1
    have hT₄supp : T₄ ∈ supp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₄)).1
    have haT₄ : a ∈ T₄ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₄)).2.1
    have hbT₄ : b ∈ T₄ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT₄)).2.2
    have hT₄ne₂ : T₄ ≠ T₂ := fun h ↦ hbnotT₂ (h ▸ hbT₄)
    have hanotT₃ : a ∉ T₃ := by rw [hT₃eq]; simp [hva.symm, hab, hac]
    have hT₄ne₃ : T₄ ≠ T₃ := fun h ↦ hanotT₃ (h ▸ haT₄)
    have hsupp_a_eq : supp.filter (fun S ↦ a ∈ S) = {T₁, T₂, T₄} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact Finset.mem_filter.mpr ⟨hT₁, haT₁⟩
        · rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₂supp, haT₂⟩
          · rw [Finset.mem_singleton.mp hS]
            exact Finset.mem_filter.mpr ⟨hT₄supp, haT₄⟩
      · rw [Finset.card_insert_of_notMem (by simp [hT₂ne₁.symm, hT₄ne₁.symm]),
          Finset.card_insert_of_notMem (by simp [hT₄ne₂.symm]), Finset.card_singleton, ha3]
    have hcT₄ : c ∈ T₄ := by
      have hpos : 1 ≤ (supp.filter (fun S ↦ a ∈ S ∧ c ∈ S)).card :=
        Finset.card_pos.mpr ⟨T₂, Finset.mem_filter.mpr ⟨hT₂supp, haT₂, hcT₂⟩⟩
      have heven : 2 ≤ (supp.filter (fun S ↦ a ∈ S ∧ c ∈ S)).card := by
        rcases hsupp_pair a c hac with ⟨k, hk⟩; omega
      have hsub : supp.filter (fun S ↦ a ∈ S ∧ c ∈ S) ⊆ {T₁, T₂, T₄} := by
        rw [← hsupp_a_eq]
        exact fun S hS ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1⟩
      have hcnT₁ : c ∉ T₁ := by rw [hT₁eq]; simp [hvc.symm, hac.symm, hbc.symm]
      by_contra hcnT₄
      have hsub2 : supp.filter (fun S ↦ a ∈ S ∧ c ∈ S) ⊆ {T₂} := fun S hS ↦ by
        rcases Finset.mem_insert.mp (hsub hS) with rfl | hmem
        · exact False.elim (hcnT₁ (Finset.mem_filter.mp hS).2.2)
        · rcases Finset.mem_insert.mp hmem with rfl | hmem
          · simp
          · rw [Finset.mem_singleton.mp hmem] at hS
            exact False.elim (hcnT₄ (Finset.mem_filter.mp hS).2.2)
      have hle1 : (supp.filter (fun S ↦ a ∈ S ∧ c ∈ S)).card ≤ ({T₂} : Finset _).card :=
        Finset.card_le_card hsub2
      rw [Finset.card_singleton] at hle1
      omega
    have hT₄c : T₄.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₄supp).1).2
    have hT₄eq : T₄ = {a, b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hT₄c]; simp [hab, hac, hbc])).symm
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haT₄
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbT₄
        · rw [Finset.mem_singleton.mp hx]; exact hcT₄
    have hb3 : (supp.filter (fun S ↦ b ∈ S)).card = 3 := by
      have hge3 : 3 ≤ (supp.filter (fun S ↦ b ∈ S)).card := by
        have hsub : {T₁, T₃, T₄} ⊆ supp.filter (fun S ↦ b ∈ S) := fun S hS ↦ by
          rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₁, hbT₁⟩
          · rcases Finset.mem_insert.mp hS with rfl | hS
            · exact Finset.mem_filter.mpr ⟨hT₃supp, hbT₃⟩
            · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨hT₄supp, hbT₄⟩
        calc 3 = ({T₁, T₃, T₄} : Finset _).card := by
              rw [Finset.card_insert_of_notMem (by simp [hT₃ne₁.symm, hT₄ne₁.symm]),
                Finset.card_insert_of_notMem (by simp [hT₄ne₃.symm]), Finset.card_singleton]
          _ ≤ (supp.filter (fun S ↦ b ∈ S)).card := Finset.card_le_card hsub
      rcases hsupp_deg b with h0 | h3 <;> omega
    have hc3 : (supp.filter (fun S ↦ c ∈ S)).card = 3 := by
      have hge3 : 3 ≤ (supp.filter (fun S ↦ c ∈ S)).card := by
        have hsub : {T₂, T₃, T₄} ⊆ supp.filter (fun S ↦ c ∈ S) := fun S hS ↦ by
          rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₂supp, hcT₂⟩
          · rcases Finset.mem_insert.mp hS with rfl | hS
            · exact Finset.mem_filter.mpr ⟨hT₃supp, hcT₃⟩
            · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨hT₄supp, hcT₄⟩
        calc 3 = ({T₂, T₃, T₄} : Finset _).card := by
              rw [Finset.card_insert_of_notMem (by simp [hT₃ne₂.symm, hT₄ne₂.symm]),
                Finset.card_insert_of_notMem (by simp [hT₄ne₃.symm]), Finset.card_singleton]
          _ ≤ (supp.filter (fun S ↦ c ∈ S)).card := Finset.card_le_card hsub
      rcases hsupp_deg c with h0 | h3 <;> omega
    let remSupp := supp \ {T₁, T₂, T₃, T₄}
    have hrem_card : remSupp.card = 2 := by
      have hsub4 : {T₁, T₂, T₃, T₄} ⊆ supp := fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hT₁
        · rcases Finset.mem_insert.mp hS with rfl | hS
          · exact hT₂supp
          · rcases Finset.mem_insert.mp hS with rfl | hS
            · exact hT₃supp
            · rw [Finset.mem_singleton.mp hS]; exact hT₄supp
      have hcard4 : ({T₁, T₂, T₃, T₄} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hT₂ne₁.symm, hT₃ne₁.symm, hT₄ne₁.symm]),
          Finset.card_insert_of_notMem (by simp [hT₃ne₂.symm, hT₄ne₂.symm]),
          Finset.card_insert_of_notMem (by simp [hT₄ne₃.symm]), Finset.card_singleton]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub4, hsupp_card, hcard4]
    have hrem_ne : remSupp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hrem_ne with ⟨T₅, hT₅⟩
    have hT₅supp : T₅ ∈ supp := Finset.sdiff_subset hT₅
    have hT₅not4 : T₅ ∉ ({T₁, T₂, T₃, T₄} : Finset _) := (Finset.mem_sdiff.mp hT₅).2
    have hT₅c : T₅.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₅supp).1).2
    have hT₅ne : T₅.Nonempty := Finset.card_pos.mp (by omega)
    rcases hT₅ne with ⟨z, hzT₅⟩
    have hznv : z ≠ v := fun h ↦ by
      have hzS : T₅ ∈ supp.filter (fun S ↦ v ∈ S) := Finset.mem_filter.mpr ⟨hT₅supp, h ▸ hzT₅⟩
      rw [hsupp_v_eq] at hzS
      rcases Finset.mem_insert.mp hzS with h1 | hzS
      · exact hT₅not4 (h1 ▸ Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hzS with h2 | hzS
        · exact hT₅not4 (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have h3 := Finset.mem_singleton.mp hzS
          exact hT₅not4 (h3 ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hzna : z ≠ a := fun h ↦ by
      have hzS : T₅ ∈ supp.filter (fun S ↦ a ∈ S) := Finset.mem_filter.mpr ⟨hT₅supp, h ▸ hzT₅⟩
      rw [hsupp_a_eq] at hzS
      rcases Finset.mem_insert.mp hzS with h1 | hzS
      · exact hT₅not4 (h1 ▸ Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hzS with h2 | hzS
        · exact hT₅not4 (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have h4 := Finset.mem_singleton.mp hzS
          exact hT₅not4 (h4 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hznb : z ≠ b := fun h ↦ by
      have hsub : {T₁, T₃, T₄} ⊆ supp.filter (fun S ↦ b ∈ S) := fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact Finset.mem_filter.mpr ⟨hT₁, hbT₁⟩
        · rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₃supp, hbT₃⟩
          · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨hT₄supp, hbT₄⟩
      have hcardb : ({T₁, T₃, T₄} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hT₃ne₁.symm, hT₄ne₁.symm]),
          Finset.card_insert_of_notMem (by simp [hT₄ne₃.symm]), Finset.card_singleton]
      have heq_b : supp.filter (fun S ↦ b ∈ S) = {T₁, T₃, T₄} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hb3, hcardb])).symm
      have hzS : T₅ ∈ supp.filter (fun S ↦ b ∈ S) := Finset.mem_filter.mpr ⟨hT₅supp, h ▸ hzT₅⟩
      rw [heq_b] at hzS
      rcases Finset.mem_insert.mp hzS with h1 | hzS
      · exact hT₅not4 (h1 ▸ Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hzS with h3 | hzS
        · exact hT₅not4 (h3 ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · have h4 := Finset.mem_singleton.mp hzS
          exact hT₅not4 (h4 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hznc : z ≠ c := fun h ↦ by
      have hsub : {T₂, T₃, T₄} ⊆ supp.filter (fun S ↦ c ∈ S) := fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact Finset.mem_filter.mpr ⟨hT₂supp, hcT₂⟩
        · rcases Finset.mem_insert.mp hS with rfl | hS
          · exact Finset.mem_filter.mpr ⟨hT₃supp, hcT₃⟩
          · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨hT₄supp, hcT₄⟩
      have hcardc : ({T₂, T₃, T₄} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hT₃ne₂.symm, hT₄ne₂.symm]),
          Finset.card_insert_of_notMem (by simp [hT₄ne₃.symm]), Finset.card_singleton]
      have heq_c : supp.filter (fun S ↦ c ∈ S) = {T₂, T₃, T₄} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hcardc])).symm
      have hzS : T₅ ∈ supp.filter (fun S ↦ c ∈ S) := Finset.mem_filter.mpr ⟨hT₅supp, h ▸ hzT₅⟩
      rw [heq_c] at hzS
      rcases Finset.mem_insert.mp hzS with h2 | hzS
      · exact hT₅not4 (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · rcases Finset.mem_insert.mp hzS with h3 | hzS
        · exact hT₅not4 (h3 ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · have h4 := Finset.mem_singleton.mp hzS
          exact hT₅not4 (h4 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hz_sub : supp.filter (fun S ↦ z ∈ S) ⊆ remSupp := fun S hS ↦ by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS).1, fun h4 ↦ ?_⟩
      have hzS := (Finset.mem_filter.mp hS).2
      rcases Finset.mem_insert.mp h4 with rfl | h4
      · rw [hT₁eq] at hzS; simp [hznv, hzna, hznb] at hzS
      · rcases Finset.mem_insert.mp h4 with rfl | h4
        · rw [hT₂eq] at hzS; simp [hznv, hzna, hznc] at hzS
        · rcases Finset.mem_insert.mp h4 with rfl | h4
          · rw [hT₃eq] at hzS; simp [hznv, hznb, hznc] at hzS
          · rw [Finset.mem_singleton.mp h4, hT₄eq] at hzS; simp [hzna, hznb, hznc] at hzS
    have hz_le2 : (supp.filter (fun S ↦ z ∈ S)).card ≤ 2 :=
      (Finset.card_le_card hz_sub).trans_eq hrem_card
    have hz_ge1 : 1 ≤ (supp.filter (fun S ↦ z ∈ S)).card :=
      Finset.card_pos.mpr ⟨T₅, Finset.mem_filter.mpr ⟨hT₅supp, hzT₅⟩⟩
    rcases hsupp_deg z with h0 | h3 <;> omega

end Papers.arxiv_2203_02283
