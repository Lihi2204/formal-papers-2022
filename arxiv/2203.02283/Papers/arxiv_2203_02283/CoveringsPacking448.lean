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

public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_02283.CoveringsPacking448Base

/-!
# Exact Upper Bound `T_{4,4}(8) ≤ 36` (`arXiv:2203.02283`)

This module proves `packingNumber_4_4_8_le`: `T_{4,4}(8) ≤ 36` via complement duality and
vertex-deletion averaging (`f(4) ≤ 3`, `f(5) ≤ 7`, `f(6) ≤ 14`, `f(7) ≤ 23`) under standard
Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

private lemma a_count_rel_fin6 {α : Type*} [DecidableEq α] {U : Finset α}
    {A : Multiset (Finset α)} (hA : IsDual44 U A)
    {x₀ x₁ y₀ y₁ z₀ z₁ : α} (hnd : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup)
    (hUeq : U = {x₀, x₁, y₀, y₁, z₀, z₁})
    (hdx₀ : (A.filter fun T ↦ x₀ ∈ T).card = 7)
    (hu₀ : A.count {x₀, x₁, y₀} + A.count {x₀, x₁, y₁} +
      A.count {x₀, x₁, z₀} + A.count {x₀, x₁, z₁} = 2)
    (hq_other : ∀ Q ⊆ U, Q.card = 4 → Q ≠ {y₀, y₁, z₀, z₁} →
      Q ≠ {x₀, x₁, z₀, z₁} → Q ≠ {x₀, x₁, y₀, y₁} → subCount A Q = 3) :
    A.count {z₀, z₁, x₀} + 1 =
      A.count {y₀, y₁, x₀} + (A.count {y₀, y₁, z₀} + A.count {y₀, y₁, z₁}) := by
  have hx₀U : x₀ ∈ U := by rw [hUeq]; simp
  have hy₀U : y₀ ∈ U := by rw [hUeq]; simp
  have hy₁U : y₁ ∈ U := by rw [hUeq]; simp
  have hz₀U : z₀ ∈ U := by rw [hUeq]; simp
  have hz₁U : z₁ ∈ U := by rw [hUeq]; simp
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨hx₀₁, hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩,
    ⟨hx₁y₀, hx₁y₁, hx₁z₀, hx₁z₁⟩, ⟨hy₀₁, hy₀z₀, hy₀z₁⟩, ⟨hy₁z₀, hy₁z₁⟩, _⟩
  have hq0 : subCount A {x₀, y₀, y₁, z₀} = 3 := hq_other _
    (Finset.insert_subset_iff.mpr ⟨hx₀U, Finset.insert_subset_iff.mpr ⟨hy₀U,
      Finset.insert_subset_iff.mpr ⟨hy₁U, Finset.singleton_subset_iff.mpr hz₀U⟩⟩⟩)
    (by rw [Finset.card_insert_of_notMem (by simp [hx₀y₀, hx₀y₁, hx₀z₀]),
      Finset.card_insert_of_notMem (by simp [hy₀₁, hy₀z₀]), Finset.card_pair hy₁z₀])
    (fun h ↦ by have : x₀ ∈ ({y₀, y₁, z₀, z₁} : Finset α) := h ▸ by simp
                simp [hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁] at this)
    (fun h ↦ by have : y₀ ∈ ({x₀, x₁, z₀, z₁} : Finset α) := h ▸ by simp
                simp [Ne.symm hx₀y₀, Ne.symm hx₁y₀, hy₀z₀, hy₀z₁] at this)
    (fun h ↦ by have : z₀ ∈ ({x₀, x₁, y₀, y₁} : Finset α) := h ▸ by simp
                simp [Ne.symm hx₀z₀, Ne.symm hx₁z₀, Ne.symm hy₀z₀, Ne.symm hy₁z₀] at this)
  have hq1 : subCount A {x₀, y₀, y₁, z₁} = 3 := hq_other _
    (Finset.insert_subset_iff.mpr ⟨hx₀U, Finset.insert_subset_iff.mpr ⟨hy₀U,
      Finset.insert_subset_iff.mpr ⟨hy₁U, Finset.singleton_subset_iff.mpr hz₁U⟩⟩⟩)
    (by rw [Finset.card_insert_of_notMem (by simp [hx₀y₀, hx₀y₁, hx₀z₁]),
      Finset.card_insert_of_notMem (by simp [hy₀₁, hy₀z₁]), Finset.card_pair hy₁z₁])
    (fun h ↦ by have : x₀ ∈ ({y₀, y₁, z₀, z₁} : Finset α) := h ▸ by simp
                simp [hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁] at this)
    (fun h ↦ by have : y₀ ∈ ({x₀, x₁, z₀, z₁} : Finset α) := h ▸ by simp
                simp [Ne.symm hx₀y₀, Ne.symm hx₁y₀, hy₀z₀, hy₀z₁] at this)
    (fun h ↦ by have : z₁ ∈ ({x₀, x₁, y₀, y₁} : Finset α) := h ▸ by simp
                simp [Ne.symm hx₀z₁, Ne.symm hx₁z₁, Ne.symm hy₀z₁, Ne.symm hy₁z₁] at this)
  have hdec := (triple_decomp_fin6 (isDual44_iff.mp hA).1 hnd hUeq).2.1
  rw [hdx₀, hu₀] at hdec
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₀U hy₀U hy₁U hz₀U hx₀y₀ hx₀y₁ hx₀z₀
    hy₀₁ hy₀z₀ hy₁z₀] at hq0
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₀U hy₀U hy₁U hz₁U hx₀y₀ hx₀y₁ hx₀z₁
    hy₀₁ hy₀z₁ hy₁z₁] at hq1
  have heq : ({x₀, y₀, y₁} : Finset α) = {y₀, y₁, x₀} := by
    rw [Finset.insert_comm x₀ y₀]; congr 1; exact Finset.pair_comm x₀ y₁
  rw [heq] at hq0 hq1
  omega

private lemma case_C_B_le_9 {α : Type*} [DecidableEq α] {U : Finset α}
    {A B : Multiset (Finset α)} (hA : IsDual44 U A)
    (hB : ∀ E ∈ B, E ⊆ U ∧ E.card = 2)
    (hAB : ∀ T ⊆ U, T.card = 3 → subCount B T + subCount A T ≤ 3)
    {x₀ x₁ y₀ y₁ z₀ z₁ : α} (hnd : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup)
    (hUeq : U = {x₀, x₁, y₀, y₁, z₀, z₁})
    (haP0y0 : A.count {x₀, x₁, y₀} = 1) (haP0z0 : A.count {x₀, x₁, z₀} = 1)
    (haP0y1 : A.count {x₀, x₁, y₁} = 0) (haP0z1 : A.count {x₀, x₁, z₁} = 0)
    (haP1x0 : A.count {y₀, y₁, x₀} = 1) (haP1z0 : A.count {y₀, y₁, z₀} = 1)
    (haP1x1 : A.count {y₀, y₁, x₁} = 0) (haP1z1 : A.count {y₀, y₁, z₁} = 0)
    (haP2x0 : A.count {z₀, z₁, x₀} = 1) (haP2y0 : A.count {z₀, z₁, y₀} = 1)
    (haP2x1 : A.count {z₀, z₁, x₁} = 0) (haP2y1 : A.count {z₀, z₁, y₁} = 0)
    (hq1 : subCount A {x₀, y₀, z₀, z₁} = 3) (hq2 : subCount A {x₀, y₀, y₁, z₁} = 3)
    (hq3 : subCount A {x₀, x₁, y₁, z₁} = 3) (hq4 : subCount A {x₁, y₀, y₁, z₁} = 3)
    (hq5 : subCount A {x₁, y₁, z₀, z₁} = 3) : B.card ≤ 9 := by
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
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₀U hy₀U hz₀U hz₁U hx₀y₀ hx₀z₀ hx₀z₁
    hy₀z₀ hy₀z₁ hz₀₁] at hq1
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₀U hy₀U hy₁U hz₁U hx₀y₀ hx₀y₁ hx₀z₁
    hy₀₁ hy₀z₁ hy₁z₁] at hq2
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₀U hx₁U hy₁U hz₁U hx₀₁ hx₀y₁ hx₀z₁
    hx₁y₁ hx₁z₁ hy₁z₁] at hq3
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₁U hy₀U hy₁U hz₁U hx₁y₀ hx₁y₁ hx₁z₁
    hy₀₁ hy₀z₁ hy₁z₁] at hq4
  rw [subCount_quad_of_card3 (isDual44_iff.mp hA).1 hx₁U hy₁U hz₀U hz₁U hx₁y₁ hx₁z₀ hx₁z₁
    hy₁z₀ hy₁z₁ hz₀₁] at hq5
  have he_x0z : ({x₀, z₀, z₁} : Finset α) = {z₀, z₁, x₀} := by
    rw [Finset.insert_comm x₀ z₀]; congr 1; exact Finset.pair_comm x₀ z₁
  have he_y0z : ({y₀, z₀, z₁} : Finset α) = {z₀, z₁, y₀} := by
    rw [Finset.insert_comm y₀ z₀]; congr 1; exact Finset.pair_comm y₀ z₁
  have he_x0y : ({x₀, y₀, y₁} : Finset α) = {y₀, y₁, x₀} := by
    rw [Finset.insert_comm x₀ y₀]; congr 1; exact Finset.pair_comm x₀ y₁
  have he_x1y : ({x₁, y₀, y₁} : Finset α) = {y₀, y₁, x₁} := by
    rw [Finset.insert_comm x₁ y₀]; congr 1; exact Finset.pair_comm x₁ y₁
  have he_x1z : ({x₁, z₀, z₁} : Finset α) = {z₀, z₁, x₁} := by
    rw [Finset.insert_comm x₁ z₀]; congr 1; exact Finset.pair_comm x₁ z₁
  have he_y1z : ({y₁, z₀, z₁} : Finset α) = {z₀, z₁, y₁} := by
    rw [Finset.insert_comm y₁ z₀]; congr 1; exact Finset.pair_comm y₁ z₁
  rw [he_x0z, he_y0z, haP2x0, haP2y0] at hq1
  rw [he_x0y, haP1x0, haP1z1] at hq2
  rw [haP0y1, haP0z1] at hq3
  rw [he_x1y, haP1x1, haP1z1] at hq4
  rw [he_x1z, he_y1z, haP2x1, haP2y1] at hq5
  have hm0_sum : A.count {x₀, y₁, z₁} + A.count {x₁, y₀, z₁} +
      A.count {x₁, y₁, z₀} + A.count {x₁, y₁, z₁} ≥ 5 := by omega
  have hT3 : ∀ p q r : α, p ∈ U → q ∈ U → r ∈ U → p ≠ q → p ≠ r → q ≠ r →
      subCount B {p, q, r} + A.count {p, q, r} ≤ 3 := fun p q r hp hq hr hpq hpr hqr ↦ by
    have hsub : {p, q, r} ⊆ U := Finset.insert_subset_iff.mpr
      ⟨hp, Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩⟩
    have hc : ({p, q, r} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    have hle := hAB {p, q, r} hsub hc
    have ha : A.count {p, q, r} ≤ subCount A {p, q, r} := by
      rw [subCount_eq_sum_count (isDual44_iff.mp hA).1 hsub]
      exact Finset.single_le_sum (f := fun T ↦ A.count T) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_powersetCard.mpr ⟨Subset.rfl, hc⟩)
    omega
  have hb00 := hT3 x₀ x₁ y₀ hx₀U hx₁U hy₀U hx₀₁ hx₀y₀ hx₁y₀
  have hb01 := hT3 x₀ x₁ z₀ hx₀U hx₁U hz₀U hx₀₁ hx₀z₀ hx₁z₀
  have hb10 := hT3 y₀ y₁ x₀ hy₀U hy₁U hx₀U hy₀₁ (Ne.symm hx₀y₀) (Ne.symm hx₀y₁)
  have hb11 := hT3 y₀ y₁ z₀ hy₀U hy₁U hz₀U hy₀₁ hy₀z₀ hy₁z₀
  have hb20 := hT3 z₀ z₁ x₀ hz₀U hz₁U hx₀U hz₀₁ (Ne.symm hx₀z₀) (Ne.symm hx₀z₁)
  have hb21 := hT3 z₀ z₁ y₀ hz₀U hz₁U hy₀U hz₀₁ (Ne.symm hy₀z₀) (Ne.symm hy₀z₁)
  rw [subCount_triple_of_card2 hB hx₀U hx₁U hy₀U hx₀₁ hx₀y₀ hx₁y₀, haP0y0] at hb00
  rw [subCount_triple_of_card2 hB hx₀U hx₁U hz₀U hx₀₁ hx₀z₀ hx₁z₀, haP0z0] at hb01
  rw [subCount_triple_of_card2 hB hy₀U hy₁U hx₀U hy₀₁ (Ne.symm hx₀y₀) (Ne.symm hx₀y₁), haP1x0]
    at hb10
  rw [subCount_triple_of_card2 hB hy₀U hy₁U hz₀U hy₀₁ hy₀z₀ hy₁z₀, haP1z0] at hb11
  rw [subCount_triple_of_card2 hB hz₀U hz₁U hx₀U hz₀₁ (Ne.symm hx₀z₀) (Ne.symm hx₀z₁), haP2x0]
    at hb20
  rw [subCount_triple_of_card2 hB hz₀U hz₁U hy₀U hz₀₁ (Ne.symm hy₀z₀) (Ne.symm hy₀z₁), haP2y0]
    at hb21
  rw [Finset.pair_comm y₀ x₀, Finset.pair_comm y₁ x₀] at hb10
  rw [Finset.pair_comm z₀ x₀, Finset.pair_comm z₁ x₀] at hb20
  rw [Finset.pair_comm z₀ y₀, Finset.pair_comm z₁ y₀] at hb21
  have hm_1 := hT3 x₀ y₁ z₁ hx₀U hy₁U hz₁U hx₀y₁ hx₀z₁ hy₁z₁
  have hm_2 := hT3 x₁ y₀ z₁ hx₁U hy₀U hz₁U hx₁y₀ hx₁z₁ hy₀z₁
  have hm_3 := hT3 x₁ y₁ z₀ hx₁U hy₁U hz₀U hx₁y₁ hx₁z₀ hy₁z₀
  have hm_4 := hT3 x₁ y₁ z₁ hx₁U hy₁U hz₁U hx₁y₁ hx₁z₁ hy₁z₁
  rw [subCount_triple_of_card2 hB hx₀U hy₁U hz₁U hx₀y₁ hx₀z₁ hy₁z₁] at hm_1
  rw [subCount_triple_of_card2 hB hx₁U hy₀U hz₁U hx₁y₀ hx₁z₁ hy₀z₁] at hm_2
  rw [subCount_triple_of_card2 hB hx₁U hy₁U hz₀U hx₁y₁ hx₁z₀ hy₁z₀] at hm_3
  rw [subCount_triple_of_card2 hB hx₁U hy₁U hz₁U hx₁y₁ hx₁z₁ hy₁z₁] at hm_4
  have hBc := sum_pairs_fin6 hB hnd hUeq
  have h2B : 2 * B.card ≤ 19 := by
    linarith only [hBc, hm0_sum, hb00, hb01, hb10, hb11, hb20, hb21, hm_1, hm_2, hm_3, hm_4]
  omega

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hbd⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac, had⟩

private lemma ne_four_of_mem_notMem {α : Type*} [DecidableEq α] {a b c d t u v w z : α}
    (ht1 : t = a ∨ t = b ∨ t = c ∨ t = d)
    (ht2 : t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ t ≠ z) :
    ({a, b, c, d} : Finset α) ≠ {u, v, w, z} := by
  intro h
  have hm : t ∈ ({a, b, c, d} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact ht1
  rw [h] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> tauto

private lemma set4_comm {α : Type*} [DecidableEq α] (a₀ a₁ b₀ b₁ : α) :
    ({a₀, a₁, b₀, b₁} : Finset α) = {b₀, b₁, a₀, a₁} := by
  have e1 : ({a₀, a₁, b₀, b₁} : Finset α) = {a₀, a₁} ∪ {b₀, b₁} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
  have e2 : ({b₀, b₁, a₀, a₁} : Finset α) = {b₀, b₁} ∪ {a₀, a₁} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
  rw [e1, e2, Finset.union_comm]

private lemma set6_eq_unions {α : Type*} [DecidableEq α] (x₀ x₁ y₀ y₁ z₀ z₁ : α) :
    ({x₀, x₁, y₀, y₁, z₀, z₁} : Finset α) = {x₀, x₁} ∪ {y₀, y₁} ∪ {z₀, z₁} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]

private lemma mem6 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    a ∈ ({a, b, c, d, e, f} : Finset α) ∧ b ∈ ({a, b, c, d, e, f} : Finset α) ∧
    c ∈ ({a, b, c, d, e, f} : Finset α) ∧ d ∈ ({a, b, c, d, e, f} : Finset α) ∧
    e ∈ ({a, b, c, d, e, f} : Finset α) ∧ f ∈ ({a, b, c, d, e, f} : Finset α) := by
  refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _))),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))⟩

private lemma dual44_card7_B_le_9 {α : Type*} [DecidableEq α] {U : Finset α}
    {A B : Multiset (Finset α)} (hU : U.card = 6) (hA : IsDual44 U A) (hAc : A.card = 14)
    (hB : ∀ E ∈ B, E ⊆ U ∧ E.card = 2)
    (hAB : ∀ T ⊆ U, T.card = 3 → subCount B T + subCount A T ≤ 3) :
    B.card ≤ 9 := by
  rcases dual44_card6_structure hU hA hAc with
    ⟨a₀, a₁, b₀, b₁, c₀, c₁, hnd, hUeq, hdeg, hq⟩
  rcases hUeq.symm ▸ mem6 a₀ a₁ b₀ b₁ c₀ c₁ with
    ⟨ha₀U, ha₁U, hb₀U, hb₁U, hc₀U, hc₁U⟩
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨ha₀₁, ha₀b₀, ha₀b₁, ha₀c₀, ha₀c₁⟩,
    ⟨ha₁b₀, ha₁b₁, ha₁c₀, ha₁c₁⟩, ⟨hb₀₁, hb₀c₀, hb₀c₁⟩, ⟨hb₁c₀, hb₁c₁⟩, hc₀₁⟩
  have hq2_of : ∀ {w x y z : α}, w ∈ U → x ∈ U → y ∈ U → z ∈ U →
      w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      (({w, x, y, z} : Finset α) = {b₀, b₁, c₀, c₁} ∨
        ({w, x, y, z} : Finset α) = {a₀, a₁, c₀, c₁} ∨
        ({w, x, y, z} : Finset α) = {a₀, a₁, b₀, b₁}) →
      A.count {w, x, y} + A.count {w, x, z} + A.count {w, y, z} + A.count {x, y, z} = 2 := by
    intro w x y z hw hx hy hz hwx hwy hwz hxy hxz hyz hor
    have hsub : {w, x, y, z} ⊆ U := Finset.insert_subset_iff.mpr ⟨hw,
      Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr
        ⟨hy, Finset.singleton_subset_iff.mpr hz⟩⟩⟩
    have hcard : ({w, x, y, z} : Finset α).card = 4 :=
      card_four_of_ne hwx hwy hwz hxy hxz hyz
    have hs := hq {w, x, y, z} hsub hcard
    simp only [hor, ↓reduceIte] at hs
    rw [← subCount_quad_of_card3 (isDual44_iff.mp hA).1 hw hx hy hz hwx hwy hwz hxy hxz hyz]
    exact hs
  have hu01_10 : A.count {a₀, a₁, b₀} + A.count {a₀, a₁, b₁} +
      A.count {b₀, b₁, a₀} + A.count {b₀, b₁, a₁} = 2 := by
    have := hq2_of ha₀U ha₁U hb₀U hb₁U ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ (Or.inr (Or.inr rfl))
    have he1 : ({a₀, b₀, b₁} : Finset α) = {b₀, b₁, a₀} := by
      rw [Finset.insert_comm a₀ b₀]; congr 1; exact Finset.pair_comm a₀ b₁
    have he2 : ({a₁, b₀, b₁} : Finset α) = {b₀, b₁, a₁} := by
      rw [Finset.insert_comm a₁ b₀]; congr 1; exact Finset.pair_comm a₁ b₁
    rw [he1, he2] at this; omega
  have hu02_20 : A.count {a₀, a₁, c₀} + A.count {a₀, a₁, c₁} +
      A.count {c₀, c₁, a₀} + A.count {c₀, c₁, a₁} = 2 := by
    have := hq2_of ha₀U ha₁U hc₀U hc₁U ha₀₁ ha₀c₀ ha₀c₁ ha₁c₀ ha₁c₁ hc₀₁ (Or.inr (Or.inl rfl))
    have he1 : ({a₀, c₀, c₁} : Finset α) = {c₀, c₁, a₀} := by
      rw [Finset.insert_comm a₀ c₀]; congr 1; exact Finset.pair_comm a₀ c₁
    have he2 : ({a₁, c₀, c₁} : Finset α) = {c₀, c₁, a₁} := by
      rw [Finset.insert_comm a₁ c₀]; congr 1; exact Finset.pair_comm a₁ c₁
    rw [he1, he2] at this; omega
  have hu12_21 : A.count {b₀, b₁, c₀} + A.count {b₀, b₁, c₁} +
      A.count {c₀, c₁, b₀} + A.count {c₀, c₁, b₁} = 2 := by
    have := hq2_of hb₀U hb₁U hc₀U hc₁U hb₀₁ hb₀c₀ hb₀c₁ hb₁c₀ hb₁c₁ hc₀₁ (Or.inl rfl)
    have he1 : ({b₀, c₀, c₁} : Finset α) = {c₀, c₁, b₀} := by
      rw [Finset.insert_comm b₀ c₀]; congr 1; exact Finset.pair_comm b₀ c₁
    have he2 : ({b₁, c₀, c₁} : Finset α) = {c₀, c₁, b₁} := by
      rw [Finset.insert_comm b₁ c₀]; congr 1; exact Finset.pair_comm b₁ c₁
    rw [he1, he2] at this; omega
  have hdecA := triple_decomp_fin6 (isDual44_iff.mp hA).1 hnd hUeq
  have hd_a₀ := hdeg a₀ ha₀U
  have hd_a₁ := hdeg a₁ ha₁U
  rw [hdecA.2.1] at hd_a₀
  rw [hdecA.2.2] at hd_a₁
  have hdecA1 := hdecA.1
  rw [hAc] at hdecA1
  clear hdecA
  have hu₀_sum : A.count {a₀, a₁, b₀} + A.count {a₀, a₁, b₁} +
      A.count {a₀, a₁, c₀} + A.count {a₀, a₁, c₁} = 2 := by
    linarith only [hdecA1, hd_a₀, hd_a₁, hu12_21]
  clear hdecA1 hd_a₀ hd_a₁
  have hnd_b : [b₀, b₁, c₀, c₁, a₀, a₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hb₀₁, hb₀c₀, hb₀c₁, Ne.symm ha₀b₀, Ne.symm ha₁b₀⟩,
      ⟨hb₁c₀, hb₁c₁, Ne.symm ha₀b₁, Ne.symm ha₁b₁⟩,
      ⟨hc₀₁, Ne.symm ha₀c₀, Ne.symm ha₁c₀⟩, ⟨Ne.symm ha₀c₁, Ne.symm ha₁c₁⟩, ha₀₁⟩
  have hU_b : U = {b₀, b₁, c₀, c₁, a₀, a₁} := by
    rw [hUeq, set6_eq_unions, set6_eq_unions, Finset.union_assoc, Finset.union_comm {a₀, a₁}]
  have hdecB := triple_decomp_fin6 (isDual44_iff.mp hA).1 hnd_b hU_b
  have hd_b₀ := hdeg b₀ hb₀U
  have hd_b₁ := hdeg b₁ hb₁U
  rw [hdecB.2.1] at hd_b₀
  rw [hdecB.2.2] at hd_b₁
  have hdecB1 := hdecB.1
  rw [hAc] at hdecB1
  clear hdecB
  have hu₁_sum : A.count {b₀, b₁, c₀} + A.count {b₀, b₁, c₁} +
      A.count {b₀, b₁, a₀} + A.count {b₀, b₁, a₁} = 2 := by
    linarith only [hdecB1, hd_b₀, hd_b₁, hu02_20]
  clear hdecB1 hd_b₀ hd_b₁
  have hnd_c : [c₀, c₁, a₀, a₁, b₀, b₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hc₀₁, Ne.symm ha₀c₀, Ne.symm ha₁c₀, Ne.symm hb₀c₀, Ne.symm hb₁c₀⟩,
      ⟨Ne.symm ha₀c₁, Ne.symm ha₁c₁, Ne.symm hb₀c₁, Ne.symm hb₁c₁⟩,
      ⟨ha₀₁, ha₀b₀, ha₀b₁⟩, ⟨ha₁b₀, ha₁b₁⟩, hb₀₁⟩
  have hU_c : U = {c₀, c₁, a₀, a₁, b₀, b₁} := by
    rw [hUeq, set6_eq_unions, set6_eq_unions, Finset.union_comm _ {c₀, c₁}, Finset.union_assoc]
  have hdecC := triple_decomp_fin6 (isDual44_iff.mp hA).1 hnd_c hU_c
  have hd_c₀ := hdeg c₀ hc₀U
  have hd_c₁ := hdeg c₁ hc₁U
  rw [hdecC.2.1] at hd_c₀
  rw [hdecC.2.2] at hd_c₁
  have hdecC1 := hdecC.1
  rw [hAc] at hdecC1
  clear hdecC
  have hu₂_sum : A.count {c₀, c₁, a₀} + A.count {c₀, c₁, a₁} +
      A.count {c₀, c₁, b₀} + A.count {c₀, c₁, b₁} = 2 := by
    linarith only [hdecC1, hd_c₀, hd_c₁, hu01_10]
  clear hdecC1 hd_c₀ hd_c₁
  have hnd_a1 : [a₁, a₀, b₀, b₁, c₀, c₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm ha₀₁, ha₁b₀, ha₁b₁, ha₁c₀, ha₁c₁⟩,
      ⟨ha₀b₀, ha₀b₁, ha₀c₀, ha₀c₁⟩, ⟨hb₀₁, hb₀c₀, hb₀c₁⟩, ⟨hb₁c₀, hb₁c₁⟩, hc₀₁⟩
  have hU_a1 : U = {a₁, a₀, b₀, b₁, c₀, c₁} := by
    rw [hUeq, set6_eq_unions, set6_eq_unions, Finset.pair_comm a₀ a₁]
  have hnd_b1 : [b₁, b₀, c₀, c₁, a₀, a₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hb₀₁, hb₁c₀, hb₁c₁, Ne.symm ha₀b₁, Ne.symm ha₁b₁⟩,
      ⟨hb₀c₀, hb₀c₁, Ne.symm ha₀b₀, Ne.symm ha₁b₀⟩,
      ⟨hc₀₁, Ne.symm ha₀c₀, Ne.symm ha₁c₀⟩, ⟨Ne.symm ha₀c₁, Ne.symm ha₁c₁⟩, ha₀₁⟩
  have hU_b1 : U = {b₁, b₀, c₀, c₁, a₀, a₁} := by
    rw [hU_b, set6_eq_unions, set6_eq_unions, Finset.pair_comm b₀ b₁]
  have hnd_c1 : [c₁, c₀, a₀, a₁, b₀, b₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hc₀₁, Ne.symm ha₀c₁, Ne.symm ha₁c₁, Ne.symm hb₀c₁, Ne.symm hb₁c₁⟩,
      ⟨Ne.symm ha₀c₀, Ne.symm ha₁c₀, Ne.symm hb₀c₀, Ne.symm hb₁c₀⟩,
      ⟨ha₀₁, ha₀b₀, ha₀b₁⟩, ⟨ha₁b₀, ha₁b₁⟩, hb₀₁⟩
  have hU_c1 : U = {c₁, c₀, a₀, a₁, b₀, b₁} := by
    rw [hU_c, set6_eq_unions, set6_eq_unions, Finset.pair_comm c₀ c₁]
  have hq_perm : ∀ {p₀ p₁ q₀ q₁ r₀ r₁ : α},
      ({p₀, p₁} = ({a₀, a₁} : Finset α) ∧ {q₀, q₁} = ({b₀, b₁} : Finset α) ∧
        {r₀, r₁} = ({c₀, c₁} : Finset α)) ∨
      ({p₀, p₁} = ({a₀, a₁} : Finset α) ∧ {q₀, q₁} = ({c₀, c₁} : Finset α) ∧
        {r₀, r₁} = ({b₀, b₁} : Finset α)) ∨
      ({p₀, p₁} = ({b₀, b₁} : Finset α) ∧ {q₀, q₁} = ({c₀, c₁} : Finset α) ∧
        {r₀, r₁} = ({a₀, a₁} : Finset α)) ∨
      ({p₀, p₁} = ({c₀, c₁} : Finset α) ∧ {q₀, q₁} = ({a₀, a₁} : Finset α) ∧
        {r₀, r₁} = ({b₀, b₁} : Finset α)) →
      ∀ Q ⊆ U, Q.card = 4 → Q ≠ {q₀, q₁, r₀, r₁} → Q ≠ {p₀, p₁, r₀, r₁} →
        Q ≠ {p₀, p₁, q₀, q₁} → subCount A Q = 3 := by
    intro p₀ p₁ q₀ q₁ r₀ r₁ hor Q hQU hQc h1 h2 h3
    have h4 : ∀ {s₀ s₁ t₀ t₁ : α}, ({p₀, p₁} = ({s₀, s₁} : Finset α) ∧
        {q₀, q₁} = ({t₀, t₁} : Finset α)) →
        ({p₀, p₁, q₀, q₁} : Finset α) = {s₀, s₁, t₀, t₁} := by
      intro s₀ s₁ t₀ t₁ ⟨hA', hB'⟩
      have hU' : ({p₀, p₁, q₀, q₁} : Finset α) = {p₀, p₁} ∪ {q₀, q₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hV' : ({s₀, s₁, t₀, t₁} : Finset α) = {s₀, s₁} ∪ {t₀, t₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      rw [hU', hV', hA', hB']
    have hu : ∀ {s₀ s₁ t₀ t₁ : α}, ({q₀, q₁} = ({s₀, s₁} : Finset α) ∧
        {r₀, r₁} = ({t₀, t₁} : Finset α)) →
        ({q₀, q₁, r₀, r₁} : Finset α) = {s₀, s₁, t₀, t₁} := by
      intro s₀ s₁ t₀ t₁ ⟨hA', hB'⟩
      have hU' : ({q₀, q₁, r₀, r₁} : Finset α) = {q₀, q₁} ∪ {r₀, r₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hV' : ({s₀, s₁, t₀, t₁} : Finset α) = {s₀, s₁} ∪ {t₀, t₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      rw [hU', hV', hA', hB']
    have hw : ∀ {s₀ s₁ t₀ t₁ : α}, ({p₀, p₁} = ({s₀, s₁} : Finset α) ∧
        {r₀, r₁} = ({t₀, t₁} : Finset α)) →
        ({p₀, p₁, r₀, r₁} : Finset α) = {s₀, s₁, t₀, t₁} := by
      intro s₀ s₁ t₀ t₁ ⟨hA', hB'⟩
      have hU' : ({p₀, p₁, r₀, r₁} : Finset α) = {p₀, p₁} ∪ {r₀, r₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hV' : ({s₀, s₁, t₀, t₁} : Finset α) = {s₀, s₁} ∪ {t₀, t₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      rw [hU', hV', hA', hB']
    have hs := hq Q hQU hQc
    rcases hor with ⟨hp, hq', hr⟩ | ⟨hp, hq', hr⟩ | ⟨hp, hq', hr⟩ | ⟨hp, hq', hr⟩
    · rw [hu ⟨hq', hr⟩] at h1; rw [hw ⟨hp, hr⟩] at h2; rw [h4 ⟨hp, hq'⟩] at h3
      simp only [h1, h2, h3, or_self, ↓reduceIte] at hs; exact hs
    · rw [hu ⟨hq', hr⟩] at h1; rw [h4 ⟨hp, hq'⟩] at h3; rw [hw ⟨hp, hr⟩] at h2
      rw [set4_comm c₀ c₁ b₀ b₁] at h1
      simp only [h1, h3, h2, or_self, ↓reduceIte] at hs; exact hs
    · rw [hu ⟨hq', hr⟩] at h1; rw [hw ⟨hp, hr⟩] at h2; rw [h4 ⟨hp, hq'⟩] at h3
      rw [set4_comm c₀ c₁ a₀ a₁] at h1; rw [set4_comm b₀ b₁ a₀ a₁] at h2
      simp only [h3, h1, h2, or_self, ↓reduceIte] at hs; exact hs
    · rw [hu ⟨hq', hr⟩] at h1; rw [hw ⟨hp, hr⟩] at h2; rw [h4 ⟨hp, hq'⟩] at h3
      rw [set4_comm c₀ c₁ b₀ b₁] at h2; rw [set4_comm c₀ c₁ a₀ a₁] at h3
      simp only [h2, h3, h1, or_self, ↓reduceIte] at hs; exact hs
  have hrel_a₀ := a_count_rel_fin6 hA hnd hUeq (hdeg a₀ ha₀U) hu₀_sum
    (hq_perm (Or.inl ⟨rfl, rfl, rfl⟩))
  have hrel_a₁ := a_count_rel_fin6 hA hnd_a1 hU_a1 (hdeg a₁ ha₁U)
    (by
      rw [Finset.insert_comm a₁ a₀ {b₀}, Finset.insert_comm a₁ a₀ {b₁},
        Finset.insert_comm a₁ a₀ {c₀}, Finset.insert_comm a₁ a₀ {c₁}]
      exact hu₀_sum)
    (hq_perm (Or.inl ⟨Finset.pair_comm _ _, rfl, rfl⟩))
  have hrel_b₀ := a_count_rel_fin6 hA hnd_b hU_b (hdeg b₀ hb₀U) hu₁_sum
    (hq_perm (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  have hrel_b₁ := a_count_rel_fin6 hA hnd_b1 hU_b1 (hdeg b₁ hb₁U)
    (by
      rw [Finset.insert_comm b₁ b₀ {c₀}, Finset.insert_comm b₁ b₀ {c₁},
        Finset.insert_comm b₁ b₀ {a₀}, Finset.insert_comm b₁ b₀ {a₁}]
      exact hu₁_sum)
    (hq_perm (Or.inr (Or.inr (Or.inl ⟨Finset.pair_comm _ _, rfl, rfl⟩))))
  have hrel_c₀ := a_count_rel_fin6 hA hnd_c hU_c (hdeg c₀ hc₀U) hu₂_sum
    (hq_perm (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
  have hrel_c₁ := a_count_rel_fin6 hA hnd_c1 hU_c1 (hdeg c₁ hc₁U)
    (by
      rw [Finset.insert_comm c₁ c₀ {a₀}, Finset.insert_comm c₁ c₀ {a₁},
        Finset.insert_comm c₁ c₀ {b₀}, Finset.insert_comm c₁ c₀ {b₁}]
      exact hu₂_sum)
    (hq_perm (Or.inr (Or.inr (Or.inr ⟨Finset.pair_comm _ _, rfl, rfl⟩))))
  rcases (show A.count {c₀, c₁, a₀} + A.count {c₀, c₁, a₁} = 2 ∨
      A.count {c₀, c₁, a₀} + A.count {c₀, c₁, a₁} = 0 ∨
      A.count {c₀, c₁, a₀} + A.count {c₀, c₁, a₁} = 1 by
        clear * - hu₂_sum; omega) with ht2 | ht0 | ht1
  · have hp2y0 : A.count {c₀, c₁, b₀} = 0 := by clear * - hu₂_sum ht2; omega
    have hp2y1 : A.count {c₀, c₁, b₁} = 0 := by clear * - hu₂_sum ht2; omega
    have hp0z0 : A.count {a₀, a₁, c₀} = 0 := by clear * - hu02_20 ht2; omega
    have hp0z1 : A.count {a₀, a₁, c₁} = 0 := by clear * - hu02_20 ht2; omega
    have hp0y_sum : A.count {a₀, a₁, b₀} + A.count {a₀, a₁, b₁} = 2 := by
      clear * - hu₀_sum hp0z0 hp0z1; omega
    have hp1x0 : A.count {b₀, b₁, a₀} = 0 := by clear * - hu01_10 hp0y_sum; omega
    have hp1x1 : A.count {b₀, b₁, a₁} = 0 := by clear * - hu01_10 hp0y_sum; omega
    have hp1z_sum : A.count {b₀, b₁, c₀} + A.count {b₀, b₁, c₁} = 2 := by
      clear * - hu₁_sum hp1x0 hp1x1; omega
    have hp2x0 : A.count {c₀, c₁, a₀} = 1 := by clear * - hrel_a₀ hp1x0 hp1z_sum; omega
    have hp2x1 : A.count {c₀, c₁, a₁} = 1 := by clear * - hrel_a₁ hp1x1 hp1z_sum; omega
    have hp0y0 : A.count {a₀, a₁, b₀} = 1 := by clear * - hrel_b₀ hp2y0 ht2; omega
    have hp0y1 : A.count {a₀, a₁, b₁} = 1 := by clear * - hrel_b₁ hp2y1 ht2; omega
    have hp1z0 : A.count {b₀, b₁, c₀} = 1 := by clear * - hrel_c₀ hp0z0 hp0y_sum; omega
    have hp1z1 : A.count {b₀, b₁, c₁} = 1 := by clear * - hrel_c₁ hp0z1 hp0y_sum; omega
    exact case_AB_B_le_9 hA hAc hB hAB hnd hUeq
      hp0y0 hp0y1 hp0z0 hp0z1 hp1x0 hp1x1 hp1z0 hp1z1 hp2x0 hp2x1 hp2y0 hp2y1
      (hq_perm (Or.inl ⟨rfl, rfl, rfl⟩))
  · have hnd_s : [a₀, a₁, c₀, c₁, b₀, b₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨ha₀₁, ha₀c₀, ha₀c₁, ha₀b₀, ha₀b₁⟩, ⟨ha₁c₀, ha₁c₁, ha₁b₀, ha₁b₁⟩,
        ⟨hc₀₁, Ne.symm hb₀c₀, Ne.symm hb₁c₀⟩, ⟨Ne.symm hb₀c₁, Ne.symm hb₁c₁⟩, hb₀₁⟩
    have hU_s : U = {a₀, a₁, c₀, c₁, b₀, b₁} := by
      rw [hUeq, set6_eq_unions, set6_eq_unions, Finset.union_assoc,
        Finset.union_comm {b₀, b₁}, ← Finset.union_assoc]
    have hp2x0 : A.count {c₀, c₁, a₀} = 0 := by clear * - ht0; omega
    have hp2x1 : A.count {c₀, c₁, a₁} = 0 := by clear * - ht0; omega
    have hp2y_sum : A.count {c₀, c₁, b₀} + A.count {c₀, c₁, b₁} = 2 := by
      clear * - hu₂_sum ht0; omega
    have hp1z0 : A.count {b₀, b₁, c₀} = 0 := by clear * - hu12_21 hp2y_sum; omega
    have hp1z1 : A.count {b₀, b₁, c₁} = 0 := by clear * - hu12_21 hp2y_sum; omega
    have hp1x_sum : A.count {b₀, b₁, a₀} + A.count {b₀, b₁, a₁} = 2 := by
      clear * - hu₁_sum hp1z0 hp1z1; omega
    have hp0y0 : A.count {a₀, a₁, b₀} = 0 := by clear * - hu01_10 hp1x_sum; omega
    have hp0y1 : A.count {a₀, a₁, b₁} = 0 := by clear * - hu01_10 hp1x_sum; omega
    have hp0z_sum : A.count {a₀, a₁, c₀} + A.count {a₀, a₁, c₁} = 2 := by
      clear * - hu₀_sum hp0y0 hp0y1; omega
    have hp1x0 : A.count {b₀, b₁, a₀} = 1 := by clear * - hrel_a₀ hp2x0 hp1z0 hp1z1; omega
    have hp1x1 : A.count {b₀, b₁, a₁} = 1 := by clear * - hrel_a₁ hp2x1 hp1z0 hp1z1; omega
    have hp2y0 : A.count {c₀, c₁, b₀} = 1 := by clear * - hrel_b₀ hp0y0 ht0; omega
    have hp2y1 : A.count {c₀, c₁, b₁} = 1 := by clear * - hrel_b₁ hp0y1 ht0; omega
    have hp0z0 : A.count {a₀, a₁, c₀} = 1 := by clear * - hrel_c₀ hp1z0 hp0y0 hp0y1; omega
    have hp0z1 : A.count {a₀, a₁, c₁} = 1 := by clear * - hrel_c₁ hp1z1 hp0y0 hp0y1; omega
    exact case_AB_B_le_9 hA hAc hB hAB hnd_s hU_s
      hp0z0 hp0z1 hp0y0 hp0y1 hp2x0 hp2x1 hp2y0 hp2y1 hp1x0 hp1x1 hp1z0 hp1z1
      (hq_perm (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · have hp2y_sum : A.count {c₀, c₁, b₀} + A.count {c₀, c₁, b₁} = 1 := by
      clear * - hu₂_sum ht1; omega
    have hp0z_sum : A.count {a₀, a₁, c₀} + A.count {a₀, a₁, c₁} = 1 := by
      clear * - hu02_20 ht1; omega
    have hp0y_sum : A.count {a₀, a₁, b₀} + A.count {a₀, a₁, b₁} = 1 := by
      clear * - hu₀_sum hp0z_sum; omega
    have hp1x_sum : A.count {b₀, b₁, a₀} + A.count {b₀, b₁, a₁} = 1 := by
      clear * - hu01_10 hp0y_sum; omega
    have hp1z_sum : A.count {b₀, b₁, c₀} + A.count {b₀, b₁, c₁} = 1 := by
      clear * - hu₁_sum hp1x_sum; omega
    have hpx : ∃ x₀ x₁, (x₀ = a₀ ∧ x₁ = a₁ ∨ x₀ = a₁ ∧ x₁ = a₀) ∧
        A.count {b₀, b₁, x₀} = 1 ∧ A.count {b₀, b₁, x₁} = 0 ∧
        A.count {c₀, c₁, x₀} = 1 ∧ A.count {c₀, c₁, x₁} = 0 := by
      by_cases h : A.count {b₀, b₁, a₀} = 1
      · exact ⟨a₀, a₁, Or.inl ⟨rfl, rfl⟩, h,
          by clear * - h hp1x_sum; omega,
          by clear * - h hp1z_sum hrel_a₀; omega,
          by clear * - h hp1x_sum hp1z_sum hrel_a₁; omega⟩
      · exact ⟨a₁, a₀, Or.inr ⟨rfl, rfl⟩,
          by clear * - h hp1x_sum; omega,
          by clear * - h hp1x_sum; omega,
          by clear * - h hp1x_sum hp1z_sum hrel_a₁; omega,
          by clear * - h hp1x_sum hp1z_sum hrel_a₀; omega⟩
    have hpy : ∃ y₀ y₁, (y₀ = b₀ ∧ y₁ = b₁ ∨ y₀ = b₁ ∧ y₁ = b₀) ∧
        A.count {c₀, c₁, y₀} = 1 ∧ A.count {c₀, c₁, y₁} = 0 ∧
        A.count {a₀, a₁, y₀} = 1 ∧ A.count {a₀, a₁, y₁} = 0 := by
      by_cases h : A.count {c₀, c₁, b₀} = 1
      · exact ⟨b₀, b₁, Or.inl ⟨rfl, rfl⟩, h,
          by clear * - h hp2y_sum; omega,
          by clear * - h ht1 hrel_b₀; omega,
          by clear * - h hp2y_sum ht1 hrel_b₁; omega⟩
      · exact ⟨b₁, b₀, Or.inr ⟨rfl, rfl⟩,
          by clear * - h hp2y_sum; omega,
          by clear * - h hp2y_sum; omega,
          by clear * - h hp2y_sum ht1 hrel_b₁; omega,
          by clear * - h hp2y_sum ht1 hrel_b₀; omega⟩
    have hpz : ∃ z₀ z₁, (z₀ = c₀ ∧ z₁ = c₁ ∨ z₀ = c₁ ∧ z₁ = c₀) ∧
        A.count {a₀, a₁, z₀} = 1 ∧ A.count {a₀, a₁, z₁} = 0 ∧
        A.count {b₀, b₁, z₀} = 1 ∧ A.count {b₀, b₁, z₁} = 0 := by
      by_cases h : A.count {a₀, a₁, c₀} = 1
      · exact ⟨c₀, c₁, Or.inl ⟨rfl, rfl⟩, h,
          by clear * - h hp0z_sum; omega,
          by clear * - h hp0y_sum hrel_c₀; omega,
          by clear * - h hp0z_sum hp0y_sum hrel_c₁; omega⟩
      · exact ⟨c₁, c₀, Or.inr ⟨rfl, rfl⟩,
          by clear * - h hp0z_sum; omega,
          by clear * - h hp0z_sum; omega,
          by clear * - h hp0z_sum hp0y_sum hrel_c₁; omega,
          by clear * - h hp0z_sum hp0y_sum hrel_c₀; omega⟩
    rcases hpx with ⟨x₀, x₁, hx_eq, ha1x0, ha1x1, ha2x0, ha2x1⟩
    rcases hpy with ⟨y₀, y₁, hy_eq, ha2y0, ha2y1, ha0y0, ha0y1⟩
    rcases hpz with ⟨z₀, z₁, hz_eq, ha0z0, ha0z1, ha1z0, ha1z1⟩
    have haP : ({x₀, x₁} : Finset α) = {a₀, a₁} ∧ ({y₀, y₁} : Finset α) = {b₀, b₁} ∧
        ({z₀, z₁} : Finset α) = {c₀, c₁} := by
      refine ⟨?_, ?_, ?_⟩
      · rcases hx_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      · rcases hy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      · rcases hz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
    have hnd_xyz : [x₀, x₁, y₀, y₁, z₀, z₁].Nodup := by
      have hxne : x₀ ≠ x₁ := by
        rcases hx_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ha₀₁
        · exact Ne.symm ha₀₁
      have hyne : y₀ ≠ y₁ := by
        rcases hy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb₀₁
        · exact Ne.symm hb₀₁
      have hzne : z₀ ≠ z₁ := by
        rcases hz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc₀₁
        · exact Ne.symm hc₀₁
      have hxU : ∀ t ∈ ({x₀, x₁} : Finset α), t ∈ ({a₀, a₁} : Finset α) := by
        rw [haP.1]; exact fun _ h ↦ h
      have hyU : ∀ t ∈ ({y₀, y₁} : Finset α), t ∈ ({b₀, b₁} : Finset α) := by
        rw [haP.2.1]; exact fun _ h ↦ h
      have hzU : ∀ t ∈ ({z₀, z₁} : Finset α), t ∈ ({c₀, c₁} : Finset α) := by
        rw [haP.2.2]; exact fun _ h ↦ h
      have hxy_nd : ∀ x ∈ ({x₀, x₁} : Finset α), ∀ y ∈ ({y₀, y₁} : Finset α), x ≠ y := by
        intro x hx y hy hxy
        have h1 := hxU x hx; have h2 := hyU y hy; subst hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · exact ha₀b₀ h2
        · exact ha₀b₁ h2
        · exact ha₁b₀ h2
        · exact ha₁b₁ h2
      have hxz_nd : ∀ x ∈ ({x₀, x₁} : Finset α), ∀ z ∈ ({z₀, z₁} : Finset α), x ≠ z := by
        intro x hx z hz hxz
        have h1 := hxU x hx; have h2 := hzU z hz; subst hxz
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · exact ha₀c₀ h2
        · exact ha₀c₁ h2
        · exact ha₁c₀ h2
        · exact ha₁c₁ h2
      have hyz_nd : ∀ y ∈ ({y₀, y₁} : Finset α), ∀ z ∈ ({z₀, z₁} : Finset α), y ≠ z := by
        intro y hy z hz hyz
        have h1 := hyU y hy; have h2 := hzU z hz; subst hyz
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · exact hb₀c₀ h2
        · exact hb₀c₁ h2
        · exact hb₁c₀ h2
        · exact hb₁c₁ h2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      have hm_x₀ : x₀ ∈ ({x₀, x₁} : Finset α) := Finset.mem_insert_self _ _
      have hm_x₁ : x₁ ∈ ({x₀, x₁} : Finset α) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm_y₀ : y₀ ∈ ({y₀, y₁} : Finset α) := Finset.mem_insert_self _ _
      have hm_y₁ : y₁ ∈ ({y₀, y₁} : Finset α) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm_z₀ : z₀ ∈ ({z₀, z₁} : Finset α) := Finset.mem_insert_self _ _
      have hm_z₁ : z₁ ∈ ({z₀, z₁} : Finset α) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact ⟨⟨hxne, hxy_nd x₀ hm_x₀ y₀ hm_y₀, hxy_nd x₀ hm_x₀ y₁ hm_y₁,
          hxz_nd x₀ hm_x₀ z₀ hm_z₀, hxz_nd x₀ hm_x₀ z₁ hm_z₁⟩,
        ⟨hxy_nd x₁ hm_x₁ y₀ hm_y₀, hxy_nd x₁ hm_x₁ y₁ hm_y₁,
          hxz_nd x₁ hm_x₁ z₀ hm_z₀, hxz_nd x₁ hm_x₁ z₁ hm_z₁⟩,
        ⟨hyne, hyz_nd y₀ hm_y₀ z₀ hm_z₀, hyz_nd y₀ hm_y₀ z₁ hm_z₁⟩,
        ⟨hyz_nd y₁ hm_y₁ z₀ hm_z₀, hyz_nd y₁ hm_y₁ z₁ hm_z₁⟩, hzne⟩
    have hU_xyz : U = {x₀, x₁, y₀, y₁, z₀, z₁} := by
      have hL : ({a₀, a₁, b₀, b₁, c₀, c₁} : Finset α) =
          ({a₀, a₁} : Finset α) ∪ {b₀, b₁} ∪ {c₀, c₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hR : ({x₀, x₁, y₀, y₁, z₀, z₁} : Finset α) =
          ({x₀, x₁} : Finset α) ∪ {y₀, y₁} ∪ {z₀, z₁} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      rw [hUeq, hL, hR, haP.1, haP.2.1, haP.2.2]
    have hq_xyz := hq_perm (Or.inl haP)
    have hnd_x := hnd_xyz
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd_x
    rcases hnd_x with ⟨⟨hx₀₁, hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩,
      ⟨hx₁y₀, hx₁y₁, hx₁z₀, hx₁z₁⟩, ⟨hy₀₁, hy₀z₀, hy₀z₁⟩, ⟨hy₁z₀, hy₁z₁⟩, hz₀₁⟩
    rcases hU_xyz.symm ▸ mem6 x₀ x₁ y₀ y₁ z₀ z₁ with
      ⟨hx₀U, hx₁U, hy₀U, hy₁U, hz₀U, hz₁U⟩
    have hrep : ∀ t : α, ({x₀, x₁, t} : Finset α) = {a₀, a₁, t} ∧
        ({y₀, y₁, t} : Finset α) = {b₀, b₁, t} ∧ ({z₀, z₁, t} : Finset α) = {c₀, c₁, t} := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · rcases hx_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.insert_comm _ _ _
      · rcases hy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.insert_comm _ _ _
      · rcases hz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.insert_comm _ _ _
    refine case_C_B_le_9 hA hB hAB hnd_xyz hU_xyz
      (by rw [(hrep y₀).1]; exact ha0y0) (by rw [(hrep z₀).1]; exact ha0z0)
      (by rw [(hrep y₁).1]; exact ha0y1) (by rw [(hrep z₁).1]; exact ha0z1)
      (by rw [(hrep x₀).2.1]; exact ha1x0) (by rw [(hrep z₀).2.1]; exact ha1z0)
      (by rw [(hrep x₁).2.1]; exact ha1x1) (by rw [(hrep z₁).2.1]; exact ha1z1)
      (by rw [(hrep x₀).2.2]; exact ha2x0) (by rw [(hrep y₀).2.2]; exact ha2y0)
      (by rw [(hrep x₁).2.2]; exact ha2x1) (by rw [(hrep y₁).2.2]; exact ha2y1)
      (hq_xyz _ (Finset.insert_subset_iff.mpr ⟨hx₀U, Finset.insert_subset_iff.mpr ⟨hy₀U,
        Finset.insert_subset_iff.mpr ⟨hz₀U, Finset.singleton_subset_iff.mpr hz₁U⟩⟩⟩)
        (card_four_of_ne hx₀y₀ hx₀z₀ hx₀z₁ hy₀z₀ hy₀z₁ hz₀₁)
        (ne_four_of_mem_notMem (Or.inl rfl) ⟨hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inl rfl))
          ⟨Ne.symm hx₀y₀, Ne.symm hx₁y₀, hy₀z₀, hy₀z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inr (Or.inl rfl)))
          ⟨Ne.symm hx₀z₀, Ne.symm hx₁z₀, Ne.symm hy₀z₀, Ne.symm hy₁z₀⟩))
      (hq_xyz _ (Finset.insert_subset_iff.mpr ⟨hx₀U, Finset.insert_subset_iff.mpr ⟨hy₀U,
        Finset.insert_subset_iff.mpr ⟨hy₁U, Finset.singleton_subset_iff.mpr hz₁U⟩⟩⟩)
        (card_four_of_ne hx₀y₀ hx₀y₁ hx₀z₁ hy₀₁ hy₀z₁ hy₁z₁)
        (ne_four_of_mem_notMem (Or.inl rfl) ⟨hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inl rfl))
          ⟨Ne.symm hx₀y₀, Ne.symm hx₁y₀, hy₀z₀, hy₀z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inr (Or.inr rfl)))
          ⟨Ne.symm hx₀z₁, Ne.symm hx₁z₁, Ne.symm hy₀z₁, Ne.symm hy₁z₁⟩))
      (hq_xyz _ (Finset.insert_subset_iff.mpr ⟨hx₀U, Finset.insert_subset_iff.mpr ⟨hx₁U,
        Finset.insert_subset_iff.mpr ⟨hy₁U, Finset.singleton_subset_iff.mpr hz₁U⟩⟩⟩)
        (card_four_of_ne hx₀₁ hx₀y₁ hx₀z₁ hx₁y₁ hx₁z₁ hy₁z₁)
        (ne_four_of_mem_notMem (Or.inl rfl) ⟨hx₀y₀, hx₀y₁, hx₀z₀, hx₀z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inr (Or.inl rfl)))
          ⟨Ne.symm hx₀y₁, Ne.symm hx₁y₁, hy₁z₀, hy₁z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inr (Or.inr rfl)))
          ⟨Ne.symm hx₀z₁, Ne.symm hx₁z₁, Ne.symm hy₀z₁, Ne.symm hy₁z₁⟩))
      (hq_xyz _ (Finset.insert_subset_iff.mpr ⟨hx₁U, Finset.insert_subset_iff.mpr ⟨hy₀U,
        Finset.insert_subset_iff.mpr ⟨hy₁U, Finset.singleton_subset_iff.mpr hz₁U⟩⟩⟩)
        (card_four_of_ne hx₁y₀ hx₁y₁ hx₁z₁ hy₀₁ hy₀z₁ hy₁z₁)
        (ne_four_of_mem_notMem (Or.inl rfl) ⟨hx₁y₀, hx₁y₁, hx₁z₀, hx₁z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inl rfl))
          ⟨Ne.symm hx₀y₀, Ne.symm hx₁y₀, hy₀z₀, hy₀z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inr (Or.inr rfl)))
          ⟨Ne.symm hx₀z₁, Ne.symm hx₁z₁, Ne.symm hy₀z₁, Ne.symm hy₁z₁⟩))
      (hq_xyz _ (Finset.insert_subset_iff.mpr ⟨hx₁U, Finset.insert_subset_iff.mpr ⟨hy₁U,
        Finset.insert_subset_iff.mpr ⟨hz₀U, Finset.singleton_subset_iff.mpr hz₁U⟩⟩⟩)
        (card_four_of_ne hx₁y₁ hx₁z₀ hx₁z₁ hy₁z₀ hy₁z₁ hz₀₁)
        (ne_four_of_mem_notMem (Or.inl rfl) ⟨hx₁y₀, hx₁y₁, hx₁z₀, hx₁z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inl rfl))
          ⟨Ne.symm hx₀y₁, Ne.symm hx₁y₁, hy₁z₀, hy₁z₁⟩)
        (ne_four_of_mem_notMem (Or.inr (Or.inr (Or.inl rfl)))
          ⟨Ne.symm hx₀z₀, Ne.symm hx₁z₀, Ne.symm hy₀z₀, Ne.symm hy₁z₀⟩))

private lemma dual44_le_23_of_card_eq_7 {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (hU : U.card = 7) (hD : IsDual44 U D) : D.card ≤ 23 := by
  by_contra hgt23
  have hDge : 24 ≤ D.card := by omega
  have hsum := dual44_delete_sum (by omega : 4 ≤ U.card) hD
  have hle14 : ∀ v ∈ U, (D.filter fun T ↦ v ∉ T).card ≤ 14 := fun v hv ↦
    dual44_le_14_of_card_eq_6 (by rw [Finset.card_erase_of_mem hv, hU]) (isDual44_erase hD v)
  have hex : ∃ v ∈ U, (D.filter fun T ↦ v ∉ T).card = 14 := by
    by_contra hno
    push Not at hno
    have hle13 : ∑ v ∈ U, (D.filter fun T ↦ v ∉ T).card ≤ ∑ _v ∈ U, 13 :=
      Finset.sum_le_sum fun v hv ↦ by have := hle14 v hv; have := hno v hv; omega
    simp only [Finset.sum_const, hU, smul_eq_mul] at hle13
    rw [hU] at hsum
    omega
  rcases hex with ⟨v, hvU, hv14⟩
  let A := D.filter fun T ↦ v ∉ T
  let B := (D.filter fun T ↦ v ∈ T).map fun T ↦ T.erase v
  have hABc : A.card + B.card = D.card := by
    have hsplit := congrArg Multiset.card (Multiset.filter_add_not (fun T ↦ v ∈ T) D)
    rw [Multiset.card_add] at hsplit
    have hBc : B.card = (D.filter fun T ↦ v ∈ T).card := Multiset.card_map _ _
    change (D.filter fun T ↦ v ∈ T).card + A.card = D.card at hsplit
    omega
  have hBle9 : B.card ≤ 9 := by
    refine dual44_card7_B_le_9 (by rw [Finset.card_erase_of_mem hvU, hU]) (isDual44_erase hD v)
      hv14 (fun E hE ↦ ?_) (fun S hSU hSc ↦ ?_)
    · rcases Multiset.mem_map.mp hE with ⟨T, hT, rfl⟩
      rcases Multiset.mem_filter.mp hT with ⟨hTD, hvT⟩
      exact ⟨Finset.erase_subset_erase v (isDual44_mem hD hTD).1,
        by rw [Finset.card_erase_of_mem hvT, (isDual44_mem hD hTD).2]⟩
    · have hvS : v ∉ S := fun hv ↦ (Finset.mem_erase.mp (hSU hv)).1 rfl
      have hQsub : insert v S ⊆ U := Finset.insert_subset_iff.mpr
        ⟨hvU, hSU.trans (Finset.erase_subset v U)⟩
      have hQc : (insert v S).card = 4 := by rw [Finset.card_insert_of_notMem hvS, hSc]
      have hDQ := isDual44_subCount hD hQsub hQc
      have hsplit : subCount D (insert v S) = subCount B S + subCount A S := by
        rw [subCount_def]
        have hf := congrArg Multiset.card
          (Multiset.filter_add_not (fun T ↦ v ∈ T) (D.filter fun T ↦ T ⊆ insert v S))
        rw [Multiset.card_add] at hf
        have h1 : ((D.filter fun T ↦ T ⊆ insert v S).filter fun T ↦ v ∈ T).card =
            subCount B S := by
          rw [subCount_def]; dsimp only [B]; rw [Multiset.filter_map]
          simp only [Multiset.card_map, Multiset.filter_filter]
          congr 1
          refine Multiset.filter_congr fun T _ ↦ ?_
          simp only [Function.comp_apply]
          constructor
          · rintro ⟨hvT, hTsub⟩
            refine ⟨fun x hx ↦ ?_, hvT⟩
            rcases Finset.mem_insert.mp (hTsub (Finset.erase_subset v T hx)) with rfl | hxS
            · exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
            · exact hxS
          · rintro ⟨hTeS, hvT⟩
            refine ⟨hvT, fun x hx ↦ ?_⟩
            by_cases hxv : x = v
            · subst hxv; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hTeS (Finset.mem_erase.mpr ⟨hxv, hx⟩))
        have h2 : ((D.filter fun T ↦ T ⊆ insert v S).filter fun T ↦ v ∉ T).card =
            subCount A S := by
          rw [subCount_def]; dsimp only [A]; rw [Multiset.filter_filter, Multiset.filter_filter]
          congr 1
          refine Multiset.filter_congr fun T _ ↦ ?_
          constructor
          · rintro ⟨hvT, hTsub⟩
            refine ⟨fun x hx ↦ ?_, hvT⟩
            rcases Finset.mem_insert.mp (hTsub hx) with rfl | hxS
            · exact False.elim (hvT hx)
            · exact hxS
          · rintro ⟨hTS, hvT⟩
            exact ⟨hvT, hTS.trans (Finset.subset_insert v S)⟩
        rw [h1, h2] at hf
        exact hf.symm
      dsimp only [A] at hsplit
      clear * - hDQ hsplit; omega
  have hAc : A.card = 14 := hv14
  clear * - hDge hABc hBle9 hAc; omega

private lemma dual44_le_36_of_card_eq_8 {α : Type*} [DecidableEq α] {U : Finset α}
    {D : Multiset (Finset α)} (hU : U.card = 8) (hD : IsDual44 U D) : D.card ≤ 36 := by
  have hsum := dual44_delete_sum (by omega : 4 ≤ U.card) hD
  have hle : ∑ v ∈ U, (D.filter fun T ↦ v ∉ T).card ≤ ∑ _v ∈ U, 23 :=
    Finset.sum_le_sum fun v hv ↦
      dual44_le_23_of_card_eq_7 (by rw [Finset.card_erase_of_mem hv, hU]) (isDual44_erase hD v)
  simp only [Finset.sum_const, hU, smul_eq_mul] at hle
  rw [hU] at hsum
  omega

/-- Exact upper bound `T_{4,4}(8) ≤ 36` (matching Gurobi's `T_{4,4}(8) = 36` in Table 1). -/
theorem packingNumber_4_4_8_le : packingNumber 4 4 8 ≤ 36 := by
  rw [packingNumber_le_iff]
  intro C hC
  rw [isPacking_iff] at hC
  let D := dualPacking C
  have hD : IsDual44 (Finset.univ : Finset (Fin 8)) D := by
    refine isDual44_iff.mpr ⟨fun T hT ↦ ⟨Finset.subset_univ T, ?_⟩, fun Q _ hQc ↦ ?_⟩
    · have hTc := card_mem_dualPacking hC.1 hT; omega
    · rw [subCount_dualPacking]
      refine hC.2 (Finset.univ \ Q) ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hQc]
  have hD36 := dual44_le_36_of_card_eq_8 (by simp : (Finset.univ : Finset (Fin 8)).card = 8) hD
  rwa [card_dualPacking] at hD36

end Papers.arxiv_2203_02283
