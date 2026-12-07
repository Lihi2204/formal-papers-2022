module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Wiedmer, "Right-angled Artin groups
   as finite-index subgroups of their outer automorphism groups", arXiv:2209.02033v2,
   https://arxiv.org/abs/2209.02033, DOI: https://doi.org/10.1112/blms.12975. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02033.RigidConstruction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Rigidity of Wiedmer's Graph Construction $\Gamma'(\Lambda)$

For any simple graph `Λ : SimpleGraph (Fin n)` with `3 ≤ n`, this module proves that Wiedmer's
rigid graph `gammaPrimeGraph Λ : SimpleGraph (GammaPrimeVertex n)` from `arXiv:2209.02033v2`
(Section 3) admits no non-trivial graph automorphisms (`subsingleton_aut_gammaPrimeGraph`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_02033

open SimpleGraph

private def nextFinAut {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private def prevFinAut {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private lemma prevFinAut_nextFinAut {n : ℕ} (i : Fin n) :
    prevFinAut (nextFinAut i) = i := by
  apply Fin.ext
  dsimp [prevFinAut, nextFinAut]
  have hi := i.2
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    rw [show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show i.1 + 1 = n by omega, Nat.mod_self]
    rw [show 0 + n - 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

private lemma nextFinAut_prevFinAut {n : ℕ} (i : Fin n) :
    nextFinAut (prevFinAut i) = i := by
  apply Fin.ext
  dsimp [prevFinAut, nextFinAut]
  have hi := i.2
  by_cases h : i.1 = 0
  · rw [h]
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [show 0 + n - 1 = n - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : (i.1 + n - 1) % n = i.1 - 1 := by
      rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

private noncomputable def neighborCount {n : ℕ} (Λ : SimpleGraph (Fin n))
    (x : GammaPrimeVertex n) : ℕ :=
  Nat.card ((gammaPrimeGraph Λ).neighborSet x)

private lemma neighborCount_map {n : ℕ} {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (x : GammaPrimeVertex n) :
    neighborCount Λ (φ x) = neighborCount Λ x :=
  (Nat.card_congr (φ.mapNeighborSet x)).symm

private lemma neighborCount_eq_card_filter {n : ℕ} (Λ : SimpleGraph (Fin n))
    (x : GammaPrimeVertex n) :
    neighborCount Λ x = by
      classical
      exact (Finset.univ.filter fun y ↦ (gammaPrimeGraph Λ).Adj x y).card := by
  classical
  rw [neighborCount, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype
    (Finset.univ.filter fun y ↦ (gammaPrimeGraph Λ).Adj x y)
    fun y ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

private lemma card_le_filter_of_subset {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] (s : Finset α) (hs : ∀ y ∈ s, p y) :
    s.card ≤ (Finset.univ.filter p).card :=
  Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hs y hy⟩

private def embV (n : ℕ) : Fin n ↪ GammaPrimeVertex n where
  toFun := GammaPrimeVertex.v
  inj' _ _ h := GammaPrimeVertex.v.inj h

private def embC (n : ℕ) : Fin n ↪ GammaPrimeVertex n where
  toFun := GammaPrimeVertex.c
  inj' _ _ h := GammaPrimeVertex.c.inj h

@[simp]
private lemma embV_apply {n : ℕ} (i : Fin n) : embV n i = .v i := rfl

@[simp]
private lemma embC_apply {n : ℕ} (j : Fin n) : embC n j = .c j := rfl

private lemma mem_map_embV {n : ℕ} (y : GammaPrimeVertex n) :
    y ∈ Finset.univ.map (embV n) ↔ ∃ i : Fin n, y = .v i := by
  simp [eq_comm]

private lemma mem_map_embC {n : ℕ} (y : GammaPrimeVertex n) :
    y ∈ Finset.univ.map (embC n) ↔ ∃ j : Fin n, y = .c j := by
  simp [eq_comm]

private lemma neighborCount_a {n : ℕ} (Λ : SimpleGraph (Fin n)) (k : Fin 3) :
    neighborCount Λ (.a k) = 3 := by
  classical
  fin_cases k
  · change neighborCount Λ (.a 0) = 3
    rw [neighborCount_eq_card_filter]
    have hfilter :
        (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.a 0) y) =
          {.a 1, .a 2, .b 0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases y with
      | a l => fin_cases l <;> simp
      | b l => fin_cases l <;> simp
      | v _ | c _ | d _ => simp
    rw [hfilter]
    simp
  · change neighborCount Λ (.a 1) = 3
    rw [neighborCount_eq_card_filter]
    have hfilter :
        (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.a 1) y) =
          {.a 0, .a 2, .b 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases y with
      | a l => fin_cases l <;> simp
      | b l => fin_cases l <;> simp
      | v _ | c _ | d _ => simp
    rw [hfilter]
    simp
  · change neighborCount Λ (.a 2) = 3
    rw [neighborCount_eq_card_filter]
    have hfilter :
        (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.a 2) y) =
          {.a 0, .a 1, .b 2} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases y with
      | a l => fin_cases l <;> simp
      | b l => fin_cases l <;> simp
      | v _ | c _ | d _ => simp
    rw [hfilter]
    simp

private lemma four_le_neighborCount_non_a {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {x : GammaPrimeVertex n} (hx : ∀ k : Fin 3, x ≠ .a k) :
    4 ≤ neighborCount Λ x := by
  classical
  rw [neighborCount_eq_card_filter]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  cases x with
  | a k => exact False.elim (hx k rfl)
  | b k =>
    let s : Finset (GammaPrimeVertex n) := {.a k, .v i0, .v i1, .v i2}
    have hcard : s.card = 4 := by simp [s, h01, h02, h12]
    rw [← hcard]
    refine card_le_filter_of_subset s fun y hy ↦ ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  | v i =>
    let s : Finset (GammaPrimeVertex n) := {.b 0, .b 1, .b 2, .c i}
    have hcard : s.card = 4 := by simp [s]
    rw [← hcard]
    refine card_le_filter_of_subset s fun y hy ↦ ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  | c j =>
    let s : Finset (GammaPrimeVertex n) := {.d 0, .d 1, .d 2, .v j}
    have hcard : s.card = 4 := by simp [s]
    rw [← hcard]
    refine card_le_filter_of_subset s fun y hy ↦ ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  | d k =>
    fin_cases k
    · let s : Finset (GammaPrimeVertex n) := {.b 0, .c i0, .c i1, .c i2}
      have hcard : s.card = 4 := by simp [s, h01, h02, h12]
      rw [← hcard]
      refine card_le_filter_of_subset s fun y hy ↦ ?_
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    · let s : Finset (GammaPrimeVertex n) := {.d 2, .c i0, .c i1, .c i2}
      have hcard : s.card = 4 := by simp [s, h01, h02, h12]
      rw [← hcard]
      refine card_le_filter_of_subset s fun y hy ↦ ?_
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    · let s : Finset (GammaPrimeVertex n) := {.b 2, .c i0, .c i1, .c i2}
      have hcard : s.card = 4 := by simp [s, h01, h02, h12]
      rw [← hcard]
      refine card_le_filter_of_subset s fun y hy ↦ ?_
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp

private lemma neighborCount_eq_three_iff {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (x : GammaPrimeVertex n) :
    neighborCount Λ x = 3 ↔ ∃ k : Fin 3, x = .a k := by
  constructor
  · intro h
    by_contra hna
    have h4 := four_le_neighborCount_non_a hn Λ (fun k hk ↦ hna ⟨k, hk⟩)
    omega
  · rintro ⟨k, rfl⟩
    exact neighborCount_a Λ k

private lemma neighborCount_b_zero {n : ℕ} (Λ : SimpleGraph (Fin n)) :
    neighborCount Λ (.b 0) = n + 2 := by
  classical
  rw [neighborCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.b 0) y) =
        insert (.a 0) (insert (.d 0) (Finset.univ.map (embV n))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_map_embV]
    cases y with
    | a l => simp [eq_comm]
    | b _ | c _ => simp
    | v i => simp
    | d l => fin_cases l <;> simp
  rw [hfilter, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma neighborCount_b_one {n : ℕ} (Λ : SimpleGraph (Fin n)) :
    neighborCount Λ (.b 1) = n + 1 := by
  classical
  rw [neighborCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.b 1) y) =
        insert (.a 1) (Finset.univ.map (embV n)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_map_embV]
    cases y with
    | a l => simp [eq_comm]
    | b _ | c _ | d _ => simp
    | v i => simp
  rw [hfilter, Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private lemma neighborCount_b_two {n : ℕ} (Λ : SimpleGraph (Fin n)) :
    neighborCount Λ (.b 2) = n + 2 := by
  classical
  rw [neighborCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.b 2) y) =
        insert (.a 2) (insert (.d 2) (Finset.univ.map (embV n))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_map_embV]
    cases y with
    | a l => simp [eq_comm]
    | b _ | c _ => simp
    | v i => simp
    | d l => fin_cases l <;> simp
  rw [hfilter, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma neighborCount_d_zero {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    neighborCount Λ (.d 0) = n + 2 := by
  classical
  rw [neighborCount_eq_card_filter]
  let i0 : Fin n := ⟨0, by omega⟩
  have hfilter :
      (Finset.univ.filter fun y : GammaPrimeVertex n ↦ (gammaPrimeGraph Λ).Adj (.d 0) y) =
        insert (.b 0) (insert (.v i0) (Finset.univ.map (embC n))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_map_embC]
    cases y with
    | a _ | d _ => simp
    | b l => fin_cases l <;> simp
    | v i => simp [i0, Fin.ext_iff]
    | c _ => simp
  rw [hfilter, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma n_add_three_le_neighborCount_d_two {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) :
    n + 3 ≤ neighborCount Λ (.d 2) := by
  classical
  rw [neighborCount_eq_card_filter]
  let i2 : Fin n := ⟨2, by omega⟩
  let s : Finset (GammaPrimeVertex n) :=
    insert (.b 2) (insert (.d 1) (insert (.v i2) (Finset.univ.map (embC n))))
  have hcard : s.card = n + 3 := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine card_le_filter_of_subset s fun y hy ↦ ?_
  simp only [s, Finset.mem_insert, mem_map_embC] at hy
  rcases hy with rfl | rfl | rfl | ⟨j, rfl⟩
  · simp
  · simp
  · simp [i2]
  · simp

private lemma map_is_a_iff {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (x : GammaPrimeVertex n) :
    (∃ k : Fin 3, φ x = .a k) ↔ ∃ k : Fin 3, x = .a k := by
  rw [← neighborCount_eq_three_iff hn Λ (φ x), neighborCount_map,
    neighborCount_eq_three_iff hn Λ x]

private lemma is_b_iff {n : ℕ} (Λ : SimpleGraph (Fin n)) (x : GammaPrimeVertex n) :
    (∃ k : Fin 3, x = .b k) ↔
      (∀ k : Fin 3, x ≠ .a k) ∧ ∃ k : Fin 3, (gammaPrimeGraph Λ).Adj x (.a k) := by
  cases x with
  | a k =>
    constructor
    · rintro ⟨l, hl⟩; cases hl
    · rintro ⟨hna, _⟩; exact False.elim (hna k rfl)
  | b k => simp
  | v _ | c _ | d _ => simp

private lemma map_is_b_iff {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (x : GammaPrimeVertex n) :
    (∃ k : Fin 3, φ x = .b k) ↔ ∃ k : Fin 3, x = .b k := by
  rw [is_b_iff Λ, is_b_iff Λ]
  have h1 : (∀ k : Fin 3, φ x ≠ .a k) ↔ ∀ k : Fin 3, x ≠ .a k := by
    rw [← not_exists, ← not_exists, map_is_a_iff hn φ x]
  refine and_congr h1 ⟨?_, ?_⟩
  · rintro ⟨k, hadj⟩
    have hak : ∃ l : Fin 3, φ.symm (.a k) = .a l :=
      (map_is_a_iff hn φ.symm (.a k)).mpr ⟨k, rfl⟩
    rcases hak with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hmap := (φ.symm.map_rel_iff).mpr hadj
    simpa [hl] using hmap
  · rintro ⟨k, hadj⟩
    have hak : ∃ l : Fin 3, φ (.a k) = .a l :=
      (map_is_a_iff hn φ (.a k)).mpr ⟨k, rfl⟩
    rcases hak with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hmap := φ.map_rel_iff.mpr hadj
    rwa [hl] at hmap

private lemma map_b_one {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.b 1) = .b 1 := by
  obtain ⟨k, hk⟩ := (map_is_b_iff hn φ (.b 1)).mpr ⟨1, rfl⟩
  have hdeg := neighborCount_map φ (.b 1)
  rw [hk, neighborCount_b_one] at hdeg
  fin_cases k
  · change neighborCount Λ (.b 0) = n + 1 at hdeg
    rw [neighborCount_b_zero] at hdeg
    omega
  · exact hk
  · change neighborCount Λ (.b 2) = n + 1 at hdeg
    rw [neighborCount_b_two] at hdeg
    omega

private lemma map_a_one {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.a 1) = .a 1 := by
  obtain ⟨k, hk⟩ := (map_is_a_iff hn φ (.a 1)).mpr ⟨1, rfl⟩
  have hadj : (gammaPrimeGraph Λ).Adj (φ (.a 1)) (φ (.b 1)) :=
    φ.map_rel_iff.mpr (by simp)
  rw [hk, map_b_one hn φ, gammaPrimeGraph_adj_a_b] at hadj
  rw [hk, hadj]

private lemma is_v_iff {n : ℕ} (Λ : SimpleGraph (Fin n)) (x : GammaPrimeVertex n) :
    (∃ i : Fin n, x = .v i) ↔
      x ≠ .a 1 ∧ (gammaPrimeGraph Λ).Adj x (.b 1) := by
  cases x with
  | a k => simp [GammaPrimeVertex.a.injEq]
  | b _ | c _ | d _ => simp
  | v i => simp

private lemma map_is_v_iff {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (x : GammaPrimeVertex n) :
    (∃ i : Fin n, φ x = .v i) ↔ ∃ i : Fin n, x = .v i := by
  rw [is_v_iff Λ, is_v_iff Λ]
  have ha1 : φ x ≠ .a 1 ↔ x ≠ .a 1 := by
    constructor
    · intro h hx; exact h (hx ▸ map_a_one hn φ)
    · intro h hφ
      exact h (φ.toEquiv.injective (hφ.trans (map_a_one hn φ).symm))
  have hb1 : (gammaPrimeGraph Λ).Adj (φ x) (.b 1) ↔ (gammaPrimeGraph Λ).Adj x (.b 1) := by
    have h := φ.map_rel_iff (a := x) (b := .b 1)
    rwa [map_b_one hn φ] at h
  exact and_congr ha1 hb1

private lemma map_b_zero_or_two {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) {k : Fin 3} (hk : k = 0 ∨ k = 2) :
    φ (.b k) = .b 0 ∨ φ (.b k) = .b 2 := by
  obtain ⟨l, hl⟩ := (map_is_b_iff hn φ (.b k)).mpr ⟨k, rfl⟩
  fin_cases l
  · exact Or.inl hl
  · exfalso
    have h1 := map_b_one hn φ
    have heq : GammaPrimeVertex.b k = .b 1 := φ.toEquiv.injective (hl.trans h1.symm)
    rcases hk with rfl | rfl <;> simp at heq
  · exact Or.inr hl

private lemma is_d_zero_or_two_iff {n : ℕ} (Λ : SimpleGraph (Fin n)) (x : GammaPrimeVertex n) :
    (x = .d 0 ∨ x = .d 2) ↔
      (∀ k : Fin 3, x ≠ .a k) ∧ (∀ i : Fin n, x ≠ .v i) ∧
        ((gammaPrimeGraph Λ).Adj x (.b 0) ∨ (gammaPrimeGraph Λ).Adj x (.b 2)) := by
  cases x with
  | a k =>
    constructor
    · rintro (h | h) <;> cases h
    · rintro ⟨hna, _⟩; exact False.elim (hna k rfl)
  | b _ | c _ => simp
  | v i =>
    constructor
    · rintro (h | h) <;> cases h
    · rintro ⟨_, hnv, _⟩; exact False.elim (hnv i rfl)
  | d k =>
    fin_cases k <;> simp

private lemma map_d_zero_and_two {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.d 0) = .d 0 ∧ φ (.d 2) = .d 2 := by
  have hpres : ∀ k : Fin 3, (k = 0 ∨ k = 2) → φ (.d k) = .d 0 ∨ φ (.d k) = .d 2 := by
    intro k hk
    rw [is_d_zero_or_two_iff Λ]
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have ⟨m, hm⟩ := (map_is_a_iff hn φ (.d k)).mp ⟨l, hl⟩
      simp at hm
    · intro i hi
      have ⟨m, hm⟩ := (map_is_v_iff hn φ (.d k)).mp ⟨i, hi⟩
      simp at hm
    · have hadj : (gammaPrimeGraph Λ).Adj (.d k) (.b k) := by
        rcases hk with rfl | rfl <;> simp
      have hmap := φ.map_rel_iff.mpr hadj
      rcases map_b_zero_or_two hn φ hk with hb | hb <;> rw [hb] at hmap
      · exact Or.inl hmap
      · exact Or.inr hmap
  have hd0 : φ (.d 0) = .d 0 := by
    rcases hpres 0 (Or.inl rfl) with h | h
    · exact h
    · exfalso
      have hdeg := neighborCount_map φ (.d 0)
      rw [h, neighborCount_d_zero hn Λ] at hdeg
      have hge := n_add_three_le_neighborCount_d_two hn Λ
      omega
  have hd2 : φ (.d 2) = .d 2 := by
    rcases hpres 2 (Or.inr rfl) with h | h
    · exfalso
      have heq : (GammaPrimeVertex.d 2 : GammaPrimeVertex n) = .d 0 :=
        φ.toEquiv.injective (h.trans hd0.symm)
      simp at heq
    · exact h
  exact ⟨hd0, hd2⟩

private lemma map_b_all {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (k : Fin 3) :
    φ (.b k) = .b k := by
  have ⟨hd0, hd2⟩ := map_d_zero_and_two hn φ
  fin_cases k
  · rcases map_b_zero_or_two hn φ (Or.inl rfl) with h | h
    · exact h
    · exfalso
      have hadj : (gammaPrimeGraph Λ).Adj (φ (.b 0)) (φ (.d 0)) :=
        φ.map_rel_iff.mpr (by simp)
      rw [h, hd0] at hadj
      simp at hadj
  · exact map_b_one hn φ
  · rcases map_b_zero_or_two hn φ (Or.inr rfl) with h | h
    · exfalso
      have hadj : (gammaPrimeGraph Λ).Adj (φ (.b 2)) (φ (.d 2)) :=
        φ.map_rel_iff.mpr (by simp)
      rw [h, hd2] at hadj
      simp at hadj
    · exact h

private lemma map_a_all {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (k : Fin 3) :
    φ (.a k) = .a k := by
  obtain ⟨l, hl⟩ := (map_is_a_iff hn φ (.a k)).mpr ⟨k, rfl⟩
  have hadj : (gammaPrimeGraph Λ).Adj (φ (.a k)) (φ (.b k)) :=
    φ.map_rel_iff.mpr (by simp)
  rw [hl, map_b_all hn φ k, gammaPrimeGraph_adj_a_b] at hadj
  rw [hl, hadj]

private lemma map_d_one {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.d 1) = .d 1 := by
  have ⟨hd0, hd2⟩ := map_d_zero_and_two hn φ
  cases h : φ (.d 1) with
  | a l =>
    have heq := φ.toEquiv.injective (h.trans (map_a_all hn φ l).symm)
    simp at heq
  | b l =>
    have heq := φ.toEquiv.injective (h.trans (map_b_all hn φ l).symm)
    simp at heq
  | v i =>
    have ⟨m, hm⟩ := (map_is_v_iff hn φ (.d 1)).mp ⟨i, h⟩
    simp at hm
  | c j =>
    exfalso
    have hadj : (gammaPrimeGraph Λ).Adj (.c j) (.d 0) := by simp
    rw [← h, ← hd0, φ.map_rel_iff] at hadj
    simp at hadj
  | d l =>
    fin_cases l
    · exfalso
      have heq := φ.toEquiv.injective (h.trans hd0.symm)
      simp at heq
    · rfl
    · exfalso
      have heq := φ.toEquiv.injective (h.trans hd2.symm)
      simp at heq

private lemma map_d_all {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (k : Fin 3) :
    φ (.d k) = .d k := by
  fin_cases k
  · exact (map_d_zero_and_two hn φ).1
  · exact map_d_one hn φ
  · exact (map_d_zero_and_two hn φ).2

private lemma map_is_c {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) (j : Fin n) :
    ∃ r : Fin n, φ (.c j) = .c r := by
  cases h : φ (.c j) with
  | a l =>
    exfalso
    have heq := φ.toEquiv.injective (h.trans (map_a_all hn φ l).symm)
    simp at heq
  | b l =>
    exfalso
    have heq := φ.toEquiv.injective (h.trans (map_b_all hn φ l).symm)
    simp at heq
  | v i =>
    exfalso
    have ⟨m, hm⟩ := (map_is_v_iff hn φ (.c j)).mp ⟨i, h⟩
    simp at hm
  | c r => exact ⟨r, rfl⟩
  | d l =>
    exfalso
    have heq := φ.toEquiv.injective (h.trans (map_d_all hn φ l).symm)
    simp at heq

private lemma map_v_zero {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.v ⟨0, by omega⟩) = .v ⟨0, by omega⟩ := by
  obtain ⟨r, hr⟩ := (map_is_v_iff hn φ (.v ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, rfl⟩
  have hadj : (gammaPrimeGraph Λ).Adj (φ (.v ⟨0, by omega⟩)) (φ (.d 0)) :=
    φ.map_rel_iff.mpr (by simp)
  rw [hr, map_d_all hn φ 0, gammaPrimeGraph_adj_v_d] at hadj
  have hr0 : r.1 = 0 := by
    rcases hadj with ⟨_, h0⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · exact h0
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) hk)
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) hk)
  rw [hr]
  exact congrArg GammaPrimeVertex.v (Fin.ext hr0)

private lemma map_v_one {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.v ⟨1, by omega⟩) = .v ⟨1, by omega⟩ := by
  obtain ⟨r, hr⟩ := (map_is_v_iff hn φ (.v ⟨1, by omega⟩)).mpr ⟨⟨1, by omega⟩, rfl⟩
  have hadj : (gammaPrimeGraph Λ).Adj (φ (.v ⟨1, by omega⟩)) (φ (.d 1)) :=
    φ.map_rel_iff.mpr (by simp)
  rw [hr, map_d_all hn φ 1, gammaPrimeGraph_adj_v_d] at hadj
  have hr1 : r.1 = 1 := by
    rcases hadj with ⟨hk, _⟩ | ⟨_, h1⟩ | ⟨hk, _⟩
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) hk)
    · exact h1
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) hk)
  rw [hr]
  exact congrArg GammaPrimeVertex.v (Fin.ext hr1)

private lemma map_c_zero {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    φ (.c ⟨0, by omega⟩) = .c ⟨0, by omega⟩ := by
  obtain ⟨r, hr⟩ := map_is_c hn φ ⟨0, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hadj0 : (gammaPrimeGraph Λ).Adj (φ (.c i0)) (φ (.v i0)) :=
    φ.map_rel_iff.mpr (by simp [i0])
  have hadj1 : (gammaPrimeGraph Λ).Adj (φ (.c i0)) (φ (.v i1)) := by
    refine φ.map_rel_iff.mpr ?_
    rw [gammaPrimeGraph_adj_c_v]
    right
    simp [i0, i1, Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [hr, map_v_zero hn φ, gammaPrimeGraph_adj_c_v] at hadj0
  rw [hr, map_v_one hn φ, gammaPrimeGraph_adj_c_v] at hadj1
  have hr_lt := r.2
  have hr0 : r.1 = 0 := by
    rcases hadj0 with h0 | h0
    · exact (congrArg Fin.val h0).symm
    · have h0' : (r.1 + 1) % n = 0 := h0.symm
      have hr_eq : r.1 = n - 1 := by
        by_cases hlt : r.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at h0'; omega
        · omega
      rcases hadj1 with h1 | h1
      · have hv1 : 1 = r.1 := congrArg Fin.val h1
        omega
      · have h1' : (r.1 + 1) % n = 1 := h1.symm
        omega
  rw [hr]
  exact congrArg GammaPrimeVertex.c (Fin.ext hr0)

private lemma c_adj_v_iff {n : ℕ} (Λ : SimpleGraph (Fin n)) (j i : Fin n) :
    (gammaPrimeGraph Λ).Adj (.v i) (.c j) ↔ j = i ∨ j = prevFinAut i := by
  rw [gammaPrimeGraph_adj_v_c]
  refine or_congr eq_comm ?_
  constructor
  · intro h
    have hi : i = nextFinAut j := Fin.ext h
    rw [hi, prevFinAut_nextFinAut]
  · rintro rfl
    exact congrArg Fin.val (nextFinAut_prevFinAut i).symm

private lemma v_adj_c_iff {n : ℕ} (Λ : SimpleGraph (Fin n)) (j i : Fin n) :
    (gammaPrimeGraph Λ).Adj (.c j) (.v i) ↔ i = j ∨ i = nextFinAut j := by
  rw [gammaPrimeGraph_adj_c_v]
  exact or_congr Iff.rfl ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩

private lemma map_v_and_c_step {n : ℕ} (hn : 3 ≤ n) {Λ : SimpleGraph (Fin n)}
    (φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :
    ∀ m : ℕ, (hm : m < n) →
      φ (.v ⟨m, hm⟩) = .v ⟨m, hm⟩ ∧ φ (.c ⟨m, hm⟩) = .c ⟨m, hm⟩
  | 0, _ => ⟨map_v_zero hn φ, map_c_zero hn φ⟩
  | m + 1, hm => by
    have ⟨ih_v, ih_c⟩ := map_v_and_c_step hn φ m (by omega)
    let im : Fin n := ⟨m, by omega⟩
    let im1 : Fin n := ⟨m + 1, hm⟩
    have hne_im : im1 ≠ im := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [im, im1] at hv
      omega
    have hnext : nextFinAut im = im1 := by
      apply Fin.ext
      dsimp [nextFinAut, im, im1]
      exact Nat.mod_eq_of_lt hm
    have hprev : prevFinAut im1 = im := by
      rw [← hnext, prevFinAut_nextFinAut]
    have hv_fix : φ (.v im1) = .v im1 := by
      obtain ⟨r, hr⟩ := (map_is_v_iff hn φ (.v im1)).mpr ⟨im1, rfl⟩
      have hadj : (gammaPrimeGraph Λ).Adj (φ (.c im)) (φ (.v im1)) := by
        refine φ.map_rel_iff.mpr ?_
        rw [v_adj_c_iff, hnext]
        exact Or.inr rfl
      rw [ih_c, hr, v_adj_c_iff, hnext] at hadj
      rcases hadj with rfl | rfl
      · exfalso
        have heq := φ.toEquiv.injective (hr.trans ih_v.symm)
        exact hne_im (GammaPrimeVertex.v.inj heq)
      · exact hr
    have hc_fix : φ (.c im1) = .c im1 := by
      obtain ⟨r, hr⟩ := map_is_c hn φ im1
      have hadj : (gammaPrimeGraph Λ).Adj (φ (.v im1)) (φ (.c im1)) :=
        φ.map_rel_iff.mpr (by simp)
      rw [hv_fix, hr, c_adj_v_iff, hprev] at hadj
      rcases hadj with rfl | rfl
      · exact hr
      · exfalso
        have heq := φ.toEquiv.injective (hr.trans ih_c.symm)
        exact hne_im (GammaPrimeVertex.c.inj heq)
    exact ⟨hv_fix, hc_fix⟩

/-- For `3 ≤ n` and any simple graph `Λ : SimpleGraph (Fin n)`, Wiedmer's rigid graph
`gammaPrimeGraph Λ` has no non-trivial graph automorphisms (`Aut(Γ'(Λ)) = {1}`). -/
theorem subsingleton_aut_gammaPrimeGraph {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    Subsingleton (gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) := by
  have hid : ∀ φ : gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ, φ = SimpleGraph.Iso.refl := by
    intro φ
    ext x
    cases x with
    | a k => exact map_a_all hn φ k
    | b k => exact map_b_all hn φ k
    | v i => exact (map_v_and_c_step hn φ i.1 i.2).1
    | c j => exact (map_v_and_c_step hn φ j.1 j.2).2
    | d k => exact map_d_all hn φ k
  exact ⟨fun φ ψ ↦ (hid φ).trans (hid ψ).symm⟩

end Papers.arxiv_2209_02033
