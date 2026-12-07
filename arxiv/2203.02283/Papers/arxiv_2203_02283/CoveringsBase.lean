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

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2203_02283.Defs

import Mathlib.Data.Nat.Bitwise

/-!
# Packing Duplication, Orbit Coverings, and Bitmask Checker (`arXiv:2203.02283`)

This module formalizes the general covering machinery from Section 2.1 of Jeremy Tan, *An attack
on Zarankiewicz's problem through SAT solving* (`arXiv:2203.02283`), under standard Lean axioms:

1. The duplication remark for perfect `T_{a,2}(m)` packings (`isPacking_add`,
   `two_mul_packingNumber_two_le_three`, and `perfect_packing_double`).
2. The orbit-generated covering framework (`orbitCovering`) and its permutation invariance
   (`coverCount_orbitCovering_map`).
3. A verified executable bitmask-and-anchor kernel checker (`checkPackingThree`, `checkPackingFour`,
   `packingNumber_three_ge_of_check`, and `packingNumber_four_ge_of_check`).
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. Duplication of Packings -/

/-- Adding an `(a, b₁)`-packing and an `(a, b₂)`-packing produces an `(a, b₁ + b₂ - 1)`-packing. -/
theorem isPacking_add {a b₁ b₂ m : ℕ} {C₁ C₂ : Multiset (Finset (Fin m))}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hC₁ : IsPacking a b₁ m C₁) (hC₂ : IsPacking a b₂ m C₂) :
    IsPacking a (b₁ + b₂ - 1) m (C₁ + C₂) := by
  rw [isPacking_iff] at hC₁ hC₂ ⊢
  refine ⟨fun E hE ↦ ?_, fun S hS ↦ ?_⟩
  · rcases Multiset.mem_add.mp hE with h | h
    · exact hC₁.1 E h
    · exact hC₂.1 E h
  · rw [coverCount_def, Multiset.filter_add, Multiset.card_add]
    have h1 := hC₁.2 S hS
    have h2 := hC₂.2 S hS
    rw [coverCount_def] at h1 h2
    omega

/-- Duplicating an optimal `(a, 2)`-packing yields `2 * T_{a,2}(m) ≤ T_{a,3}(m)`. -/
theorem two_mul_packingNumber_two_le_three (a m : ℕ) :
    2 * packingNumber a 2 m ≤ packingNumber a 3 m := by
  rcases exists_optimal_packing a 2 m with ⟨C, hC, hcard⟩
  have hadd : IsPacking a 3 m (C + C) := by
    simpa using isPacking_add (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hC hC
  have hle := card_le_packingNumber_of_isPacking hadd
  rw [Multiset.card_add, hcard] at hle
  omega

/-- If a perfect `(a, 2)`-packing exists, duplicating it yields a perfect `(a, 3)`-packing. -/
theorem perfect_packing_double {a m : ℕ}
    (hperf : (a + 1) * packingNumber a 2 m = m.choose a) :
    (a + 1) * packingNumber a 3 m = 2 * m.choose a := by
  have hle : (a + 1) * packingNumber a 3 m ≤ 2 * m.choose a := by
    simpa using mul_packingNumber_le a 3 m
  have hge : 2 * m.choose a ≤ (a + 1) * packingNumber a 3 m := by
    have h2 := two_mul_packingNumber_two_le_three a m
    calc
      2 * m.choose a = 2 * ((a + 1) * packingNumber a 2 m) := by rw [hperf]
      _ = (a + 1) * (2 * packingNumber a 2 m) := by ring
      _ ≤ (a + 1) * packingNumber a 3 m := Nat.mul_le_mul_left (a + 1) h2
  omega

/-! ### 2. Orbit-Generated Coverings and Symmetry Invariance -/

/-- The multiset of subsets obtained by generating the orbit of each base subset in `bases`
individually under the permutations in `G`, summing the resulting orbits with multiplicity. -/
def orbitCovering {m : ℕ} (G : List (Equiv.Perm (Fin m))) (bases : List (Finset (Fin m))) :
    Multiset (Finset (Fin m)) :=
  (bases.map fun B ↦ (G.map fun g ↦ B.map g.toEmbedding).toFinset.val).sum

lemma orbitCovering_def {m : ℕ} (G : List (Equiv.Perm (Fin m))) (bases : List (Finset (Fin m))) :
    orbitCovering G bases =
      (bases.map fun B ↦ (G.map fun g ↦ B.map g.toEmbedding).toFinset.val).sum := by
  unfold orbitCovering
  rfl

private lemma coverCount_add {m : ℕ} (C₁ C₂ : Multiset (Finset (Fin m))) (S : Finset (Fin m)) :
    coverCount (C₁ + C₂) S = coverCount C₁ S + coverCount C₂ S := by
  simp [coverCount_def]

private lemma orbit_finset_map_eq {m : ℕ} (G : List (Equiv.Perm (Fin m)))
    (g : Equiv.Perm (Fin m)) (hG : ∀ h ∈ G, g * h ∈ G) (B : Finset (Fin m)) :
    ((G.map fun h ↦ B.map h.toEmbedding).toFinset).map
        (Finset.mapEmbedding g.toEmbedding).toEmbedding =
      (G.map fun h ↦ B.map h.toEmbedding).toFinset := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro E hE
  rw [Finset.mem_map] at hE
  rcases hE with ⟨F, hF, rfl⟩
  rw [List.mem_toFinset, List.mem_map] at hF ⊢
  rcases hF with ⟨h, hhG, rfl⟩
  refine ⟨g * h, hG h hhG, ?_⟩
  change B.map (g * h).toEmbedding = (B.map h.toEmbedding).map g.toEmbedding
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨h y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

private lemma coverCount_finset_map_eq {m : ℕ} (s : Finset (Finset (Fin m)))
    (g : Equiv.Perm (Fin m))
    (hs : s.map (Finset.mapEmbedding g.toEmbedding).toEmbedding = s) (S : Finset (Fin m)) :
    coverCount s.val (S.map g.toEmbedding) = coverCount s.val S := by
  rw [coverCount_def, coverCount_def]
  have hcard : ∀ (t : Finset (Finset (Fin m))) (T : Finset (Fin m)),
      (t.val.filter fun E ↦ T ⊆ E).card = (t.filter fun E ↦ T ⊆ E).card := fun t T ↦ by
    rw [← Finset.card_val, Finset.filter_val]
  rw [hcard, hcard]
  conv_lhs => rw [← hs]
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext F
  simp [Finset.mapEmbedding_apply]

/-- If `G` is closed under left multiplication by `g`, then `g` preserves `coverCount` for
`orbitCovering G bases`. -/
theorem coverCount_orbitCovering_map {m : ℕ} (G : List (Equiv.Perm (Fin m)))
    (bases : List (Finset (Fin m))) (g : Equiv.Perm (Fin m))
    (hG : ∀ h ∈ G, g * h ∈ G) (S : Finset (Fin m)) :
    coverCount (orbitCovering G bases) (S.map g.toEmbedding) =
      coverCount (orbitCovering G bases) S := by
  rw [orbitCovering_def]
  induction bases with
  | nil => simp [coverCount_def]
  | cons B bs ih =>
    simp only [List.map_cons, List.sum_cons, coverCount_add]
    rw [coverCount_finset_map_eq _ g (orbit_finset_map_eq G g hG B) S, ih]

/-! ### 3. Verified Bitmask-and-Anchor Packing Checker -/

/-- Decode the lowest `m` bits of `u : ℕ` into a subset of `Fin m`. -/
def maskToFinset (m : ℕ) (u : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ u.testBit i.1

lemma maskToFinset_def (m u : ℕ) :
    maskToFinset m u = Finset.univ.filter fun i : Fin m ↦ u.testBit i.1 := by
  unfold maskToFinset
  rfl

@[simp]
lemma mem_maskToFinset {m u : ℕ} {i : Fin m} :
    i ∈ maskToFinset m u ↔ u.testBit i.1 = true := by
  simp [maskToFinset_def]

/-- Encode a list of bit positions as a natural-number bitmask. -/
@[expose] def mkMask (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x ↦ acc ||| (1 <<< x)) 0

/-- Remove duplicate natural numbers from a list. -/
@[expose] def dedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => if xs.contains x then dedupNat xs else x :: dedupNat xs

private lemma mem_dedupNat {l : List ℕ} {a : ℕ} : a ∈ dedupNat l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split_ifs with h
    · rw [ih, List.mem_cons]
      have hx : x ∈ xs := List.contains_iff_mem.mp h
      exact ⟨Or.inr, fun h' ↦ h'.elim (fun e ↦ e ▸ hx) id⟩
    · simp [ih]

private lemma nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup := by
  induction l with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split_ifs with h
    · exact ih
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      rw [mem_dedupNat]
      exact fun hx ↦ h (List.contains_iff_mem.mpr hx)

private lemma maskToFinset_inj_of_lt {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m)
    (h : maskToFinset m u = maskToFinset m v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have hmem := Finset.ext_iff.mp h ⟨i, hi⟩
    simp only [mem_maskToFinset] at hmem
    cases hu' : u.testBit i <;> cases hv' : v.testBit i <;> simp_all
  · have h1 : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Loop helper transporting the lowest `k` bits of `u` along `g : Equiv.Perm (Fin m)`. -/
@[expose] def applyMaskLoop (m : ℕ) (g : Equiv.Perm (Fin m)) (u : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    if hk : k < m then
      let acc' := if u.testBit k then acc ||| (1 <<< (g ⟨k, hk⟩).1) else acc
      applyMaskLoop m g u k acc'
    else
      applyMaskLoop m g u k acc

/-- Apply a permutation `g : Equiv.Perm (Fin m)` to an `m`-bit mask `u`. -/
@[expose] def applyMask {m : ℕ} (g : Equiv.Perm (Fin m)) (u : ℕ) : ℕ :=
  applyMaskLoop m g u m 0

private lemma testBit_one_shiftLeft (r j : ℕ) :
    (1 <<< r).testBit j = decide (j = r) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : j ≥ r
  · simp only [h, decide_true, Bool.true_and]
    have : (1 : ℕ).testBit (j - r) = decide (j - r = 0) := by
      cases hsub : j - r with
      | zero => rfl
      | succ d =>
        have hlt : 1 < 2 ^ (d + 1) :=
          lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow hlt]
    rw [this]
    by_cases heq : j = r
    · simp [heq]
    · simp [heq]; omega
  · simp only [h, decide_false, Bool.false_and]
    have : j ≠ r := by omega
    simp [this]

private lemma applyMaskLoop_testBit {m : ℕ} (g : Equiv.Perm (Fin m)) (u : ℕ) :
    ∀ k ≤ m, ∀ acc j,
      (applyMaskLoop m g u k acc).testBit j = true ↔
        acc.testBit j = true ∨ ∃ i : Fin m, i.1 < k ∧ u.testBit i.1 = true ∧ (g i).1 = j
  | 0, _, acc, j => by simp [applyMaskLoop]
  | k + 1, hk, acc, j => by
    have hkm : k < m := by omega
    simp only [applyMaskLoop, hkm, ↓reduceDIte]
    rw [applyMaskLoop_testBit g u k (by omega)]
    split_ifs with hbit
    · rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq]
      constructor
      · rintro ((hacc | hgj) | ⟨i, hik, hi, hgi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨⟨k, hkm⟩, Nat.lt_succ_self k, hbit, hgj.symm⟩
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hi, hgi⟩
      · rintro (hacc | ⟨i, hik, hi, hgi⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
          · exact Or.inr ⟨i, hlt, hi, hgi⟩
          · have : i = ⟨k, hkm⟩ := Fin.ext heq; subst this
            exact Or.inl (Or.inr hgi.symm)
    · constructor
      · rintro (hacc | ⟨i, hik, hi, hgi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hi, hgi⟩
      · rintro (hacc | ⟨i, hik, hi, hgi⟩)
        · exact Or.inl hacc
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
          · exact Or.inr ⟨i, hlt, hi, hgi⟩
          · rw [heq] at hi; exact absurd hi (by simp [hbit])

private lemma applyMaskLoop_lt {m : ℕ} (g : Equiv.Perm (Fin m)) (u : ℕ) :
    ∀ k ≤ m, ∀ acc, acc < 2 ^ m → applyMaskLoop m g u k acc < 2 ^ m
  | 0, _, acc, hacc => hacc
  | k + 1, hk, acc, hacc => by
    have hkm : k < m := by omega
    simp only [applyMaskLoop, hkm, ↓reduceDIte]
    apply applyMaskLoop_lt g u k (by omega)
    split_ifs
    · have hsh : 1 <<< (g ⟨k, hkm⟩).1 < 2 ^ m := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) (g ⟨k, hkm⟩).2
      exact Nat.or_lt_two_pow hacc hsh
    · exact hacc

private lemma maskToFinset_applyMask {m : ℕ} (g : Equiv.Perm (Fin m)) (u : ℕ) :
    maskToFinset m (applyMask g u) = (maskToFinset m u).map g.toEmbedding := by
  ext j
  simp only [mem_maskToFinset, Finset.mem_map, Equiv.coe_toEmbedding]
  rw [applyMask, applyMaskLoop_testBit g u m le_rfl 0 j.1]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  exact ⟨fun ⟨i, _, hi, hgi⟩ ↦ ⟨i, hi, Fin.ext hgi⟩, fun ⟨i, hi, hgi⟩ ↦ ⟨i, i.2, hi, hgi ▸ rfl⟩⟩

/-- Deduplicated orbit bitmask lists generated from `baseMasks` under `G`. -/
@[expose] def orbitLists {m : ℕ} (G : List (Equiv.Perm (Fin m))) (baseMasks : List ℕ) :
    List (List ℕ) :=
  baseMasks.map fun u ↦ dedupNat (G.map fun g ↦ applyMask g u)

private lemma ofList_dedupNat_map_maskToFinset {m : ℕ} (G : List (Equiv.Perm (Fin m))) (u : ℕ) :
    Multiset.ofList ((dedupNat (G.map fun g ↦ applyMask g u)).map (maskToFinset m)) =
      (G.map fun g ↦ (maskToFinset m u).map g.toEmbedding).toFinset.val := by
  set L := G.map fun g ↦ applyMask g u
  have hlt : ∀ v ∈ dedupNat L, v < 2 ^ m := by
    intro v hv
    rcases List.mem_map.mp (mem_dedupNat.mp hv) with ⟨g, _, rfl⟩
    exact applyMaskLoop_lt g u m le_rfl 0 (Nat.two_pow_pos m)
  have hnodup : ((dedupNat L).map (maskToFinset m)).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab ↦ maskToFinset_inj_of_lt (hlt a ha) (hlt b hb) hab)
      (nodup_dedupNat L)
  have hset : ((dedupNat L).map (maskToFinset m)).toFinset =
      (G.map fun g ↦ (maskToFinset m u).map g.toEmbedding).toFinset := by
    ext E
    simp only [List.mem_toFinset, List.mem_map, mem_dedupNat, L]
    exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨g, hg, h ▸ (maskToFinset_applyMask g u).symm⟩,
      fun ⟨g, hg, h⟩ ↦ ⟨applyMask g u, ⟨g, hg, rfl⟩, h ▸ maskToFinset_applyMask g u⟩⟩
  rw [← hset, List.toFinset_val, List.Nodup.dedup hnodup]

lemma orbitCovering_eq_sum_orbitLists {m : ℕ} (G : List (Equiv.Perm (Fin m)))
    (baseMasks : List ℕ) :
    orbitCovering G (baseMasks.map (maskToFinset m)) =
      ((orbitLists G baseMasks).map fun orb ↦ Multiset.ofList (orb.map (maskToFinset m))).sum := by
  rw [orbitCovering_def]
  induction baseMasks with
  | nil => simp [orbitLists]
  | cons u us ih =>
    simp only [orbitLists, List.map_cons, List.sum_cons] at ih ⊢
    rw [ofList_dedupNat_map_maskToFinset G u, ih]

/-- Count the number of set bits of `u` strictly below `k`. -/
@[expose] def popcountUpTo (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => popcountUpTo u k + if u.testBit k then 1 else 0

private lemma popcountUpTo_eq_sum (u : ℕ) :
    ∀ k, popcountUpTo u k = ∑ i ∈ Finset.range k, if u.testBit i then 1 else 0
  | 0 => by simp [popcountUpTo]
  | k + 1 => by rw [popcountUpTo, popcountUpTo_eq_sum u k, Finset.sum_range_succ]

lemma card_maskToFinset (m u : ℕ) : (maskToFinset m u).card = popcountUpTo u m := by
  rw [maskToFinset_def, Finset.card_filter, popcountUpTo_eq_sum]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if u.testBit i then 1 else 0) m

lemma card_mem_orbitCovering {m a : ℕ} {G : List (Equiv.Perm (Fin m))}
    {baseMasks : List ℕ}
    (hbase : baseMasks.all (fun u ↦ popcountUpTo u m == a + 1) = true) :
    ∀ E ∈ orbitCovering G (baseMasks.map (maskToFinset m)), E.card = a + 1 := by
  rw [List.all_eq_true] at hbase
  rw [orbitCovering_def]
  intro E hE
  induction baseMasks with
  | nil => simp at hE
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hE
    rcases hE with h | h
    · have h' : E ∈ (G.map fun g ↦ (maskToFinset m u).map g.toEmbedding).toFinset := h
      rw [List.mem_toFinset, List.mem_map] at h'
      rcases h' with ⟨g, _, rfl⟩
      rw [Finset.card_map, card_maskToFinset]
      exact beq_iff_eq.mp (hbase u List.mem_cons_self)
    · exact ih (fun v hv ↦ hbase v (List.mem_cons_of_mem u hv)) h

private lemma coverCount_ofList_masks {m : ℕ} (masks : List ℕ) (S : Finset (Fin m)) :
    coverCount (Multiset.ofList (masks.map (maskToFinset m))) S =
      masks.countP fun u ↦ decide (S ⊆ maskToFinset m u) := by
  rw [coverCount_def]
  induction masks with
  | nil => simp
  | cons u us ih =>
    have hcons : Multiset.ofList ((u :: us).map (maskToFinset m)) =
        maskToFinset m u ::ₘ Multiset.ofList (us.map (maskToFinset m)) := rfl
    rw [hcons, Multiset.filter_cons, List.countP_cons]
    by_cases h : S ⊆ maskToFinset m u
    · simp only [h, decide_true, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, ih,
        Nat.add_comm]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, ih, Nat.add_zero]

lemma coverCount_sum_orbitLists {m : ℕ} (orbs : List (List ℕ)) (S : Finset (Fin m)) :
    coverCount ((orbs.map fun orb ↦ Multiset.ofList (orb.map (maskToFinset m))).sum) S =
      (orbs.map fun orb ↦ orb.countP fun u ↦ decide (S ⊆ maskToFinset m u)).sum := by
  induction orbs with
  | nil => simp [coverCount_def]
  | cons orb orbs ih =>
    simp only [List.map_cons, List.sum_cons, coverCount_add, coverCount_ofList_masks, ih]

private lemma countP_filter_eq {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter p).countP q = l.countP fun x ↦ p x && q x := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [List.countP_cons, hp, ih]

lemma card_orbitCovering_eq {m : ℕ} (G : List (Equiv.Perm (Fin m))) (baseMasks : List ℕ) :
    (orbitCovering G (baseMasks.map (maskToFinset m))).card =
      ((orbitLists G baseMasks).map List.length).sum := by
  rw [orbitCovering_eq_sum_orbitLists]
  induction orbitLists G baseMasks with
  | nil => simp
  | cons orb orbs ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.card_add, Multiset.coe_card, List.length_map,
      ih]

/-- Count how many bitmasks across `orbs` have bit `i` set. -/
@[expose] def countBitOrbs (orbs : List (List ℕ)) (i : ℕ) : ℕ :=
  (orbs.map fun orb ↦ orb.countP fun u ↦ u.testBit i).sum

lemma countBitOrbs_def (orbs : List (List ℕ)) (i : ℕ) :
    countBitOrbs orbs i = (orbs.map fun orb ↦ orb.countP fun u ↦ u.testBit i).sum := rfl

/-- Check that every bit `i < n` with `i ≠ r` occurs in at most `b - 1` masks of `orbs`. -/
@[expose] def checkOneBit (r : ℕ) (orbs : List (List ℕ)) (b : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    checkOneBit r orbs b i &&
    if i == r then true
    else decide (countBitOrbs orbs i ≤ b - 1)

/-- Check all pairs `(i, j)` with `i < j < n` and `i, j ≠ r` in anchor-`r`-filtered orbits. -/
@[expose] def checkPairsFrom (b r : ℕ) (orbsR : List (List ℕ)) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    checkPairsFrom b r orbsR j &&
    if j == r then true
    else checkOneBit r (orbsR.map fun orb ↦ orb.filter fun u ↦ u.testBit j) b j

/-- Check all triples `(i, j, k)` with `i < j < k < n` and `i, j, k ≠ r` in `orbsR`. -/
@[expose] def checkTriplesFrom (b r : ℕ) (orbsR : List (List ℕ)) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    checkTriplesFrom b r orbsR k &&
    if k == r then true
    else checkPairsFrom b r (orbsR.map fun orb ↦ orb.filter fun u ↦ u.testBit k) k

lemma checkOneBit_sound {r b : ℕ} {orbs : List (List ℕ)} :
    ∀ n, checkOneBit r orbs b n = true →
      ∀ i < n, i ≠ r → countBitOrbs orbs i ≤ b - 1
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi, hir => by
    simp only [checkOneBit, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact checkOneBit_sound n h.1 i hlt hir
    · have hne : (i == r) = false := beq_false_of_ne hir
      simpa [hne] using h.2

private lemma checkPairsFrom_sound {b r : ℕ} {orbsR : List (List ℕ)} :
    ∀ n, checkPairsFrom b r orbsR n = true →
      ∀ j < n, j ≠ r → ∀ i < j, i ≠ r →
        countBitOrbs (orbsR.map fun orb ↦ orb.filter fun u ↦ u.testBit j) i ≤ b - 1
  | 0, _, _, hj, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj, hjr, i, hij, hir => by
    simp only [checkPairsFrom, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact checkPairsFrom_sound n h.1 j hlt hjr i hij hir
    · have hne : (j == r) = false := beq_false_of_ne hjr
      exact checkOneBit_sound j (by simpa [hne] using h.2) i hij hir

private lemma checkTriplesFrom_sound {b r : ℕ} {orbsR : List (List ℕ)} :
    ∀ n, checkTriplesFrom b r orbsR n = true →
      ∀ k < n, k ≠ r → ∀ j < k, j ≠ r → ∀ i < j, i ≠ r →
        countBitOrbs ((orbsR.map fun orb ↦ orb.filter fun u ↦ u.testBit k).map
          fun orb ↦ orb.filter fun u ↦ u.testBit j) i ≤ b - 1
  | 0, _, _, hk, _, _, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk, hkr, j, hjk, hjr, i, hij, hir => by
    simp only [checkTriplesFrom, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact checkTriplesFrom_sound n h.1 k hlt hkr j hjk hjr i hij hir
    · have hne : (k == r) = false := beq_false_of_ne hkr
      exact checkPairsFrom_sound k (by simpa [hne] using h.2) j hjk hjr i hij hir

/-- Executable bitmask checker verifying a `(3, b)`-packing of size `expected` over `anchors`. -/
@[expose] def checkPackingThree (m b expected : ℕ) (baseMasks anchors : List ℕ)
    (orbs : List (List ℕ)) : Bool :=
  ((orbs.map List.length).sum == expected) &&
  baseMasks.all (fun u ↦ popcountUpTo u m == 4) &&
  anchors.all fun r ↦
    checkPairsFrom b r (orbs.map fun orb ↦ orb.filter fun u ↦ u.testBit r) m

/-- Executable bitmask checker verifying a `(4, b)`-packing of size `expected` over `anchors`. -/
@[expose] def checkPackingFour (m b expected : ℕ) (baseMasks anchors : List ℕ)
    (orbs : List (List ℕ)) : Bool :=
  ((orbs.map List.length).sum == expected) &&
  baseMasks.all (fun u ↦ popcountUpTo u m == 5) &&
  anchors.all fun r ↦
    checkTriplesFrom b r (orbs.map fun orb ↦ orb.filter fun u ↦ u.testBit r) m

private lemma anchors_cov_of_bool {m : ℕ} (G : List (Equiv.Perm (Fin m))) (anchors : List ℕ)
    (h : (List.finRange m).all (fun x ↦ G.any fun g ↦ anchors.contains (g x).1) = true) :
    ∀ x : Fin m, ∃ g ∈ G, (g x).1 ∈ anchors := by
  intro x
  rw [List.all_eq_true] at h
  rcases List.any_eq_true.mp (h x (List.mem_finRange x)) with ⟨g, hg, hmem⟩
  exact ⟨g, hg, List.contains_iff_mem.mp hmem⟩

private lemma exists_triple_ordered {m : ℕ} {T : Finset (Fin m)} (hT : T.card = 3) :
    ∃ i j k : Fin m, i.1 < j.1 ∧ j.1 < k.1 ∧ T = {i, j, k} := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let i := T.min' hTne
  have hiT : i ∈ T := Finset.min'_mem T hTne
  have h1 : (T.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiT, hT]
  rcases Finset.card_eq_two.mp h1 with ⟨y, z, hyz, hyz_eq⟩
  have hiy : i < y := lt_of_le_of_ne (Finset.min'_le T y (Finset.mem_of_mem_erase
    (by rw [hyz_eq]; simp))) (Ne.symm (Finset.mem_erase.mp (by rw [hyz_eq]; simp)).1)
  have hiz : i < z := lt_of_le_of_ne (Finset.min'_le T z (Finset.mem_of_mem_erase
    (by rw [hyz_eq]; simp))) (Ne.symm (Finset.mem_erase.mp (by rw [hyz_eq]; simp)).1)
  rcases lt_or_gt_of_ne hyz with hlt | hgt
  · exact ⟨i, y, z, hiy, hlt, by rw [← hyz_eq, Finset.insert_erase hiT]⟩
  · exact ⟨i, z, y, hiz, hgt, by rw [Finset.pair_comm, ← hyz_eq, Finset.insert_erase hiT]⟩

/-- Soundness of `checkPackingThree`: a passing check implies `expected ≤ T_{3,b}(m)`. -/
theorem packingNumber_three_ge_of_check {m b expected : ℕ}
    (G : List (Equiv.Perm (Fin m))) (baseMasks anchors : List ℕ)
    (hclosed : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (hcov : (List.finRange m).all (fun x ↦ G.any fun g ↦ anchors.contains (g x).1) = true)
    (hchk : checkPackingThree m b expected baseMasks anchors (orbitLists G baseMasks) = true) :
    expected ≤ packingNumber 3 b m := by
  set orbs := orbitLists G baseMasks
  simp only [checkPackingThree, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hcard⟩, hanch⟩
  rw [List.all_eq_true] at hanch
  have hpack : IsPacking 3 b m (orbitCovering G (baseMasks.map (maskToFinset m))) := by
    rw [isPacking_iff]
    refine ⟨card_mem_orbitCovering (by simpa [List.all_eq_true] using hcard), fun S hS ↦ ?_⟩
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hxS⟩
    rcases anchors_cov_of_bool G anchors hcov x with ⟨g, hgG, hgx⟩
    rw [← coverCount_orbitCovering_map G (baseMasks.map (maskToFinset m)) g (hclosed g hgG) S]
    set S' := S.map g.toEmbedding
    set r : Fin m := g x
    have hrS' : r ∈ S' := Finset.mem_map.mpr ⟨x, hxS, rfl⟩
    have herase : (S'.erase r).card = 2 := by rw [Finset.card_erase_of_mem hrS']; simp [S', hS]
    rcases Finset.card_eq_two.mp herase with ⟨y, z, hyz, hyz_eq⟩
    have hpair : ∃ i j : Fin m, i.1 < j.1 ∧ i ≠ r ∧ j ≠ r ∧ S'.erase r = {i, j} := by
      have hyr : y ≠ r := (Finset.mem_erase.mp (by rw [hyz_eq]; simp)).1
      have hzr : z ≠ r := (Finset.mem_erase.mp (by rw [hyz_eq]; simp)).1
      rcases lt_or_gt_of_ne hyz with hlt | hgt
      · exact ⟨y, z, hlt, hyr, hzr, hyz_eq⟩
      · exact ⟨z, y, hgt, hzr, hyr, by rw [hyz_eq, Finset.pair_comm]⟩
    rcases hpair with ⟨i, j, hij, hir, hjr, hT⟩
    have hS'eq : S' = insert r {i, j} := by rw [← hT, Finset.insert_erase hrS']
    have hsub : ∀ u : ℕ, decide (S' ⊆ maskToFinset m u) =
        (u.testBit r.1 && (u.testBit j.1 && u.testBit i.1)) := by
      intro u; rw [hS'eq]
      cases hr : u.testBit r.1 <;> cases hi : u.testBit i.1 <;> cases hj : u.testBit j.1 <;>
        simp [Finset.insert_subset_iff, hr, hi, hj]
    rw [orbitCovering_eq_sum_orbitLists, coverCount_sum_orbitLists]
    have hcnt : (orbs.map fun orb ↦ orb.countP fun u ↦ decide (S' ⊆ maskToFinset m u)).sum =
        countBitOrbs ((orbs.map fun orb ↦ orb.filter fun u ↦ u.testBit r.1).map
          fun orb ↦ orb.filter fun u ↦ u.testBit j.1) i.1 := by
      simp only [countBitOrbs, List.map_map]
      congr 1
      refine List.map_congr_left fun orb _ ↦ ?_
      simp only [Function.comp_apply, countP_filter_eq]
      exact List.countP_congr fun u _ ↦ by rw [hsub u]
    rw [hcnt]
    exact checkPairsFrom_sound m (hanch r.1 hgx) j.1 j.2 (Fin.val_ne_of_ne hjr)
      i.1 hij (Fin.val_ne_of_ne hir)
  have hcard' : (orbitCovering G (baseMasks.map (maskToFinset m))).card = expected := by
    rw [card_orbitCovering_eq]; exact hlen
  rw [← hcard']; exact card_le_packingNumber_of_isPacking hpack

/-- Soundness of `checkPackingFour`: a passing check implies `expected ≤ T_{4,b}(m)`. -/
theorem packingNumber_four_ge_of_check {m b expected : ℕ}
    (G : List (Equiv.Perm (Fin m))) (baseMasks anchors : List ℕ)
    (hclosed : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (hcov : (List.finRange m).all (fun x ↦ G.any fun g ↦ anchors.contains (g x).1) = true)
    (hchk : checkPackingFour m b expected baseMasks anchors (orbitLists G baseMasks) = true) :
    expected ≤ packingNumber 4 b m := by
  set orbs := orbitLists G baseMasks
  simp only [checkPackingFour, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hcard⟩, hanch⟩
  rw [List.all_eq_true] at hanch
  have hpack : IsPacking 4 b m (orbitCovering G (baseMasks.map (maskToFinset m))) := by
    rw [isPacking_iff]
    refine ⟨card_mem_orbitCovering (by simpa [List.all_eq_true] using hcard), fun S hS ↦ ?_⟩
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hxS⟩
    rcases anchors_cov_of_bool G anchors hcov x with ⟨g, hgG, hgx⟩
    rw [← coverCount_orbitCovering_map G (baseMasks.map (maskToFinset m)) g (hclosed g hgG) S]
    set S' := S.map g.toEmbedding
    set r : Fin m := g x
    have hrS' : r ∈ S' := Finset.mem_map.mpr ⟨x, hxS, rfl⟩
    have herase : (S'.erase r).card = 3 := by rw [Finset.card_erase_of_mem hrS']; simp [S', hS]
    rcases exists_triple_ordered herase with ⟨i, j, k, hij, hjk, hT⟩
    have hir : i ≠ r := (Finset.mem_erase.mp (by rw [hT]; simp)).1
    have hjr : j ≠ r := (Finset.mem_erase.mp (by rw [hT]; simp)).1
    have hkr : k ≠ r := (Finset.mem_erase.mp (by rw [hT]; simp)).1
    have hS'eq : S' = insert r {i, j, k} := by rw [← hT, Finset.insert_erase hrS']
    have hsub : ∀ u : ℕ, decide (S' ⊆ maskToFinset m u) =
        (u.testBit r.1 && (u.testBit k.1 && (u.testBit j.1 && u.testBit i.1))) := by
      intro u; rw [hS'eq]
      cases hr : u.testBit r.1 <;> cases hi : u.testBit i.1 <;>
        cases hj : u.testBit j.1 <;> cases hk : u.testBit k.1 <;>
        simp [Finset.insert_subset_iff, hr, hi, hj, hk]
    rw [orbitCovering_eq_sum_orbitLists, coverCount_sum_orbitLists]
    have hcnt : (orbs.map fun orb ↦ orb.countP fun u ↦ decide (S' ⊆ maskToFinset m u)).sum =
        countBitOrbs (((orbs.map fun orb ↦ orb.filter fun u ↦ u.testBit r.1).map
          fun orb ↦ orb.filter fun u ↦ u.testBit k.1).map
          fun orb ↦ orb.filter fun u ↦ u.testBit j.1) i.1 := by
      simp only [countBitOrbs, List.map_map]
      congr 1
      refine List.map_congr_left fun orb _ ↦ ?_
      simp only [Function.comp_apply, countP_filter_eq]
      exact List.countP_congr fun u _ ↦ by rw [hsub u]
    rw [hcnt]
    exact checkTriplesFrom_sound m (hanch r.1 hgx) k.1 k.2 (Fin.val_ne_of_ne hkr)
      j.1 hjk (Fin.val_ne_of_ne hjr) i.1 hij (Fin.val_ne_of_ne hir)
  have hcard' : (orbitCovering G (baseMasks.map (maskToFinset m))).card = expected := by
    rw [card_orbitCovering_eq]; exact hlen
  rw [← hcard']; exact card_le_packingNumber_of_isPacking hpack

end Papers.arxiv_2203_02283
