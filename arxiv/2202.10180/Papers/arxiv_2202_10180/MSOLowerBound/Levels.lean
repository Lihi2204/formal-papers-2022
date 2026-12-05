module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2202_10180.MSOLowerBound.Formulas

/-!
# Canonical Level Partition on `encodeSet`

This module defines the canonical depth partition `canonLevels i A` of positions in
`encodeSet i A` and proves that it satisfies the level-partition formula $\lev_i$
(`canonLevels_isLevelPartition`, Section 5 of `arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».canonLevels`
- `Papers.«arxiv-2202.10180».canonLevels_isLevelPartition`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 5 (`\label{mso}`), lines 446–458: level predicates $D_0, \dots, D_i$ and $\lev_i$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Canonical Level Partition on `encodeSet` -/

/-- Canonical depth partition `D_0, ..., D_i` of positions in `encodeSet i A`. -/
def canonLevels : ∀ (i : ℕ) (A : HFSet (i + 1)), Fin (i + 1) → Set (Fin (encodeSet i A).len)
  | 0, _, _ => Set.univ
  | i + 1, A, j =>
    Fin.lastCases
      {p : Fin (encodeSet (i + 1) A).len |
        p.val = 0 ∨ p.val = (encodeSet (i + 1) A).len - 1}
      (fun m ↦ {p : Fin (encodeSet (i + 1) A).len |
        ∃ (a : HFSet (i + 1)) (_ : a ∈ A) (k : Fin (encodeSet i a).len),
          p.val = elemStartPos i A a + k.val ∧ k ∈ canonLevels i a m})
      j

private theorem flatMap_pos_decomp {i : ℕ} :
    ∀ {L : List (HFSet (i + 1))} {m : ℕ},
      m < (L.flatMap (fun b ↦ (encodeSet i b).letters)).length →
      ∃ (L₁ L₂ : List (HFSet (i + 1))) (a : HFSet (i + 1)) (k : Fin (encodeSet i a).len),
        L = L₁ ++ a :: L₂ ∧
        m = (L₁.flatMap (fun b ↦ (encodeSet i b).letters)).length + k.val
  | [], _, hm => by simp at hm
  | a :: L', m, hm => by
    rw [List.flatMap_cons, List.length_append] at hm
    by_cases hlt : m < (encodeSet i a).len
    · exact ⟨[], L', a, ⟨m, hlt⟩, rfl, by simp⟩
    · have hm' :
          m - (encodeSet i a).len < (L'.flatMap (fun b ↦ (encodeSet i b).letters)).length := by
        change m < (encodeSet i a).len + _ at hm
        omega
      obtain ⟨L₁, L₂, b, k, hsplit, heq⟩ := flatMap_pos_decomp hm'
      refine ⟨a :: L₁, L₂, b, k, by rw [hsplit]; rfl, ?_⟩
      rw [List.flatMap_cons, List.length_append]
      change m = (encodeSet i a).len + _ + k.val
      omega

private theorem takeWhile_ne_of_nodup {α : Type*} [DecidableEq α] {a : α} :
    ∀ {L₁ L₂ : List α}, (L₁ ++ a :: L₂).Nodup → (L₁ ++ a :: L₂).takeWhile (· ≠ a) = L₁
  | [], _, _ => by simp
  | x :: xs, L₂, hnd => by
    rw [List.cons_append] at hnd ⊢
    have hxa : x ≠ a := fun h ↦ by
      subst h
      exact (List.nodup_cons.mp hnd).1 (List.mem_append_right xs List.mem_cons_self)
    rw [List.takeWhile_cons_of_pos (by simpa using hxa),
      takeWhile_ne_of_nodup (List.nodup_cons.mp hnd).2]

private theorem inner_pos_decomp {i : ℕ} (A : HFSet (i + 2)) (p : Fin (encodeSet (i + 1) A).len)
    (hp0 : p.val ≠ 0) (hplast : p.val ≠ (encodeSet (i + 1) A).len - 1) :
    ∃ (a : HFSet (i + 1)) (_ : a ∈ A) (k : Fin (encodeSet i a).len),
      p.val = elemStartPos i A a + k.val := by
  have hlen : (encodeSet (i + 1) A).len =
      ((A.sort (@HFSet.le (i + 1))).flatMap (fun b ↦ (encodeSet i b).letters)).length + 2 := by
    change (encodeSet (i + 1) A).letters.length = _
    rw [letters_encodeSet_succ, List.length_cons, List.length_append, List.length_singleton]
  have hm :
      p.val - 1 <
        ((A.sort (@HFSet.le (i + 1))).flatMap (fun b ↦ (encodeSet i b).letters)).length := by
    have := p.isLt; omega
  obtain ⟨L₁, L₂, a, k, hsplit, heq⟩ := flatMap_pos_decomp hm
  have ha_sort : a ∈ A.sort (@HFSet.le (i + 1)) := by rw [hsplit]; simp
  have ha : a ∈ A := (Finset.mem_sort _).mp ha_sort
  obtain ⟨L₁', L₂', hsplit', _, _, hp1, _⟩ := exists_split_encodeSet_succ ha
  have hnd : (L₁ ++ a :: L₂).Nodup := hsplit ▸ Finset.sort_nodup _ _
  have hnd' : (L₁' ++ a :: L₂').Nodup := hsplit' ▸ Finset.sort_nodup _ _
  have hL1_eq : L₁ = L₁' := by
    rw [← takeWhile_ne_of_nodup hnd, ← hsplit, hsplit', takeWhile_ne_of_nodup hnd']
  subst hL1_eq
  exact ⟨a, ha, k, by omega⟩

theorem elem_pos_inj {i : ℕ} {A : HFSet (i + 2)} {a b : HFSet (i + 1)}
    (ha : a ∈ A) (hb : b ∈ A) {ka : Fin (encodeSet i a).len} {kb : Fin (encodeSet i b).len}
    (heq : elemStartPos i A a + ka.val = elemStartPos i A b + kb.val) :
    a = b ∧ ka.val = kb.val := by
  rcases hfSet_lt_trichotomy a b with hlt | rfl | hgt
  · have hsep := elemEndPos_lt_elemStartPos ha hb hlt
    have hsub := elemEndPos_sub_elemStartPos A a
    have hka := ka.isLt
    omega
  · exact ⟨rfl, by omega⟩
  · have hsep := elemEndPos_lt_elemStartPos hb ha hgt
    have hsub := elemEndPos_sub_elemStartPos A b
    have hkb := kb.isLt
    omega

private theorem canonLevels_part1 :
    ∀ (i : ℕ) (A : HFSet (i + 1)) (x : Fin (encodeSet i A).len),
      (∃ j : Fin (i + 1), x ∈ canonLevels i A j) ∧
      (∀ j k : Fin (i + 1), j ≠ k → ¬ (x ∈ canonLevels i A j ∧ x ∈ canonLevels i A k))
  | 0, _, _ =>
    ⟨⟨0, trivial⟩, fun j k hjk _ ↦ hjk (Fin.ext (by omega))⟩
  | i + 1, A, x => by
    constructor
    · by_cases hx0 : x.val = 0 ∨ x.val = (encodeSet (i + 1) A).len - 1
      · exact ⟨Fin.last (i + 1), by simp [canonLevels, hx0]⟩
      · push Not at hx0
        obtain ⟨a, ha, k, heq⟩ := inner_pos_decomp A x hx0.1 hx0.2
        obtain ⟨⟨m, hm⟩, _⟩ := canonLevels_part1 i a k
        refine ⟨m.castSucc, ?_⟩
        simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq]
        exact ⟨a, ha, k, heq, hm⟩
    · intro j k hjk ⟨hj, hk⟩
      refine Fin.lastCases (motive := fun j' ↦
        j' ≠ k → x ∈ canonLevels (i + 1) A j' → x ∈ canonLevels (i + 1) A k → False)
        ?_ (fun j' ↦ ?_) j hjk hj hk
      · intro hne hj' hk'
        simp only [canonLevels, Fin.lastCases_last, Set.mem_ofPred_eq] at hj'
        refine Fin.lastCases (motive := fun k' ↦
          Fin.last (i + 1) ≠ k' → x ∈ canonLevels (i + 1) A k' → False)
          (fun h _ ↦ h rfl) (fun k' _ hk'' ↦ ?_) k hne hk'
        simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hk''
        obtain ⟨a, ha, idx, heq, _⟩ := hk''
        have hb := elemPos_bounds ha
        have hsub := elemEndPos_sub_elemStartPos A a
        have hidx := idx.isLt
        omega
      · intro hne hj' hk'
        simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hj'
        obtain ⟨a, ha, ka, heqa, hka⟩ := hj'
        refine Fin.lastCases (motive := fun k' ↦
          j'.castSucc ≠ k' → x ∈ canonLevels (i + 1) A k' → False)
          (fun _ hk'' ↦ ?_) (fun k' hne' hk'' ↦ ?_) k hne hk'
        · simp only [canonLevels, Fin.lastCases_last, Set.mem_ofPred_eq] at hk''
          have hb := elemPos_bounds ha
          have hsub := elemEndPos_sub_elemStartPos A a
          have hidx := ka.isLt
          omega
        · simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hk''
          obtain ⟨b, hb, kb, heqb, hkb⟩ := hk''
          obtain ⟨hab, hkeq⟩ := elem_pos_inj ha hb (heqa.symm.trans heqb)
          subst hab
          have hkeq' : ka = kb := Fin.ext hkeq
          subst hkeq'
          have hj'k' : j' ≠ k' := fun h ↦ hne' (congrArg Fin.castSucc h)
          exact (canonLevels_part1 i a ka).2 j' k' hj'k' ⟨hka, hkb⟩

private theorem canonLevels_last_iff (i : ℕ) (A : HFSet (i + 1)) (x : Fin (encodeSet i A).len) :
    x ∈ canonLevels i A (Fin.last i) ↔ x.val = 0 ∨ x.val = (encodeSet i A).len - 1 := by
  cases i with
  | zero =>
    have hlen := len_encodeSet_zero A
    have hx := x.isLt
    simp only [canonLevels, Set.mem_univ, true_iff]
    omega
  | succ i =>
    simp [canonLevels]

theorem isSetPair_canonLevels_last_iff (i : ℕ) (A : HFSet (i + 1))
    (x₁ x₂ : Fin (encodeSet i A).len) :
    IsSetPair (encodeSet i A) i (restrictLevels (canonLevels i A) (Fin.last i)) x₁ x₂ ↔
      x₁.val = 0 ∧ x₂.val = (encodeSet i A).len - 1 := by
  cases i with
  | zero =>
    have hlen := len_encodeSet_zero A
    simp only [isSetPair_zero, restrictLevels_apply]
    constructor
    · rintro ⟨hlt, _, _, _, _, _⟩
      have hx₁ := x₁.isLt; have hx₂ := x₂.isLt
      change x₁.val < x₂.val at hlt
      omega
    · rintro ⟨hx₁, hx₂⟩
      refine ⟨by change x₁.val < x₂.val; omega, ?_, ?_, ?_, trivial, trivial⟩
      · intro z ⟨hz1, hz2⟩
        change x₁.val < z.val at hz1; change z.val < x₂.val at hz2; omega
      · have h0 : x₁ = ⟨0, by omega⟩ := Fin.ext hx₁
        rw [h0]; exact charAt_zero_encodeSet 0 A
      · have hl : x₂ = ⟨(encodeSet 0 A).len - 1, by omega⟩ := Fin.ext hx₂
        rw [hl]; exact charAt_last_encodeSet 0 A
  | succ k =>
    simp only [isSetPair_succ, restrictLevels_apply, Fin.val_last]
    constructor
    · rintro ⟨hlt, _, _, hd1, hd2, _⟩
      have hd1' : x₁ ∈ canonLevels (k + 1) A (Fin.last (k + 1)) := hd1
      have hd2' : x₂ ∈ canonLevels (k + 1) A (Fin.last (k + 1)) := hd2
      rw [canonLevels_last_iff] at hd1' hd2'
      change x₁.val < x₂.val at hlt
      omega
    · rintro ⟨hx₁, hx₂⟩
      have hlen2 := two_le_len_encodeSet (k + 1) A
      have hd1 : x₁ ∈ canonLevels (k + 1) A (Fin.last (k + 1)) :=
        (canonLevels_last_iff _ _ _).mpr (Or.inl hx₁)
      have hd2 : x₂ ∈ canonLevels (k + 1) A (Fin.last (k + 1)) :=
        (canonLevels_last_iff _ _ _).mpr (Or.inr hx₂)
      refine ⟨by change x₁.val < x₂.val; omega, ?_, ?_, hd1, hd2, ?_⟩
      · have h0 : x₁ = ⟨0, (encodeSet (k + 1) A).len_pos⟩ := Fin.ext hx₁
        rw [h0]; exact charAt_zero_encodeSet (k + 1) A
      · have hl : x₂ = ⟨(encodeSet (k + 1) A).len - 1,
          Nat.sub_lt (encodeSet (k + 1) A).len_pos Nat.zero_lt_one⟩ := Fin.ext hx₂
        rw [hl]; exact charAt_last_encodeSet (k + 1) A
      · intro y hy1 hy2 hy
        have hy' : y ∈ canonLevels (k + 1) A (Fin.last (k + 1)) := hy
        rw [canonLevels_last_iff] at hy'
        change x₁.val < y.val at hy1; change y.val < x₂.val at hy2
        omega

@[simp] theorem canonLevels_succ_castSucc {i : ℕ} (A : HFSet (i + 2)) (m : Fin (i + 1))
    (p : Fin (encodeSet (i + 1) A).len) :
    p ∈ canonLevels (i + 1) A m.castSucc ↔
      ∃ (a : HFSet (i + 1)) (_ : a ∈ A) (k : Fin (encodeSet i a).len),
        p.val = elemStartPos i A a + k.val ∧ k ∈ canonLevels i a m := by
  simp [canonLevels]

theorem canonLevels_succ_castSucc_mem {i : ℕ} {A : HFSet (i + 2)} {a : HFSet (i + 1)}
    (ha : a ∈ A) (m : Fin (i + 1)) (k : Fin (encodeSet i a).len) (hk : k ∈ canonLevels i a m) :
    (⟨elemStartPos i A a + k.val, by
        have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A a; omega⟩ :
      Fin (encodeSet (i + 1) A).len) ∈ canonLevels (i + 1) A m.castSucc := by
  rw [canonLevels_succ_castSucc]
  exact ⟨a, ha, k, rfl, hk⟩

theorem isSetPair_canonLevels_castSucc_iff {k : ℕ}
    (ih : ∀ a : HFSet (k + 1), IsLevelPartition (encodeSet k a) k (canonLevels k a))
    (A' : HFSet (k + 2)) (m : Fin (k + 1)) (x₁ x₂ : Fin (encodeSet (k + 1) A').len) :
    IsSetPair (encodeSet (k + 1) A') m.val (restrictLevels (canonLevels (k + 1) A') m.castSucc)
      x₁ x₂ ↔
      ∃ (a : HFSet (k + 1)) (_ : a ∈ A') (y₁ y₂ : Fin (encodeSet k a).len),
        x₁.val = elemStartPos k A' a + y₁.val ∧
        x₂.val = elemStartPos k A' a + y₂.val ∧
        IsSetPair (encodeSet k a) m.val (restrictLevels (canonLevels k a) m) y₁ y₂ := by
  obtain ⟨mv, hmlt⟩ := m
  cases mv with
  | zero =>
    simp only [isSetPair_zero, restrictLevels_apply]
    constructor
    · rintro ⟨hlt, hno, hc1, hc2, hx₁_mem, hx₂_mem⟩
      change x₁ ∈ canonLevels (k + 1) A' (Fin.castSucc ⟨0, hmlt⟩) at hx₁_mem
      change x₂ ∈ canonLevels (k + 1) A' (Fin.castSucc ⟨0, hmlt⟩) at hx₂_mem
      simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hx₁_mem hx₂_mem
      obtain ⟨a, ha, y₁, heq₁, hy₁⟩ := hx₁_mem
      obtain ⟨b, hb, y₂, heq₂, hy₂⟩ := hx₂_mem
      have hab : a = b := by
        rcases hfSet_lt_trichotomy a b with hlt' | rfl | hgt
        · have hsep := elemEndPos_lt_elemStartPos ha hb hlt'
          have hsub := elemEndPos_sub_elemStartPos A' a
          have hz_bounds := elemPos_bounds ha
          let z : Fin (encodeSet (k + 1) A').len := ⟨elemEndPos k A' a, by omega⟩
          have hz_char : (encodeSet (k + 1) A').charAt z = .r := charAt_elemEndPos ha
          have hx₁_lt_z : x₁ < z := by
            change x₁.val < z.val
            have hle : x₁.val ≤ elemEndPos k A' a := by omega
            refine Nat.lt_of_le_of_ne hle fun heq ↦ ?_
            have hz_eq : x₁ = z := Fin.ext heq
            rw [hz_eq, hz_char] at hc1; cases hc1
          have hz_lt_x₂ : z < x₂ := by change elemEndPos k A' a < x₂.val; omega
          exact absurd ⟨hx₁_lt_z, hz_lt_x₂⟩ (hno z)
        · rfl
        · have hsep := elemEndPos_lt_elemStartPos hb ha hgt
          have hsub := elemEndPos_sub_elemStartPos A' b
          have hy₂_lt := y₂.isLt
          change x₁.val < x₂.val at hlt; omega
      subst hab
      refine ⟨a, ha, y₁, y₂, heq₁, heq₂, ?_, ?_, ?_, ?_, hy₁, hy₂⟩
      · change y₁.val < y₂.val; change x₁.val < x₂.val at hlt; omega
      · intro w ⟨hw1, hw2⟩
        let z : Fin (encodeSet (k + 1) A').len :=
          ⟨elemStartPos k A' a + w.val, by
            have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A' a; omega⟩
        refine hno z ⟨?_, ?_⟩
        · change x₁.val < z.val; dsimp only [z]; change y₁.val < w.val at hw1; omega
        · change z.val < x₂.val; dsimp only [z]; change w.val < y₂.val at hw2; omega
      · have hc := charAt_encodeSet_elem ha y₁
        have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
        rw [hx₁_eq, hc1] at hc; exact hc.symm
      · have hc := charAt_encodeSet_elem ha y₂
        have hx₂_eq : (⟨elemStartPos k A' a + y₂.val, heq₂ ▸ x₂.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₂ := Fin.ext heq₂.symm
        rw [hx₂_eq, hc2] at hc; exact hc.symm
    · rintro ⟨a, ha, y₁, y₂, heq₁, heq₂, hlt, hno, hc1, hc2, hy₁, hy₂⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change x₁.val < x₂.val; change y₁.val < y₂.val at hlt; omega
      · intro z ⟨hz1, hz2⟩
        have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A' a
        have hy₂_lt := y₂.isLt
        change x₁.val < z.val at hz1; change z.val < x₂.val at hz2
        let w : Fin (encodeSet k a).len := ⟨z.val - elemStartPos k A' a, by omega⟩
        refine hno w ⟨?_, ?_⟩
        · change y₁.val < w.val; dsimp only [w]; omega
        · change w.val < y₂.val; dsimp only [w]; omega
      · have hc := charAt_encodeSet_elem ha y₁
        have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
        rw [hx₁_eq] at hc; exact hc.trans hc1
      · have hc := charAt_encodeSet_elem ha y₂
        have hx₂_eq : (⟨elemStartPos k A' a + y₂.val, heq₂ ▸ x₂.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₂ := Fin.ext heq₂.symm
        rw [hx₂_eq] at hc; exact hc.trans hc2
      · have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
        rw [← hx₁_eq]; exact canonLevels_succ_castSucc_mem ha ⟨0, hmlt⟩ y₁ hy₁
      · have hx₂_eq : (⟨elemStartPos k A' a + y₂.val, heq₂ ▸ x₂.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₂ := Fin.ext heq₂.symm
        rw [← hx₂_eq]; exact canonLevels_succ_castSucc_mem ha ⟨0, hmlt⟩ y₂ hy₂
  | succ m' =>
    simp only [isSetPair_succ, restrictLevels_apply]
    constructor
    · rintro ⟨hlt, hc1, hc2, hx₁_mem, hx₂_mem, hall⟩
      have hx₁_mem' : x₁ ∈ canonLevels (k + 1) A' (Fin.castSucc ⟨m' + 1, hmlt⟩) := hx₁_mem
      have hx₂_mem' : x₂ ∈ canonLevels (k + 1) A' (Fin.castSucc ⟨m' + 1, hmlt⟩) := hx₂_mem
      simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hx₁_mem' hx₂_mem'
      obtain ⟨a, ha, y₁, heq₁, hy₁⟩ := hx₁_mem'
      obtain ⟨b, hb, y₂, heq₂, hy₂⟩ := hx₂_mem'
      have hab : a = b := by
        rcases hfSet_lt_trichotomy a b with hlt' | rfl | hgt
        · have hsep := elemEndPos_lt_elemStartPos ha hb hlt'
          have hsub := elemEndPos_sub_elemStartPos A' a
          have hy₁_char : (encodeSet k a).charAt y₁ = .l := by
            have hc := charAt_encodeSet_elem ha y₁
            have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
                Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
            rw [hx₁_eq, hc1] at hc; exact hc.symm
          have ih_a := (isLevelPartition_def _ _ _).mp (ih a)
          obtain ⟨y₁', hy₁'_pair⟩ := ih_a.2.2.1 y₁ ⟨m' + 1, hmlt⟩ hy₁_char hy₁
          simp only [isSetPair_succ, restrictLevels_apply] at hy₁'_pair
          let z' : Fin (encodeSet (k + 1) A').len :=
            ⟨elemStartPos k A' a + y₁'.val, by
              have hb' := elemPos_bounds ha; have hy' := y₁'.isLt; omega⟩
          have hy₁_lt_y₁' : y₁.val < y₁'.val := hy₁'_pair.1
          have hx₁_lt_z' : x₁ < z' := by change x₁.val < z'.val; dsimp only [z']; omega
          have hz'_lt_x₂ : z' < x₂ := by
            change z'.val < x₂.val; dsimp only [z']; have hy' := y₁'.isLt; omega
          exact False.elim (hall z' hx₁_lt_z' hz'_lt_x₂
            (canonLevels_succ_castSucc_mem ha ⟨m' + 1, hmlt⟩ y₁' hy₁'_pair.2.2.2.2.1))
        · rfl
        · have hsep := elemEndPos_lt_elemStartPos hb ha hgt
          have hsub := elemEndPos_sub_elemStartPos A' b
          have hy₂_lt := y₂.isLt
          change x₁.val < x₂.val at hlt; omega
      subst hab
      refine ⟨a, ha, y₁, y₂, heq₁, heq₂, ?_, ?_, ?_, hy₁, hy₂, ?_⟩
      · change y₁.val < y₂.val; change x₁.val < x₂.val at hlt; omega
      · have hc := charAt_encodeSet_elem ha y₁
        have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
        rw [hx₁_eq, hc1] at hc; exact hc.symm
      · have hc := charAt_encodeSet_elem ha y₂
        have hx₂_eq : (⟨elemStartPos k A' a + y₂.val, heq₂ ▸ x₂.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₂ := Fin.ext heq₂.symm
        rw [hx₂_eq, hc2] at hc; exact hc.symm
      · intro w hw1 hw2 hw_mem
        let z : Fin (encodeSet (k + 1) A').len :=
          ⟨elemStartPos k A' a + w.val, by
            have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A' a; omega⟩
        refine hall z ?_ ?_ (canonLevels_succ_castSucc_mem ha ⟨m' + 1, hmlt⟩ w hw_mem)
        · change x₁.val < z.val; dsimp only [z]; change y₁.val < w.val at hw1; omega
        · change z.val < x₂.val; dsimp only [z]; change w.val < y₂.val at hw2; omega
    · rintro ⟨a, ha, y₁, y₂, heq₁, heq₂, hlt, hc1, hc2, hy₁, hy₂, hall⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change x₁.val < x₂.val; change y₁.val < y₂.val at hlt; omega
      · have hc := charAt_encodeSet_elem ha y₁
        have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
        rw [hx₁_eq] at hc; exact hc.trans hc1
      · have hc := charAt_encodeSet_elem ha y₂
        have hx₂_eq : (⟨elemStartPos k A' a + y₂.val, heq₂ ▸ x₂.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₂ := Fin.ext heq₂.symm
        rw [hx₂_eq] at hc; exact hc.trans hc2
      · have hx₁_eq : (⟨elemStartPos k A' a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₁ := Fin.ext heq₁.symm
        rw [← hx₁_eq]; exact canonLevels_succ_castSucc_mem ha ⟨m' + 1, hmlt⟩ y₁ hy₁
      · have hx₂_eq : (⟨elemStartPos k A' a + y₂.val, heq₂ ▸ x₂.isLt⟩ :
            Fin (encodeSet (k + 1) A').len) = x₂ := Fin.ext heq₂.symm
        rw [← hx₂_eq]; exact canonLevels_succ_castSucc_mem ha ⟨m' + 1, hmlt⟩ y₂ hy₂
      · intro z hz1 hz2 hz_mem
        have hz_mem' : z ∈ canonLevels (k + 1) A' (Fin.castSucc ⟨m' + 1, hmlt⟩) := hz_mem
        simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hz_mem'
        obtain ⟨b, hb, w, heqw, hw_mem⟩ := hz_mem'
        have hab : a = b := by
          rcases hfSet_lt_trichotomy a b with hlt' | rfl | hgt
          · have hsep := elemEndPos_lt_elemStartPos ha hb hlt'
            have hsub := elemEndPos_sub_elemStartPos A' a; have hy₂_lt := y₂.isLt
            change z.val < x₂.val at hz2; omega
          · rfl
          · have hsep := elemEndPos_lt_elemStartPos hb ha hgt
            have hsub := elemEndPos_sub_elemStartPos A' b; have hw_lt := w.isLt
            change x₁.val < z.val at hz1; omega
        subst hab
        have hw1 : y₁ < w := by change y₁.val < w.val; change x₁.val < z.val at hz1; omega
        have hw2 : w < y₂ := by change w.val < y₂.val; change z.val < x₂.val at hz2; omega
        exact hall w hw1 hw2 hw_mem

/-- The canonical depth partition `canonLevels i A` satisfies $\lev_i$ on `encodeSet i A`. -/
theorem canonLevels_isLevelPartition :
    ∀ (i : ℕ) (A : HFSet (i + 1)), IsLevelPartition (encodeSet i A) i (canonLevels i A)
  | 0, A => by
    have hlen := len_encodeSet_zero A
    rw [isLevelPartition_def]
    refine ⟨canonLevels_part1 0 A, ?_, ?_, ?_⟩
    · intro j x₁ x₂ hset y hy1 hy2
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      simp only [Fin.val_zero, isSetPair_zero] at hset
      exact absurd ⟨hy1, hy2⟩ (hset.2.1 y)
    · intro x₁ j hchar _
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      refine ⟨⟨(encodeSet 0 A).len - 1, by omega⟩, ?_⟩
      change IsSetPair (encodeSet 0 A) 0
        (restrictLevels (canonLevels 0 A) (Fin.last 0)) x₁ ⟨(encodeSet 0 A).len - 1, by omega⟩
      rw [isSetPair_canonLevels_last_iff 0]
      have hx₁ := x₁.isLt
      refine ⟨?_, rfl⟩
      by_contra hne
      have hx₁_eq : x₁ = ⟨(encodeSet 0 A).len - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hr := charAt_last_encodeSet 0 A
      rw [← hx₁_eq, hchar] at hr
      cases hr
    · intro x₁ j hchar _
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      refine ⟨⟨0, by omega⟩, ?_⟩
      change IsSetPair (encodeSet 0 A) 0
        (restrictLevels (canonLevels 0 A) (Fin.last 0)) ⟨0, by omega⟩ x₁
      rw [isSetPair_canonLevels_last_iff 0]
      have hx₁ := x₁.isLt
      refine ⟨rfl, ?_⟩
      by_contra hne
      have hx₁_eq : x₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hl := charAt_zero_encodeSet 0 A
      rw [← hx₁_eq, hchar] at hl
      cases hl
  | i + 1, A => by
    have ih := canonLevels_isLevelPartition i
    rw [isLevelPartition_def]
    refine ⟨canonLevels_part1 (i + 1) A, ?_, ?_, ?_⟩
    · intro j x₁ x₂ hset y hy1 hy2
      refine Fin.lastCases (motive := fun j' ↦
        IsSetPair (encodeSet (i + 1) A) j'.val (restrictLevels (canonLevels (i + 1) A) j') x₁ x₂ →
          ∀ y : Fin (encodeSet (i + 1) A).len, x₁ < y → y < x₂ →
            ∃ k : Fin j'.val, y ∈ canonLevels (i + 1) A ⟨k.val, Nat.lt_trans k.isLt j'.isLt⟩)
        ?_ (fun m ↦ ?_) j hset y hy1 hy2
      · intro hset' y hy1 hy2
        simp only [Fin.val_last] at hset'
        rw [isSetPair_canonLevels_last_iff (i + 1)] at hset'
        have hy0 : y.val ≠ 0 := by change x₁.val < y.val at hy1; omega
        have hyl : y.val ≠ (encodeSet (i + 1) A).len - 1 := by
          change y.val < x₂.val at hy2; omega
        obtain ⟨a, ha, k, heq⟩ := inner_pos_decomp A y hy0 hyl
        obtain ⟨⟨m, hm⟩, _⟩ := canonLevels_part1 i a k
        have hmem := canonLevels_succ_castSucc_mem ha m k hm
        have hy_eq : (⟨elemStartPos i A a + k.val, heq ▸ y.isLt⟩ :
            Fin (encodeSet (i + 1) A).len) = y := Fin.ext heq.symm
        rw [hy_eq] at hmem
        exact ⟨m, hmem⟩
      · intro hset' y hy1 hy2
        simp only [Fin.val_castSucc] at hset'
        rw [isSetPair_canonLevels_castSucc_iff ih] at hset'
        obtain ⟨a, ha, z₁, z₂, heq₁, heq₂, hz_pair⟩ := hset'
        have hy_gt : elemStartPos i A a + z₁.val < y.val := by
          change x₁.val < y.val at hy1; omega
        have hy_lt : y.val < elemStartPos i A a + z₂.val := by
          change y.val < x₂.val at hy2; omega
        have hz₂_lt := z₂.isLt
        let w : Fin (encodeSet i a).len := ⟨y.val - elemStartPos i A a, by omega⟩
        have ih_a := (isLevelPartition_def _ _ _).mp (ih a)
        obtain ⟨k, hk⟩ := ih_a.2.1 m z₁ z₂ hz_pair w
          (by change z₁.val < w.val; dsimp only [w]; omega)
          (by change w.val < z₂.val; dsimp only [w]; omega)
        refine ⟨k, ?_⟩
        have hw_mem := canonLevels_succ_castSucc_mem ha ⟨k.val, Nat.lt_trans k.isLt m.isLt⟩ w hk
        have hy_eq : (⟨elemStartPos i A a + w.val, by
            have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A a; omega⟩ :
            Fin (encodeSet (i + 1) A).len) = y :=
          Fin.ext (by dsimp only [w]; omega)
        rwa [hy_eq] at hw_mem
    · intro x₁ j hchar hx₁
      refine Fin.lastCases (motive := fun j' ↦
        x₁ ∈ canonLevels (i + 1) A j' →
          ∃ x₂ : Fin (encodeSet (i + 1) A).len,
            IsSetPair (encodeSet (i + 1) A) j'.val
              (restrictLevels (canonLevels (i + 1) A) j') x₁ x₂)
        ?_ (fun m ↦ ?_) j hx₁
      · intro hx₁'
        rw [canonLevels_last_iff] at hx₁'
        rcases hx₁' with hx0 | hxl
        · refine ⟨⟨(encodeSet (i + 1) A).len - 1,
            Nat.sub_lt (encodeSet (i + 1) A).len_pos Nat.zero_lt_one⟩, ?_⟩
          simp only [Fin.val_last]
          rw [isSetPair_canonLevels_last_iff (i + 1)]
          exact ⟨hx0, rfl⟩
        · have hxl_eq : x₁ = ⟨(encodeSet (i + 1) A).len - 1,
            Nat.sub_lt (encodeSet (i + 1) A).len_pos Nat.zero_lt_one⟩ := Fin.ext hxl
          rw [hxl_eq, charAt_last_encodeSet] at hchar
          cases hchar
      · intro hx₁'
        simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hx₁'
        obtain ⟨a, ha, y₁, heq₁, hy₁⟩ := hx₁'
        have hy₁_char : (encodeSet i a).charAt y₁ = .l := by
          have hc := charAt_encodeSet_elem ha y₁
          have hx₁_eq : (⟨elemStartPos i A a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
              Fin (encodeSet (i + 1) A).len) = x₁ := Fin.ext heq₁.symm
          rw [hx₁_eq, hchar] at hc
          exact hc.symm
        have ih_a := (isLevelPartition_def _ _ _).mp (ih a)
        obtain ⟨y₂, hy₂_pair⟩ := ih_a.2.2.1 y₁ m hy₁_char hy₁
        let x₂ : Fin (encodeSet (i + 1) A).len :=
          ⟨elemStartPos i A a + y₂.val, by
            have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A a
            have hy₂ := y₂.isLt; omega⟩
        refine ⟨x₂, ?_⟩
        simp only [Fin.val_castSucc]
        rw [isSetPair_canonLevels_castSucc_iff ih]
        exact ⟨a, ha, y₁, y₂, heq₁, rfl, hy₂_pair⟩
    · intro x₁ j hchar hx₁
      refine Fin.lastCases (motive := fun j' ↦
        x₁ ∈ canonLevels (i + 1) A j' →
          ∃ x₂ : Fin (encodeSet (i + 1) A).len,
            IsSetPair (encodeSet (i + 1) A) j'.val
              (restrictLevels (canonLevels (i + 1) A) j') x₂ x₁)
        ?_ (fun m ↦ ?_) j hx₁
      · intro hx₁'
        rw [canonLevels_last_iff] at hx₁'
        rcases hx₁' with hx0 | hxl
        · have hx0_eq : x₁ = ⟨0, (encodeSet (i + 1) A).len_pos⟩ := Fin.ext hx0
          rw [hx0_eq, charAt_zero_encodeSet] at hchar
          cases hchar
        · refine ⟨⟨0, (encodeSet (i + 1) A).len_pos⟩, ?_⟩
          simp only [Fin.val_last]
          rw [isSetPair_canonLevels_last_iff (i + 1)]
          exact ⟨rfl, hxl⟩
      · intro hx₁'
        simp only [canonLevels, Fin.lastCases_castSucc, Set.mem_ofPred_eq] at hx₁'
        obtain ⟨a, ha, y₁, heq₁, hy₁⟩ := hx₁'
        have hy₁_char : (encodeSet i a).charAt y₁ = .r := by
          have hc := charAt_encodeSet_elem ha y₁
          have hx₁_eq : (⟨elemStartPos i A a + y₁.val, heq₁ ▸ x₁.isLt⟩ :
              Fin (encodeSet (i + 1) A).len) = x₁ := Fin.ext heq₁.symm
          rw [hx₁_eq, hchar] at hc
          exact hc.symm
        have ih_a := (isLevelPartition_def _ _ _).mp (ih a)
        obtain ⟨y₂, hy₂_pair⟩ := ih_a.2.2.2 y₁ m hy₁_char hy₁
        let x₂ : Fin (encodeSet (i + 1) A).len :=
          ⟨elemStartPos i A a + y₂.val, by
            have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A a
            have hy₂ := y₂.isLt; omega⟩
        refine ⟨x₂, ?_⟩
        simp only [Fin.val_castSucc]
        rw [isSetPair_canonLevels_castSucc_iff ih]
        exact ⟨a, ha, y₂, y₁, rfl, heq₁, hy₂_pair⟩

end Papers.arxiv_2202_10180
