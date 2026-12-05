module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.LowerBounds

import Mathlib.Tactic.Linarith

/-!
# Harper's Vertex Isoperimetric Theorem on the Hypercube `Q_d` (Section 6.4)

Proves **Harper's Vertex Isoperimetric Theorem** (`main.tex` L812, citing Harper 1966)
unconditionally under standard Lean axioms via Leader's codimension-1 simplicial compression
induction: initial segments of the simplicial order minimize the closed neighborhood size
`|A ∪ δ A|` among all subsets `A ⊆ Q_d` of a given cardinality.

## Main definitions

* `Papers.arxiv_2204_04185.hammingWeight`: Hamming weight of `x : Fin d → Bool`.
* `Papers.arxiv_2204_04185.flipBit`: single-coordinate bit flip on `Fin d → Bool`.
* `Papers.arxiv_2204_04185.simCode`: injective `ℕ`-valued simplicial order encoding on `Q_d`.
* `Papers.arxiv_2204_04185.simInitSeg`: initial segment of `Q_d` of size `m` in simplicial order.
* `Papers.arxiv_2204_04185.closedNbhd`: closed neighborhood `A ∪ δ A` in `hypercubeGraph d`.

## Main results

* `Papers.arxiv_2204_04185.harper_vertex_isoperimetric`: Harper's Vertex Isoperimetric Theorem
  for every `d : ℕ` and `A : Finset (Fin d → Bool)`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-- Hamming weight `|x| = #{i | x i = true}` on `Fin d → Bool`. -/
@[expose] def hammingWeight {d : ℕ} (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ x i = true).card

theorem hammingWeight_eq_card {d : ℕ} (x : Fin d → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin d ↦ x i = true).card := rfl

theorem hammingWeight_const_false (d : ℕ) :
    hammingWeight (fun _ : Fin d ↦ false) = 0 := by
  simp [hammingWeight]

theorem hammingWeight_const_true (d : ℕ) :
    hammingWeight (fun _ : Fin d ↦ true) = d := by
  simp [hammingWeight]

theorem hammingWeight_add_compl {d : ℕ} (x : Fin d → Bool) :
    hammingWeight x + hammingWeight (fun i ↦ !x i) = d := by
  unfold hammingWeight
  dsimp only
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ x i = true)
      (Finset.univ.filter fun i : Fin d ↦ (!x i) = true) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; exact Bool.false_ne_true h2'
  have hunion : (Finset.univ.filter fun i : Fin d ↦ x i = true) ∪
      (Finset.univ.filter fun i : Fin d ↦ (!x i) = true) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases _ : x i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Harper's Vertex Isoperimetric Theorem via Codimension-1 Simplicial Compression -/

section HarperTheorem

/-- Flip bit `i` of `x : Fin d → Bool`. -/
@[expose] def flipBit {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update x i (!x i)

theorem flipBit_apply_self {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    flipBit x i i = !x i := by
  simp [flipBit]

theorem flipBit_apply_ne {d : ℕ} (x : Fin d → Bool) {i j : Fin d} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, Function.update_of_ne h]

theorem flipBit_flipBit {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    flipBit (flipBit x i) i = x := funext fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp [flipBit]
  · simp [flipBit, Function.update_of_ne hji]

theorem flipBit_adj {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (hypercubeGraph d).Adj x (flipBit x i) := by
  rw [hypercubeGraph_adj_iff]
  refine ⟨i, ?_, fun j hj ↦ by simp [flipBit, Function.update_of_ne hj]⟩
  simp [flipBit]

theorem adj_iff_exists_flipBit {d : ℕ} (x y : Fin d → Bool) :
    (hypercubeGraph d).Adj x y ↔ ∃ i : Fin d, y = flipBit x i := by
  rw [hypercubeGraph_adj_iff]
  constructor
  · rintro ⟨i, hne, hother⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp only [flipBit, Function.update_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · simp only [flipBit, Function.update_of_ne hji]; exact (hother j hji).symm
  · rintro ⟨i, rfl⟩; exact (hypercubeGraph_adj_iff d x (flipBit x i)).mp (flipBit_adj x i)

theorem hammingWeight_flipBit_true {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (hi : x i = true) : hammingWeight (flipBit x i) + 1 = hammingWeight x := by
  unfold hammingWeight
  have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦ x j = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have heq : (Finset.univ.filter fun j : Fin d ↦ flipBit x i j = true) =
      (Finset.univ.filter fun j : Fin d ↦ x j = true).erase i := by
    ext j
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, flipBit]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · rw [Function.update_of_ne hji]; simp [hji]
  rw [heq, Finset.card_erase_of_mem hmem]
  have := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

theorem hammingWeight_flipBit_false {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (hi : x i = false) : hammingWeight (flipBit x i) = hammingWeight x + 1 := by
  have h1 := hammingWeight_flipBit_true (flipBit x i) i (by simp [flipBit, hi])
  have h2 : flipBit (flipBit x i) i = x := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [flipBit]
    · simp [flipBit, Function.update_of_ne hji]
  rw [h2] at h1
  exact h1.symm

/-- Big-endian binary encoding of `(!x 0, ..., !x (d - 1))` in `[0, 2^d - 1]`. -/
def lexCode {d : ℕ} (x : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if x i then 0 else 2 ^ (d - 1 - i.1)

private theorem lexCode_lt {d : ℕ} (x : Fin d → Bool) : lexCode x < 2 ^ d := by
  unfold lexCode
  have hsum_pow : ∀ k : ℕ, ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hle : (∑ i : Fin d, if x i then 0 else 2 ^ (d - 1 - i.1)) ≤
      ∑ i : Fin d, 2 ^ (d - 1 - i.1) :=
    Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact Nat.zero_le _
      · exact le_rfl
  have heq : (∑ i : Fin d, 2 ^ (d - 1 - i.1)) = ∑ j ∈ Finset.range d, 2 ^ j := by
    refine Finset.sum_bij' (fun i _ ↦ d - 1 - i.1) (fun j hj ↦ ⟨d - 1 - j, by
        have := Finset.mem_range.mp hj; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (by omega)
    · intro _ _; exact Finset.mem_univ _
    · intro i _; exact Fin.ext (by dsimp; omega)
    · intro j hj; have := Finset.mem_range.mp hj; dsimp; omega
    · intro _ _; rfl
  have hpow := hsum_pow d
  omega

/-- Strict big-endian characterization: `lexCode x < lexCode y` iff at the smallest index `i`
where `x i ≠ y i`, we have `x i = true` and `y i = false`. -/
private theorem lexCode_lt_iff {d : ℕ} (x y : Fin d → Bool) :
    lexCode x < lexCode y ↔
      ∃ i : Fin d, x i = true ∧ y i = false ∧ ∀ j : Fin d, j.1 < i.1 → x j = y j := by
  have htail : ∀ (k : ℕ) (hk : k < d) (w : Fin d → Bool),
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
        if w j then 0 else 2 ^ (d - 1 - j.1)) < 2 ^ (d - 1 - k) := by
    intro k hk w
    have hsum_pow : ∀ m : ℕ, ∑ r ∈ Finset.range m, 2 ^ r + 1 = 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
          if w j then 0 else 2 ^ (d - 1 - j.1)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), 2 ^ (d - 1 - j.1) :=
      Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
    have heq : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), 2 ^ (d - 1 - j.1)) =
        ∑ r ∈ Finset.range (d - 1 - k), 2 ^ r := by
      refine Finset.sum_bij' (fun j _ ↦ d - 1 - j.1)
        (fun r hr ↦ ⟨d - 1 - r, by have := Finset.mem_range.mp hr; omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_range.mp hr; dsimp; omega⟩
      · intro j _; exact Fin.ext (by dsimp; omega)
      · intro r hr; have := Finset.mem_range.mp hr; dsimp; omega
      · intro _ _; rfl
    have hpow := hsum_pow (d - 1 - k)
    omega
  have hsplit : ∀ (i : Fin d) (w : Fin d → Bool),
      lexCode w =
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1),
          if w j then 0 else 2 ^ (d - 1 - j.1)) +
        (if w i then 0 else 2 ^ (d - 1 - i.1)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ i.1 < j.1),
          if w j then 0 else 2 ^ (d - 1 - j.1)) := by
    intro i w; unfold lexCode
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
      (fun j : Fin d ↦ j.1 < i.1) (fun j ↦ if w j then 0 else 2 ^ (d - 1 - j.1))).symm
    rw [h1]
    have h2 : (Finset.univ.filter fun j : Fin d ↦ ¬j.1 < i.1) =
        insert i (Finset.univ.filter fun j : Fin d ↦ i.1 < j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [h2, Finset.sum_insert (by simp), add_assoc]
  constructor
  · intro hlt
    have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hex : ∃ k : ℕ, ∃ hk : k < d, x ⟨k, hk⟩ ≠ y ⟨k, hk⟩ := by
      by_contra hall; push Not at hall
      exact hne (funext fun j ↦ hall j.1 j.isLt)
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk, hne_k⟩
    have hagree : ∀ j : Fin d, j.1 < k → x j = y j := fun j hj ↦ by
      by_contra h
      exact Nat.find_min hex hj ⟨j.isLt, h⟩
    refine ⟨⟨k, hk⟩, ?_, ?_, hagree⟩
    · cases hx : x ⟨k, hk⟩ <;> cases hy : y ⟨k, hk⟩
      · exact (hne_k (hx.trans hy.symm)).elim
      · exfalso
        have hsx := hsplit ⟨k, hk⟩ x
        have hsy := hsplit ⟨k, hk⟩ y
        have hpre : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k),
            if x j then 0 else 2 ^ (d - 1 - j.1)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k),
              if y j then 0 else 2 ^ (d - 1 - j.1) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_filter.mp hj).2]
        have hty := htail k hk y
        simp only [hx, hy, ↓reduceIte, Bool.false_eq_true, add_zero] at hsx hsy
        omega
      · rfl
      · exact (hne_k (hx.trans hy.symm)).elim
    · cases hx : x ⟨k, hk⟩ <;> cases hy : y ⟨k, hk⟩
      · exact (hne_k (hx.trans hy.symm)).elim
      · exfalso
        have hsx := hsplit ⟨k, hk⟩ x
        have hsy := hsplit ⟨k, hk⟩ y
        have hpre : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k),
            if x j then 0 else 2 ^ (d - 1 - j.1)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k),
              if y j then 0 else 2 ^ (d - 1 - j.1) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_filter.mp hj).2]
        have hty := htail k hk y
        simp only [hx, hy, ↓reduceIte, Bool.false_eq_true, add_zero] at hsx hsy
        omega
      · rfl
      · exact (hne_k (hx.trans hy.symm)).elim
  · rintro ⟨i, hxi, hyi, hagree⟩
    have hsx := hsplit i x
    have hsy := hsplit i y
    have hpre : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1),
        if x j then 0 else 2 ^ (d - 1 - j.1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1),
          if y j then 0 else 2 ^ (d - 1 - j.1) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_filter.mp hj).2]
    have htx := htail i.1 i.isLt x
    simp only [hxi, hyi, ↓reduceIte, Bool.false_eq_true, add_zero] at hsx hsy
    omega

/-- Injective `ℕ`-valued simplicial order encoding on `Q_d`: smaller Hamming weight comes first,
with ties broken lexicographically (`true` before `false` at the first differing coordinate). -/
def simCode {d : ℕ} (x : Fin d → Bool) : ℕ :=
  hammingWeight x * 2 ^ d + lexCode x

theorem simCode_lt_iff {d : ℕ} (x y : Fin d → Bool) :
    simCode x < simCode y ↔
      hammingWeight x < hammingWeight y ∨
        (hammingWeight x = hammingWeight y ∧ lexCode x < lexCode y) := by
  unfold simCode
  have hx := lexCode_lt x
  have hy := lexCode_lt y
  have hpow : 0 < 2 ^ d := pow_pos (by norm_num) d
  constructor
  · intro hlt
    by_cases hw : hammingWeight x < hammingWeight y
    · exact Or.inl hw
    · by_cases hweq : hammingWeight x = hammingWeight y
      · rw [hweq] at hlt; exact Or.inr ⟨hweq, by linarith⟩
      · exfalso
        have : hammingWeight y + 1 ≤ hammingWeight x := by omega
        have : hammingWeight y * 2 ^ d + 2 ^ d ≤ hammingWeight x * 2 ^ d := by nlinarith
        omega
  · rintro (hw | ⟨hweq, hl⟩)
    · have : hammingWeight x * 2 ^ d + 2 ^ d ≤ hammingWeight y * 2 ^ d := by nlinarith
      omega
    · rw [hweq]; linarith

private theorem simCode_injective (d : ℕ) : Function.Injective (@simCode d) := by
  intro x y heq
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < d, x ⟨k, hk⟩ ≠ y ⟨k, hk⟩ := by
    by_contra hall; push Not at hall
    exact hne (funext fun j ↦ hall j.1 j.isLt)
  let k := Nat.find hex
  rcases Nat.find_spec hex with ⟨hk, hne_k⟩
  have hagree : ∀ j : Fin d, j.1 < k → x j = y j := fun j hj ↦ by
    by_contra h; exact Nat.find_min hex hj ⟨j.isLt, h⟩
  have hlex : lexCode x < lexCode y ∨ lexCode y < lexCode x := by
    cases hx : x ⟨k, hk⟩ <;> cases hy : y ⟨k, hk⟩
    · exact (hne_k (hx.trans hy.symm)).elim
    · exact Or.inr ((lexCode_lt_iff y x).mpr ⟨⟨k, hk⟩, hy, hx, fun j hj ↦ (hagree j hj).symm⟩)
    · exact Or.inl ((lexCode_lt_iff x y).mpr ⟨⟨k, hk⟩, hx, hy, hagree⟩)
    · exact (hne_k (hx.trans hy.symm)).elim
  have hwx := lexCode_lt x
  have hwy := lexCode_lt y
  have hpow : 0 < 2 ^ d := pow_pos (by norm_num) d
  unfold simCode at heq
  have hw_eq : hammingWeight x = hammingWeight y := by
    by_contra hne_w
    rcases lt_or_gt_of_ne hne_w with h | h
    · have : hammingWeight x * 2 ^ d + 2 ^ d ≤ hammingWeight y * 2 ^ d := by nlinarith
      omega
    · have : hammingWeight y * 2 ^ d + 2 ^ d ≤ hammingWeight x * 2 ^ d := by nlinarith
      omega
  rw [hw_eq] at heq
  omega

/-- The `m`-element initial segment of `Q_d` in simplicial order (`0 ≤ m ≤ 2^d`), defined by taking
the `m` vertices with smallest `simCode`. -/
def simInitSeg (d m : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x : Fin d → Bool ↦
    (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x).card < m

private theorem simRank_bijective (d : ℕ) :
    Function.Bijective (fun x : Fin d → Bool ↦
      (⟨(Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x).card, by
        have hlt : (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x).card <
            (Finset.univ : Finset (Fin d → Bool)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            fun heq ↦ ?_⟩)
          have hx : x ∈ Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x := by
            rw [heq]; exact Finset.mem_univ x
          exact lt_irrefl _ (Finset.mem_filter.mp hx).2
        simpa using hlt⟩ : Fin (2 ^ d))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ heq ↦ ?_, by simp⟩
  have hcard : (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₁).card =
      (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₂).card :=
    congrArg Fin.val heq
  by_contra hne
  have hcode : simCode x₁ ≠ simCode x₂ := fun h ↦ hne (simCode_injective d h)
  rcases lt_or_gt_of_ne hcode with hlt | hgt
  · have hss : (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₁) ⊂
        (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₂) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hy).2 hlt⟩, fun h ↦ ?_⟩
      have hx₁ : x₁ ∈ Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₁ := by
        rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp hx₁).2
    have := Finset.card_lt_card hss; omega
  · have hss : (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₂) ⊂
        (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₁) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hy).2 hgt⟩, fun h ↦ ?_⟩
      have hx₂ : x₂ ∈ Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x₂ := by
        rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp hx₂).2
    have := Finset.card_lt_card hss; omega

theorem card_simInitSeg (d m : ℕ) (hm : m ≤ 2 ^ d) :
    (simInitSeg d m).card = m := by
  let rank : (Fin d → Bool) ≃ Fin (2 ^ d) := Equiv.ofBijective _ (simRank_bijective d)
  have heq : simInitSeg d m = (Finset.range m).attach.image fun k ↦
      rank.symm ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ := by
    ext x
    simp only [simInitSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    constructor
    · intro hlt
      refine ⟨(rank x).1, Finset.mem_range.mpr hlt, ?_⟩
      have : (⟨(rank x).1, by omega⟩ : Fin (2 ^ d)) = rank x := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · rintro ⟨k, hk, rfl⟩
      have h1 : (rank (rank.symm ⟨k, by have := Finset.mem_range.mp hk; omega⟩)).1 = k := by
        simp
      change (rank (rank.symm ⟨k, by have := Finset.mem_range.mp hk; omega⟩)).1 < m
      rw [h1]
      exact Finset.mem_range.mp hk
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b h; exact Subtype.ext (congrArg Fin.val (rank.symm.injective h))

theorem simInitSeg_downward {d m : ℕ} {x y : Fin d → Bool}
    (hy : y ∈ simInitSeg d m) (hlt : simCode x < simCode y) : x ∈ simInitSeg d m := by
  simp only [simInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  have hsub : (Finset.univ.filter fun z : Fin d → Bool ↦ simCode z < simCode x) ⊆
      Finset.univ.filter fun z : Fin d → Bool ↦ simCode z < simCode y := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hy

private theorem simInitSeg_mono {d m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    simInitSeg d m₁ ⊆ simInitSeg d m₂ := fun _ hx ↦
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 h⟩

private theorem eq_simInitSeg_of_downward {d : ℕ} (A : Finset (Fin d → Bool))
    (hdown : ∀ x y : Fin d → Bool, y ∈ A → simCode x < simCode y → x ∈ A) :
    A = simInitSeg d A.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hss : (Finset.univ.filter fun y : Fin d → Bool ↦ simCode y < simCode x) ⊂ A := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy ↦ hdown y x hx (Finset.mem_filter.mp hy).2, fun h ↦ ?_⟩
      rw [← h] at hx
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
    exact Finset.card_lt_card hss
  · have hle : A.card ≤ 2 ^ d := (Finset.card_le_univ A).trans (by simp)
    rw [card_simInitSeg d A.card hle]

/-- Closed neighborhood `N[A] = A ∪ δ A` in `Q_d`. -/
def closedNbhd {d : ℕ} (A : Finset (Fin d → Bool)) : Finset (Fin d → Bool) :=
  A ∪ vertexBoundary (hypercubeGraph d) A

theorem mem_closedNbhd_iff {d : ℕ} (A : Finset (Fin d → Bool)) (y : Fin d → Bool) :
    y ∈ closedNbhd A ↔ y ∈ A ∨ ∃ x ∈ A, (hypercubeGraph d).Adj x y := by
  unfold closedNbhd
  rw [Finset.mem_union, mem_vertexBoundary_iff]
  by_cases hy : y ∈ A
  · simp [hy]
  · simp [hy]

theorem card_closedNbhd_eq {d : ℕ} (A : Finset (Fin d → Bool)) :
    (closedNbhd A).card = A.card + (vertexBoundary (hypercubeGraph d) A).card := by
  unfold closedNbhd
  rw [Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro y hy hbd
  exact (mem_vertexBoundary_iff.mp hbd).1 hy

/-- **(F1)** The closed neighborhood of any simplicial initial segment is again a simplicial initial
segment! -/
private theorem closedNbhd_simInitSeg_downward (d m : ℕ) :
    ∀ x y : Fin d → Bool, y ∈ closedNbhd (simInitSeg d m) →
      simCode x < simCode y → x ∈ closedNbhd (simInitSeg d m) := by
  intro z y hy hlt
  rw [mem_closedNbhd_iff] at hy ⊢
  rcases hy with hyI | ⟨x, hxI, hxy⟩
  · exact Or.inl (simInitSeg_downward hyI hlt)
  · rcases (simCode_lt_iff z y).mp hlt with hw_lt | ⟨hw_eq, hlex_lt⟩
    · rcases (adj_iff_exists_flipBit x y).mp hxy with ⟨j, rfl⟩
      cases hxj : x j
      · have hwy := hammingWeight_flipBit_false x j hxj
        have hw_le : hammingWeight z ≤ hammingWeight x := by omega
        rcases hw_le.eq_or_lt with hzx_eq | hzx_lt
        · -- `w(z) = w(x)` and `y = flipBit x j` (`x j = false`)
          -- If `z` has `w(z) = 0`, `z = x ∈ I`; otherwise check `simCode z ≤ simCode x`?
          -- Actually `z` might satisfy `simCode x < simCode z`, wait: if `w(z) = w(x) ≥ 1`, then
          -- flipping any `true` bit of `z` gives `u` with `w(u) = w(x) - 1 < w(x)`, so `u ∈ I`
          -- and `Adj u z`, hence `z ∈ closedNbhd I`!!
          by_cases hwx0 : hammingWeight x = 0
          · have hzx0 : hammingWeight z = 0 := by omega
            have hzeq : z = x := funext fun i ↦ by
              have h1 : z i = false := by
                by_contra h; push Not at h
                have : 0 < hammingWeight z := Finset.card_pos.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩
                omega
              have h2 : x i = false := by
                by_contra h; push Not at h
                have : 0 < hammingWeight x := Finset.card_pos.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩
                omega
              rw [h1, h2]
            exact Or.inl (hzeq ▸ hxI)
          · have hzp : 0 < hammingWeight z := by omega
            obtain ⟨t, ht⟩ := Finset.card_pos.mp hzp
            have hzt : z t = true := (Finset.mem_filter.mp ht).2
            let u := flipBit z t
            have hwu : hammingWeight u < hammingWeight x := by
              have := hammingWeight_flipBit_true z t hzt; dsimp only [u]; omega
            have huI : u ∈ simInitSeg d m :=
              simInitSeg_downward hxI ((simCode_lt_iff u x).mpr (Or.inl hwu))
            exact Or.inr ⟨u, huI, (flipBit_adj z t).symm⟩
        · exact Or.inl (simInitSeg_downward hxI ((simCode_lt_iff z x).mpr (Or.inl hzx_lt)))
      · have hwy := hammingWeight_flipBit_true x j hxj
        have hzx_lt : hammingWeight z < hammingWeight x := by omega
        exact Or.inl (simInitSeg_downward hxI ((simCode_lt_iff z x).mpr (Or.inl hzx_lt)))
    · -- Same Hamming weight `w(z) = w(y)`, `lexCode z < lexCode y`
      rcases (adj_iff_exists_flipBit x y).mp hxy with ⟨j, rfl⟩
      cases hxj : x j
      · -- `y = x ∪ {j}` (`w(y) = w(x) + 1 ≥ 1`). Let `l` be the LARGEST `true` bit of `z`!
        have hwy := hammingWeight_flipBit_false x j hxj
        have hzp : 0 < hammingWeight z := by omega
        have hne : (Finset.univ.filter fun t : Fin d ↦ z t = true).Nonempty :=
          Finset.card_pos.mp hzp
        let l : Fin d := (Finset.univ.filter fun t : Fin d ↦ z t = true).max' hne
        have hzl : z l = true := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have hl_max : ∀ t : Fin d, z t = true → t.1 ≤ l.1 := fun t ht ↦
          Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        let z' := flipBit z l
        have hwz' : hammingWeight z' = hammingWeight x := by
          have := hammingWeight_flipBit_true z l hzl; dsimp only [z']; omega
        have hle_code : simCode z' ≤ simCode x := by
          by_cases heq : z' = x
          · rw [heq]
          · apply le_of_lt
            rw [simCode_lt_iff]; right; refine ⟨hwz', (lexCode_lt_iff z' x).mpr ?_⟩
            rcases (lexCode_lt_iff z (flipBit x j)).mp hlex_lt with ⟨i, hzi, hyi, hagree⟩
            have hli : i.1 ≤ l.1 := hl_max i hzi
            by_cases hjlt : j.1 < i.1
            · -- `j < i`: on `< j`, `z' = z = y = x`; at `j`, `z' j = true`, `x j = false`.
              refine ⟨j, ?_, hxj, fun t ht ↦ ?_⟩
              · have hjl : j ≠ l := fun h ↦ by subst h; omega
                have hzj : z j = flipBit x j j := hagree j hjlt
                simp only [z', flipBit, Function.update_of_ne hjl, hzj, Function.update_self, hxj]
                rfl
              · have htl : t ≠ l := fun h ↦ by subst h; omega
                have htj : t ≠ j := fun h ↦ by subst h; omega
                have hzt := hagree t (lt_trans ht hjlt)
                simp only [z', flipBit, Function.update_of_ne htl, hzt, Function.update_of_ne htj]
            · -- `i ≤ j`: note `j ≠ i` since `flipBit x j i = false` while `flipBit x j j = true`!
              have hji : j ≠ i := fun h ↦ by
                subst h; simp [flipBit, hxj] at hyi
              have hij : i.1 < j.1 := by have := Fin.val_ne_of_ne hji; omega
              by_cases hlt_il : i.1 < l.1
              · refine ⟨i, ?_, ?_, fun t ht ↦ ?_⟩
                · have hil : i ≠ l := fun h ↦ by subst h; omega
                  simp [z', flipBit, Function.update_of_ne hil, hzi]
                · simp only [flipBit, Function.update_of_ne hji.symm] at hyi
                  exact hyi
                · have htl : t ≠ l := fun h ↦ by subst h; omega
                  have htj : t ≠ j := fun h ↦ by subst h; omega
                  have hzt := hagree t ht
                  simp only [z', flipBit, Function.update_of_ne htl, hzt, Function.update_of_ne htj]
              · -- `l = i`: then `z' = x` contradicts `heq`!
                exfalso; apply heq
                have hli_eq : l = i := Fin.ext (by omega)
                subst hli_eq
                -- `z` agrees with `flipBit x j` on `< l`, `z l = true`, `z t = false` for `t > l`.
                -- Since `w(z) = w(flipBit x j)` and `flipBit x j l = false`, `flipBit x j` has
                -- `j > l` as its unique `true` bit on `> l`, so `x` has no `true` bits on `≥ l`.
                have hsub_x : (Finset.univ.filter fun t : Fin d ↦ x t = true) ⊆
                    Finset.univ.filter fun t : Fin d ↦ z' t = true := by
                  intro t ht
                  have hxt := (Finset.mem_filter.mp ht).2
                  have htj : t ≠ j := fun h ↦ by
                    subst h; rw [hxj] at hxt; exact Bool.false_ne_true hxt
                  have htl : t ≠ l := fun h ↦ by
                    subst h
                    simp only [flipBit, Function.update_of_ne htj] at hyi
                    rw [hxt] at hyi; exact Bool.false_ne_true.symm hyi
                  by_cases hlt_t : t.1 < l.1
                  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    have hzt := hagree t hlt_t
                    simp only [z', flipBit, Function.update_of_ne htl, hzt,
                      Function.update_of_ne htj, hxt]
                  · -- `l < t`: then `flipBit x j` has BOTH `t` and `j` as `true` bits `> l`,
                    -- making `w(flipBit x j) ≥ w(z) + 1`, contradiction!
                    exfalso
                    have hsub_z : (Finset.univ.filter fun r : Fin d ↦ z' r = true) ⊆
                        (Finset.univ.filter fun r : Fin d ↦ x r = true).erase t := by
                      intro r hr
                      have hzr := (Finset.mem_filter.mp hr).2
                      have hrl : r ≠ l := fun h ↦ by
                        subst h; simp [z', flipBit, hzl] at hzr
                      simp only [z', flipBit, Function.update_of_ne hrl] at hzr
                      have hrlt : r.1 < l.1 := by
                        have := hl_max r hzr; have := Fin.val_ne_of_ne hrl; omega
                      have hrj : r ≠ j := fun h ↦ by subst h; omega
                      have hrt : r ≠ t := fun h ↦ by subst h; omega
                      refine Finset.mem_erase.mpr
                        ⟨hrt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                      have := hagree r hrlt
                      simp only [flipBit, Function.update_of_ne hrj] at this
                      rwa [← this]
                    have hle_c := Finset.card_le_card hsub_z
                    rw [Finset.card_erase_of_mem ht] at hle_c
                    have hpos_x : 0 < hammingWeight x := Finset.card_pos.mpr ⟨t, ht⟩
                    unfold hammingWeight at hwz' hpos_x
                    omega
                have heq_f := Finset.eq_of_subset_of_card_le hsub_x
                  (by unfold hammingWeight at hwz'; omega)
                refine funext fun t ↦ ?_
                have hmem : (x t = true) ↔ (z' t = true) := by
                  have := Finset.ext_iff.mp heq_f t
                  simpa using this
                cases h1 : x t <;> cases h2 : z' t <;> simp_all
        have hz'I : z' ∈ simInitSeg d m := by
          rcases hle_code.eq_or_lt with heq_c | hlt_c
          · rw [simCode_injective d heq_c]; exact hxI
          · exact simInitSeg_downward hxI hlt_c
        exact Or.inr ⟨z', hz'I, (flipBit_adj z l).symm⟩
      · -- `y = flipBit x j` with `x j = true`, so `w(z) = w(y) = w(x) - 1 < w(x)` -> `z ∈ I`!
        have hwy := hammingWeight_flipBit_true x j hxj
        exact Or.inl (simInitSeg_downward hxI ((simCode_lt_iff z x).mpr (Or.inl (by omega))))

private theorem closedNbhd_simInitSeg_eq (d m : ℕ) :
    closedNbhd (simInitSeg d m) = simInitSeg d (closedNbhd (simInitSeg d m)).card :=
  eq_simInitSeg_of_downward _ (closedNbhd_simInitSeg_downward d m)

/-- Delete coordinate `i : Fin (d + 1)` from `x : Fin (d + 1) → Bool`. -/
private def dropCoord {d : ℕ} (i : Fin (d + 1)) (x : Fin (d + 1) → Bool) (j : Fin d) : Bool :=
  x (i.succAbove j)

/-- Insert bit `b` at coordinate `i : Fin (d + 1)` into `y : Fin d → Bool`. -/
private def insCoord {d : ℕ} (i : Fin (d + 1)) (b : Bool) (y : Fin d → Bool) :
    Fin (d + 1) → Bool :=
  Fin.insertNth i b y

private theorem dropCoord_insCoord {d : ℕ} (i : Fin (d + 1)) (b : Bool) (y : Fin d → Bool) :
    dropCoord i (insCoord i b y) = y := funext fun j ↦ by
  simp [dropCoord, insCoord]

private theorem insCoord_apply_self {d : ℕ} (i : Fin (d + 1)) (b : Bool) (y : Fin d → Bool) :
    insCoord i b y i = b := by simp [insCoord]

private theorem insCoord_dropCoord {d : ℕ} (i : Fin (d + 1)) (x : Fin (d + 1) → Bool) :
    insCoord i (x i) (dropCoord i x) = x := funext fun k ↦ by
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simp [insCoord]
  · simp [insCoord, dropCoord]

private theorem insCoord_injective {d : ℕ} (i : Fin (d + 1)) (b : Bool) :
    Function.Injective (insCoord i b) := fun y₁ y₂ h ↦ by
  have := congrArg (dropCoord i) h
  rwa [dropCoord_insCoord, dropCoord_insCoord] at this

private theorem hammingWeight_insCoord {d : ℕ} (i : Fin (d + 1)) (b : Bool) (y : Fin d → Bool) :
    hammingWeight (insCoord i b y) = hammingWeight y + (if b then 1 else 0) := by
  unfold hammingWeight
  let s : Finset (Fin (d + 1)) := Finset.univ.filter fun k ↦ insCoord i b y k = true
  have hpart : s = (Finset.univ.filter fun j : Fin d ↦ y j = true).map i.succAboveEmb ∪
      (if b then {i} else ∅) := by
    ext k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
    · by_cases hb : b = true <;> simp [s, insCoord, hb, Fin.succAbove_ne]
    · by_cases hb : b = true <;>
        simp [s, insCoord, hb, Fin.succAbove_ne, (Fin.succAbove_right_injective).eq_iff]
  change s.card = _
  rw [hpart, Finset.card_union_of_disjoint]
  · rw [Finset.card_map]; split_ifs <;> simp
  · rw [Finset.disjoint_left]; intro k hk
    rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩
    split_ifs
    · simp [Fin.succAbove_ne]
    · simp

/-- Deleting a coordinate `i` where `x i = y i` strictly preserves the simplicial order! -/
private theorem simCode_insCoord_lt_iff {d : ℕ} (i : Fin (d + 1)) (b : Bool)
    (y₁ y₂ : Fin d → Bool) :
    simCode (insCoord i b y₁) < simCode (insCoord i b y₂) ↔ simCode y₁ < simCode y₂ := by
  rw [simCode_lt_iff, simCode_lt_iff, hammingWeight_insCoord, hammingWeight_insCoord]
  have hlex : lexCode (insCoord i b y₁) < lexCode (insCoord i b y₂) ↔ lexCode y₁ < lexCode y₂ := by
    rw [lexCode_lt_iff, lexCode_lt_iff]
    constructor
    · rintro ⟨k, hk1, hk2, hagree⟩
      have hki : k ≠ i := fun h ↦ by
        subst h
        have h1 : b = true := by simpa [insCoord] using hk1
        have h2 : b = false := by simpa [insCoord] using hk2
        exact Bool.false_ne_true (h2.symm.trans h1)
      rcases Fin.exists_succAbove_eq hki with ⟨j, rfl⟩
      refine ⟨j, by simpa [insCoord] using hk1, by simpa [insCoord] using hk2, fun r hr ↦ ?_⟩
      have hlt : (i.succAbove r).1 < (i.succAbove j).1 := Fin.succAbove_lt_succAbove_iff.mpr hr
      simpa [insCoord] using hagree (i.succAbove r) hlt
    · rintro ⟨j, hj1, hj2, hagree⟩
      refine ⟨i.succAbove j, by simpa [insCoord] using hj1, by simpa [insCoord] using hj2,
        fun k hk ↦ ?_⟩
      refine Fin.succAboveCases i (by simp [insCoord]) (fun r hr ↦ ?_) k hk
      have hlt : r.1 < j.1 := Fin.succAbove_lt_succAbove_iff.mp hr
      simpa [insCoord] using hagree r hlt
  simp only [hlex, add_lt_add_iff_right, add_left_inj]

/-- Codimension-1 compression `C_i A` of `A ⊆ Q_{d + 1}` along coordinate `i`: replaces each
`b`-slice (`b ∈ {false, true}`) by the `d`-dimensional simplicial initial segment of the same size.
-/
private def compress {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    Finset (Fin (d + 1) → Bool) :=
  let A₀ := (A.filter fun x ↦ x i = false).image (dropCoord i)
  let A₁ := (A.filter fun x ↦ x i = true).image (dropCoord i)
  (simInitSeg d A₀.card).image (insCoord i false) ∪
    (simInitSeg d A₁.card).image (insCoord i true)

private theorem card_compress {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    (compress i A).card = A.card := by
  unfold compress
  have hdisj : Disjoint
      ((simInitSeg d ((A.filter fun x ↦ x i = false).image (dropCoord i)).card).image
        (insCoord i false))
      ((simInitSeg d ((A.filter fun x ↦ x i = true).image (dropCoord i)).card).image
        (insCoord i true)) := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    rcases Finset.mem_image.mp h0 with ⟨y₀, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨y₁, _, heq⟩
    have := congrArg (fun f : Fin (d + 1) → Bool ↦ f i) heq
    simp [insCoord] at this
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (insCoord_injective i false),
    Finset.card_image_of_injective _ (insCoord_injective i true)]
  have hle0 : ((A.filter fun x ↦ x i = false).image (dropCoord i)).card ≤ 2 ^ d :=
    (Finset.card_le_univ _).trans (by simp)
  have hle1 : ((A.filter fun x ↦ x i = true).image (dropCoord i)).card ≤ 2 ^ d :=
    (Finset.card_le_univ _).trans (by simp)
  rw [card_simInitSeg d _ hle0, card_simInitSeg d _ hle1]
  have hinj0 : Set.InjOn (dropCoord i) (A.filter fun x ↦ x i = false : Set _) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    rw [← insCoord_dropCoord i x₁, ← insCoord_dropCoord i x₂, h1, h2, heq]
  have hinj1 : Set.InjOn (dropCoord i) (A.filter fun x ↦ x i = true : Set _) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    rw [← insCoord_dropCoord i x₁, ← insCoord_dropCoord i x₂, h1, h2, heq]
  rw [Finset.card_image_of_injOn hinj0, Finset.card_image_of_injOn hinj1]
  have hdisjA : Disjoint (A.filter fun x ↦ x i = false) (A.filter fun x ↦ x i = true) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact Bool.false_ne_true ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunionA : (A.filter fun x ↦ x i = false) ∪ (A.filter fun x ↦ x i = true) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
  rw [← Finset.card_union_of_disjoint hdisjA, hunionA]

private theorem sum_simCode_compress_lt {d : ℕ} (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool))
    (hne : compress i A ≠ A) :
    (∑ x ∈ compress i A, simCode x) < ∑ x ∈ A, simCode x := by
  -- Helper: on any slice `b`, replacing `S` by `simInitSeg d S.card` does not increase
  -- `∑ y ∈ S, simCode (insCoord i b y)`, and strictly decreases it if `S ≠ simInitSeg d S.card`.
  have hslice : ∀ (b : Bool) (S : Finset (Fin d → Bool)),
      (∑ y ∈ simInitSeg d S.card, simCode (insCoord i b y)) ≤
        ∑ y ∈ S, simCode (insCoord i b y) ∧
      (simInitSeg d S.card ≠ S →
        (∑ y ∈ simInitSeg d S.card, simCode (insCoord i b y)) <
          ∑ y ∈ S, simCode (insCoord i b y)) := by
    intro b S
    set I := simInitSeg d S.card
    have hI_card : I.card = S.card :=
      card_simInitSeg d S.card ((Finset.card_le_univ S).trans (by simp))
    have hdiff_card : (I \ S).card = (S \ I).card := by
      have h1 := Finset.card_sdiff_add_card_inter I S
      have h2 := Finset.card_sdiff_add_card_inter S I
      rw [Finset.inter_comm] at h2
      omega
    have hsplitI : (∑ y ∈ I, simCode (insCoord i b y)) =
        (∑ y ∈ I \ S, simCode (insCoord i b y)) + (∑ y ∈ I ∩ S, simCode (insCoord i b y)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
    have hsplitS : (∑ y ∈ S, simCode (insCoord i b y)) =
        (∑ y ∈ S \ I, simCode (insCoord i b y)) + (∑ y ∈ I ∩ S, simCode (insCoord i b y)) := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S I),
        Finset.sdiff_union_inter]
    have hlt_all : ∀ u ∈ I \ S, ∀ v ∈ S \ I,
        simCode (insCoord i b u) < simCode (insCoord i b v) := by
      intro u hu v hv
      rw [simCode_insCoord_lt_iff]
      have huI := (Finset.mem_sdiff.mp hu).1
      have hvnotI := (Finset.mem_sdiff.mp hv).2
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with heq | hlt
      · exact hvnotI (simCode_injective d heq ▸ huI)
      · exact hvnotI (simInitSeg_downward huI hlt)
    by_cases hneI : I = S
    · rw [hneI]; exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
    · have hnonempty : (I \ S).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hneI (Finset.eq_of_subset_of_card_le hemp hI_card.ge)
      have hnonempty2 : (S \ I).Nonempty := Finset.card_pos.mp (by
        rw [← hdiff_card]; exact hnonempty.card_pos)
      let M := (I \ S).sup' hnonempty (fun u ↦ simCode (insCoord i b u))
      have h1 : ∑ u ∈ I \ S, simCode (insCoord i b u) ≤ (I \ S).card * M := by
        calc ∑ u ∈ I \ S, simCode (insCoord i b u)
            ≤ ∑ _u ∈ I \ S, M :=
              Finset.sum_le_sum fun u hu ↦ Finset.le_sup' (f := fun u ↦ simCode (insCoord i b u)) hu
          _ = (I \ S).card * M := by simp
      have h2 : (S \ I).card * (M + 1) ≤ ∑ v ∈ S \ I, simCode (insCoord i b v) := by
        calc (S \ I).card * (M + 1)
            = ∑ _v ∈ S \ I, (M + 1) := by simp
          _ ≤ ∑ v ∈ S \ I, simCode (insCoord i b v) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hM_lt : M < simCode (insCoord i b v) :=
                (Finset.sup'_lt_iff hnonempty).mpr fun u hu ↦ hlt_all u hu v hv
              omega
      have hstrict : (∑ u ∈ I \ S, simCode (insCoord i b u)) <
          ∑ v ∈ S \ I, simCode (insCoord i b v) := by
        have hpos : 0 < (I \ S).card := hnonempty.card_pos
        rw [hdiff_card] at h1 hpos
        nlinarith
      exact ⟨by omega, fun _ ↦ by omega⟩
  -- Decompose both `A` and `compress i A` into `false` and `true` slices
  let S₀ := (A.filter fun x ↦ x i = false).image (dropCoord i)
  let S₁ := (A.filter fun x ↦ x i = true).image (dropCoord i)
  have hA_eq : A = S₀.image (insCoord i false) ∪ S₁.image (insCoord i true) := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx
      cases hxi : x i
      · exact Or.inl ⟨dropCoord i x, ⟨x, ⟨hx, hxi⟩, rfl⟩, by rw [← hxi, insCoord_dropCoord]⟩
      · exact Or.inr ⟨dropCoord i x, ⟨x, ⟨hx, hxi⟩, rfl⟩, by rw [← hxi, insCoord_dropCoord]⟩
    · rintro (⟨y, ⟨x', ⟨hx', hxi'⟩, rfl⟩, rfl⟩ | ⟨y, ⟨x', ⟨hx', hxi'⟩, rfl⟩, rfl⟩)
      · rwa [← hxi', insCoord_dropCoord]
      · rwa [← hxi', insCoord_dropCoord]
  have hsum_split : ∀ (T₀ T₁ : Finset (Fin d → Bool)),
      (∑ x ∈ T₀.image (insCoord i false) ∪ T₁.image (insCoord i true), simCode x) =
      (∑ y ∈ T₀, simCode (insCoord i false y)) + (∑ y ∈ T₁, simCode (insCoord i true y)) := by
    intro T₀ T₁
    have hdisj : Disjoint (T₀.image (insCoord i false)) (T₁.image (insCoord i true)) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      have := congrArg (fun f : Fin (d + 1) → Bool ↦ f i) heq
      simp [insCoord] at this
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ insCoord_injective i false h),
      Finset.sum_image (fun _ _ _ _ h ↦ insCoord_injective i true h)]
  have hne_or : simInitSeg d S₀.card ≠ S₀ ∨ simInitSeg d S₁.card ≠ S₁ := by
    by_contra hall; push Not at hall
    apply hne
    unfold compress
    change (simInitSeg d S₀.card).image (insCoord i false) ∪
        (simInitSeg d S₁.card).image (insCoord i true) = A
    rw [hall.1, hall.2, ← hA_eq]
  have hs0 := hslice false S₀
  have hs1 := hslice true S₁
  have hL : (∑ x ∈ compress i A, simCode x) =
      (∑ y ∈ simInitSeg d S₀.card, simCode (insCoord i false y)) +
      (∑ y ∈ simInitSeg d S₁.card, simCode (insCoord i true y)) := hsum_split _ _
  have hR : (∑ x ∈ A, simCode x) =
      (∑ y ∈ S₀, simCode (insCoord i false y)) + (∑ y ∈ S₁, simCode (insCoord i true y)) := by
    conv_lhs => rw [hA_eq]
    exact hsum_split S₀ S₁
  rcases hne_or with h0 | h1
  · have := hs0.2 h0; omega
  · have := hs1.2 h1; omega

/-- **(F2)** Given Harper in dimension `d`, codimension-1 compression `compress i A` in dimension
`d + 1` never increases the closed neighborhood size `|N[A]|`. -/
private theorem card_closedNbhd_compress_le {d : ℕ}
    (ih : ∀ B : Finset (Fin d → Bool),
      (closedNbhd (simInitSeg d B.card)).card ≤ (closedNbhd B).card)
    (i : Fin (d + 1)) (A : Finset (Fin (d + 1) → Bool)) :
    (closedNbhd (compress i A)).card ≤ (closedNbhd A).card := by
  let S₀ := (A.filter fun x ↦ x i = false).image (dropCoord i)
  let S₁ := (A.filter fun x ↦ x i = true).image (dropCoord i)
  let I₀ := simInitSeg d S₀.card
  let I₁ := simInitSeg d S₁.card
  -- Slice characterization of `closedNbhd` along coordinate `i`
  have hslice_nbhd : ∀ (T₀ T₁ : Finset (Fin d → Bool)),
      closedNbhd (T₀.image (insCoord i false) ∪ T₁.image (insCoord i true)) =
      (closedNbhd T₀ ∪ T₁).image (insCoord i false) ∪
      (closedNbhd T₁ ∪ T₀).image (insCoord i true) := by
    intro T₀ T₁
    ext z
    rw [mem_closedNbhd_iff]
    conv_rhs => rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    have hmem_T : ∀ (x : Fin (d + 1) → Bool),
        x ∈ T₀.image (insCoord i false) ∪ T₁.image (insCoord i true) ↔
        (x i = false ∧ dropCoord i x ∈ T₀) ∨ (x i = true ∧ dropCoord i x ∈ T₁) := by
      intro x; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact Or.inl ⟨insCoord_apply_self _ _ _, by rwa [dropCoord_insCoord]⟩
        · exact Or.inr ⟨insCoord_apply_self _ _ _, by rwa [dropCoord_insCoord]⟩
      · rintro (⟨h0, hy⟩ | ⟨h1, hy⟩)
        · exact Or.inl ⟨dropCoord i x, hy, by rw [← h0, insCoord_dropCoord]⟩
        · exact Or.inr ⟨dropCoord i x, hy, by rw [← h1, insCoord_dropCoord]⟩
    have hadj_ins : ∀ (x y : Fin (d + 1) → Bool),
        (hypercubeGraph (d + 1)).Adj x y ↔
        (x i = y i ∧ (hypercubeGraph d).Adj (dropCoord i x) (dropCoord i y)) ∨
        (x i ≠ y i ∧ dropCoord i x = dropCoord i y) := by
      intro x y
      rw [hypercubeGraph_adj_iff, hypercubeGraph_adj_iff]
      constructor
      · rintro ⟨k, hne, hother⟩
        by_cases hki : k = i
        · subst k
          exact Or.inr ⟨hne, funext fun j ↦ hother (i.succAbove j) (Fin.succAbove_ne i j)⟩
        · rcases Fin.exists_succAbove_eq hki with ⟨j, rfl⟩
          exact Or.inl ⟨hother i (Ne.symm hki), j, hne, fun r hr ↦
            hother (i.succAbove r) (fun h ↦ hr (Fin.succAbove_right_injective h))⟩
      · rintro (⟨heq, j, hne, hother⟩ | ⟨hne, hdrop⟩)
        · refine ⟨i.succAbove j, hne, fun k hk ↦ ?_⟩
          refine Fin.succAboveCases i (fun _ ↦ heq) (fun r hr ↦ ?_) k hk
          exact hother r (fun h ↦ hr (congrArg i.succAbove h))
        · refine ⟨i, hne, fun k hk ↦ ?_⟩
          rcases Fin.exists_succAbove_eq hk with ⟨j, rfl⟩
          exact congrFun hdrop j
    cases hzi : z i
    · constructor
      · rintro (hz | ⟨x, hx, hxz⟩)
        · rw [hmem_T] at hz
          rcases hz with ⟨_, h0⟩ | ⟨h1, _⟩
          · refine Or.inl ⟨dropCoord i z, Finset.mem_union_left _ ?_, ?_⟩
            · exact (mem_closedNbhd_iff T₀ _).mpr (Or.inl h0)
            · rw [← hzi, insCoord_dropCoord]
          · rw [hzi] at h1; exact (Bool.false_ne_true h1).elim
        · rw [hmem_T] at hx; rw [hadj_ins] at hxz
          refine Or.inl ⟨dropCoord i z, ?_, by rw [← hzi, insCoord_dropCoord]⟩
          rcases hxz with ⟨hxi, hadj'⟩ | ⟨hne, hdrop⟩
          · rw [hzi] at hxi
            rcases hx with ⟨_, hx0⟩ | ⟨h1, _⟩
            · exact Finset.mem_union_left _ ((mem_closedNbhd_iff T₀ _).mpr (Or.inr ⟨_, hx0, hadj'⟩))
            · rw [hxi] at h1; exact (Bool.false_ne_true h1).elim
          · rcases hx with ⟨h0, _⟩ | ⟨_, hx1⟩
            · exact (hne (h0.trans hzi.symm)).elim
            · exact Finset.mem_union_right _ (hdrop ▸ hx1)
      · rintro (⟨y, hy, hyz⟩ | ⟨y, _, hyz⟩)
        · have hy_eq : y = dropCoord i z := by rw [← hyz, dropCoord_insCoord]
          subst hy_eq
          rcases Finset.mem_union.mp hy with hnb | hy1
          · rcases (mem_closedNbhd_iff T₀ _).mp hnb with hy0 | ⟨u, hu0, huy⟩
            · exact Or.inl ((hmem_T z).mpr (Or.inl ⟨hzi, hy0⟩))
            · refine Or.inr ⟨insCoord i false u, (hmem_T _).mpr (Or.inl ⟨insCoord_apply_self _ _ _,
                by rwa [dropCoord_insCoord]⟩), (hadj_ins _ _).mpr (Or.inl ⟨by simp [insCoord, hzi],
                by rwa [dropCoord_insCoord]⟩)⟩
          · refine Or.inr ⟨insCoord i true (dropCoord i z),
              (hmem_T _).mpr (Or.inr ⟨insCoord_apply_self _ _ _, by rwa [dropCoord_insCoord]⟩),
              (hadj_ins _ _).mpr (Or.inr ⟨by simp [insCoord, hzi], by rw [dropCoord_insCoord]⟩)⟩
        · have := congrArg (fun f : Fin (d + 1) → Bool ↦ f i) hyz
          simp [insCoord, hzi] at this
    · constructor
      · rintro (hz | ⟨x, hx, hxz⟩)
        · rw [hmem_T] at hz
          rcases hz with ⟨h0, _⟩ | ⟨_, h1⟩
          · rw [hzi] at h0; exact (Bool.false_ne_true.symm h0).elim
          · refine Or.inr ⟨dropCoord i z, Finset.mem_union_left _ ?_, ?_⟩
            · exact (mem_closedNbhd_iff T₁ _).mpr (Or.inl h1)
            · rw [← hzi, insCoord_dropCoord]
        · rw [hmem_T] at hx; rw [hadj_ins] at hxz
          refine Or.inr ⟨dropCoord i z, ?_, by rw [← hzi, insCoord_dropCoord]⟩
          rcases hxz with ⟨hxi, hadj'⟩ | ⟨hne, hdrop⟩
          · rw [hzi] at hxi
            rcases hx with ⟨h0, _⟩ | ⟨_, hx1⟩
            · rw [hxi] at h0; exact (Bool.false_ne_true.symm h0).elim
            · exact Finset.mem_union_left _ ((mem_closedNbhd_iff T₁ _).mpr (Or.inr ⟨_, hx1, hadj'⟩))
          · rcases hx with ⟨_, hx0⟩ | ⟨h1, _⟩
            · exact Finset.mem_union_right _ (hdrop ▸ hx0)
            · exact (hne (h1.trans hzi.symm)).elim
      · rintro (⟨y, _, hyz⟩ | ⟨y, hy, hyz⟩)
        · have := congrArg (fun f : Fin (d + 1) → Bool ↦ f i) hyz
          simp [insCoord, hzi] at this
        · have hy_eq : y = dropCoord i z := by rw [← hyz, dropCoord_insCoord]
          subst hy_eq
          rcases Finset.mem_union.mp hy with hnb | hy0
          · rcases (mem_closedNbhd_iff T₁ _).mp hnb with hy1 | ⟨u, hu1, huy⟩
            · exact Or.inl ((hmem_T z).mpr (Or.inr ⟨hzi, hy1⟩))
            · refine Or.inr ⟨insCoord i true u, (hmem_T _).mpr (Or.inr ⟨insCoord_apply_self _ _ _,
                by rwa [dropCoord_insCoord]⟩), (hadj_ins _ _).mpr (Or.inl ⟨by simp [insCoord, hzi],
                by rwa [dropCoord_insCoord]⟩)⟩
          · refine Or.inr ⟨insCoord i false (dropCoord i z),
              (hmem_T _).mpr (Or.inl ⟨insCoord_apply_self _ _ _, by rwa [dropCoord_insCoord]⟩),
              (hadj_ins _ _).mpr (Or.inr ⟨by simp [insCoord, hzi], by rw [dropCoord_insCoord]⟩)⟩
  have hcard_slice : ∀ (U₀ U₁ : Finset (Fin d → Bool)),
      (U₀.image (insCoord i false) ∪ U₁.image (insCoord i true)).card = U₀.card + U₁.card := by
    intro U₀ U₁
    have hdisj : Disjoint (U₀.image (insCoord i false)) (U₁.image (insCoord i true)) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      have := congrArg (fun f : Fin (d + 1) → Bool ↦ f i) heq; simp [insCoord] at this
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (insCoord_injective i false),
      Finset.card_image_of_injective _ (insCoord_injective i true)]
  have hA_eq : A = S₀.image (insCoord i false) ∪ S₁.image (insCoord i true) := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx
      cases hxi : x i
      · exact Or.inl ⟨dropCoord i x, ⟨x, ⟨hx, hxi⟩, rfl⟩, by rw [← hxi, insCoord_dropCoord]⟩
      · exact Or.inr ⟨dropCoord i x, ⟨x, ⟨hx, hxi⟩, rfl⟩, by rw [← hxi, insCoord_dropCoord]⟩
    · rintro (⟨y, ⟨x', ⟨hx', hxi'⟩, rfl⟩, rfl⟩ | ⟨y, ⟨x', ⟨hx', hxi'⟩, rfl⟩, rfl⟩)
      · rwa [← hxi', insCoord_dropCoord]
      · rwa [← hxi', insCoord_dropCoord]
  have hLHS : (closedNbhd (compress i A)).card =
      (closedNbhd I₀ ∪ I₁).card + (closedNbhd I₁ ∪ I₀).card := by
    unfold compress
    rw [hslice_nbhd I₀ I₁, hcard_slice]
  have hRHS : (closedNbhd A).card =
      (closedNbhd S₀ ∪ S₁).card + (closedNbhd S₁ ∪ S₀).card := by
    conv_lhs => rw [hA_eq]
    rw [hslice_nbhd S₀ S₁, hcard_slice]
  -- Initial segments are nested, so `|closedNbhd I₀ ∪ I₁| = max |closedNbhd I₀| |I₁|`!
  have hmax_init : ∀ m₁ m₂ : ℕ, m₁ ≤ 2 ^ d → m₂ ≤ 2 ^ d →
      (simInitSeg d m₁ ∪ simInitSeg d m₂).card = max m₁ m₂ := by
    intro m₁ m₂ hm₁ hm₂
    rcases le_total m₁ m₂ with h | h
    · rw [Finset.union_eq_right.mpr (simInitSeg_mono h), card_simInitSeg d m₂ hm₂, max_eq_right h]
    · rw [Finset.union_eq_left.mpr (simInitSeg_mono h), card_simInitSeg d m₁ hm₁, max_eq_left h]
  have hI0_le : (closedNbhd I₀ ∪ I₁).card ≤ (closedNbhd S₀ ∪ S₁).card := by
    rw [closedNbhd_simInitSeg_eq d S₀.card,
      hmax_init _ _ ((Finset.card_le_univ _).trans (by simp))
        ((Finset.card_le_univ _).trans (by simp))]
    exact max_le ((ih S₀).trans (Finset.card_le_card Finset.subset_union_left))
      (Finset.card_le_card Finset.subset_union_right)
  have hI1_le : (closedNbhd I₁ ∪ I₀).card ≤ (closedNbhd S₁ ∪ S₀).card := by
    rw [closedNbhd_simInitSeg_eq d S₁.card,
      hmax_init _ _ ((Finset.card_le_univ _).trans (by simp))
        ((Finset.card_le_univ _).trans (by simp))]
    exact max_le ((ih S₁).trans (Finset.card_le_card Finset.subset_union_left))
      (Finset.card_le_card Finset.subset_union_right)
  omega

/-- **Harper's Vertex Isoperimetric Theorem (Harper 1966; Section 6.4, `main.tex` L812)**:
among all subsets `A ⊆ Q_d` of a given cardinality, the simplicial initial segment
`simInitSeg d A.card` minimizes the closed neighborhood size `|A ∪ δ A|` (and hence `|δ A|`). -/
theorem harper_vertex_isoperimetric :
    ∀ (d : ℕ) (A : Finset (Fin d → Bool)),
      (closedNbhd (simInitSeg d A.card)).card ≤ (closedNbhd A).card
  | 0, A => by
    have h0 : A = simInitSeg 0 A.card := eq_simInitSeg_of_downward A fun x y hy hlt ↦ by
      have : x = y := funext fun i ↦ i.elim0
      subst this; exact (lt_irrefl _ hlt).elim
    rw [← h0]
  | 1, A => by
    have hcard_le : A.card ≤ 2 := (Finset.card_le_univ A).trans (by simp)
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · have hA : A = ∅ := Finset.card_eq_zero.mp h0
      have hI : simInitSeg 1 0 = ∅ := Finset.card_eq_zero.mp (card_simInitSeg 1 0 (by norm_num))
      rw [h0, hA, hI]
    · have hcl : closedNbhd A = Finset.univ := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        ext y
        simp only [mem_closedNbhd_iff, Finset.mem_univ, iff_true]
        by_cases hyx : y = x
        · exact Or.inl (hyx ▸ hx)
        · refine Or.inr ⟨x, hx, (hypercubeGraph_adj_iff 1 x y).mpr
            ⟨0, fun h ↦ hyx (funext fun j ↦ ?_),
            fun j hj ↦ (hj (Fin.ext (by omega))).elim⟩⟩
          have : j = 0 := Fin.ext (by omega); rw [this, h.symm]
      rw [hcl]
      exact Finset.card_le_univ _
  | d + 2, A => by
    -- Strong induction on the simplicial potential `∑ x ∈ A, simCode x`
    suffices hpot : ∀ (M : ℕ) (B : Finset (Fin (d + 2) → Bool)),
        (∑ x ∈ B, simCode x) ≤ M →
        (closedNbhd (simInitSeg (d + 2) B.card)).card ≤ (closedNbhd B).card from
      hpot _ A le_rfl
    intro M
    induction M with
    | zero =>
      intro B hB
      have hdown : ∀ x y : Fin (d + 2) → Bool, y ∈ B → simCode x < simCode y → x ∈ B := by
        intro x y hy hlt
        have hle := Finset.single_le_sum (f := fun z : Fin (d + 2) → Bool ↦ simCode z)
          (fun _ _ ↦ Nat.zero_le _) hy
        omega
      rw [← eq_simInitSeg_of_downward B hdown]
    | succ M ihM =>
      intro B hB
      by_cases hex_comp : ∃ i : Fin (d + 2), compress i B ≠ B
      · rcases hex_comp with ⟨i, hi⟩
        have hlt := sum_simCode_compress_lt i B hi
        have h1 := ihM (compress i B) (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hB))
        rw [card_compress i B] at h1
        have h2 := card_closedNbhd_compress_le (harper_vertex_isoperimetric (d + 1)) i B
        exact h1.trans h2
      · -- `B` is compressed in ALL `d + 2` directions (`(F3)` stability step)!
        push Not at hex_comp
        by_cases hIeq : B = simInitSeg (d + 2) B.card
        · rw [← hIeq]
        · -- `B` is compressed in all directions, so `B` differs from `simInitSeg (d + 2) B.card`
          -- by a SINGLE complementary adjacent pair `(x, y)` with `y = !x`!
          have hcomp_down : ∀ (i : Fin (d + 2)) (u v : Fin (d + 2) → Bool),
              u i = v i → v ∈ B → simCode u < simCode v → u ∈ B := by
            intro i u v huv hv hlt
            have hBi : compress i B = B := hex_comp i
            rw [← hBi] at hv ⊢
            unfold compress at hv ⊢
            cases hbi : u i
            · have hv0 : v i = false := huv.symm.trans hbi
              rcases Finset.mem_union.mp hv with h0 | h1
              · rcases Finset.mem_image.mp h0 with ⟨y, hy, hy_eq⟩
                have hlt' : simCode (dropCoord i u) < simCode y := by
                  rw [← simCode_insCoord_lt_iff i false, hy_eq]
                  rwa [← hbi, insCoord_dropCoord]
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨dropCoord i u,
                  simInitSeg_downward hy hlt', by rw [← hbi, insCoord_dropCoord]⟩)
              · rcases Finset.mem_image.mp h1 with ⟨_, _, hy_eq⟩
                have := congrArg (fun f : Fin (d + 2) → Bool ↦ f i) hy_eq
                simp [insCoord, hv0] at this
            · have hv1 : v i = true := huv.symm.trans hbi
              rcases Finset.mem_union.mp hv with h0 | h1
              · rcases Finset.mem_image.mp h0 with ⟨_, _, hy_eq⟩
                have := congrArg (fun f : Fin (d + 2) → Bool ↦ f i) hy_eq
                simp [insCoord, hv1] at this
              · rcases Finset.mem_image.mp h1 with ⟨y, hy, hy_eq⟩
                have hlt' : simCode (dropCoord i u) < simCode y := by
                  rw [← simCode_insCoord_lt_iff i true, hy_eq]
                  rwa [← hbi, insCoord_dropCoord]
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨dropCoord i u,
                  simInitSeg_downward hy hlt', by rw [← hbi, insCoord_dropCoord]⟩)
          have hpair_compl : ∀ u v : Fin (d + 2) → Bool,
              u ∉ B → v ∈ B → simCode u < simCode v → v = fun i ↦ !u i := by
            intro u v hu hv hlt
            refine funext fun i ↦ ?_
            cases hui : u i <;> cases hvi : v i
            · exact (hu (hcomp_down i u v (hui.trans hvi.symm) hv hlt)).elim
            · rfl
            · rfl
            · exact (hu (hcomp_down i u v (hui.trans hvi.symm) hv hlt)).elim
          -- Since `B ≠ simInitSeg`, there exist `x ∉ B` and `y ∈ B` with `simCode x < simCode y`
          have hex_inv : ∃ x y : Fin (d + 2) → Bool, x ∉ B ∧ y ∈ B ∧ simCode x < simCode y := by
            by_contra hall; push Not at hall
            apply hIeq
            refine eq_simInitSeg_of_downward B fun u v hv hlt ↦ ?_
            by_contra hu
            have := hall u v hu hv
            omega
          rcases hex_inv with ⟨x, y, hxB, hyB, hxy_lt⟩
          have hy_eq : y = fun i ↦ !x i := hpair_compl x y hxB hyB hxy_lt
          -- Uniqueness: every `z ≠ x` with `simCode z < simCode y` is in `B`, and every `z ≠ y`
          -- with `simCode x < simCode z` is NOT in `B`!
          have hbelow : ∀ z : Fin (d + 2) → Bool, z ≠ x → simCode z < simCode y → z ∈ B := by
            intro z hzx hzlt
            by_contra hzB
            have h1 := hpair_compl z y hzB hyB hzlt
            apply hzx
            refine funext fun i ↦ ?_
            have h2 := congrFun (hy_eq.symm.trans h1) i
            exact Bool.not_inj h2.symm
          have habove : ∀ z : Fin (d + 2) → Bool, z ≠ y → simCode x < simCode z → z ∉ B := by
            intro z hzy hzlt hzB
            have h1 := hpair_compl x z hxB hzB hzlt
            exact hzy (h1.trans hy_eq.symm)
          have hno_between : ∀ z : Fin (d + 2) → Bool,
              ¬(simCode x < simCode z ∧ simCode z < simCode y) := by
            intro z ⟨h1, h2⟩
            have hzx : z ≠ x := fun h ↦ by subst h; exact lt_irrefl _ h1
            have hzy : z ≠ y := fun h ↦ by subst h; exact lt_irrefl _ h2
            exact habove z hzy h1 (hbelow z hzx h2)
          -- Hence `I := (B.erase y) ∪ {x}` is downward closed, so `I = simInitSeg (d + 2) B.card`!
          let I : Finset (Fin (d + 2) → Bool) := insert x (B.erase y)
          have hI_card : I.card = B.card := by
            have hx_not : x ∉ B.erase y := fun h ↦ hxB (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hyB]
            have := Finset.card_pos.mpr ⟨y, hyB⟩
            omega
          have hI_eq : simInitSeg (d + 2) B.card = I := by
            rw [← hI_card]
            refine (eq_simInitSeg_of_downward I fun u v hv hlt ↦ ?_).symm
            have hvu_le : simCode u < simCode y := by
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact lt_trans hlt hxy_lt
              · have hvB := Finset.mem_of_mem_erase hv'
                have hv_ney := Finset.ne_of_mem_erase hv'
                have hv_lt : simCode v < simCode x := by
                  by_contra hge; push Not at hge
                  rcases hge.eq_or_lt with heq | hgt
                  · exact hxB (simCode_injective _ heq ▸ hvB)
                  · exact habove v hv_ney hgt hvB
                exact lt_trans (lt_trans hlt hv_lt) hxy_lt
            by_cases hux : u = x
            · exact hux ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hbelow u hux hvu_le⟩)
              intro huy; subst huy; exact lt_irrefl _ hvu_le
          rw [hI_eq]
          -- Case `d = 0` (`n = 2` vertices? Wait: `d + 2 = 2` -> `Q_2` has 4 vertices!)
          cases d with
          | zero =>
            -- On `Q_2`, `I` has size 2 (`{00, 10}`), `B = {00, 01}`, and `closedNbhd B = univ`.
            have hx_all : (fun _ : Fin 2 ↦ false) ∈ B := by
              have h0 : simCode (fun _ : Fin 2 ↦ false) < simCode y := by
                have hw0 : hammingWeight (fun _ : Fin 2 ↦ false) = 0 := by simp [hammingWeight]
                have hwy : 0 < hammingWeight y := by
                  by_contra h; push Not at h
                  have hy0 : y = fun _ ↦ false := funext fun i ↦ by
                    by_contra ht; push Not at ht
                    have : 0 < hammingWeight y := Finset.card_pos.mpr
                      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ht⟩⟩
                    omega
                  have hx1 : x = fun _ ↦ true := funext fun i ↦ by
                    have := congrFun hy_eq i
                    rw [hy0] at this; cases hxi : x i <;> simp [hxi] at this ⊢
                  have hlt := (simCode_lt_iff x y).mp hxy_lt
                  have hwx : hammingWeight x = 2 := by simp [hx1, hammingWeight]
                  omega
                exact (simCode_lt_iff _ _).mpr (Or.inl (by omega))
              by_cases hx0 : (fun _ : Fin 2 ↦ false) = x
              · exfalso
                -- If `x = 00`, `y = 11`, then `10` lies strictly between `x` and `y`!
                have hy1 : y = fun _ ↦ true := funext fun i ↦ by rw [hy_eq, ← hx0]; rfl
                let z : Fin 2 → Bool := fun i ↦ decide (i.1 = 0)
                have hwz : hammingWeight z = 1 := by decide
                have hwx : hammingWeight x = 0 := by rw [← hx0]; decide
                have hwy : hammingWeight y = 2 := by rw [hy1]; decide
                exact hno_between z ⟨(simCode_lt_iff _ _).mpr (Or.inl (by omega)),
                  (simCode_lt_iff _ _).mpr (Or.inl (by omega))⟩
              · exact hbelow _ hx0 h0
            have hclB : closedNbhd B = Finset.univ := by
              ext z
              simp only [mem_closedNbhd_iff, Finset.mem_univ, iff_true]
              by_cases hz : z = fun _ ↦ false
              · exact Or.inl (hz ▸ hx_all)
              · by_cases hz1 : z = fun _ ↦ true
                · -- `y` has weight `≥ 1` and `y ≠ 11`, so `w(y) = 1`, adjacent to `11`.
                  have hwy1 : hammingWeight y = 1 := by
                    have hy_ne0 : y ≠ fun _ ↦ false := fun h ↦ by
                      have hsim := (simCode_lt_iff x y).mp hxy_lt
                      have hwy0 : hammingWeight y = 0 := by rw [h]; simp [hammingWeight]
                      have hlex_f : lexCode x < lexCode y → False := fun hl ↦ by
                        rcases (lexCode_lt_iff x y).mp hl with ⟨i, hxi, _, _⟩
                        have : 0 < hammingWeight x := Finset.card_pos.mpr
                          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
                        omega
                      rcases hsim with h1 | ⟨h1, h2⟩
                      · omega
                      · exact hlex_f h2
                    have hy_ne1 : y ≠ fun _ ↦ true := fun h ↦ by
                      have hx0 : x = fun _ ↦ false := funext fun i ↦ by
                        have := congrFun (h.symm.trans hy_eq) i
                        cases hxi : x i <;> simp [hxi] at this ⊢
                      let w : Fin 2 → Bool := fun i ↦ decide (i.1 = 0)
                      have hww : hammingWeight w = 1 := by decide
                      have hwx : hammingWeight x = 0 := by rw [hx0]; simp [hammingWeight]
                      have hwy : hammingWeight y = 2 := by rw [h]; simp [hammingWeight]
                      exact hno_between w ⟨(simCode_lt_iff _ _).mpr (Or.inl (by omega)),
                        (simCode_lt_iff _ _).mpr (Or.inl (by omega))⟩
                    have : hammingWeight y ≤ 2 := (Finset.card_le_univ _).trans (by simp)
                    have hpos : 0 < hammingWeight y := by
                      by_contra h; push Not at h
                      exact hy_ne0 (funext fun i ↦ by
                        by_contra ht; push Not at ht
                        have : 0 < hammingWeight y := Finset.card_pos.mpr
                          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ht⟩⟩
                        omega)
                    have hlt2 : hammingWeight y < 2 := by
                      by_contra hge
                      have hcard_eq : (Finset.univ.filter fun i : Fin 2 ↦ y i = true).card =
                          hammingWeight y := rfl
                      have h2 : (Finset.univ.filter fun i : Fin 2 ↦ y i = true) = Finset.univ :=
                        Finset.eq_univ_of_card _ (by
                          rw [hcard_eq]; simp only [Fintype.card_fin]; omega)
                      exact hy_ne1 (funext fun i ↦ by
                        have hm : i ∈ Finset.univ.filter (fun i : Fin 2 ↦ y i = true) := by
                          rw [h2]; exact Finset.mem_univ i
                        exact (Finset.mem_filter.mp hm).2)
                    omega
                  have hex_f : ∃ i : Fin 2, y i = false := by
                    by_contra hall; push Not at hall
                    have h2 : hammingWeight y = 2 := by
                      have : (Finset.univ.filter fun i : Fin 2 ↦ y i = true) = Finset.univ := by
                        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                        cases hyi : y i
                        · exact (hall i hyi).elim
                        · rfl
                      unfold hammingWeight; rw [this]; simp
                    omega
                  rcases hex_f with ⟨i, hyi⟩
                  refine Or.inr ⟨y, hyB, ?_⟩
                  rw [hz1, adj_iff_exists_flipBit]
                  refine ⟨i, funext fun j ↦ ?_⟩
                  by_cases hji : j = i
                  · subst hji; simp [flipBit, hyi]
                  · simp only [flipBit, Function.update_of_ne hji]
                    cases hyj : y j
                    · exfalso
                      have h0 : hammingWeight y = 0 := by
                        have hem : (Finset.univ.filter fun r : Fin 2 ↦ y r = true) = ∅ := by
                          rw [Finset.filter_eq_empty_iff]; intro r _
                          have hrij : r = i ∨ r = j := by
                            have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
                            rcases (by omega : r.1 = i.1 ∨ r.1 = j.1) with h | h
                            · exact Or.inl (Fin.ext h)
                            · exact Or.inr (Fin.ext h)
                          rcases hrij with rfl | rfl
                          · simp [hyi]
                          · simp [hyj]
                        unfold hammingWeight; rw [hem]; simp
                      omega
                    · rfl
                · -- `z` has weight `1`, so `z` is adjacent to `00 ∈ B`!
                  have hex_t : ∃ i : Fin 2, z i = true := by
                    by_contra hall; push Not at hall
                    exact hz (funext fun i ↦ by
                      cases h : z i
                      · rfl
                      · exact (hall i h).elim)
                  rcases hex_t with ⟨i, hzi⟩
                  refine Or.inr ⟨fun _ ↦ false, hx_all, ?_⟩
                  rw [adj_iff_exists_flipBit]
                  refine ⟨i, funext fun j ↦ ?_⟩
                  by_cases hji : j = i
                  · subst hji; simp [flipBit, hzi]
                  · simp only [flipBit, Function.update_of_ne hji]
                    cases hzj : z j
                    · rfl
                    · exfalso
                      exact hz1 (funext fun r ↦ by
                        have hrij : r = i ∨ r = j := by
                          have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
                          rcases (by omega : r.1 = i.1 ∨ r.1 = j.1) with h | h
                          · exact Or.inl (Fin.ext h)
                          · exact Or.inr (Fin.ext h)
                        rcases hrij with rfl | rfl <;> assumption)
            rw [hclB]; exact Finset.card_le_univ _
          | succ d =>
            -- For `n = d + 3 ≥ 3`, prove `closedNbhd I ⊆ closedNbhd B` directly!
            let n := d + 3
            have hwy_sum : hammingWeight x + hammingWeight y = n := by
              unfold hammingWeight
              have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ x i = true)
                  (Finset.univ.filter fun i : Fin n ↦ y i = true) := by
                rw [Finset.disjoint_left]; intro i h1 h2
                have hx1 := (Finset.mem_filter.mp h1).2
                have hy1 := (Finset.mem_filter.mp h2).2
                have hyi := congrFun hy_eq i
                rw [hyi, hx1] at hy1; exact Bool.false_ne_true hy1
              have hunion : (Finset.univ.filter fun i : Fin n ↦ x i = true) ∪
                  (Finset.univ.filter fun i : Fin n ↦ y i = true) = Finset.univ := by
                ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  iff_true]
                have hyi := congrFun hy_eq i
                rw [hyi]
                cases _ : x i <;> simp
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
            have hwx_le_wy : hammingWeight x ≤ hammingWeight y := by
              rcases (simCode_lt_iff x y).mp hxy_lt with h | ⟨h, _⟩ <;> omega
            have hwx_pos : 1 ≤ hammingWeight x := by
              by_contra h0
              have hx0 : hammingWeight x = 0 := by omega
              have hwy : hammingWeight y = n := by omega
              let w : Fin n → Bool := fun i ↦ decide (i.1 = 0)
              have hww : hammingWeight w = 1 := by
                have : (Finset.univ.filter fun i : Fin n ↦ w i = true) = {⟨0, by omega⟩} := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                    w, decide_eq_true_eq, Fin.ext_iff]
                unfold hammingWeight; rw [this]; simp
              exact hno_between w ⟨(simCode_lt_iff _ _).mpr (Or.inl (by omega)),
                (simCode_lt_iff _ _).mpr (Or.inl (by omega))⟩
            have hx_last : x ⟨n - 1, by omega⟩ = true := by
              by_contra hnf
              have hxf : x ⟨n - 1, by omega⟩ = false := by
                cases h : x ⟨n - 1, by omega⟩ <;> simp_all
              have hcard_x : (Finset.univ.filter fun t : Fin n ↦ x t = true).card =
                  hammingWeight x := rfl
              have hne : (Finset.univ.filter fun t : Fin n ↦ x t = true).Nonempty :=
                Finset.card_pos.mp (by rw [hcard_x]; omega)
              let t : Fin n := (Finset.univ.filter fun r : Fin n ↦ x r = true).max' hne
              have hxt : x t = true := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
              have ht_lt : t.1 < n - 1 := by
                have hne_t : t ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                  rw [h, hxf] at hxt; exact Bool.false_ne_true hxt
                have h1 := t.isLt
                have h2 := Fin.val_ne_of_ne hne_t
                dsimp only at h2
                omega
              let x' : Fin n → Bool := flipBit (flipBit x t) ⟨n - 1, by omega⟩
              have hwx' : hammingWeight x' = hammingWeight x := by
                have h1 := hammingWeight_flipBit_true x t hxt
                have h2 := hammingWeight_flipBit_false (flipBit x t) ⟨n - 1, by omega⟩ (by
                  have hne_t : (⟨n - 1, by omega⟩ : Fin n) ≠ t := fun h ↦ by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [flipBit, Function.update_of_ne hne_t, hxf])
                dsimp only [x']
                omega
              have hlt1 : simCode x < simCode x' := by
                rw [simCode_lt_iff]; right; refine ⟨hwx'.symm, (lexCode_lt_iff x x').mpr ?_⟩
                refine ⟨t, hxt, ?_, fun r hr ↦ ?_⟩
                · have hne_t : t ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [x', flipBit, Function.update_of_ne hne_t, hxt]
                · have hrt : r ≠ t := fun h ↦ by subst h; exact lt_irrefl _ hr
                  have hrn : r ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [x', flipBit, Function.update_of_ne hrn, Function.update_of_ne hrt]
              have hlt2 : simCode x' < simCode y := by
                rcases hwx_le_wy.eq_or_lt with hweq | hwlt
                · -- Even `n = 2 * w(x) ≥ 3`, so `w(x) ≥ 2`, hence `t ≥ 1` and `x' 0 = x 0 = true`!
                  have hwx2 : 2 ≤ hammingWeight x := by omega
                  have ht_pos : 0 < t.1 := by
                    by_contra h0
                    have hsub : (Finset.univ.filter fun r : Fin n ↦ x r = true) ⊆
                        ({⟨0, by omega⟩} : Finset (Fin n)) := by
                      intro r hr
                      have hle := Finset.le_max' _ r hr
                      rw [Finset.mem_singleton]
                      have : r.1 ≤ t.1 := hle
                      exact Fin.ext (by dsimp; omega)
                    have hle1 : (Finset.univ.filter fun r : Fin n ↦ x r = true).card ≤ 1 :=
                      (Finset.card_le_card hsub).trans (by simp)
                    have hcard_x' : (Finset.univ.filter fun r : Fin n ↦ x r = true).card =
                        hammingWeight x := rfl
                    omega
                  have hx0 : x ⟨0, by omega⟩ = true := by
                    have hlx := ((simCode_lt_iff x y).mp hxy_lt).resolve_left (by omega)
                    rcases (lexCode_lt_iff x y).mp hlx.2 with ⟨i, hxi, _, hagree⟩
                    by_cases hi0 : i = ⟨0, by omega⟩
                    · exact hi0 ▸ hxi
                    · exfalso
                      have h0lt : (⟨0, by omega⟩ : Fin n).1 < i.1 := by
                        have := Fin.val_ne_of_ne hi0; dsimp at this ⊢; omega
                      have h0eq := hagree ⟨0, by omega⟩ h0lt
                      have hy0 := congrFun hy_eq ⟨0, by omega⟩
                      rw [hy0] at h0eq
                      cases h : x ⟨0, by omega⟩ <;> simp at h0eq
                  rw [simCode_lt_iff]; right; refine ⟨hwx'.trans hweq, (lexCode_lt_iff x' y).mpr ?_⟩
                  refine ⟨⟨0, by omega⟩, ?_, ?_, fun r hr ↦ (Nat.not_lt_zero r.1 hr).elim⟩
                  · have h0t : (⟨0, by omega⟩ : Fin n) ≠ t := fun h ↦ by
                      have := congrArg Fin.val h; dsimp at this; omega
                    have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                      have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [x', flipBit]
                    rw [Function.update_of_ne h0n, Function.update_of_ne h0t, hx0]
                  · have hy0 := congrFun hy_eq ⟨0, by omega⟩
                    rw [hy0, hx0]; rfl
                · exact (simCode_lt_iff x' y).mpr (Or.inl (by omega))
              exact hno_between x' ⟨hlt1, hlt2⟩
            refine Finset.card_le_card fun z hz ↦ ?_
            rw [mem_closedNbhd_iff] at hz ⊢
            rcases hz with hzI | ⟨u, huI, huz⟩
            · rcases Finset.mem_insert.mp hzI with hzx | hzB'
              · -- `z = x`: flip bit `n - 1` off to get a smaller-weight neighbor in `B`!
                rw [hzx]
                let u' := flipBit x ⟨n - 1, by omega⟩
                have hu'_lt : simCode u' < simCode x :=
                  (simCode_lt_iff u' x).mpr (Or.inl (by
                    have := hammingWeight_flipBit_true x ⟨n - 1, by omega⟩ hx_last
                    dsimp only [u']; omega))
                have hu'B : u' ∈ B := hbelow u'
                  (fun h ↦ by rw [h] at hu'_lt; exact lt_irrefl _ hu'_lt)
                  (lt_trans hu'_lt hxy_lt)
                exact Or.inr ⟨u', hu'B, (flipBit_adj x ⟨n - 1, by omega⟩).symm⟩
              · exact Or.inl (Finset.mem_of_mem_erase hzB')
            · rcases Finset.mem_insert.mp huI with hux | huB'
              · rw [hux] at huz
                rcases (adj_iff_exists_flipBit x z).mp huz with ⟨j, rfl⟩
                cases hxj : x j
                · -- `z = flipBit x j` (`x j = false`, so `j < n - 1`). Flip bit `n - 1` off!
                  have hj_ne : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                    rw [h, hx_last] at hxj; exact Bool.false_ne_true.symm hxj
                  have hj_lt : j.1 < n - 1 := by
                    have h1 := j.isLt
                    have h2 := Fin.val_ne_of_ne hj_ne
                    dsimp only at h2; omega
                  let u' := flipBit (flipBit x j) ⟨n - 1, by omega⟩
                  have hwu' : hammingWeight u' = hammingWeight x := by
                    have h1 := hammingWeight_flipBit_false x j hxj
                    have h2 := hammingWeight_flipBit_true (flipBit x j) ⟨n - 1, by omega⟩
                      (by simp [flipBit, Function.update_of_ne hj_ne.symm, hx_last])
                    dsimp only [u']; omega
                  have hu'_lt : simCode u' < simCode x := by
                    rw [simCode_lt_iff]; right; refine ⟨hwu', (lexCode_lt_iff u' x).mpr ?_⟩
                    refine ⟨j, ?_, hxj, fun r hr ↦ ?_⟩
                    · simp [u', flipBit, Function.update_of_ne hj_ne, hxj]
                    · have hrj : r ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hr
                      have hrn : r ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                        have := congrArg Fin.val h; dsimp at this; omega
                      simp [u', flipBit, Function.update_of_ne hrn, Function.update_of_ne hrj]
                  have hu'B : u' ∈ B := hbelow u'
                    (fun h ↦ by rw [h] at hu'_lt; exact lt_irrefl _ hu'_lt)
                    (lt_trans hu'_lt hxy_lt)
                  exact Or.inr ⟨u', hu'B, (flipBit_adj (flipBit x j) ⟨n - 1, by omega⟩).symm⟩
                · -- `z = flipBit x j` with `x j = true`, so `w(z) < w(x)`, hence `z ∈ B`!
                  have hz_lt : simCode (flipBit x j) < simCode x :=
                    (simCode_lt_iff _ _).mpr (Or.inl (by
                      have := hammingWeight_flipBit_true x j hxj; omega))
                  exact Or.inl (hbelow _ (fun h ↦ by rw [h] at hz_lt; exact lt_irrefl _ hz_lt)
                    (lt_trans hz_lt hxy_lt))
              · exact Or.inr ⟨u, Finset.mem_of_mem_erase huB', huz⟩

end HarperTheorem

end Papers.arxiv_2204_04185
