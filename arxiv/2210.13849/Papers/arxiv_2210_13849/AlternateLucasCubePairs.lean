module

/- Source paper attribution (adapted work):
   Adapted from: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, "Euler numbers and diametral
   paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes", arXiv:2210.13849
   (staged preprint, 2022-10-25), https://arxiv.org/abs/2210.13849.
   Copyright (c) 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_13849.AlternateLucasWords

/-!
# Classification and Count of Diametral Pairs in Alternate Lucas Cubes (`arXiv:2210.13849`)

Formalizes Proposition 3 of Eğecioğlu, Saygı, and
Saygı (*"Euler numbers and diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas
cubes"*, `arXiv:2210.13849`, Section 5) on the canonical `altLucasCube n` carrier:

* `Papers.arxiv_2210_13849.diametralPairs_altLucasCube`: exact classification of the four
  diametral pairs of `altLucasCube (2 * k + 3 + s)` for `s ∈ {0, 1}` and `4 ≤ 2 * k + 3 + s`.
* `Papers.arxiv_2210_13849.diametralPairs_altLucasCube_pairwise_ne`: pairwise distinctness of
  the four unordered diametral pairs for `4 ≤ 2 * k + 3 + s`.
* `Papers.arxiv_2210_13849.ncard_diametralPairs_altLucasCube`: cardinality
  `(diametralPairs (altLucasCube n)).ncard = 4` for all `4 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph

section DiametralPairs

private lemma strictly_alternating_eq_of_eq_at {n m : ℕ} (hm : m ≤ n) {f g : Fin n → Bool}
    (hf : ∀ i : ℕ, (hi : i + 1 < m) → f ⟨i + 1, by omega⟩ = !(f ⟨i, by omega⟩))
    (hg : ∀ i : ℕ, (hi : i + 1 < m) → g ⟨i + 1, by omega⟩ = !(g ⟨i, by omega⟩))
    {a : ℕ} (ha : a < m) (heq : f ⟨a, by omega⟩ = g ⟨a, by omega⟩) :
    ∀ j : ℕ, (hj : j < m) → f ⟨j, by omega⟩ = g ⟨j, by omega⟩ := by
  have hiff : ∀ j : ℕ, (hj : j < m) →
      (f ⟨j, by omega⟩ = g ⟨j, by omega⟩ ↔ f ⟨0, by omega⟩ = g ⟨0, by omega⟩) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [hf j hj, hg j hj, Bool.not_inj_iff]; exact ih (by omega)
  have h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩ := (hiff a ha).mp heq
  intro j hj; exact (hiff j hj).mpr h0

private lemma altLucasWord_zeroStart_strictly_alternating (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (w : Fin 3 → Bool) :
    ∀ i : ℕ, (hi : i + 1 < s + 2 * k) →
      altLucasWord k s false true w ⟨i + 1, by omega⟩ =
        !(altLucasWord k s false true w ⟨i, by omega⟩) := by
  intro i hi
  rw [altLucasWord_zeroStart_eq_decide k s hs w (by omega),
    altLucasWord_zeroStart_eq_decide k s hs w (by omega)]
  rcases hs with rfl | rfl <;> by_cases hev : Even i <;> simp [Nat.even_add_one, hev]

private lemma altLucasU3_strictly_alternating (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    ∀ i : ℕ, (hi : i + 1 < 2 * k + 2 + s) →
      (altLucasU3 k s).1 ⟨i + 1, by omega⟩ = !((altLucasU3 k s).1 ⟨i, by omega⟩) := by
  intro i hi
  rw [altLucasU3_eq_decide k s hs (by omega), altLucasU3_eq_decide k s hs (by omega)]
  rcases hs with rfl | rfl <;> by_cases hev : Even i <;> simp [Nat.even_add_one, hev]

private lemma exists_unique_eq_of_hammingDist_eq_sub_one {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n → Bool} (hd : hammingDist x y = n - 1) :
    ∃ a : Fin n, x a = y a ∧ ∀ i : Fin n, i ≠ a → x i ≠ y i := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = y i
  have hS : S = (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i)ᶜ := by ext i; simp [S]
  have hcard : S.card = 1 := by
    rw [hS, Finset.card_compl, Fintype.card_fin]; rw [hammingDist] at hd; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha_mem : a ∈ S := ha ▸ Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_filter.mp ha_mem).2, fun i hi heq ↦ ?_⟩
  have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
  rw [ha, Finset.mem_singleton] at hm; exact hi hm

private lemma eq_false_at_unique_eq_of_mem_fib {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → Bool}
    (hx : IsFibonacciString x) (hy : IsFibonacciString y)
    {a : Fin n} (ha_eq : x a = y a) (ha_ne : ∀ i : Fin n, i ≠ a → x i ≠ y i) :
    x a = false := by
  have hxf := isFibonacciString_iff_nat.mp hx
  have hyf := isFibonacciString_iff_nat.mp hy
  by_contra htrue
  have hxa : x a = true := by cases h : x a <;> simp_all
  have hya : y a = true := ha_eq.symm.trans hxa
  by_cases ha0 : 0 < a.val
  · have hdiff := ha_ne ⟨a.val - 1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
    have hidx : (⟨a.val - 1 + 1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
    cases hxb : x ⟨a.val - 1, by omega⟩
    · have hyb : y ⟨a.val - 1, by omega⟩ = true := by
        cases h : y ⟨a.val - 1, by omega⟩ <;> simp_all
      exact hyf (a.val - 1) (by omega) ⟨hyb, hidx ▸ hya⟩
    · exact hxf (a.val - 1) (by omega) ⟨hxb, hidx ▸ hxa⟩
  · have hdiff := ha_ne ⟨1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
    have hidx : (⟨0, by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
    cases hxb : x ⟨1, by omega⟩
    · have hyb : y ⟨1, by omega⟩ = true := by cases h : y ⟨1, by omega⟩ <;> simp_all
      exact hyf 0 (by omega) ⟨hidx ▸ hya, hyb⟩
    · exact hxf 0 (by omega) ⟨hidx ▸ hxa, hxb⟩

private lemma strictly_alternating_away_from_unique_eq {n : ℕ} {x y : Fin n → Bool}
    (hx : IsFibonacciString x) (hy : IsFibonacciString y)
    {a : Fin n} (ha_ne : ∀ i : Fin n, i ≠ a → x i ≠ y i) :
    ∀ i : ℕ, (hi : i + 1 < n) → i ≠ a.val → i + 1 ≠ a.val →
      x ⟨i + 1, hi⟩ = !(x ⟨i, by omega⟩) := by
  have hxf := isFibonacciString_iff_nat.mp hx
  have hyf := isFibonacciString_iff_nat.mp hy
  intro i hi hi1 hi2
  have hne1 : x ⟨i, by omega⟩ ≠ y ⟨i, by omega⟩ :=
    ha_ne ⟨i, by omega⟩ (fun h ↦ hi1 (congrArg Fin.val h))
  have hne2 : x ⟨i + 1, hi⟩ ≠ y ⟨i + 1, hi⟩ :=
    ha_ne ⟨i + 1, hi⟩ (fun h ↦ hi2 (congrArg Fin.val h))
  cases ha' : x ⟨i, by omega⟩ <;> cases hb' : x ⟨i + 1, hi⟩
  · exfalso; apply hyf i hi
    refine ⟨?_, ?_⟩ <;> [cases h : y ⟨i, by omega⟩; cases h : y ⟨i + 1, hi⟩] <;> simp_all
  · rfl
  · rfl
  · exact False.elim (hxf i hi ⟨ha', hb'⟩)

private lemma sub_three_le_unique_eq_of_mem_altLucas {n : ℕ} (hn : 4 ≤ n) {x y : Fin n → Bool}
    (hx : IsAlternateLucasString x) (hy : IsAlternateLucasString y)
    {a : Fin n} (ha_ne : ∀ i : Fin n, i ≠ a → x i ≠ y i) :
    n - 3 ≤ a.val := by
  by_contra hlt; push Not at hlt
  have h1 : x ⟨n - 2, by omega⟩ = !(x ⟨n - 3, by omega⟩) := by
    have h := strictly_alternating_away_from_unique_eq hx.1 hy.1 ha_ne (n - 3) (by omega)
      (by omega) (by omega)
    rwa [show (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at h
  have h2 : x ⟨n - 1, by omega⟩ = !(x ⟨n - 2, by omega⟩) := by
    have h := strictly_alternating_away_from_unique_eq hx.1 hy.1 ha_ne (n - 2) (by omega)
      (by omega) (by omega)
    rwa [show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at h
  have h31 : x ⟨n - 1, by omega⟩ = x ⟨n - 3, by omega⟩ := by rw [h2, h1, Bool.not_not]
  have hne3 : x ⟨n - 3, by omega⟩ ≠ y ⟨n - 3, by omega⟩ :=
    ha_ne ⟨n - 3, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
  have hne1 : x ⟨n - 1, by omega⟩ ≠ y ⟨n - 1, by omega⟩ :=
    ha_ne ⟨n - 1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
  cases h3 : x ⟨n - 3, by omega⟩
  · apply hy.2 (by omega)
    refine ⟨?_, ?_⟩
    · cases h : y ⟨n - 3, by omega⟩ <;> simp_all
    · rw [h31, h3] at hne1; cases h : y ⟨n - 1, by omega⟩ <;> simp_all
  · exact hx.2 (by omega) ⟨h3, h31.trans h3⟩

private lemma eq_altLucasWord_of_prefix_and_suffix (k s : ℕ) {w : Fin 3 → Bool}
    {x b : {z : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString z}}
    (hb : b.1 = altLucasWord k s false true w)
    (hpre : ∀ j : ℕ, (hj : j < s + 2 * k) → x.1 ⟨j, by omega⟩ = b.1 ⟨j, by omega⟩)
    (hs0 : x.1 ⟨s + 2 * k, by omega⟩ = w 0) (hs1 : x.1 ⟨s + 2 * k + 1, by omega⟩ = w 1)
    (hs2 : x.1 ⟨s + 2 * k + 2, by omega⟩ = w 2) : x = b := by
  apply Subtype.ext; funext i
  by_cases hi : i.val < s + 2 * k
  · exact hpre i.val hi
  · rcases (show i.val = s + 2 * k ∨ i.val = s + 2 * k + 1 ∨ i.val = s + 2 * k + 2 by
        have := i.isLt; omega) with h0 | h1 | h2
    · rw [show i = ⟨s + 2 * k, by omega⟩ from Fin.ext h0, hs0, hb, altLucasWord_suffix_zero]
    · rw [show i = ⟨s + 2 * k + 1, by omega⟩ from Fin.ext h1, hs1, hb, altLucasWord_suffix_one]
    · rw [show i = ⟨s + 2 * k + 2, by omega⟩ from Fin.ext h2, hs2, hb, altLucasWord_suffix_two]

private lemma eq_complement_of_unique_eq (k s : ℕ) {w₁ w₂ : Fin 3 → Bool}
    {x y u v : {z : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString z}}
    (hu : u.1 = altLucasWord k s false true w₁) (hv : v.1 = altLucasWord k s true false w₂)
    {j₀ : Fin 3} (hw_eq : w₁ j₀ = w₂ j₀) (hw_ne : ∀ j ≠ j₀, w₂ j = !(w₁ j))
    (hx : x = u)
    (ha_eq : x.1 ⟨s + 2 * k + j₀.val, by omega⟩ = y.1 ⟨s + 2 * k + j₀.val, by omega⟩)
    (ha_ne : ∀ i : Fin (2 * k + 3 + s),
      i ≠ ⟨s + 2 * k + j₀.val, by omega⟩ → x.1 i ≠ y.1 i) : y = v := by
  obtain ⟨hweq, hwne⟩ := altLucasWord_complement_away_from k s w₁ w₂ hw_eq hw_ne
  apply Subtype.ext; funext i; rw [hv]
  by_cases hi : i = ⟨s + 2 * k + j₀.val, by omega⟩
  · subst hi; rw [← ha_eq, hx, hu, hweq]
  · have hxy := ha_ne i hi; have hwx := hwne i hi; rw [hx, hu] at hxy
    cases h1 : altLucasWord k s false true w₁ i <;>
      cases h2 : altLucasWord k s true false w₂ i <;> cases h3 : y.1 i <;> simp_all

private lemma pair_case_last_oriented (k s : ℕ) (hs : s = 0 ∨ s = 1)
    {x y : {z : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString z}}
    {a : Fin (2 * k + 3 + s)} (ha_val : a.val = 2 * k + 2 + s)
    (ha_false : x.1 a = false) (ha_eq : x.1 a = y.1 a)
    (ha_ne : ∀ i : Fin (2 * k + 3 + s), i ≠ a → x.1 i ≠ y.1 i)
    (hx_mid : x.1 ⟨2 * k + 1 + s, by omega⟩ = false) :
    x = altLucasU3 k s ∧ y = altLucasV1 k s hs := by
  have hprefix : ∀ j : ℕ, (hj : j < 2 * k + 2 + s) →
      x.1 ⟨j, by omega⟩ = (altLucasU3 k s).1 ⟨j, by omega⟩ := by
    refine strictly_alternating_eq_of_eq_at (by omega)
      (fun i hi ↦ strictly_alternating_away_from_unique_eq x.2.1 y.2.1 ha_ne i (by omega)
        (by omega) (by omega))
      (altLucasU3_strictly_alternating k s hs) (a := 2 * k + 1 + s) (by omega) ?_
    rw [show (⟨2 * k + 1 + s, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k + 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)] at hx_mid ⊢
    rw [hx_mid, altLucasU3_val, altLucasWord_suffix_one]; rfl
  have hx0 : x.1 ⟨s + 2 * k, by omega⟩ = true := by
    rw [hprefix (s + 2 * k) (by omega), altLucasU3_val, altLucasWord_suffix_zero]; rfl
  have hx1 : x.1 ⟨s + 2 * k + 1, by omega⟩ = false := by
    rw [show (⟨s + 2 * k + 1, by omega⟩ : Fin (2 * k + 3 + s)) =
      ⟨2 * k + 1 + s, by omega⟩ from Fin.ext (by dsimp only; omega), hx_mid]
  have hx2 : x.1 ⟨s + 2 * k + 2, by omega⟩ = false := by
    rw [show (⟨s + 2 * k + 2, by omega⟩ : Fin (2 * k + 3 + s)) = a from
      Fin.ext (by dsimp only; omega), ha_false]
  have hx_eq : x = altLucasU3 k s :=
    eq_altLucasWord_of_prefix_and_suffix k s (altLucasU3_val k s)
      (fun j hj ↦ hprefix j (by omega)) hx0 hx1 hx2
  have ha_id : a = ⟨s + 2 * k + (2 : Fin 3).val, by omega⟩ := Fin.ext (by dsimp only; omega)
  refine ⟨hx_eq, eq_complement_of_unique_eq k s (altLucasU3_val k s) (altLucasV1_val k s hs)
    (j₀ := 2) rfl (fun j hj ↦ by fin_cases j <;> simp_all) hx_eq (ha_id ▸ ha_eq)
    (fun i hi ↦ ha_ne i (ha_id ▸ hi))⟩

private lemma pair_case_penult_oriented (k s : ℕ) (hs : s = 0 ∨ s = 1)
    {x y : {z : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString z}}
    {a : Fin (2 * k + 3 + s)} (ha_val : a.val = 2 * k + 1 + s)
    (ha_false : x.1 a = false) (ha_eq : x.1 a = y.1 a)
    (ha_ne : ∀ i : Fin (2 * k + 3 + s), i ≠ a → x.1 i ≠ y.1 i)
    (hx_mid : x.1 ⟨2 * k + s, by omega⟩ = true) :
    x = altLucasU3 k s ∧ y = altLucasV2 k s hs := by
  have hprefix : ∀ j : ℕ, (hj : j < 2 * k + 1 + s) →
      x.1 ⟨j, by omega⟩ = (altLucasU3 k s).1 ⟨j, by omega⟩ := by
    refine strictly_alternating_eq_of_eq_at (by omega)
      (fun i hi ↦ strictly_alternating_away_from_unique_eq x.2.1 y.2.1 ha_ne i (by omega)
        (by omega) (by omega))
      (fun i hi ↦ altLucasU3_strictly_alternating k s hs i (by omega))
      (a := 2 * k + s) (by omega) ?_
    rw [show (⟨2 * k + s, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k, by omega⟩ from
        Fin.ext (by dsimp only; omega)] at hx_mid ⊢
    rw [hx_mid, altLucasU3_val, altLucasWord_suffix_zero]; rfl
  have hx0 : x.1 ⟨s + 2 * k, by omega⟩ = true := by
    rw [show (⟨s + 2 * k, by omega⟩ : Fin (2 * k + 3 + s)) =
      ⟨2 * k + s, by omega⟩ from Fin.ext (by dsimp only; omega), hx_mid]
  have hx1 : x.1 ⟨s + 2 * k + 1, by omega⟩ = false := by
    rw [show (⟨s + 2 * k + 1, by omega⟩ : Fin (2 * k + 3 + s)) = a from
      Fin.ext (by dsimp only; omega), ha_false]
  have hx2 : x.1 ⟨s + 2 * k + 2, by omega⟩ = false := by
    by_contra htrue
    have h1 : x.1 ⟨s + 2 * k + 2, by omega⟩ = true := by
      cases h : x.1 ⟨s + 2 * k + 2, by omega⟩ <;> simp_all
    apply x.2.2 (by omega)
    rw [show (⟨2 * k + 3 + s - 3, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show (⟨2 * k + 3 + s - 1, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k + 2, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
    exact ⟨hx0, h1⟩
  have hx_eq : x = altLucasU3 k s :=
    eq_altLucasWord_of_prefix_and_suffix k s (altLucasU3_val k s)
      (fun j hj ↦ hprefix j (by omega)) hx0 hx1 hx2
  have ha_id : a = ⟨s + 2 * k + (1 : Fin 3).val, by omega⟩ := Fin.ext (by dsimp only; omega)
  refine ⟨hx_eq, eq_complement_of_unique_eq k s (altLucasU3_val k s) (altLucasV2_val k s hs)
    (j₀ := 1) rfl (fun j hj ↦ by fin_cases j <;> simp_all) hx_eq (ha_id ▸ ha_eq)
    (fun i hi ↦ ha_ne i (ha_id ▸ hi))⟩

private lemma pair_case_antepenult_oriented (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) {x y : {z : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString z}}
    {a : Fin (2 * k + 3 + s)} (ha_val : a.val = 2 * k + s)
    (ha_false : x.1 a = false) (ha_eq : x.1 a = y.1 a)
    (ha_ne : ∀ i : Fin (2 * k + 3 + s), i ≠ a → x.1 i ≠ y.1 i)
    (hx_prev : x.1 ⟨s + 2 * k - 1, by omega⟩ = false) :
    (x = altLucasU1 k s ∧ y = altLucasV1 k s hs) ∨
      (x = altLucasU2 k s ∧ y = altLucasV2 k s hs) := by
  have hprefix : ∀ (w : Fin 3 → Bool) (j : ℕ), (hj : j < s + 2 * k) →
      x.1 ⟨j, by omega⟩ = altLucasWord k s false true w ⟨j, by omega⟩ := by
    intro w
    refine strictly_alternating_eq_of_eq_at (by omega)
      (fun i hi ↦ strictly_alternating_away_from_unique_eq x.2.1 y.2.1 ha_ne i (by omega)
        (by omega) (by omega))
      (altLucasWord_zeroStart_strictly_alternating k s hs w) (a := s + 2 * k - 1) (by omega) ?_
    rw [hx_prev, altLucasWord_zeroStart_eq_decide k s hs w (by omega)]
    rcases hs with rfl | rfl
    · have hodd : ¬ Even (0 + 2 * k - 1) := fun ⟨m, hm⟩ ↦ by omega
      simp only [↓reduceIte]; rw [decide_eq_false hodd]
    · have hev : Even (1 + 2 * k - 1) := ⟨k, by omega⟩
      simp only [one_ne_zero, ↓reduceIte, decide_eq_true hev, Bool.not_true]
  have hlast_alt : x.1 ⟨s + 2 * k + 2, by omega⟩ = !(x.1 ⟨s + 2 * k + 1, by omega⟩) := by
    have h := strictly_alternating_away_from_unique_eq x.2.1 y.2.1 ha_ne (s + 2 * k + 1)
      (by omega) (by omega) (by omega)
    rwa [show (⟨s + 2 * k + 1 + 1, by omega⟩ : Fin (2 * k + 3 + s)) =
      ⟨s + 2 * k + 2, by omega⟩ from rfl] at h
  have ha_id : a = ⟨s + 2 * k + (0 : Fin 3).val, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hx0 : x.1 ⟨s + 2 * k, by omega⟩ = false := by
    rw [show (⟨s + 2 * k, by omega⟩ : Fin (2 * k + 3 + s)) = a from
      Fin.ext (by dsimp only; omega), ha_false]
  cases hx1 : x.1 ⟨s + 2 * k + 1, by omega⟩
  · left
    have hx_eq : x = altLucasU1 k s :=
      eq_altLucasWord_of_prefix_and_suffix k s (altLucasU1_val k s)
        (fun j hj ↦ hprefix _ j hj) hx0 hx1 (by rw [hlast_alt, hx1]; rfl)
    exact ⟨hx_eq, eq_complement_of_unique_eq k s (altLucasU1_val k s) (altLucasV1_val k s hs)
      (j₀ := 0) rfl (fun j hj ↦ by fin_cases j <;> simp_all) hx_eq (ha_id ▸ ha_eq)
      (fun i hi ↦ ha_ne i (ha_id ▸ hi))⟩
  · right
    have hx_eq : x = altLucasU2 k s :=
      eq_altLucasWord_of_prefix_and_suffix k s (altLucasU2_val k s)
        (fun j hj ↦ hprefix _ j hj) hx0 hx1 (by rw [hlast_alt, hx1]; rfl)
    exact ⟨hx_eq, eq_complement_of_unique_eq k s (altLucasU2_val k s) (altLucasV2_val k s hs)
      (j₀ := 0) rfl (fun j hj ↦ by fin_cases j <;> simp_all) hx_eq (ha_id ▸ ha_eq)
      (fun i hi ↦ ha_ne i (ha_id ▸ hi))⟩

/-- Classification of all diametral pairs of `altLucasCube (2 * k + 3 + s)` when
`s = 0 ∨ s = 1` and `4 ≤ 2 * k + 3 + s` (Proposition 3 of Eğecioğlu, Saygı, and Saygı). -/
theorem diametralPairs_altLucasCube (k s : ℕ) (hs : s = 0 ∨ s = 1) (hn : 4 ≤ 2 * k + 3 + s) :
    diametralPairs (altLucasCube (2 * k + 3 + s)) =
      {s(altLucasU1 k s, altLucasV1 k s hs),
       s(altLucasU2 k s, altLucasV2 k s hs),
       s(altLucasU3 k s, altLucasV2 k s hs),
       s(altLucasU3 k s, altLucasV1 k s hs)} := by
  have hdiam := diam_altLucasCube (n := 2 * k + 3 + s) (by omega)
  ext p
  induction p using Sym2.ind with
  | _ x y =>
    simp only [mem_diametralPairs_iff, isDiametralPair_mk_of_finite, connected_altLucasCube,
      true_and, hdiam, dist_altLucasCube, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hd
      obtain ⟨a, ha_eq, ha_ne⟩ := exists_unique_eq_of_hammingDist_eq_sub_one (by omega) hd
      have hx_false := eq_false_at_unique_eq_of_mem_fib (by omega) x.2.1 y.2.1 ha_eq ha_ne
      have hy_false : y.1 a = false := ha_eq.symm.trans hx_false
      have ha_lb := sub_three_le_unique_eq_of_mem_altLucas hn x.2 y.2 ha_ne
      rcases (show a.val = 2 * k + 2 + s ∨ a.val = 2 * k + 1 + s ∨ a.val = 2 * k + s by
          have := a.isLt; omega) with ha1 | ha2 | ha3
      · have hdiff := ha_ne ⟨2 * k + 1 + s, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
        cases hx_mid : x.1 ⟨2 * k + 1 + s, by omega⟩
        · obtain ⟨rfl, rfl⟩ := pair_case_last_oriented k s hs ha1 hx_false ha_eq ha_ne hx_mid
          exact Or.inr (Or.inr (Or.inr rfl))
        · have hy_mid : y.1 ⟨2 * k + 1 + s, by omega⟩ = false := by
            cases h : y.1 ⟨2 * k + 1 + s, by omega⟩ <;> simp_all
          obtain ⟨rfl, rfl⟩ := pair_case_last_oriented k s hs ha1 hy_false ha_eq.symm
            (fun i hi ↦ (ha_ne i hi).symm) hy_mid
          rw [Sym2.eq_swap]; exact Or.inr (Or.inr (Or.inr rfl))
      · have hdiff := ha_ne ⟨2 * k + s, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
        cases hx_mid : x.1 ⟨2 * k + s, by omega⟩
        · have hy_mid : y.1 ⟨2 * k + s, by omega⟩ = true := by
            cases h : y.1 ⟨2 * k + s, by omega⟩ <;> simp_all
          obtain ⟨rfl, rfl⟩ := pair_case_penult_oriented k s hs ha2 hy_false ha_eq.symm
            (fun i hi ↦ (ha_ne i hi).symm) hy_mid
          rw [Sym2.eq_swap]; exact Or.inr (Or.inr (Or.inl rfl))
        · obtain ⟨rfl, rfl⟩ := pair_case_penult_oriented k s hs ha2 hx_false ha_eq ha_ne hx_mid
          exact Or.inr (Or.inr (Or.inl rfl))
      · have hdiff := ha_ne ⟨s + 2 * k - 1, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
        cases hx_prev : x.1 ⟨s + 2 * k - 1, by omega⟩
        · rcases pair_case_antepenult_oriented k s hs hn ha3 hx_false ha_eq ha_ne hx_prev with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hy_prev : y.1 ⟨s + 2 * k - 1, by omega⟩ = false := by
            cases h : y.1 ⟨s + 2 * k - 1, by omega⟩ <;> simp_all
          rcases pair_case_antepenult_oriented k s hs hn ha3 hy_false ha_eq.symm
            (fun i hi ↦ (ha_ne i hi).symm) hy_prev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Sym2.eq_swap]; exact Or.inl rfl
          · rw [Sym2.eq_swap]; exact Or.inr (Or.inl rfl)
    · rintro (heq | heq | heq | heq) <;>
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hammingDist_altLucasU1_V1]; omega
      · rw [hammingDist_comm, hammingDist_altLucasU1_V1]; omega
      · rw [hammingDist_altLucasU2_V2]; omega
      · rw [hammingDist_comm, hammingDist_altLucasU2_V2]; omega
      · rw [hammingDist_altLucasU3_V2]; omega
      · rw [hammingDist_comm, hammingDist_altLucasU3_V2]; omega
      · rw [hammingDist_altLucasU3_V1]; omega
      · rw [hammingDist_comm, hammingDist_altLucasU3_V1]; omega

/-- The four diametral pairs in `diametralPairs_altLucasCube` are pairwise distinct when
`4 ≤ 2 * k + 3 + s`. -/
theorem diametralPairs_altLucasCube_pairwise_ne (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (hn : 4 ≤ 2 * k + 3 + s) :
    let p1 := s(altLucasU1 k s, altLucasV1 k s hs)
    let p2 := s(altLucasU2 k s, altLucasV2 k s hs)
    let p3 := s(altLucasU3 k s, altLucasV2 k s hs)
    let p4 := s(altLucasU3 k s, altLucasV1 k s hs)
    p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
  intro p1 p2 p3 p4
  obtain ⟨hu12, hu13, hu23, hv12, hu1v1, hu1v2, hu2v1, hu2v2, hu3v1, hu3v2⟩ :=
    altLucasEndpoints_distinct k s hs hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [Sym2.eq_iff] at h <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hu12 h1
  · exact hu1v2 h1
  · exact hu13 h1
  · exact hu1v2 h1
  · exact hu13 h1
  · exact hu1v1 h1
  · exact hu23 h1
  · exact hu2v2 h1
  · exact hu23 h1
  · exact hu2v1 h1
  · exact hv12 h2.symm
  · exact hu3v1 h1

/-- For `4 ≤ n`, the Alternate Lucas cube `altLucasCube n` has exactly `4` diametral pairs. -/
theorem ncard_diametralPairs_altLucasCube {n : ℕ} (hn : 4 ≤ n) :
    (diametralPairs (altLucasCube n)).ncard = 4 := by
  obtain ⟨k, s, hs, rfl⟩ : ∃ k s, (s = 0 ∨ s = 1) ∧ n = 2 * k + 3 + s :=
    ⟨(n - 3) / 2, (n - 3) % 2, by omega, by omega⟩
  rw [diametralPairs_altLucasCube k s hs hn]
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := diametralPairs_altLucasCube_pairwise_ne k s hs hn
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]),
    Set.ncard_insert_of_notMem (by simp [h34]),
    Set.ncard_singleton]

end DiametralPairs

end Papers.arxiv_2210_13849
