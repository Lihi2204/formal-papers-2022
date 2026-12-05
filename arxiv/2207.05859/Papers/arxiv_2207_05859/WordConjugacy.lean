module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Christoffel

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Word Conjugacy, Primitivity, and Fractional Powers

Word conjugacy (`IsConjugate`), conjugacy classes (`conjClass`), primitivity via integer powers
(`isPrimitive_iff_not_pow`), commutation and unique primitive roots
(`commute_imp_common_power`, `exists_unique_primitive_root`), fractional powers (`fracPow`),
fractional-power conjugacy classes (`fracPowClass`), Lemma `size` (`ncard_fracPowClass` and
`fracPowClass_eq_iff`), and Example 1 (`Preliminaries.tex`) for Shuo Li,
*A note on the Lie complexity and beyond* (`arXiv:2207.05859`).

## Main declarations

* `Papers.arxiv_2207_05859.IsConjugate`, `Papers.arxiv_2207_05859.conjClass`
* `Papers.arxiv_2207_05859.commute_imp_common_power`,
  `Papers.arxiv_2207_05859.isPrimitive_iff_not_pow`,
  `Papers.arxiv_2207_05859.exists_unique_primitive_root`
* `Papers.arxiv_2207_05859.fracPow`, `Papers.arxiv_2207_05859.fracPowClass`
* `Papers.arxiv_2207_05859.ncard_fracPowClass`,
  `Papers.arxiv_2207_05859.fracPowClass_eq_iff`
* `Papers.arxiv_2207_05859.example1_fracPow_five_thirds`,
  `Papers.arxiv_2207_05859.example1_fracPow_two_thirds`,
  `Papers.arxiv_2207_05859.example1_conjClass`,
  `Papers.arxiv_2207_05859.example1_fracPowClass_one`,
  `Papers.arxiv_2207_05859.example1_fracPowClass_two`,
  `Papers.arxiv_2207_05859.example1_fracPowClass_five`

## Source correspondence

* `Preliminaries.tex`: conjugacy,
  primitivity, fractional powers, fractional-power classes, and Example 1.
* `quasi-small.tex`: `ncard_fracPowClass` and
  `fracPowClass_eq_iff` (repaired with `1 ≤ n`).

## Formalization Notes

* `Lemma size` (`quasi-small.tex:33-36`) omits `1 ≤ n` in the
  equality characterization `[p]_n = [q]_n ↔ p ~ q`: at `n = 0`, `p = [false]` and `q = [true]`
  are non-conjugate primitive words of length `1 ≥ 1 - 0`, yet `[p]_0 = {[]} = [q]_0`. The sharp
  lemma adds `1 ≤ n` (`fracPowClass_eq_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2207_05859

open List

/-! ### 1. Word Conjugacy and Conjugacy Classes -/

section Conjugacy

variable {α : Type*}

/-- Two finite words `u` and `v` are conjugate if `u = x ++ y` and `v = y ++ x` for some
words `x, y : List α`. -/
def IsConjugate (u v : List α) : Prop :=
  ∃ x y : List α, u = x ++ y ∧ v = y ++ x

theorem isConjugate_def (u v : List α) :
    IsConjugate u v = (∃ x y : List α, u = x ++ y ∧ v = y ++ x) := rfl

theorem isConjugate_iff (u v : List α) :
    IsConjugate u v ↔ ∃ x y : List α, u = x ++ y ∧ v = y ++ x := Iff.rfl

/-- Conjugacy is equivalent to equality up to cyclic left rotation. -/
theorem isConjugate_iff_exists_rotate {u v : List α} :
    IsConjugate u v ↔ ∃ k : ℕ, u.rotate k = v := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩; exact ⟨x.length, by rw [rotate_append_length_eq]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨u.take (k % u.length), u.drop (k % u.length),
      (take_append_drop (k % u.length) u).symm, rotate_eq_drop_append_take_mod⟩

/-- Every word is conjugate to itself. -/
@[refl, simp] theorem isConjugate_refl (u : List α) : IsConjugate u u :=
  ⟨[], u, rfl, by simp⟩

/-- Conjugacy is symmetric. -/
@[symm] theorem isConjugate_symm {u v : List α} (h : IsConjugate u v) : IsConjugate v u := by
  obtain ⟨x, y, rfl, rfl⟩ := h; exact ⟨y, x, rfl, rfl⟩

/-- Symmetry equivalence for word conjugacy. -/
theorem isConjugate_comm {u v : List α} : IsConjugate u v ↔ IsConjugate v u :=
  ⟨isConjugate_symm, isConjugate_symm⟩

/-- Conjugacy is transitive. -/
@[trans] theorem isConjugate_trans {u v w : List α}
    (huv : IsConjugate u v) (hvw : IsConjugate v w) : IsConjugate u w := by
  rw [isConjugate_iff_exists_rotate] at huv hvw ⊢
  obtain ⟨k₁, rfl⟩ := huv; obtain ⟨k₂, rfl⟩ := hvw
  exact ⟨k₁ + k₂, by rw [rotate_rotate]⟩

/-- Conjugate words have equal length. -/
theorem isConjugate_length_eq {u v : List α} (h : IsConjugate u v) : u.length = v.length := by
  obtain ⟨x, y, rfl, rfl⟩ := h; simp only [length_append, Nat.add_comm]

/-- Conjugate words are permutations of each other. -/
theorem isConjugate_perm {u v : List α} (h : IsConjugate u v) : u ~ v := by
  obtain ⟨x, y, rfl, rfl⟩ := h; exact perm_append_comm

/-- Conjugate words have equal letter multiplicities. -/
theorem isConjugate_count_eq [BEq α] {u v : List α}
    (h : IsConjugate u v) (a : α) : u.count a = v.count a :=
  (isConjugate_perm h).count_eq a

@[simp] theorem isConjugate_nil_left {v : List α} : IsConjugate [] v ↔ v = [] := by
  rw [isConjugate_iff_exists_rotate]; simp [eq_comm]

@[simp] theorem isConjugate_nil_right {u : List α} : IsConjugate u [] ↔ u = [] := by
  rw [isConjugate_comm, isConjugate_nil_left]

@[simp] theorem isConjugate_singleton_left {a : α} {v : List α} :
    IsConjugate [a] v ↔ v = [a] := by
  rw [isConjugate_iff_exists_rotate]; simp [eq_comm]

@[simp] theorem isConjugate_singleton_right {u : List α} {a : α} :
    IsConjugate u [a] ↔ u = [a] := by
  rw [isConjugate_comm, isConjugate_singleton_left]

/-- Conjugacy class `[u]` of a finite word `u : List α`. -/
def conjClass (u : List α) : Set (List α) := { v | IsConjugate u v }

theorem conjClass_def (u : List α) : conjClass u = { v | IsConjugate u v } := rfl

@[simp, grind =] theorem mem_conjClass_iff {u v : List α} :
    v ∈ conjClass u ↔ IsConjugate u v := Iff.rfl

@[simp] theorem conjClass_nil : conjClass ([] : List α) = {[]} := by ext v; simp

@[simp] theorem conjClass_singleton (a : α) : conjClass [a] = {[a]} := by
  ext v; simp only [mem_conjClass_iff, isConjugate_singleton_left, Set.mem_singleton_iff]

theorem self_mem_conjClass (u : List α) : u ∈ conjClass u := isConjugate_refl u

/-- Two words have the same conjugacy class iff they are conjugate. -/
theorem conjClass_eq_iff {u v : List α} : conjClass u = conjClass v ↔ IsConjugate u v :=
  ⟨fun h ↦ by have hv : v ∈ conjClass u := h ▸ self_mem_conjClass v; exact hv,
    fun huv ↦ Set.ext fun _ ↦
      ⟨fun huw ↦ isConjugate_trans (isConjugate_symm huv) huw, fun hvw ↦ isConjugate_trans huv hvw⟩⟩

/-- For a nonempty word `u`, `conjClass u` is the image of `Set.Iio u.length` under `u.rotate`. -/
theorem conjClass_eq_image_rotate {u : List α} (hu : u ≠ []) :
    conjClass u = u.rotate '' Set.Iio u.length := by
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  ext v
  simp only [mem_conjClass_iff, isConjugate_iff_exists_rotate, Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k % u.length, Nat.mod_lt k hpos, by rw [rotate_mod, hk]⟩,
    fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Every conjugacy class is finite. -/
theorem conjClass_finite (u : List α) : (conjClass u).Finite := by
  by_cases hu : u = []
  · subst hu; simp
  · rw [conjClass_eq_image_rotate hu]; exact (Set.finite_Iio u.length).image u.rotate

/-- Every word in `conjClass u` has length `u.length`. -/
theorem length_eq_of_mem_conjClass {u v : List α} (hv : v ∈ conjClass u) :
    v.length = u.length := (isConjugate_length_eq hv).symm

end Conjugacy

/-! ### 2. Primitivity, Commutation, and Unique Primitive Roots -/

section Primitivity

variable {α : Type*}

private lemma length_replicate_flatten (k : ℕ) (r : List α) :
    (replicate k r).flatten.length = k * r.length := by
  simp [length_flatten, map_replicate, sum_replicate]

private lemma replicate_nil_flatten (k : ℕ) : (replicate k ([] : List α)).flatten = [] := by
  induction k <;> simp [replicate_succ, *]

private lemma replicate_add_flatten (a b : ℕ) (r : List α) :
    (replicate (a + b) r).flatten = (replicate a r).flatten ++ (replicate b r).flatten := by
  rw [replicate_add, flatten_append]

private lemma replicate_mul_flatten (k m : ℕ) (r : List α) :
    (replicate k (replicate m r).flatten).flatten = (replicate (k * m) r).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ, flatten_cons, ih, Nat.succ_mul, Nat.add_comm (k * m) m,
      replicate_add_flatten]

private lemma replicate_flatten_succ_right (k : ℕ) (r : List α) :
    (replicate (k + 1) r).flatten = (replicate k r).flatten ++ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (replicate (k + 2) r).flatten = r ++ (replicate (k + 1) r).flatten := by
          rw [replicate_succ, flatten_cons]
      _ = r ++ ((replicate k r).flatten ++ r) := by rw [ih]
      _ = (replicate (k + 1) r).flatten ++ r := by rw [← append_assoc, replicate_succ, flatten_cons]

private lemma replicate_flatten_rotate_step {x y : List α} (k : ℕ) :
    (replicate (k + 1) (x ++ y)).flatten = x ++ ((replicate k (y ++ x)).flatten ++ y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [replicate_succ, flatten_cons, ih]; simp [replicate_succ, flatten_cons]

private lemma rotate_replicate_flatten_length {r : List α} {k : ℕ} (hk : 1 ≤ k) :
    (replicate k r).flatten.rotate r.length = (replicate k r).flatten := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  conv_lhs =>
    rw [Nat.add_comm 1 m, replicate_succ, flatten_cons, rotate_append_length_eq,
      ← replicate_flatten_succ_right, Nat.add_comm m 1]

private lemma rotate_replicate_flatten_mul_length {r : List α} {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (replicate k r).flatten.rotate (m * r.length) = (replicate k r).flatten := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← rotate_rotate, ih, rotate_replicate_flatten_length hk]

/-- Any single-letter word `[a]` is primitive. -/
theorem isPrimitive_singleton (a : α) : IsPrimitive [a] := by
  rw [isPrimitive_iff]
  exact ⟨cons_ne_nil a [], fun d _ hlt _ ↦ by simp only [length_singleton] at hlt; omega⟩

/-- If two finite words commute under concatenation (`u ++ v = v ++ u`), then they are integer
powers of a common word `r`. -/
theorem commute_imp_common_power {u v : List α} (h : u ++ v = v ++ u) :
    ∃ r : List α, ∃ a b : ℕ,
      u = (replicate a r).flatten ∧ v = (replicate b r).flatten := by
  suffices key : ∀ n : ℕ, ∀ u v : List α, u.length + v.length ≤ n → u ++ v = v ++ u →
      ∃ r : List α, ∃ a b : ℕ, u = (replicate a r).flatten ∧ v = (replicate b r).flatten from
    key (u.length + v.length) u v le_rfl h
  intro n
  induction n with
  | zero =>
    intro u v hlen _
    have hu : u = [] := eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], 0, 0, by simp [hu], by simp [hv]⟩
  | succ n ih =>
    intro u v hlen huv
    rcases eq_or_ne u [] with rfl | hu
    · exact ⟨v, 0, 1, by simp, by simp⟩
    rcases eq_or_ne v [] with rfl | hv
    · exact ⟨u, 1, 0, by simp, by simp⟩
    have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
    have hv_pos : 0 < v.length := length_pos_of_ne_nil hv
    rcases lt_trichotomy u.length v.length with hlt | heq | hgt
    · have htake : u = v.take u.length := by
        have ht := congrArg (List.take u.length) huv
        rwa [take_left, take_append_of_le_length hlt.le] at ht
      have hv_split : v = u ++ v.drop u.length := by
        conv_lhs => rw [← take_append_drop u.length v, ← htake]
      have hcomm' : u ++ v.drop u.length = v.drop u.length ++ u := by
        have h1 : u ++ (u ++ v.drop u.length) = u ++ (v.drop u.length ++ u) := by
          conv_lhs => rw [← hv_split, huv, hv_split, append_assoc]
        exact append_cancel_left h1
      obtain ⟨r, a, b, har, hbr⟩ := ih u (v.drop u.length) (by simp; omega) hcomm'
      refine ⟨r, a, a + b, har, ?_⟩
      calc v = u ++ v.drop u.length := hv_split
        _ = (replicate a r).flatten ++ (replicate b r).flatten := congrArg₂ (· ++ ·) har hbr
        _ = (replicate (a + b) r).flatten := (replicate_add_flatten a b r).symm
    · exact ⟨u, 1, 1, by simp, by simp [(append_inj huv heq).1]⟩
    · have htake : v = u.take v.length := by
        have ht := congrArg (List.take v.length) huv.symm
        rwa [take_left, take_append_of_le_length hgt.le] at ht
      have hu_split : u = v ++ u.drop v.length := by
        conv_lhs => rw [← take_append_drop v.length u, ← htake]
      have hcomm' : u.drop v.length ++ v = v ++ u.drop v.length := by
        have h1 : v ++ (u.drop v.length ++ v) = v ++ (v ++ u.drop v.length) := by
          conv_rhs => rw [← hu_split, ← huv, hu_split, append_assoc]
        exact append_cancel_left h1
      obtain ⟨r, a, b, har, hbr⟩ := ih (u.drop v.length) v (by simp; omega) hcomm'
      refine ⟨r, b + a, b, ?_, hbr⟩
      calc u = v ++ u.drop v.length := hu_split
        _ = (replicate b r).flatten ++ (replicate a r).flatten :=
            congrArg₂ (· ++ ·) hbr har
        _ = (replicate (b + a) r).flatten := (replicate_add_flatten b a r).symm

/-- A finite word is primitive iff it is nonempty and not a `k`-th power with `k ≥ 2`. -/
theorem isPrimitive_iff_not_pow {u : List α} :
    IsPrimitive u ↔ u ≠ [] ∧ ∀ v : List α, ∀ k : ℕ, 2 ≤ k → u ≠ (replicate k v).flatten := by
  rw [isPrimitive_iff]
  constructor
  · rintro ⟨hu, hrot⟩
    refine ⟨hu, fun v k hk heq ↦ ?_⟩
    rcases eq_or_ne v [] with rfl | hv
    · rw [replicate_nil_flatten] at heq; exact hu heq
    have hv_pos : 0 < v.length := length_pos_of_ne_nil hv
    have hv_lt : v.length < u.length := by
      rw [heq, length_replicate_flatten]
      calc v.length = 1 * v.length := (Nat.one_mul _).symm
        _ < k * v.length := Nat.mul_lt_mul_of_pos_right (by omega) hv_pos
    exact hrot v.length hv_pos hv_lt (heq ▸ rotate_replicate_flatten_length (by omega))
  · rintro ⟨hu, hpow⟩
    refine ⟨hu, fun d hd hlt hrot ↦ ?_⟩
    have hcomm : u.take d ++ u.drop d = u.drop d ++ u.take d := by
      rw [take_append_drop, ← rotate_eq_drop_append_take hlt.le, hrot]
    obtain ⟨r, a, b, har, hbr⟩ := commute_imp_common_power hcomm
    have ha : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 ↦ by
      rw [ha0] at har; have hlen := congrArg length har
      simp [min_eq_left hlt.le] at hlen; omega
    have hb : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 ↦ by
      rw [hb0] at hbr; have hlen := congrArg length hbr; simp at hlen; omega
    refine hpow r (a + b) (by omega) ?_
    rw [← take_append_drop d u, har, hbr, replicate_add_flatten]

/-- Primitivity is preserved by conjugacy. -/
theorem isPrimitive_of_isConjugate {u v : List α} (huv : IsConjugate u v) (hu : IsPrimitive u) :
    IsPrimitive v := by
  rw [isPrimitive_iff] at hu ⊢
  obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 huv
  refine ⟨by simpa [rotate_eq_nil_iff] using hu.1, fun d hd hlt hrot ↦ ?_⟩
  rw [length_rotate] at hlt
  have h1 : (u.rotate d).rotate k = u.rotate k := by
    rw [rotate_rotate, Nat.add_comm d k, ← rotate_rotate, hrot]
  exact hu.2 d hd hlt (rotate_injective k h1)

/-- For a primitive word `u`, `fun k ↦ u.rotate k` is injective on `Set.Iio u.length`. -/
theorem rotate_injOn_of_isPrimitive {u : List α} (hu : IsPrimitive u) :
    Set.InjOn u.rotate (Set.Iio u.length) := by
  rw [isPrimitive_iff] at hu
  intro i hi j hj hij
  rw [Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 : (u.rotate (j - i)).rotate i = u.rotate i := by
      rw [rotate_rotate, Nat.sub_add_cancel hlt.le, hij]
    exact absurd (rotate_injective i h1) (hu.2 (j - i) (by omega) (by omega))
  · rfl
  · have h1 : (u.rotate (i - j)).rotate j = u.rotate j := by
      rw [rotate_rotate, Nat.sub_add_cancel hgt.le, hij.symm]
    exact absurd (rotate_injective j h1) (hu.2 (i - j) (by omega) (by omega))

/-- The conjugacy class of a primitive word `u` has cardinality `u.length`. -/
theorem ncard_conjClass_of_isPrimitive {u : List α} (hu : IsPrimitive u) :
    (conjClass u).ncard = u.length := by
  rw [conjClass_eq_image_rotate (isPrimitive_iff.1 hu).1,
    (rotate_injOn_of_isPrimitive hu).ncard_image]
  rw [show Set.Iio u.length = (Finset.range u.length : Set ℕ) by ext; simp, Set.ncard_coe_finset,
    Finset.card_range]

private lemma take_add_replicate_flatten {p q : List α} {k : ℕ}
    (hk : 1 ≤ k) (hle : q.length ≤ (k - 1) * p.length) :
    ((replicate k p).flatten).take (p.length + q.length) =
      p ++ ((replicate k p).flatten).take q.length := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hsplit : (replicate k p).flatten = p ++ (replicate (k - 1) p).flatten := by
    conv_lhs => rw [hk1, replicate_succ, flatten_cons]
  conv_lhs => rw [hsplit, take_append]
  rw [take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  congr 1
  have h1 : ((replicate (k - 1) p).flatten).take q.length =
      ((replicate ((k - 1) + 1) p).flatten).take q.length := by
    rw [replicate_flatten_succ_right, take_append_of_le_length (by
      rw [length_replicate_flatten]; exact hle)]
  rwa [← hk1] at h1

private lemma pow_commute_of_primitive_eq {p q : List α} {k m : ℕ}
    (hk2 : 2 ≤ k) (hm2 : 2 ≤ m)
    (heq : (replicate k p).flatten = (replicate m q).flatten) :
    p ++ q = q ++ p := by
  have hlen : k * p.length = m * q.length := by
    have := congrArg length heq; simpa [length_replicate_flatten] using this
  have hq_rem : q.length ≤ (k - 1) * p.length := by
    have : (k - 1) * p.length + p.length = k * p.length := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    nlinarith
  have hp_rem : p.length ≤ (m - 1) * q.length := by
    have : (m - 1) * q.length + q.length = m * q.length := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    nlinarith
  have htake_p : ((replicate k p).flatten).take p.length = p := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [Nat.add_comm 1 r, replicate_succ, flatten_cons, take_left]
  have htake_q : ((replicate m q).flatten).take q.length = q := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
    rw [Nat.add_comm 1 r, replicate_succ, flatten_cons, take_left]
  calc p ++ q
      = p ++ ((replicate k p).flatten).take q.length := by rw [heq, htake_q]
    _ = ((replicate k p).flatten).take (p.length + q.length) :=
        (take_add_replicate_flatten (by omega) hq_rem).symm
    _ = ((replicate m q).flatten).take (q.length + p.length) := by rw [heq, Nat.add_comm]
    _ = q ++ ((replicate m q).flatten).take p.length :=
        take_add_replicate_flatten (by omega) hp_rem
    _ = q ++ p := by rw [← heq, htake_p]

/-- Every nonempty finite word `u` has a unique primitive root `p` such that `u = p ^ k`
with `k ≥ 1`. -/
theorem exists_unique_primitive_root {u : List α} (hu : u ≠ []) :
    ∃! p : List α, IsPrimitive p ∧ ∃ k : ℕ, 1 ≤ k ∧ u = (replicate k p).flatten := by
  have hex : ∀ n : ℕ, ∀ w : List α, w.length ≤ n → w ≠ [] →
      ∃ p : List α, IsPrimitive p ∧ ∃ k : ℕ, 1 ≤ k ∧ w = (replicate k p).flatten := by
    intro n
    induction n with
    | zero => intro w hlen hw; exact absurd (eq_nil_of_length_eq_zero (by omega)) hw
    | succ n ih =>
      intro w hlen hw
      by_cases hp : IsPrimitive w
      · exact ⟨w, hp, 1, le_rfl, by simp⟩
      · have hnot : ¬ (w ≠ [] ∧ ∀ v k, 2 ≤ k → w ≠ (replicate k v).flatten) := by
          rwa [← isPrimitive_iff_not_pow]
        push Not at hnot
        obtain ⟨v, k, hk, hv_eq⟩ := hnot hw
        have hv_ne : v ≠ [] := fun hv0 ↦ by
          rw [hv0, replicate_nil_flatten] at hv_eq; exact hw hv_eq
        have hv_lt : v.length < w.length := by
          rw [hv_eq, length_replicate_flatten]
          calc v.length = 1 * v.length := (Nat.one_mul _).symm
            _ < k * v.length := Nat.mul_lt_mul_of_pos_right (by omega) (length_pos_of_ne_nil hv_ne)
        obtain ⟨p, hp_prim, m, hm1, hm_eq⟩ := ih v (by omega) hv_ne
        exact ⟨p, hp_prim, k * m, Nat.mul_pos (by omega) hm1, by
          rw [hv_eq, hm_eq, replicate_mul_flatten]⟩
  obtain ⟨p, hp_prim, k, hk1, hkp⟩ := hex u.length u le_rfl hu
  refine ⟨p, ⟨hp_prim, k, hk1, hkp⟩, ?_⟩
  rintro q ⟨hq_prim, m, hm1, hmq⟩
  have heq : (replicate k p).flatten = (replicate m q).flatten := hkp.symm.trans hmq
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [replicate_one, flatten_cons, flatten_nil, append_nil] at heq
    have hm_lt : m < 2 := by
      by_contra hge; exact (isPrimitive_iff_not_pow.1 hp_prim).2 q m (by omega) heq
    have hm_eq : m = 1 := by omega
    subst hm_eq; simpa using heq.symm
  rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
  · simp only [replicate_one, flatten_cons, flatten_nil, append_nil] at heq
    have hk_lt : k < 2 := by
      by_contra hge; exact (isPrimitive_iff_not_pow.1 hq_prim).2 p k (by omega) heq.symm
    omega
  obtain ⟨r, a, b, har, hbr⟩ := commute_imp_common_power (pow_commute_of_primitive_eq hk2 hm2 heq)
  have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp_prim).1
  have hq_ne : q ≠ [] := (isPrimitive_iff.1 hq_prim).1
  have ha1 : a = 1 := by
    have ha0 : a ≠ 0 := fun ha0 ↦ by
      rw [ha0, replicate_zero, flatten_nil] at har; exact hp_ne har
    have ha2 : a < 2 := by
      by_contra hge; exact (isPrimitive_iff_not_pow.1 hp_prim).2 r a (by omega) har
    omega
  have hb1 : b = 1 := by
    have hb0 : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, replicate_zero, flatten_nil] at hbr; exact hq_ne hbr
    have hb2 : b < 2 := by
      by_contra hge; exact (isPrimitive_iff_not_pow.1 hq_prim).2 r b (by omega) hbr
    omega
  subst ha1; subst hb1
  simp only [replicate_one, flatten_cons, flatten_nil, append_nil] at har hbr
  rw [hbr, har]

end Primitivity

/-! ### 3. Fractional Powers and Fractional-Power Conjugacy Classes -/

section FracPow

variable {α : Type*}

/-- The fractional power $u^{n/|u|}$ of a finite word `u : List α`, defined as `u` repeated
`n / u.length` times followed by `u.take (n % u.length)` (and `[]` when `u = []`). -/
def fracPow (u : List α) (n : ℕ) : List α :=
  (replicate (n / u.length) u).flatten ++ u.take (n % u.length)

theorem fracPow_def (u : List α) (n : ℕ) :
    fracPow u n = (replicate (n / u.length) u).flatten ++ u.take (n % u.length) := by
  unfold fracPow; rfl

/-- For nonempty `u`, `fracPow u n` has length `n`. -/
@[simp, grind =] theorem length_fracPow {u : List α} (hu : u ≠ []) (n : ℕ) :
    (fracPow u n).length = n := by
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  rw [fracPow_def, length_append, length_replicate_flatten, length_take,
    min_eq_left (Nat.mod_lt n hpos).le, Nat.mul_comm (n / u.length), Nat.div_add_mod]

private lemma getElem_replicate_flatten {u : List α} (hu : u ≠ []) {k i : ℕ}
    (hi : i < (replicate k u).flatten.length) :
    (replicate k u).flatten[i] = u[i % u.length]'(Nat.mod_lt i (length_pos_of_ne_nil hu)) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [replicate_succ, flatten_cons] at hi ⊢
    by_cases hlt : i < u.length
    · rw [getElem_append_left hlt]; congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [getElem_append_right (by omega)]
      rw [ih (by rw [length_append] at hi; omega)]
      congr 1
      conv_rhs => rw [show i = (i - u.length) + u.length by omega]
      rw [Nat.add_mod_right]

/-- Elementwise formula for `fracPow u n` (`u ≠ []`). -/
theorem getElem_fracPow {u : List α} (hu : u ≠ []) {n i : ℕ} (hi : i < n) :
    (fracPow u n)[i]'(by rw [length_fracPow hu]; exact hi) =
      u[i % u.length]'(Nat.mod_lt i (length_pos_of_ne_nil hu)) := by
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  set q := n / u.length
  set r := n % u.length
  have hq_len : (replicate q u).flatten.length = q * u.length := length_replicate_flatten q u
  simp only [fracPow_def]
  by_cases hlt : i < q * u.length
  · rw [getElem_append_left (by rw [hq_len]; exact hlt),
      getElem_replicate_flatten hu (by rw [hq_len]; exact hlt)]
  · have hle : (replicate q u).flatten.length ≤ i := by rw [hq_len]; omega
    rw [getElem_append_right hle, getElem_take]
    congr 1
    have hdiv := Nat.div_add_mod n u.length
    have hmul : u.length * q = q * u.length := Nat.mul_comm _ _
    have hnq : n = q * u.length + r := by rw [← hmul]; exact hdiv.symm
    have hr : r < u.length := Nat.mod_lt n hpos
    have hrem_lt : i - q * u.length < u.length := by omega
    rw [hq_len]
    conv_rhs => rw [show i = (i - q * u.length) + q * u.length by omega]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]

/-- Evaluating `fracPow u` at `u.length` recovers `u`. -/
@[simp] theorem fracPow_length (u : List α) : fracPow u u.length = u := by
  by_cases hu : u = []
  · subst hu; simp [fracPow_def]
  · simp [fracPow_def, Nat.div_self (length_pos_of_ne_nil hu)]

/-- Evaluating `fracPow u` at `0` gives `[]`. -/
@[simp, grind =] theorem fracPow_zero (u : List α) : fracPow u 0 = [] := by simp [fracPow_def]

/-- Evaluating `fracPow u` at `k * u.length` gives `(replicate k u).flatten`. -/
theorem fracPow_mul (u : List α) (k : ℕ) :
    fracPow u (k * u.length) = (replicate k u).flatten := by
  by_cases hu : u = []
  · subst hu; simp [fracPow_def]
  · simp [fracPow_def, Nat.mul_div_cancel k (length_pos_of_ne_nil hu)]

/-- Prefix truncation of `fracPow u n` at `m ≤ n` gives `fracPow u m`. -/
theorem take_fracPow (u : List α) {m n : ℕ} (hmn : m ≤ n) :
    (fracPow u n).take m = fracPow u m := by
  by_cases hu : u = []
  · subst hu; simp [fracPow_def]
  · refine ext_getElem (by simp [length_fracPow hu, hmn]) fun i hi _ ↦ ?_
    have him : i < m := by simpa [length_fracPow hu, hmn] using hi
    rw [getElem_take, getElem_fracPow hu (him.trans_le hmn), getElem_fracPow hu him]

/-- Dropping the first symbol of `fracPow u n` (`u ≠ []`, `1 ≤ n`) shifts to `u.rotate 1`. -/
theorem drop_one_fracPow {u : List α} (hu : u ≠ []) {n : ℕ} (hn : 1 ≤ n) :
    (fracPow u n).drop 1 = fracPow (u.rotate 1) (n - 1) := by
  have hu' : u.rotate 1 ≠ [] := by simpa [rotate_eq_nil_iff] using hu
  refine ext_getElem (by simp [length_fracPow hu, length_fracPow hu']) fun i hi _ ↦ ?_
  have hi' : i < n - 1 := by simpa [length_fracPow hu] using hi
  rw [getElem_drop, getElem_fracPow hu (by omega : 1 + i < n), getElem_fracPow hu' hi',
    getElem_rotate]
  congr 1; simp only [length_rotate]; rw [Nat.mod_add_mod, Nat.add_comm 1 i]

/-- Successor recurrence on the right for `fracPow u (n + 1)`. -/
theorem fracPow_succ_eq_append {u : List α} (hu : u ≠ []) (n : ℕ) :
    fracPow u (n + 1) =
      fracPow u n ++ [u[n % u.length]'(Nat.mod_lt n (length_pos_of_ne_nil hu))] := by
  refine ext_getElem (by simp [length_fracPow hu]) fun i hi _ ↦ ?_
  have hi' : i < n + 1 := by simpa [length_fracPow hu] using hi
  rw [getElem_fracPow hu hi']
  by_cases hlt : i < n
  · rw [getElem_append_left (by rw [length_fracPow hu]; exact hlt), getElem_fracPow hu hlt]
  · have hieq : i = n := by omega
    subst hieq
    rw [getElem_append_right (by rw [length_fracPow hu])]
    simp [length_fracPow hu]

/-- Successor recurrence on the left for `fracPow u (n + 1)`. -/
theorem fracPow_succ_eq_cons {u : List α} (hu : u ≠ []) (n : ℕ) :
    fracPow u (n + 1) =
      u[0]'(length_pos_of_ne_nil hu) :: fracPow (u.rotate 1) n := by
  have hu' : u.rotate 1 ≠ [] := by simpa [rotate_eq_nil_iff] using hu
  refine ext_getElem (by simp [length_fracPow hu, length_fracPow hu']) fun i hi _ ↦ ?_
  have hi' : i < n + 1 := by simpa [length_fracPow hu] using hi
  rw [getElem_fracPow hu hi']
  cases i with
  | zero => simp [Nat.zero_mod]
  | succ j =>
    rw [getElem_cons_succ, getElem_fracPow hu' (by omega), getElem_rotate]
    congr 1; simp only [length_rotate]; rw [Nat.mod_add_mod]

/-- For `m ≤ n`, `fracPow u m` is a contiguous factor of `fracPow u n`. -/
theorem fracPow_isInfix_of_le (u : List α) {m n : ℕ} (hmn : m ≤ n) :
    fracPow u m <:+: fracPow u n := by
  rw [← take_fracPow u hmn]
  exact (take_prefix m (fracPow u n)).isInfix

/-- Fractional-power conjugacy class `[u]_n = { v^{n/|v|} | v ∈ [u] }`. -/
def fracPowClass (u : List α) (n : ℕ) : Set (List α) :=
  (fun v ↦ fracPow v n) '' conjClass u

theorem fracPowClass_def (u : List α) (n : ℕ) :
    fracPowClass u n = (fun v ↦ fracPow v n) '' conjClass u := by
  unfold fracPowClass; rfl

@[simp, grind =] theorem mem_fracPowClass_iff {u t : List α} {n : ℕ} :
    t ∈ fracPowClass u n ↔ ∃ v : List α, IsConjugate u v ∧ fracPow v n = t := by
  rw [fracPowClass_def]
  simp only [Set.mem_image, mem_conjClass_iff]

/-- Every fractional-power conjugacy class is finite. -/
theorem fracPowClass_finite (u : List α) (n : ℕ) : (fracPowClass u n).Finite := by
  rw [fracPowClass_def]
  exact (conjClass_finite u).image _

/-- At `n = u.length`, `fracPowClass u u.length` coincides with `conjClass u`. -/
theorem fracPowClass_self_length {u : List α} (hu : u ≠ []) :
    fracPowClass u u.length = conjClass u := by
  ext t
  simp only [mem_fracPowClass_iff, mem_conjClass_iff]
  constructor
  · rintro ⟨v, huv, rfl⟩
    have hv_ne : v ≠ [] := fun hv0 ↦
      hu (eq_nil_of_length_eq_zero (by rw [isConjugate_length_eq huv, hv0, length_nil]))
    rwa [isConjugate_length_eq huv, fracPow_def, Nat.div_self (length_pos_of_ne_nil hv_ne),
      Nat.mod_self, take_zero, append_nil, replicate_one, flatten_cons, flatten_nil, append_nil]
  · intro hut
    have ht_ne : t ≠ [] := fun ht0 ↦
      hu (eq_nil_of_length_eq_zero (by rw [isConjugate_length_eq hut, ht0, length_nil]))
    refine ⟨t, hut, ?_⟩
    rw [isConjugate_length_eq hut, fracPow_def, Nat.div_self (length_pos_of_ne_nil ht_ne),
      Nat.mod_self, take_zero, append_nil, replicate_one, flatten_cons, flatten_nil, append_nil]

/-- Conjugate words define identical fractional-power classes `[u]_n = [v]_n`. -/
theorem fracPowClass_eq_of_isConjugate {u v : List α} (h : IsConjugate u v) (n : ℕ) :
    fracPowClass u n = fracPowClass v n := by
  rw [fracPowClass_def, fracPowClass_def, conjClass_eq_iff.2 h]

/-- Every word in `fracPowClass u n` (for `u ≠ []`) has length `n`. -/
theorem length_eq_of_mem_fracPowClass {u t : List α} {n : ℕ} (hu : u ≠ [])
    (ht : t ∈ fracPowClass u n) : t.length = n := by
  obtain ⟨v, huv, rfl⟩ := (mem_fracPowClass_iff).1 ht
  have hv : v ≠ [] := fun hv0 ↦ by
    have hlen := isConjugate_length_eq huv; rw [hv0, length_nil] at hlen
    exact hu (eq_nil_of_length_eq_zero hlen)
  exact length_fracPow hv n

/-- Factor-closed sets containing `[u]_n` also contain `[u]_m` for all `m ≤ n`. -/
theorem fracPowClass_subset_of_le {u : List α} {S : Set (List α)} {m n : ℕ} (hmn : m ≤ n)
    (hn : fracPowClass u n ⊆ S) (hfac : ∀ v ∈ S, ∀ t : List α, t <:+: v → t ∈ S) :
    fracPowClass u m ⊆ S := by
  rintro t ht
  obtain ⟨v, huv, rfl⟩ := (mem_fracPowClass_iff).1 ht
  exact hfac (fracPow v n) (hn ((mem_fracPowClass_iff).2 ⟨v, huv, rfl⟩))
    (fracPow v m) (fracPow_isInfix_of_le v hmn)

/-- Conjugacy class of a `k`-th power `(replicate k u).flatten` equals `[u]_{k |u|}`. -/
theorem conjClass_replicate_flatten (u : List α) (k : ℕ) :
    conjClass (replicate k u).flatten = fracPowClass u (k * u.length) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext t; simp only [Nat.zero_mul, replicate_zero, flatten_nil, conjClass_nil,
      Set.mem_singleton_iff, mem_fracPowClass_iff, fracPow_zero]
    exact ⟨fun ht ↦ ⟨u, isConjugate_refl u, ht.symm⟩, fun ⟨_, _, hv⟩ ↦ hv.symm⟩
  rcases eq_or_ne u [] with rfl | hu
  · ext t; simp only [length_nil, mul_zero, replicate_nil_flatten, conjClass_nil,
      Set.mem_singleton_iff, mem_fracPowClass_iff, fracPow_zero]
    exact ⟨fun ht ↦ ⟨[], isConjugate_refl [], ht.symm⟩, fun ⟨_, _, hv⟩ ↦ hv.symm⟩
  have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
  ext t
  simp only [mem_conjClass_iff, mem_fracPowClass_iff]
  constructor
  · rw [isConjugate_iff_exists_rotate]
    rintro ⟨r, rfl⟩
    let d := r % u.length
    have hd_lt : d < u.length := Nat.mod_lt r hu_pos
    have hxy : u = u.take d ++ u.drop d := (take_append_drop d u).symm
    have hx_len : (u.take d).length = d := by simp [hd_lt.le]
    let v := u.drop d ++ u.take d
    have hv_conj : IsConjugate u v := (isConjugate_iff _ _).2 ⟨u.take d, u.drop d, hxy, rfl⟩
    refine ⟨v, hv_conj, ?_⟩
    have hv_len : v.length = u.length := (isConjugate_length_eq hv_conj).symm
    rw [← hv_len, fracPow_mul]
    have hr_decomp : r = (r / u.length) * u.length + d := by
      have := Nat.div_add_mod r u.length; rw [Nat.mul_comm] at this; exact this.symm
    have hrot_mod : (replicate k u).flatten.rotate r = (replicate k u).flatten.rotate d := by
      conv_lhs => rw [hr_decomp]
      rw [← rotate_rotate, rotate_replicate_flatten_mul_length hk]
    rw [hrot_mod]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 m]
    have hstep : (replicate (m + 1) u).flatten =
        u.take d ++ ((replicate m (u.drop d ++ u.take d)).flatten ++ u.drop d) := by
      conv_lhs => rw [hxy]
      exact replicate_flatten_rotate_step m
    have hrot : (u.take d ++ ((replicate m (u.drop d ++ u.take d)).flatten ++ u.drop d)).rotate
        (u.take d).length =
        ((replicate m (u.drop d ++ u.take d)).flatten ++ u.drop d) ++ u.take d :=
      rotate_append_length_eq _ _
    rw [hstep]
    symm
    calc (u.take d ++ ((replicate m (u.drop d ++ u.take d)).flatten ++ u.drop d)).rotate d
        = (u.take d ++ ((replicate m (u.drop d ++ u.take d)).flatten ++ u.drop d)).rotate
            (u.take d).length := by rw [hx_len]
      _ = ((replicate m (u.drop d ++ u.take d)).flatten ++ u.drop d) ++ u.take d := hrot
      _ = (replicate m (u.drop d ++ u.take d)).flatten ++ (u.drop d ++ u.take d) :=
          append_assoc _ _ _
      _ = (replicate (m + 1) v).flatten := (replicate_flatten_succ_right m v).symm
  · rintro ⟨v, huv, rfl⟩
    have hv_len : v.length = u.length := (isConjugate_length_eq huv).symm
    rw [← hv_len, fracPow_mul]
    obtain ⟨x, y, hxy, hyx⟩ := (isConjugate_iff _ _).1 huv
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [isConjugate_iff]
    refine ⟨x, (replicate (k - 1) (y ++ x)).flatten ++ y, ?_, ?_⟩
    · conv_lhs => rw [hk1, hxy, replicate_flatten_rotate_step]
    · conv_lhs => rw [hk1, hyx, replicate_flatten_succ_right]
      rw [append_assoc]

private lemma injOn_fracPow_conjClass {p : List α} (hp : IsPrimitive p) {n : ℕ}
    (hn : p.length - 1 ≤ n) : Set.InjOn (fun v ↦ fracPow v n) (conjClass p) := by
  intro u hu v hv huv
  dsimp only at huv
  have hu_len : u.length = p.length := length_eq_of_mem_conjClass hu
  have hv_len : v.length = p.length := length_eq_of_mem_conjClass hv
  have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp).1
  have hu_ne : u ≠ [] := fun h0 ↦
    hp_ne (eq_nil_of_length_eq_zero (by rw [← hu_len, h0, length_nil]))
  have hv_ne : v ≠ [] := fun h0 ↦
    hp_ne (eq_nil_of_length_eq_zero (by rw [← hv_len, h0, length_nil]))
  by_cases hle : p.length ≤ n
  · have htu := congrArg (List.take p.length) huv
    rw [← hu_len, take_fracPow u (by omega), fracPow_length, hu_len, ← hv_len,
      take_fracPow v (by omega), fracPow_length] at htu
    exact htu
  · have hlen_u : u.length = n + 1 := by omega
    have hlen_v : v.length = n + 1 := by omega
    have hu_split : u = fracPow u n ++ [u[n]'(by omega)] := by
      conv_lhs => rw [← fracPow_length u, hlen_u, fracPow_succ_eq_append hu_ne]
      simp [hlen_u]
    have hv_split : v = fracPow v n ++ [v[n]'(by omega)] := by
      conv_lhs => rw [← fracPow_length v, hlen_v, fracPow_succ_eq_append hv_ne]
      simp [hlen_v]
    have hperm : fracPow u n ++ [u[n]'(by omega)] ~ fracPow v n ++ [v[n]'(by omega)] := by
      have h := isConjugate_perm
        (isConjugate_trans (isConjugate_symm ((mem_conjClass_iff).1 hu)) ((mem_conjClass_iff).1 hv))
      conv_lhs at h => rw [hu_split]
      conv_rhs at h => rw [hv_split]
      exact h
    rw [huv] at hperm
    have ha : u[n]'(by omega) = v[n]'(by omega) := by
      simpa using (perm_append_left_iff _).1 hperm
    calc u = fracPow u n ++ [u[n]'(by omega)] := hu_split
      _ = fracPow v n ++ [v[n]'(by omega)] := by rw [huv, ha]
      _ = v := hv_split.symm

/-- **Lemma `size` (Part 1)**: for primitive `p` and `p.length - 1 ≤ n`, `|[p]_n| = |p|`. -/
theorem ncard_fracPowClass {p : List α} (hp : IsPrimitive p) {n : ℕ}
    (hn : p.length - 1 ≤ n) : (fracPowClass p n).ncard = p.length := by
  rw [fracPowClass_def, (injOn_fracPow_conjClass hp hn).ncard_image,
    ncard_conjClass_of_isPrimitive hp]

private lemma countP_eq_sum_fin (P : α → Bool) (l : List α) :
    (∑ i : Fin l.length, if P l[i] then 1 else 0) = l.countP P := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [length_cons, countP_cons]
    rw [Fin.sum_univ_succ]
    have h0 : (if P (a :: l)[(0 : Fin (l.length + 1))] then 1 else 0) =
        if P a then 1 else 0 := rfl
    have hs : (∑ i : Fin l.length, if P (a :: l)[i.succ] then 1 else 0) =
        ∑ i : Fin l.length, if P l[i] then 1 else 0 := rfl
    rw [h0, hs, ih, Nat.add_comm]

private lemma coe_image_fracPow_rotate {p : List α} {n : ℕ} (hp_len : p.length = n + 1)
    [DecidableEq (List α)] :
    ((Finset.univ : Finset (Fin (n + 1))).image
      (fun k : Fin (n + 1) ↦ fracPow (p.rotate k.val) n) : Set (List α)) = fracPowClass p n := by
  ext t
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, mem_fracPowClass_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨p.rotate k.val, isConjugate_iff_exists_rotate.2 ⟨k.val, rfl⟩, rfl⟩
  · rintro ⟨u, hpu, rfl⟩
    obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hpu
    refine ⟨⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, ?_⟩
    dsimp only
    have hmod : p.rotate (k % (n + 1)) = p.rotate k := by rw [← hp_len, rotate_mod]
    rw [hmod]

private lemma sum_countP_fracPowClass_pred {p : List α} (hp : IsPrimitive p) {n : ℕ}
    (hlen : p.length = n + 1) (P : α → Bool) [DecidableEq (List α)] :
    (∑ w ∈ (Finset.univ : Finset (Fin (n + 1))).image
      (fun k : Fin (n + 1) ↦ fracPow (p.rotate k.val) n), w.countP P) = n * p.countP P := by
  have hinj : Function.Injective (fun k : Fin (n + 1) ↦ fracPow (p.rotate k.val) n) := by
    intro k₁ k₂ hk
    have hk_rot : p.rotate k₁.val = p.rotate k₂.val :=
      injOn_fracPow_conjClass hp (by omega)
        ((mem_conjClass_iff).2 (isConjugate_iff_exists_rotate.2 ⟨k₁.val, rfl⟩))
        ((mem_conjClass_iff).2 (isConjugate_iff_exists_rotate.2 ⟨k₂.val, rfl⟩)) hk
    exact Fin.ext ((rotate_injOn_of_isPrimitive hp) (by simpa [hlen] using k₁.isLt)
      (by simpa [hlen] using k₂.isLt) hk_rot)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hterm : ∀ k : Fin (n + 1),
      (fracPow (p.rotate k.val) n).countP P +
        (if P (p[(n + k.val) % (n + 1)]'(by rw [hlen]; exact Nat.mod_lt _ (Nat.succ_pos n)))
          then 1 else 0) = p.countP P := by
    intro k
    have hpk_ne : p.rotate k.val ≠ [] := by
      simpa [rotate_eq_nil_iff] using (isPrimitive_iff.1 hp).1
    have hpk_len : (p.rotate k.val).length = n + 1 := by rw [length_rotate, hlen]
    have hsplit : p.rotate k.val = fracPow (p.rotate k.val) n ++
        [(p.rotate k.val)[n % (p.rotate k.val).length]'(Nat.mod_lt _
          (length_pos_of_ne_nil hpk_ne))] := by
      conv_lhs => rw [← fracPow_length (p.rotate k.val), hpk_len, fracPow_succ_eq_append hpk_ne]
    rw [← (rotate_perm p k.val).countP_eq P]
    conv_rhs => rw [hsplit]
    rw [countP_append, countP_singleton]
    congr 2; simp only [hpk_len, Nat.mod_eq_of_lt (Nat.lt_succ_self n), getElem_rotate, hlen]
  have hsum_add : (∑ k : Fin (n + 1), (fracPow (p.rotate k.val) n).countP P) +
      (∑ k : Fin (n + 1),
        if P (p[(n + k.val) % (n + 1)]'(by rw [hlen]; exact Nat.mod_lt _ (Nat.succ_pos n)))
          then 1 else 0) = (n + 1) * p.countP P := by
    rw [← Finset.sum_add_distrib]; simp_rw [hterm]; simp [Finset.sum_const, smul_eq_mul]
  let σ : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun k ↦ ⟨(n + k.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      invFun := fun j ↦ ⟨(j.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun k ↦ Fin.ext (by
        dsimp only; rw [Nat.mod_add_mod, show n + k.val + 1 = (n + 1) + k.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun j ↦ Fin.ext (by
        dsimp only; rw [Nat.add_mod_mod, show n + (j.val + 1) = (n + 1) + j.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]) }
  have hsum_shift : (∑ k : Fin (n + 1),
      if P (p[(n + k.val) % (n + 1)]'(by rw [hlen]; exact Nat.mod_lt _ (Nat.succ_pos n)))
        then 1 else 0) = p.countP P := by
    have h1 : (∑ k : Fin (n + 1),
        if P (p[(n + k.val) % (n + 1)]'(by rw [hlen]; exact Nat.mod_lt _ (Nat.succ_pos n)))
          then 1 else 0) =
        ∑ k : Fin (n + 1),
          if P (p[(σ k).val]'(by rw [hlen]; exact (σ k).isLt)) then 1 else 0 := rfl
    have h2 : (∑ j : Fin (n + 1), if P (p[j.val]'(by omega)) then 1 else 0) =
        ∑ j : Fin p.length, if P p[j] then 1 else 0 :=
      Fintype.sum_equiv (finCongr hlen.symm) _ _ (fun _ ↦ rfl)
    rw [h1, Fintype.sum_equiv σ _ (fun j ↦ if P (p[j.val]'(by omega)) then 1 else 0)
      (fun _ ↦ rfl), h2, countP_eq_sum_fin]
  rw [hsum_shift, Nat.succ_mul] at hsum_add; omega

/-- **Lemma `size` (Part 2)**: for primitive words `p, q` of the same length and
`n ≥ max 1 (p.length - 1)`, `[p]_n = [q]_n` iff `p` and `q` are conjugate. -/
theorem fracPowClass_eq_iff {p q : List α} (hp : IsPrimitive p) (hq : IsPrimitive q)
    (hlen : p.length = q.length) {n : ℕ} (hn1 : 1 ≤ n) (hn : p.length - 1 ≤ n) :
    fracPowClass p n = fracPowClass q n ↔ IsConjugate p q := by
  refine ⟨fun heq ↦ ?_, fun hconj ↦ fracPowClass_eq_of_isConjugate hconj n⟩
  by_cases hle : p.length ≤ n
  · obtain ⟨v, hqv, hvp⟩ : fracPow p n ∈ fracPowClass q n :=
      (mem_fracPowClass_iff).1 (heq ▸ (mem_fracPowClass_iff).2 ⟨p, isConjugate_refl p, rfl⟩)
    dsimp only at hvp
    have hv_len : v.length = p.length := (isConjugate_length_eq hqv).symm.trans hlen.symm
    have htake := congrArg (List.take p.length) hvp
    rw [← hv_len, take_fracPow v (by omega), fracPow_length, hv_len,
      take_fracPow p hle, fracPow_length] at htake
    exact isConjugate_symm (htake ▸ hqv)
  · have hp_len : p.length = n + 1 := by omega
    have hq_len : q.length = n + 1 := hlen.symm.trans hp_len
    have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp).1
    obtain ⟨v, hqv, hvp⟩ : fracPow p n ∈ fracPowClass q n :=
      (mem_fracPowClass_iff).1 (heq ▸ (mem_fracPowClass_iff).2 ⟨p, isConjugate_refl p, rfl⟩)
    dsimp only at hvp
    have hv_len : v.length = n + 1 := (isConjugate_length_eq hqv).symm.trans hq_len
    have hv_ne : v ≠ [] := fun h0 ↦ by rw [h0, length_nil] at hv_len; omega
    classical
    let P : α → Bool := fun x ↦ decide (x = p[n]'(by omega))
    have hfinset_eq :
        (Finset.univ : Finset (Fin (n + 1))).image
          (fun k : Fin (n + 1) ↦ fracPow (p.rotate k.val) n) =
        (Finset.univ : Finset (Fin (n + 1))).image
          (fun k : Fin (n + 1) ↦ fracPow (q.rotate k.val) n) :=
      Finset.coe_inj.1
        (by rw [coe_image_fracPow_rotate hp_len, coe_image_fracPow_rotate hq_len, heq])
    have hmul_count : n * p.countP P = n * q.countP P := by
      rw [← sum_countP_fracPowClass_pred hp hp_len P,
        ← sum_countP_fracPowClass_pred hq hq_len P, hfinset_eq]
    have hv_count : v.countP P = p.countP P :=
      ((isConjugate_perm hqv).symm.countP_eq P).trans
        (Nat.eq_of_mul_eq_mul_left hn1 hmul_count).symm
    have hp_split : p = fracPow p n ++ [p[n]'(by omega)] := by
      conv_lhs => rw [← fracPow_length p, hp_len, fracPow_succ_eq_append hp_ne]
      simp [hp_len]
    have hv_split : v = fracPow v n ++ [v[n]'(by omega)] := by
      conv_lhs => rw [← fracPow_length v, hv_len, fracPow_succ_eq_append hv_ne]
      simp [hv_len]
    have hcount_last : (fracPow p n).countP P + 1 =
        (fracPow p n).countP P + (if P (v[n]'(by omega)) then 1 else 0) := by
      have hp_c : p.countP P = (fracPow p n).countP P + 1 := by
        conv_lhs => rw [hp_split]; simp [countP_append, P]
      have hv_c : v.countP P = (fracPow p n).countP P +
          (if P (v[n]'(by omega)) then 1 else 0) := by
        conv_lhs => rw [hv_split, hvp]; simp [countP_append, countP_singleton]
      rw [← hp_c, ← hv_c, hv_count]
    have hlast : v[n]'(by omega) = p[n]'(by omega) := by
      have hp_true : P (v[n]'(by omega)) = true := by
        by_contra hfalse; simp only [Bool.not_eq_true] at hfalse
        simp [hfalse] at hcount_last
      simpa [P] using hp_true
    exact isConjugate_symm ((by rw [hp_split, hv_split, hvp, hlast] : p = v) ▸ hqv)

/-- Counterexample showing `1 ≤ n` is needed in Lemma `size` (`fracPowClass_eq_iff`):
at `n = 0`, `[false]` and `[true]` are non-conjugate primitive words of length `1`, yet
`[[false]]_0 = {[]} = [[true]]_0`. -/
theorem fracPowClass_zero_counterexample :
    IsPrimitive [false] ∧ IsPrimitive [true] ∧ [false].length = [true].length ∧
      [false].length - 1 ≤ 0 ∧
      fracPowClass [false] 0 = fracPowClass [true] 0 ∧ ¬ IsConjugate [false] [true] := by
  refine ⟨isPrimitive_singleton false, isPrimitive_singleton true, rfl, le_rfl, ?_, ?_⟩
  · ext t
    simp only [mem_fracPowClass_iff, fracPow_zero]
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨[true], isConjugate_refl _, h⟩,
      fun ⟨_, _, h⟩ ↦ ⟨[false], isConjugate_refl _, h⟩⟩
  · intro h
    have hlen := isConjugate_count_eq h false
    simp at hlen

/-! ### 4. Example 1 (`Preliminaries.tex`) -/

section Example1

private lemma conjClass_aba_aux {v : List Bool} :
    v ∈ conjClass [false, true, false] ↔
      v = [false, false, true] ∨ v = [false, true, false] ∨ v = [true, false, false] := by
  rw [mem_conjClass_iff, isConjugate_iff_exists_rotate]
  constructor
  · rintro ⟨k, rfl⟩; rw [← rotate_mod]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> simp [h]
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Example 1 (`aba^{5/3} = abaab`). -/
theorem example1_fracPow_five_thirds :
    fracPow [false, true, false] 5 = [false, true, false, false, true] := by
  simp [fracPow_def]

/-- Example 1 (`aba^{2/3} = ab`). -/
theorem example1_fracPow_two_thirds :
    fracPow [false, true, false] 2 = [false, true] := by
  simp [fracPow_def]

/-- Example 1 (`[aba] = {aab, aba, baa}`). -/
theorem example1_conjClass :
    conjClass [false, true, false] =
      {[false, false, true], [false, true, false], [true, false, false]} := by
  ext v; simp only [conjClass_aba_aux, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Example 1 (`[aba]_1 = {a, b}`). -/
theorem example1_fracPowClass_one :
    fracPowClass [false, true, false] 1 = {[false], [true]} := by
  ext t; simp only [mem_fracPowClass_iff, ← mem_conjClass_iff, conjClass_aba_aux,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨v, rfl | rfl | rfl, rfl⟩ <;> simp [fracPow_def], ?_⟩
  rintro (rfl | rfl)
  · exact ⟨[false, false, true], Or.inl rfl, by simp [fracPow_def]⟩
  · exact ⟨[true, false, false], Or.inr (Or.inr rfl), by simp [fracPow_def]⟩

/-- Example 1 (`[aba]_2 = {aa, ab, ba}`). -/
theorem example1_fracPowClass_two :
    fracPowClass [false, true, false] 2 = {[false, false], [false, true], [true, false]} := by
  ext t; simp only [mem_fracPowClass_iff, ← mem_conjClass_iff, conjClass_aba_aux,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨v, rfl | rfl | rfl, rfl⟩ <;> simp [fracPow_def], ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨[false, false, true], Or.inl rfl, by simp [fracPow_def]⟩
  · exact ⟨[false, true, false], Or.inr (Or.inl rfl), by simp [fracPow_def]⟩
  · exact ⟨[true, false, false], Or.inr (Or.inr rfl), by simp [fracPow_def]⟩

/-- Example 1 (`[aba]_5 = {aabaa, abaab, baaba}`). -/
theorem example1_fracPowClass_five :
    fracPowClass [false, true, false] 5 =
      {[false, false, true, false, false], [false, true, false, false, true],
        [true, false, false, true, false]} := by
  ext t; simp only [mem_fracPowClass_iff, ← mem_conjClass_iff, conjClass_aba_aux,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨v, rfl | rfl | rfl, rfl⟩ <;> simp [fracPow_def], ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨[false, false, true], Or.inl rfl, by simp [fracPow_def]⟩
  · exact ⟨[false, true, false], Or.inr (Or.inl rfl), by simp [fracPow_def]⟩
  · exact ⟨[true, false, false], Or.inr (Or.inr rfl), by simp [fracPow_def]⟩

end Example1

end FracPow

end Papers.arxiv_2207_05859
