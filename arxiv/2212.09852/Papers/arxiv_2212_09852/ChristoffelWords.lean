module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Christoffel

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Binary Letter Counts, Recursive Christoffel Words, and Mechanical Characterization

This module formalizes under standard Lean axioms the binary word counts and the equivalence
between recursively defined Christoffel words and mechanical lower Christoffel words
`List.lowerChristoffel a b` from Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner,
*A $q$-analog of the Markoff injectivity conjecture holds* (`arXiv:2212.09852v4`,
`qmarkoff.tex`).

## Main declarations

- **Binary word letter counts**: `countZero`, `countOne`, `length_eq_countZero_add_countOne`,
  `countOne_lowerChristoffel`, `countZero_lowerChristoffel`.
- **Recursive Christoffel words and shortest witnesses**: `IsChristoffelWord`,
  `isChristoffelWord_false`, `isChristoffelWord_true`, `isChristoffelWord_false_true`,
  `isChristoffelWord_001`, `isChristoffelWord_011`, `isChristoffelWord_0001`,
  `isChristoffelWord_00101`, `isChristoffelWord_01011`, `isChristoffelWord_0111`,
  `isChristoffelWord_00001`, `isChristoffelWord_0001001`, `isChristoffelWord_00100101`,
  `isChristoffelWord_0010101`.
- **Mechanical and standard-pair characterization**:
  `isChristoffelWord_iff_exists_lowerChristoffel`, `lowerChristoffel_append_of_det_eq_one`,
  `det_eq_one_of_lowerChristoffel_append`, `det_param_rec`,
  `isChristoffelWord_standardPair_of_det_eq_one`, `exists_standard_split`.

## Source correspondence

- `qmarkoff.tex`, Section 1 (lines 71–83): recursive definition of
  Christoffel words, shortest Christoffel words, and equivalence with lower mechanical Christoffel
  words — `IsChristoffelWord`, `isChristoffelWord_iff_exists_lowerChristoffel`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Binary Word Letter Counts (`false = 0`, `true = 1`) -/

/-- Number of `false` (`0`) letters in a binary word `w : List Bool`, written $|w|_{\mathtt{0}}$. -/
def countZero (w : List Bool) : ℕ := w.count false

lemma countZero_def (w : List Bool) : countZero w = w.count false := by rfl

@[simp, grind =] lemma countZero_nil : countZero [] = 0 := by rfl

@[simp, grind =] lemma countZero_cons (b : Bool) (w : List Bool) :
    countZero (b :: w) = countZero w + if b then 0 else 1 := by cases b <;> simp [countZero]

@[grind =] lemma countZero_singleton (b : Bool) : countZero [b] = if b then 0 else 1 := by simp

@[simp, grind =] lemma countZero_append (u v : List Bool) :
    countZero (u ++ v) = countZero u + countZero v := by simp [countZero]

@[simp, grind =] lemma countZero_reverse (w : List Bool) :
    countZero w.reverse = countZero w := by simp [countZero]

/-- Number of `true` (`1`) letters in a binary word `w : List Bool`, written $|w|_{\mathtt{1}}$. -/
def countOne (w : List Bool) : ℕ := List.countTrue w

lemma countOne_def (w : List Bool) : countOne w = List.countTrue w := by rfl

lemma countOne_eq_count_true (w : List Bool) : countOne w = w.count true := by
  rw [countOne_def, List.countTrue_def]

@[simp, grind =] lemma countOne_nil : countOne [] = 0 := by rw [countOne_def, List.countTrue_nil]

@[simp, grind =] lemma countOne_cons (b : Bool) (w : List Bool) :
    countOne (b :: w) = countOne w + if b then 1 else 0 := by
  rw [countOne_def, countOne_def, List.countTrue_cons]

@[grind =] lemma countOne_singleton (b : Bool) : countOne [b] = if b then 1 else 0 := by simp

@[simp, grind =] lemma countOne_append (u v : List Bool) :
    countOne (u ++ v) = countOne u + countOne v := by
  rw [countOne_def, countOne_def, countOne_def, List.countTrue_append]

@[simp, grind =] lemma countOne_reverse (w : List Bool) : countOne w.reverse = countOne w := by
  rw [countOne_def, countOne_def, List.countTrue_reverse]

/-- Every binary word `w` has length equal to `countZero w + countOne w`. -/
theorem length_eq_countZero_add_countOne (w : List Bool) :
    w.length = countZero w + countOne w := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ih] <;> omega

/-- The lower Christoffel word `List.lowerChristoffel a b` with `0 < a + b` has `b` ones. -/
theorem countOne_lowerChristoffel {a b : ℕ} (hpos : 0 < a + b) :
    countOne (List.lowerChristoffel a b) = b := by
  rw [countOne_def, List.countTrue_lowerChristoffel hpos]

/-- The lower Christoffel word `List.lowerChristoffel a b` with `0 < a + b` has `a` zeros. -/
theorem countZero_lowerChristoffel {a b : ℕ} (hpos : 0 < a + b) :
    countZero (List.lowerChristoffel a b) = a := by
  have hlen := length_eq_countZero_add_countOne (List.lowerChristoffel a b)
  rw [List.length_lowerChristoffel, countOne_lowerChristoffel hpos] at hlen; omega

/-! ### 2. Recursive Christoffel Words and Mechanical Characterization -/

/-- Recursive definition of lower Christoffel words over `Bool` (`false = 0`, `true = 1`):
`[false]`, `[true]`, and `[false, true]` are Christoffel words, and whenever `u`, `v`, and `u ++ v`
are Christoffel words, so are `u ++ u ++ v` and `u ++ v ++ v`. -/
inductive IsChristoffelWord : List Bool → Prop
  | zero : IsChristoffelWord [false]
  | one : IsChristoffelWord [true]
  | zero_one : IsChristoffelWord [false, true]
  | left_child {u v : List Bool} :
      IsChristoffelWord u → IsChristoffelWord v → IsChristoffelWord (u ++ v) →
        IsChristoffelWord (u ++ u ++ v)
  | right_child {u v : List Bool} :
      IsChristoffelWord u → IsChristoffelWord v → IsChristoffelWord (u ++ v) →
        IsChristoffelWord (u ++ v ++ v)

/-- `[false]` (`0`) is a Christoffel word. -/
theorem isChristoffelWord_false : IsChristoffelWord [false] := .zero

/-- `[true]` (`1`) is a Christoffel word. -/
theorem isChristoffelWord_true : IsChristoffelWord [true] := .one

/-- `[false, true]` (`01`) is a Christoffel word. -/
theorem isChristoffelWord_false_true : IsChristoffelWord [false, true] := .zero_one

/-- `[false, false, true]` (`001`) is a Christoffel word. -/
theorem isChristoffelWord_001 : IsChristoffelWord [false, false, true] :=
  .left_child .zero .one .zero_one

/-- `[false, true, true]` (`011`) is a Christoffel word. -/
theorem isChristoffelWord_011 : IsChristoffelWord [false, true, true] :=
  .right_child .zero .one .zero_one

/-- `[false, false, false, true]` (`0001`) is a Christoffel word. -/
theorem isChristoffelWord_0001 : IsChristoffelWord [false, false, false, true] :=
  .left_child .zero .zero_one isChristoffelWord_001

/-- `[false, false, true, false, true]` (`00101`) is a Christoffel word. -/
theorem isChristoffelWord_00101 : IsChristoffelWord [false, false, true, false, true] :=
  .right_child .zero .zero_one isChristoffelWord_001

/-- `[false, true, false, true, true]` (`01011`) is a Christoffel word. -/
theorem isChristoffelWord_01011 : IsChristoffelWord [false, true, false, true, true] :=
  .left_child .zero_one .one isChristoffelWord_011

/-- `[false, true, true, true]` (`0111`) is a Christoffel word. -/
theorem isChristoffelWord_0111 : IsChristoffelWord [false, true, true, true] :=
  .right_child .zero_one .one isChristoffelWord_011

/-- `[false, false, false, false, true]` (`00001`) is a Christoffel word. -/
theorem isChristoffelWord_00001 : IsChristoffelWord [false, false, false, false, true] :=
  .left_child .zero isChristoffelWord_001 isChristoffelWord_0001

/-- `[false, false, false, true, false, false, true]` (`0001001`) is a Christoffel word. -/
theorem isChristoffelWord_0001001 :
    IsChristoffelWord [false, false, false, true, false, false, true] :=
  .right_child .zero isChristoffelWord_001 isChristoffelWord_0001

/-- `[false, false, true, false, false, true, false, true]` (`00100101`) is a Christoffel word. -/
theorem isChristoffelWord_00100101 :
    IsChristoffelWord [false, false, true, false, false, true, false, true] :=
  .left_child isChristoffelWord_001 .zero_one isChristoffelWord_00101

/-- `[false, false, true, false, true, false, true]` (`0010101`) is a Christoffel word. -/
theorem isChristoffelWord_0010101 :
    IsChristoffelWord [false, false, true, false, true, false, true] :=
  .right_child isChristoffelWord_001 .zero_one isChristoffelWord_00101

lemma add_pos_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : 0 < a + b := by
  by_contra h0
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb; exact Nat.zero_ne_one h.gcd_eq_one

lemma lowerChristoffel_one_zero : List.lowerChristoffel 1 0 = [false] :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rw [List.getElem_lowerChristoffel 1 0 (by omega)]; rfl

lemma lowerChristoffel_zero_one : List.lowerChristoffel 0 1 = [true] :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rw [List.getElem_lowerChristoffel 0 1 (by omega)]; rfl

lemma lowerChristoffel_one_one : List.lowerChristoffel 1 1 = [false, true] :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    have hi2 : i < 2 := by simpa using hi
    rw [List.getElem_lowerChristoffel 1 1 (by omega)]; interval_cases i <;> rfl

private lemma countOne_take_succ {w : List Bool} {k : ℕ} (hk : k < w.length) :
    countOne (w.take (k + 1)) = countOne (w.take k) + if w[k] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, countOne_append,
    countOne_singleton]

private lemma eq_of_length_eq_of_forall_countOne_take {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length)
    (htake : ∀ k ≤ w₁.length, countOne (w₁.take k) = countOne (w₂.take k)) : w₁ = w₂ := by
  refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
  have h1 := htake (k + 1) hk₁
  rw [countOne_take_succ hk₁, countOne_take_succ hk₂, htake k hk₁.le] at h1
  have hite : (if w₁[k] then 1 else 0) = (if w₂[k] then 1 else 0) := Nat.add_left_cancel h1
  cases hb₁ : w₁[k] <;> cases hb₂ : w₂[k] <;> simp_all

private lemma countOne_take_lowerChristoffel (a b : ℕ) {k : ℕ} (hk : k ≤ a + b) :
    countOne ((List.lowerChristoffel a b).take k) = (k * b) / (a + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < a + b := Nat.lt_of_succ_le hk
    have hk_len : k < (List.lowerChristoffel a b).length := by simpa using hk_lt
    rw [countOne_take_succ hk_len, ih hk_lt.le, List.getElem_lowerChristoffel a b hk_lt]
    have hmono : (k * b) / (a + b) ≤ ((k + 1) * b) / (a + b) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right b (Nat.le_succ k))
    have hstep : ((k + 1) * b) / (a + b) ≤ (k * b) / (a + b) + 1 :=
      (Nat.div_le_div_right (by nlinarith : (k + 1) * b ≤ k * b + (a + b))).trans_eq
        (Nat.add_div_right (k * b) (by omega))
    by_cases hgt : ((k + 1) * b) / (a + b) > (k * b) / (a + b) <;>
      simp only [decide_eq_true_eq, hgt, ↓reduceIte] <;> omega

private lemma coprime_of_det_eq_one {a₁ b₁ a₂ b₂ : ℕ} (hdet : a₁ * b₂ = b₁ * a₂ + 1) :
    Nat.Coprime a₁ b₁ ∧ Nat.Coprime a₂ b₂ ∧ Nat.Coprime (a₁ + a₂) (b₁ + b₂) := by
  have hz : (a₁ : ℤ) * b₂ - b₁ * a₂ = 1 := by omega
  exact ⟨Nat.isCoprime_iff_coprime.mp ⟨b₂, -a₂, by linear_combination hz⟩,
    Nat.isCoprime_iff_coprime.mp ⟨-b₁, a₁, by linear_combination hz⟩,
    Nat.isCoprime_iff_coprime.mp ⟨b₂, -a₂, by push_cast; linear_combination hz⟩⟩

private lemma take_append_add_length (u v : List Bool) (j : ℕ) :
    (u ++ v).take (u.length + j) = u ++ v.take j := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Standard concatenation formula: if `a₁ * b₂ = b₁ * a₂ + 1`, then concatenating the lower
Christoffel words for `(a₁, b₁)` and `(a₂, b₂)` gives `List.lowerChristoffel (a₁ + a₂) (b₁ + b₂)`.
-/
lemma lowerChristoffel_append_of_det_eq_one {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : 0 < a₁ + b₁) (h2 : 0 < a₂ + b₂) (hdet : a₁ * b₂ = b₁ * a₂ + 1) :
    List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂ =
      List.lowerChristoffel (a₁ + a₂) (b₁ + b₂) := by
  set n₁ := a₁ + b₁; set n₂ := a₂ + b₂
  set N := (a₁ + a₂) + (b₁ + b₂); set B := b₁ + b₂
  have hN_eq : N = n₁ + n₂ := by omega
  have hBn1 : B * n₁ = b₁ * N + 1 := by dsimp only [B, n₁, N]; nlinarith
  have hBn2 : B * n₂ + 1 = b₂ * N := by dsimp only [B, n₂, N]; nlinarith
  have hlen : (List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).length =
      (List.lowerChristoffel (a₁ + a₂) (b₁ + b₂)).length := by simp [N, n₁, n₂, hN_eq]
  refine eq_of_length_eq_of_forall_countOne_take hlen fun k hk ↦ ?_
  have hkN : k ≤ N := by
    simpa [List.length_append, List.length_lowerChristoffel, n₁, n₂, hN_eq] using hk
  rw [countOne_take_lowerChristoffel (a₁ + a₂) (b₁ + b₂) hkN]
  change countOne ((List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).take k) =
    (k * B) / N
  by_cases hkn1 : k < n₁
  · rw [List.take_append_of_le_length (by simp [n₁, hkn1.le]),
      countOne_take_lowerChristoffel a₁ b₁ hkn1.le]
    change (k * b₁) / n₁ = (k * B) / N
    set q₁ := (k * b₁) / n₁; set r₁ := (k * b₁) % n₁
    have hdiv₁ : n₁ * q₁ + r₁ = k * b₁ := Nat.div_add_mod (k * b₁) n₁
    have hr₁_le : (r₁ + 1) * N ≤ n₁ * N := Nat.mul_le_mul_right N (Nat.mod_lt _ h1)
    have heq : k * B * n₁ = (N * n₁) * q₁ + (r₁ * N + k) := by
      calc k * B * n₁ = k * (B * n₁) := Nat.mul_assoc k B n₁
        _ = k * (b₁ * N + 1) := by rw [hBn1]
        _ = (n₁ * q₁ + r₁) * N + k := by rw [hdiv₁]; ring
        _ = (N * n₁) * q₁ + (r₁ * N + k) := by ring
    rw [← Nat.mul_div_mul_right (k * B) N h1, heq, Nat.mul_add_div (Nat.mul_pos (by omega) h1),
      Nat.div_eq_of_lt (by nlinarith : r₁ * N + k < N * n₁), Nat.add_zero]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hkn1)
    have hjn2 : j ≤ n₂ := by omega
    have htake : (List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).take (n₁ + j) =
        List.lowerChristoffel a₁ b₁ ++ (List.lowerChristoffel a₂ b₂).take j := by
      have hlen1 : (List.lowerChristoffel a₁ b₁).length = n₁ := List.length_lowerChristoffel a₁ b₁
      rw [← hlen1, take_append_add_length]
    rw [htake, countOne_append, countOne_lowerChristoffel h1,
      countOne_take_lowerChristoffel a₂ b₂ hjn2]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_div]
      rw [Nat.mul_comm n₁ B, hBn1, Nat.mul_comm b₁ N, Nat.mul_add_div (by omega : 0 < N),
        Nat.div_eq_of_lt (by omega : 1 < N), Nat.add_zero]
    · set q₂ := (j * b₂) / n₂; set r₂ := (j * b₂) % n₂
      have hdiv₂ : n₂ * q₂ + r₂ = j * b₂ := Nat.div_add_mod (j * b₂) n₂
      have hr₂_le : (r₂ + 1) * N ≤ n₂ * N := Nat.mul_le_mul_right N (Nat.mod_lt _ h2)
      have heq_add : (n₁ + j) * B * n₂ + j = (N * n₂) * (b₁ + q₂) + r₂ * N + n₂ := by
        calc (n₁ + j) * B * n₂ + j = (B * n₁) * n₂ + j * (B * n₂ + 1) := by ring
          _ = (b₁ * N + 1) * n₂ + j * (b₂ * N) := by rw [hBn1, hBn2]
          _ = b₁ * N * n₂ + (n₂ * q₂ + r₂) * N + n₂ := by rw [hdiv₂]; ring
          _ = (N * n₂) * (b₁ + q₂) + r₂ * N + n₂ := by ring
      have heq : (n₁ + j) * B * n₂ = (N * n₂) * (b₁ + q₂) + (r₂ * N + (n₂ - j)) := by omega
      have hnj_lt : n₂ - j < N := by omega
      change b₁ + q₂ = ((n₁ + j) * B) / N
      rw [← Nat.mul_div_mul_right ((n₁ + j) * B) N h2, heq,
        Nat.mul_add_div (Nat.mul_pos (by omega) h2), Nat.div_eq_of_lt (by nlinarith), Nat.add_zero]

lemma gcdA_mod_toNat_spec {b N : ℕ} (hcop : Nat.Coprime b N) (hN : 2 ≤ N) :
    let k := (Nat.gcdA b N % (N : ℤ)).toNat
    1 ≤ k ∧ k < N ∧ (k * b) % N = 1 := by
  set x : ℤ := Nat.gcdA b N % (N : ℤ)
  have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hx_lt : x < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hbez : (b : ℤ) * Nat.gcdA b N + (N : ℤ) * Nat.gcdB b N = 1 := by
    have h := Nat.gcd_eq_gcd_ab b N; rw [hcop.gcd_eq_one] at h; push_cast at h; linarith
  have hmod_z : ((x * (b : ℤ)) % (N : ℤ)) = 1 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
      show Nat.gcdA b N * (b : ℤ) = 1 + (N : ℤ) * (-Nat.gcdB b N) by linarith,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt zero_le_one (by omega)
  have hmod_nat : (((x.toNat * b) % N : ℕ) : ℤ) = 1 := by
    push_cast; rw [Int.toNat_of_nonneg hx_nn, hmod_z]
  have hk_mod : (x.toNat * b) % N = 1 := by exact_mod_cast hmod_nat
  have hk_pos : 1 ≤ x.toNat := by
    by_contra hk0
    have h0 : x.toNat = 0 := by omega
    rw [h0, Nat.zero_mul, Nat.zero_mod] at hk_mod; exact Nat.zero_ne_one hk_mod
  exact ⟨hk_pos, by omega, hk_mod⟩

private lemma not_dvd_mul_of_coprime_add {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hk0 : 1 ≤ k) (hk : k < a + b) : ¬ (a + b) ∣ k * b := fun hdvd ↦
  Nat.not_lt.mpr (Nat.le_of_dvd hk0 ((Nat.coprime_add_self_left.mpr hcop).dvd_of_dvd_mul_right
    hdvd)) hk

/-- Converse concatenation formula: if two lower Christoffel words concatenate to a third lower
Christoffel word, their parameters add and satisfy the unimodular determinant relation
`a₁ * b₂ = b₁ * a₂ + 1`. -/
lemma det_eq_one_of_lowerChristoffel_append {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hc1 : Nat.Coprime a₁ b₁) (hc2 : Nat.Coprime a₂ b₂) (hc3 : Nat.Coprime a₃ b₃)
    (happ : List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂ =
      List.lowerChristoffel a₃ b₃) :
    a₃ = a₁ + a₂ ∧ b₃ = b₁ + b₂ ∧ a₁ * b₂ = b₁ * a₂ + 1 := by
  have h1 := add_pos_of_coprime hc1
  have h2 := add_pos_of_coprime hc2
  have h3 := add_pos_of_coprime hc3
  have ha3 : a₃ = a₁ + a₂ := by
    have h := congrArg countZero happ
    rw [countZero_append, countZero_lowerChristoffel h1, countZero_lowerChristoffel h2,
      countZero_lowerChristoffel h3] at h; exact h.symm
  have hb3 : b₃ = b₁ + b₂ := by
    have h := congrArg countOne happ
    rw [countOne_append, countOne_lowerChristoffel h1, countOne_lowerChristoffel h2,
      countOne_lowerChristoffel h3] at h; exact h.symm
  subst ha3 hb3; refine ⟨rfl, rfl, ?_⟩
  set n₁ := a₁ + b₁; set n₂ := a₂ + b₂
  set N := (a₁ + a₂) + (b₁ + b₂); set B := b₁ + b₂
  have hN_eq : N = n₁ + n₂ := by omega
  have htake_eq : ∀ k ≤ N,
      countOne ((List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).take k) =
        (k * B) / N := fun k hk ↦ by
    rw [happ, countOne_take_lowerChristoffel (a₁ + a₂) (b₁ + b₂) hk]
  have hlen1 : (List.lowerChristoffel a₁ b₁).length = n₁ := List.length_lowerChristoffel a₁ b₁
  have hb1_div : b₁ = (n₁ * B) / N := by
    have h := htake_eq n₁ (by omega)
    rw [← hlen1, List.take_left, hlen1, countOne_lowerChristoffel h1] at h; exact h
  have hb1N_le : b₁ * N ≤ n₁ * B := by rw [hb1_div, Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hcop_BN : Nat.Coprime B N := (Nat.coprime_add_self_left.mpr hc3).symm
  set k := (Nat.gcdA B N % (N : ℤ)).toNat
  obtain ⟨hk1, hkN, hk_mod⟩ := gcdA_mod_toNat_spec hcop_BN (by omega : 2 ≤ N)
  set q := (k * B) / N
  have hk_div : N * q + 1 = k * B := by
    have h := Nat.div_add_mod (k * B) N; rw [hk_mod] at h; exact h
  have hk_count : countOne ((List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).take k) =
      q := htake_eq k hkN.le
  rcases lt_trichotomy k n₁ with hlt | heq_kn1 | hgt
  · exfalso
    rw [List.take_append_of_le_length (by simp [n₁, hlt.le]),
      countOne_take_lowerChristoffel a₁ b₁ hlt.le] at hk_count
    have hrmod : 1 ≤ (k * b₁) % n₁ := Nat.pos_of_ne_zero fun h0 ↦
      not_dvd_mul_of_coprime_add hc1 hk1 hlt (Nat.dvd_of_mod_eq_zero h0)
    have hkb1_ge : n₁ * q + 1 ≤ k * b₁ := by
      have h := Nat.div_add_mod (k * b₁) n₁
      change (k * b₁) / n₁ = q at hk_count; rw [hk_count] at h; omega
    have hmul_lo : (n₁ * q + 1) * N ≤ (k * b₁) * N := Nat.mul_le_mul_right N hkb1_ge
    have hmul_hi : (k * b₁) * N ≤ (N * q + 1) * n₁ := by
      calc (k * b₁) * N = k * (b₁ * N) := by ring
        _ ≤ k * (n₁ * B) := Nat.mul_le_mul_left k hb1N_le
        _ = (k * B) * n₁ := by ring
        _ = (N * q + 1) * n₁ := by rw [hk_div]
    nlinarith
  · have hq_eq : q = b₁ := by change (k * B) / N = b₁; rw [heq_kn1, ← hb1_div]
    rw [heq_kn1, hq_eq] at hk_div; dsimp only [N, n₁, B] at hk_div; nlinarith
  · exfalso
    obtain ⟨j, hkj⟩ := Nat.exists_eq_add_of_le hgt.le
    have hj1 : 1 ≤ j := by omega
    have hjn2 : j < n₂ := by omega
    have htake : (List.lowerChristoffel a₁ b₁ ++ List.lowerChristoffel a₂ b₂).take (n₁ + j) =
        List.lowerChristoffel a₁ b₁ ++ (List.lowerChristoffel a₂ b₂).take j := by
      rw [← hlen1, take_append_add_length]
    rw [hkj, htake, countOne_append, countOne_lowerChristoffel h1,
      countOne_take_lowerChristoffel a₂ b₂ hjn2.le] at hk_count
    set q₂ := (j * b₂) / n₂
    have hq_eq : q = b₁ + q₂ := hk_count.symm
    have hrmod : 1 ≤ (j * b₂) % n₂ := Nat.pos_of_ne_zero fun h0 ↦
      not_dvd_mul_of_coprime_add hc2 hj1 hjn2 (Nat.dvd_of_mod_eq_zero h0)
    have hjb2_ge : n₂ * q₂ + 1 ≤ j * b₂ := by
      have h := Nat.div_add_mod (j * b₂) n₂
      change n₂ * q₂ + (j * b₂) % n₂ = j * b₂ at h; omega
    have hsum_BN : b₁ * N + b₂ * N = n₁ * B + n₂ * B := by
      calc b₁ * N + b₂ * N = B * (n₁ + n₂) := by rw [← hN_eq]; ring
        _ = n₁ * B + n₂ * B := by ring
    have hn2B_le : n₂ * B ≤ b₂ * N := by omega
    set i := n₂ - j
    have hi_sum : (n₁ + j) + i = N := by omega
    have hi_b2 : i * b₂ + j * b₂ = n₂ * b₂ := by
      rw [← Nat.add_mul]; exact congrArg (· * b₂) (Nat.sub_add_cancel hjn2.le)
    have hineq1 : (i * b₂ + n₂ * q₂ + 1) * N ≤ (n₂ * b₂) * N :=
      Nat.mul_le_mul_right N (by omega)
    have hid_lhs : i * (b₂ * N) + N * n₂ * (b₁ + q₂) + N ≤ N * n₂ * (b₁ + b₂) := by
      calc i * (b₂ * N) + N * n₂ * (b₁ + q₂) + N
          = (i * b₂ + n₂ * q₂ + 1) * N + N * n₂ * b₁ := by ring
        _ ≤ (n₂ * b₂) * N + N * n₂ * b₁ := Nat.add_le_add_right hineq1 _
        _ = N * n₂ * (b₁ + b₂) := by ring
    have hid_rhs : N * n₂ * (b₁ + b₂) = i * (n₂ * B) + N * n₂ * (b₁ + q₂) + n₂ := by
      have hNB : N * (b₁ + q₂) + 1 + i * B = N * B := by
        calc N * (b₁ + q₂) + 1 + i * B = N * q + 1 + i * B := by rw [hq_eq]
          _ = ((n₁ + j) + i) * B := by rw [hk_div, hkj]; ring
          _ = N * B := by rw [hi_sum]
      calc N * n₂ * (b₁ + b₂) = (N * B) * n₂ := by change N * n₂ * B = (N * B) * n₂; ring
        _ = (N * (b₁ + q₂) + 1 + i * B) * n₂ := by rw [← hNB]
        _ = i * (n₂ * B) + N * n₂ * (b₁ + q₂) + n₂ := by ring
    have hineq_i : i * (n₂ * B) ≤ i * (b₂ * N) := Nat.mul_le_mul_left i hn2B_le
    linarith

/-- Well-founded Stern–Brocot recursion principle over unimodular pairs `(a₁, b₁), (a₂, b₂)` with
`a₁ * b₂ = b₁ * a₂ + 1`. -/
lemma det_param_rec
    {P : ℕ → ℕ → ℕ → ℕ → Prop} (hbase : P 1 0 0 1)
    (hleft : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 0 < a₁ + b₁ → 0 < a₂ + b₂ → a₁ * b₂ = b₁ * a₂ + 1 →
      P a₁ b₁ a₂ b₂ → P a₁ b₁ (a₁ + a₂) (b₁ + b₂))
    (hright : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 0 < a₁ + b₁ → 0 < a₂ + b₂ → a₁ * b₂ = b₁ * a₂ + 1 →
      P a₁ b₁ a₂ b₂ → P (a₁ + a₂) (b₁ + b₂) a₂ b₂) :
    ∀ s a₁ b₁ a₂ b₂ : ℕ, a₁ + b₁ + a₂ + b₂ = s →
      0 < a₁ + b₁ → 0 < a₂ + b₂ → a₁ * b₂ = b₁ * a₂ + 1 → P a₁ b₁ a₂ b₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a₁ b₁ a₂ b₂ hs h1 h2 hdet
    rcases lt_trichotomy (a₁ + b₁) (a₂ + b₂) with hlt | heq | hgt
    · have ha_le : a₁ ≤ a₂ := by
        by_contra hnot
        have hmul := Nat.mul_le_mul (by omega : a₂ + 1 ≤ a₁) (by omega : b₁ + 2 ≤ b₂)
        nlinarith
      have hb_le : b₁ ≤ b₂ := by
        by_contra hnot
        have hmul := Nat.mul_le_mul (by omega : b₂ + 1 ≤ b₁) (by omega : a₁ + 2 ≤ a₂)
        nlinarith
      have ha₂ : a₁ + (a₂ - a₁) = a₂ := Nat.add_sub_of_le ha_le
      have hb₂ : b₁ + (b₂ - b₁) = b₂ := Nat.add_sub_of_le hb_le
      have hdet' : a₁ * (b₂ - b₁) = b₁ * (a₂ - a₁) + 1 := by
        have : a₁ * (b₁ + (b₂ - b₁)) = b₁ * (a₁ + (a₂ - a₁)) + 1 := by rw [ha₂, hb₂]; exact hdet
        linarith
      have hP := hleft h1 (by omega) hdet'
        (ih (a₁ + b₁ + (a₂ - a₁) + (b₂ - b₁)) (by omega) a₁ b₁ (a₂ - a₁) (b₂ - b₁) rfl h1
          (by omega) hdet')
      rwa [ha₂, hb₂] at hP
    · have hn : (a₁ + b₁) * b₂ = b₁ * (a₁ + b₁) + 1 := by
        calc (a₁ + b₁) * b₂ = a₁ * b₂ + b₁ * b₂ := by ring
          _ = b₁ * (a₂ + b₂) + 1 := by rw [hdet]; ring
          _ = b₁ * (a₁ + b₁) + 1 := by rw [heq]
      have hb_le : b₁ ≤ b₂ := by
        by_contra hnot
        have hb_gt : b₂ + 1 ≤ b₁ := by omega
        nlinarith
      have hmul1 : (a₁ + b₁) * (b₂ - b₁) = 1 := by
        have hsub : (a₁ + b₁) * (b₂ - b₁) + (a₁ + b₁) * b₁ = (a₁ + b₁) * b₂ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hb_le]
        linarith
      have hn1 : a₁ + b₁ = 1 := Nat.eq_one_of_mul_eq_one_right hmul1
      have ha1_pos : 1 ≤ a₁ := by
        by_contra ha0
        have h0 : a₁ = 0 := by omega
        subst h0
        simp at hdet
      have hb2_pos : 1 ≤ b₂ := by
        by_contra hb0
        have h0 : b₂ = 0 := by omega
        subst h0
        simp at hdet
      have ha1 : a₁ = 1 := by omega
      have hb1 : b₁ = 0 := by omega
      have ha2 : a₂ = 0 := by omega
      have hb2 : b₂ = 1 := by omega
      subst ha1 hb1 ha2 hb2; exact hbase
    · have ha_le : a₂ ≤ a₁ := by
        by_contra hnot
        have hmul := Nat.mul_le_mul (by omega : b₂ + 2 ≤ b₁) (by omega : a₁ + 1 ≤ a₂)
        nlinarith
      have hb_le : b₂ ≤ b₁ := by
        by_contra hnot
        have hmul := Nat.mul_le_mul (by omega : a₂ + 2 ≤ a₁) (by omega : b₁ + 1 ≤ b₂)
        nlinarith
      have ha₁ : (a₁ - a₂) + a₂ = a₁ := Nat.sub_add_cancel ha_le
      have hb₁ : (b₁ - b₂) + b₂ = b₁ := Nat.sub_add_cancel hb_le
      have hdet' : (a₁ - a₂) * b₂ = (b₁ - b₂) * a₂ + 1 := by
        have : ((a₁ - a₂) + a₂) * b₂ = ((b₁ - b₂) + b₂) * a₂ + 1 := by rw [ha₁, hb₁]; exact hdet
        linarith
      have hP := hright (by omega) h2 hdet'
        (ih ((a₁ - a₂) + (b₁ - b₂) + a₂ + b₂) (by omega) (a₁ - a₂) (b₁ - b₂) a₂ b₂ rfl (by omega)
          h2 hdet')
      rwa [ha₁, hb₁] at hP

/-- Any unimodular pair `(a₁, b₁), (a₂, b₂)` yields recursive Christoffel words at `(a₁, b₁)`,
`(a₂, b₂)`, and `(a₁ + a₂, b₁ + b₂)`. -/
lemma isChristoffelWord_standardPair_of_det_eq_one {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : 0 < a₁ + b₁) (h2 : 0 < a₂ + b₂) (hdet : a₁ * b₂ = b₁ * a₂ + 1) :
    IsChristoffelWord (List.lowerChristoffel a₁ b₁) ∧
      IsChristoffelWord (List.lowerChristoffel a₂ b₂) ∧
      IsChristoffelWord (List.lowerChristoffel (a₁ + a₂) (b₁ + b₂)) := by
  refine det_param_rec
    (P := fun x₁ y₁ x₂ y₂ ↦
      IsChristoffelWord (List.lowerChristoffel x₁ y₁) ∧
        IsChristoffelWord (List.lowerChristoffel x₂ y₂) ∧
        IsChristoffelWord (List.lowerChristoffel (x₁ + x₂) (y₁ + y₂)))
    ?_ ?_ ?_ (a₁ + b₁ + a₂ + b₂) a₁ b₁ a₂ b₂ rfl h1 h2 hdet
  · simp only [Nat.add_zero, Nat.zero_add, lowerChristoffel_one_zero, lowerChristoffel_zero_one,
      lowerChristoffel_one_one]
    exact ⟨.zero, .one, .zero_one⟩
  · intro x₁ y₁ x₂ y₂ hx1 hx2 hxdet ⟨hu, hv, huv⟩
    have happ₁ := lowerChristoffel_append_of_det_eq_one hx1 hx2 hxdet
    have happ₂ := lowerChristoffel_append_of_det_eq_one hx1 (by omega)
      (by linarith : x₁ * (y₁ + y₂) = y₁ * (x₁ + x₂) + 1)
    refine ⟨hu, huv, ?_⟩
    rw [← happ₂, ← happ₁, ← List.append_assoc]
    exact .left_child hu hv (happ₁.symm ▸ huv)
  · intro x₁ y₁ x₂ y₂ hx1 hx2 hxdet ⟨hu, hv, huv⟩
    have happ₁ := lowerChristoffel_append_of_det_eq_one hx1 hx2 hxdet
    have happ₂ := lowerChristoffel_append_of_det_eq_one (by omega) hx2
      (by linarith : (x₁ + x₂) * y₂ = (y₁ + y₂) * x₂ + 1)
    refine ⟨huv, hv, ?_⟩
    rw [← happ₂, ← happ₁]
    exact .right_child hu hv (happ₁.symm ▸ huv)

/-- Standard-pair Bezout splitting: any positive coprime pair `(a, b)` splits as
`(a₁ + a₂, b₁ + b₂)` with `a₁ * b₂ = b₁ * a₂ + 1`. -/
lemma exists_standard_split {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ∃ a₁ b₁ a₂ b₂ : ℕ, 0 < a₁ + b₁ ∧ 0 < a₂ + b₂ ∧
      a₁ + a₂ = a ∧ b₁ + b₂ = b ∧ a₁ * b₂ = b₁ * a₂ + 1 := by
  by_cases ha1 : a = 1
  · subst ha1; exact ⟨1, b - 1, 0, 1, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hb1 : b = 1
    · subst hb1; exact ⟨1, 0, a - 1, 1, by omega, by omega, by omega, by omega, by omega⟩
    · set x : ℤ := (-Nat.gcdA b a) % (a : ℤ)
      have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
      have hx_lt : x < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hbez : (b : ℤ) * Nat.gcdA b a + (a : ℤ) * Nat.gcdB b a = 1 := by
        have h := Nat.gcd_eq_gcd_ab b a; rw [hcop.symm.gcd_eq_one] at h; push_cast at h; linarith
      have hdvd_z : (a : ℤ) ∣ (b : ℤ) * x + 1 := by
        apply Int.dvd_of_emod_eq_zero
        have hbx : ((b : ℤ) * x) % (a : ℤ) = ((b : ℤ) * (-Nat.gcdA b a)) % (a : ℤ) := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        rw [Int.add_emod, hbx, ← Int.add_emod,
          show (b : ℤ) * (-Nat.gcdA b a) + 1 = (a : ℤ) * Nat.gcdB b a by linarith,
          Int.mul_emod_right]
      set a₂ := x.toNat
      have hdvd_nat : a ∣ b * a₂ + 1 := by
        rw [← Int.natCast_dvd_natCast]; simpa [a₂, Int.toNat_of_nonneg hx_nn] using hdvd_z
      have ha₂_pos : 1 ≤ a₂ := by
        by_contra h0
        have ha₂0 : a₂ = 0 := by omega
        rw [ha₂0, Nat.mul_zero, Nat.zero_add] at hdvd_nat
        have := Nat.le_of_dvd one_pos hdvd_nat; omega
      have ha₂_lt : a₂ < a := by omega
      set b₂ := (b * a₂ + 1) / a
      have hab₂ : a * b₂ = b * a₂ + 1 := Nat.mul_div_cancel' hdvd_nat
      have hb₂_pos : 1 ≤ b₂ := Nat.pos_of_ne_zero fun hb₂0 ↦ by rw [hb₂0] at hab₂; simp at hab₂
      have hb2 : 2 ≤ b := by omega
      have hb₂_lt : b₂ < b := by
        have hba1 : b * a₂ ≤ b * (a - 1) := Nat.mul_le_mul_left b (by omega)
        have hba2 : b * (a - 1) + b = b * a := by
          calc b * (a - 1) + b = b * (a - 1 + 1) := by ring
            _ = b * a := by rw [Nat.sub_add_cancel (by omega)]
        exact (Nat.mul_lt_mul_left (by omega : 0 < a)).mp (by nlinarith)
      refine ⟨a - a₂, b - b₂, a₂, b₂, by omega, by omega, by omega, by omega, ?_⟩
      zify [ha₂_lt.le, hb₂_lt.le] at hab₂ ⊢; nlinarith

/-- Exact equivalence between recursive Christoffel words and mechanical lower Christoffel words
`List.lowerChristoffel a b` with coprime parameters `Nat.Coprime a b`. -/
theorem isChristoffelWord_iff_exists_lowerChristoffel {w : List Bool} :
    IsChristoffelWord w ↔ ∃ a b : ℕ, Nat.Coprime a b ∧ w = List.lowerChristoffel a b := by
  constructor
  · intro hw
    induction hw with
    | zero => exact ⟨1, 0, Nat.coprime_one_left 0, lowerChristoffel_one_zero.symm⟩
    | one => exact ⟨0, 1, (Nat.coprime_zero_left 1).mpr rfl, lowerChristoffel_zero_one.symm⟩
    | zero_one => exact ⟨1, 1, Nat.coprime_one_left 1, lowerChristoffel_one_one.symm⟩
    | left_child _ _ _ ihu ihv ihuv =>
      obtain ⟨a₁, b₁, hc₁, rfl⟩ := ihu; obtain ⟨a₂, b₂, hc₂, rfl⟩ := ihv
      obtain ⟨a₃, b₃, hc₃, huv_eq⟩ := ihuv
      obtain ⟨rfl, rfl, hdet⟩ := det_eq_one_of_lowerChristoffel_append hc₁ hc₂ hc₃ huv_eq
      have hdetL : a₁ * (b₁ + b₂) = b₁ * (a₁ + a₂) + 1 := by linarith
      refine ⟨a₁ + (a₁ + a₂), b₁ + (b₁ + b₂), (coprime_of_det_eq_one hdetL).2.2, ?_⟩
      rw [List.append_assoc, huv_eq]
      exact lowerChristoffel_append_of_det_eq_one (add_pos_of_coprime hc₁)
        (add_pos_of_coprime hc₃) hdetL
    | right_child _ _ _ ihu ihv ihuv =>
      obtain ⟨a₁, b₁, hc₁, rfl⟩ := ihu; obtain ⟨a₂, b₂, hc₂, rfl⟩ := ihv
      obtain ⟨a₃, b₃, hc₃, huv_eq⟩ := ihuv
      obtain ⟨rfl, rfl, hdet⟩ := det_eq_one_of_lowerChristoffel_append hc₁ hc₂ hc₃ huv_eq
      have hdetR : (a₁ + a₂) * b₂ = (b₁ + b₂) * a₂ + 1 := by linarith
      refine ⟨(a₁ + a₂) + a₂, (b₁ + b₂) + b₂, (coprime_of_det_eq_one hdetR).2.2, ?_⟩
      rw [huv_eq]
      exact lowerChristoffel_append_of_det_eq_one (add_pos_of_coprime hc₃)
        (add_pos_of_coprime hc₂) hdetR
  · rintro ⟨a, b, hcop, rfl⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases (Nat.coprime_zero_left b).mp hcop with rfl; rw [lowerChristoffel_zero_one]; exact .one
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rcases (Nat.coprime_zero_right a).mp hcop with rfl
        rw [lowerChristoffel_one_zero]; exact .zero
      · obtain ⟨a₁, b₁, a₂, b₂, h1, h2, rfl, rfl, hdet⟩ := exists_standard_split ha hb hcop
        exact (isChristoffelWord_standardPair_of_det_eq_one h1 h2 hdet).2.2

end Papers.arxiv_2212_09852
