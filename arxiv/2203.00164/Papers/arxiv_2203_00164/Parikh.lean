module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Juárez-Xochitemol, Edgar Chávez,
   "Quantum jumbled pattern matching", arXiv:2203.00164, https://arxiv.org/abs/2203.00164.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Prime
import Mathlib.NumberTheory.PrimeCounting

/-!
# Parikh Vectors, Jumbled Pattern Matching, and Prime Alphabet Encoding

This module formalizes the combinatorial foundations of *Quantum jumbled pattern matching*
(`arXiv:2203.00164`, Sections 1–3 and Section 6.2): jumbled matching and the discrete jumbled
semi-metric (`main.tex:41, 45`), Parikh vectors and the Jumbled Pattern Matching (JPM) problem
(`main.tex:54–58`), the sliding-window recurrence (`main.tex:60`), the window Parikh-vector
alphabet bound (`main.tex:281`), the prime alphabet encoding (`main.tex:308–320`), and the
main equivalence theorem characterizing Parikh-vector equality via products of primes
(`main.tex:327–333`).

## Main definitions

* `Papers.arxiv_2203_00164.JumbleMatch`: two strings are permutations of each other.
* `Papers.arxiv_2203_00164.jumbledDist`: the `{0, 1}` discrete jumbled semi-metric.
* `Papers.arxiv_2203_00164.parikhVector`: letter-frequency vector of a string over an alphabet.
* `Papers.arxiv_2203_00164.windowVec`: fixed-length sliding-window substring of a text.
* `Papers.arxiv_2203_00164.jpmMatches`, `Papers.arxiv_2203_00164.jpmMatchesOfParikh`:
  the set of starting indices in a text whose substring matches a query Parikh vector.
* `Papers.arxiv_2203_00164.windowParikhAlphabet`: the alphabet of distinct Parikh vectors
  occurring across all length-`M` windows of a text.
* `Papers.arxiv_2203_00164.primeEncode`, `Papers.arxiv_2203_00164.firstPrimes`,
  `Papers.arxiv_2203_00164.primeWordProd`, `Papers.arxiv_2203_00164.primeVecProd`:
  encoding an ordered finite alphabet by the first `k` prime numbers and multiplying characters.

## Main results

* `Papers.arxiv_2203_00164.parikhVector_eq_card_positions`: exact frequency-count formula
  `parikhVector s a = #{j | s[j] = a}` (`main.tex:55`).
* `Papers.arxiv_2203_00164.parikhVector_eq_iff_perm`: equal Parikh vectors iff permutations.
* `Papers.arxiv_2203_00164.card_windowParikhAlphabet_le`: `|Σ'| ≤ N - M + 1` (`main.tex:281`).
* `Papers.arxiv_2203_00164.parikhVector_eq_iff_primeWordProd_eq` and
  `Papers.arxiv_2203_00164.parikhVector_eq_iff_prod_eq_of_mem_firstPrimes`:
  the main theorem `P(α) = P(β) ↔ ∏ αᵢ = ∏ βᵢ` (`main.tex:327–333`).
-/

public section

namespace Papers.arxiv_2203_00164

open Finset

section JumbledMatch

variable {α : Type*}

/-- Two strings `u, v ∈ α*` *jumble match* when they are permutations of each other
(`main.tex:41, 45`). -/
def JumbleMatch (u v : List α) : Prop :=
  u.Perm v

/-- Characterization of `JumbleMatch` in terms of `List.Perm`. -/
theorem jumbleMatch_iff_perm {u v : List α} : JumbleMatch u v ↔ u.Perm v :=
  Iff.rfl

/-- Jumbled matching is reflexive. -/
theorem jumbleMatch_refl (u : List α) : JumbleMatch u u :=
  List.Perm.refl u

/-- Jumbled matching is symmetric. -/
theorem jumbleMatch_symm {u v : List α} (h : JumbleMatch u v) : JumbleMatch v u :=
  h.symm

/-- Jumbled matching is transitive. -/
theorem jumbleMatch_trans {u v w : List α} (h₁ : JumbleMatch u v) (h₂ : JumbleMatch v w) :
    JumbleMatch u w :=
  h₁.trans h₂

/-- Strings that jumble match have equal lengths. -/
theorem JumbleMatch.length_eq {u v : List α} (h : JumbleMatch u v) : u.length = v.length :=
  List.Perm.length_eq h

instance instDecidableRelJumbleMatch [DecidableEq α] : DecidableRel (@JumbleMatch α) :=
  fun u v ↦ inferInstanceAs (Decidable (u.Perm v))

/-- The discrete jumbled semi-metric (`main.tex:45`): `0` if two
strings jumble match, and `1` otherwise. -/
def jumbledDist [DecidableEq α] (u v : List α) : ℕ :=
  if JumbleMatch u v then 0 else 1

/-- `jumbledDist u v = 0` iff `u` and `v` jumble match. -/
theorem jumbledDist_eq_zero_iff [DecidableEq α] {u v : List α} :
    jumbledDist u v = 0 ↔ JumbleMatch u v := by
  simp [jumbledDist]

/-- `jumbledDist u v = 1` iff `u` and `v` do not jumble match. -/
theorem jumbledDist_eq_one_iff [DecidableEq α] {u v : List α} :
    jumbledDist u v = 1 ↔ ¬JumbleMatch u v := by
  simp [jumbledDist]

/-- The jumbled semi-metric vanishes on identical strings. -/
@[simp] theorem jumbledDist_self [DecidableEq α] (u : List α) : jumbledDist u u = 0 :=
  jumbledDist_eq_zero_iff.mpr (jumbleMatch_refl u)

/-- The jumbled semi-metric is symmetric. -/
theorem jumbledDist_comm [DecidableEq α] (u v : List α) :
    jumbledDist u v = jumbledDist v u := by
  unfold jumbledDist
  by_cases h : JumbleMatch u v
  · simp [h, jumbleMatch_symm h]
  · have h' : ¬JumbleMatch v u := fun hv ↦ h (jumbleMatch_symm hv)
    simp [h, h']

/-- The jumbled semi-metric takes values in `{0, 1}`. -/
theorem jumbledDist_le_one [DecidableEq α] (u v : List α) : jumbledDist u v ≤ 1 := by
  unfold jumbledDist
  split_ifs <;> omega

/-- The jumbled semi-metric satisfies the triangle inequality. -/
theorem jumbledDist_triangle [DecidableEq α] (u v w : List α) :
    jumbledDist u w ≤ jumbledDist u v + jumbledDist v w := by
  unfold jumbledDist
  by_cases huv : JumbleMatch u v <;> by_cases hvw : JumbleMatch v w
  · simp [huv, hvw, jumbleMatch_trans huv hvw]
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Over any alphabet with at least two distinct letters, `jumbledDist` is strictly a
pseudometric (semi-metric) rather than a metric: distinct strings `[a, b]` and `[b, a]` have
jumbled distance `0`. -/
theorem exists_ne_jumbledDist_eq_zero [DecidableEq α] [Nontrivial α] :
    ∃ u v : List α, u ≠ v ∧ jumbledDist u v = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨[a, b], [b, a], ?_, ?_⟩
  · intro h
    exact hab (List.cons.inj h).1
  · exact jumbledDist_eq_zero_iff.mpr (List.Perm.swap b a [])

end JumbledMatch

section ParikhVector

variable {α : Type*}

/-- The Parikh vector of a string `s : List α` (`main.tex:55`),
recording the multiplicity of each alphabet symbol `a : α` in `s`. -/
def parikhVector [DecidableEq α] (s : List α) (a : α) : ℕ :=
  s.count a

/-- The Parikh vector of the empty string is identically zero. -/
@[simp] theorem parikhVector_nil [DecidableEq α] (a : α) :
    parikhVector ([] : List α) a = 0 := by
  rfl

/-- Consing a letter increments its Parikh-vector coordinate by `1`. -/
@[simp] theorem parikhVector_cons [DecidableEq α] (x : α) (s : List α) (a : α) :
    parikhVector (x :: s) a = parikhVector s a + if x = a then 1 else 0 := by
  simp only [parikhVector, List.count_cons, beq_iff_eq]

/-- Parikh vectors are additive under string concatenation. -/
theorem parikhVector_append [DecidableEq α] (u v : List α) (a : α) :
    parikhVector (u ++ v) a = parikhVector u a + parikhVector v a :=
  List.count_append

/-- The `a`-th coordinate of the Parikh vector equals the number of positions `j` in `s` carrying
symbol `a` (`p_i = |{j | s_j = a_i}|`, `main.tex:55`). -/
theorem parikhVector_eq_card_positions [DecidableEq α] (s : List α) (a : α) :
    parikhVector s a = #{j : Fin s.length | s[j] = a} := by
  have hof : List.ofFn (fun j : Fin s.length ↦ s[j]) = s := List.ofFn_getElem
  calc
    parikhVector s a = (List.ofFn (fun j : Fin s.length ↦ s[j])).count a := by
      rw [parikhVector, hof]
    _ = #{j : Fin s.length | s[j] = a} := List.count_ofFn _ a

/-- For a fixed-length string `f : Fin n → α`, the Parikh vector counts indices `i` with
`f i = a`. -/
theorem parikhVector_ofFn [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) :
    parikhVector (List.ofFn f) a = #{i : Fin n | f i = a} :=
  List.count_ofFn f a

/-- Every entry of the Parikh vector of `s` is at most `s.length`. -/
theorem parikhVector_le_length [DecidableEq α] (s : List α) (a : α) :
    parikhVector s a ≤ s.length :=
  List.count_le_length

/-- The entries of the Parikh vector over a finite alphabet sum to the length of the string. -/
theorem sum_parikhVector [DecidableEq α] [Fintype α] (s : List α) :
    ∑ a : α, parikhVector s a = s.length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [parikhVector_cons, sum_add_distrib, ih, List.length_cons]
    have h1 : (∑ a : α, if x = a then (1 : ℕ) else 0) = 1 := by
      simp
    omega

/-- Two strings have the same Parikh vector if and only if they are permutations of each other
(`main.tex:41, 45, 55`). -/
theorem parikhVector_eq_iff_perm [DecidableEq α] {u v : List α} :
    parikhVector u = parikhVector v ↔ u.Perm v := by
  constructor
  · intro h
    exact List.perm_iff_count.mpr fun a ↦ congrFun h a
  · intro h
    funext a
    exact List.Perm.count_eq h a

/-- Two strings have the same Parikh vector if and only if they jumble match. -/
theorem parikhVector_eq_iff_jumbleMatch [DecidableEq α] {u v : List α} :
    parikhVector u = parikhVector v ↔ JumbleMatch u v :=
  parikhVector_eq_iff_perm

end ParikhVector

section SlidingWindow

variable {α : Type*}

/-- The length-`M` contiguous substring (sliding window) of a length-`N` text `T : Fin N → α`
starting at index `k : Fin (N - M + 1)` (`main.tex:55, 189`). -/
def windowVec {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N) (k : Fin (N - M + 1)) : Fin M → α :=
  fun j ↦ T ⟨k.1 + j.1, by omega⟩

/-- Evaluation of a sliding window at offset `j`. -/
theorem windowVec_apply {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N)
    (k : Fin (N - M + 1)) (j : Fin M) :
    windowVec T hMN k j = T ⟨k.1 + j.1, by omega⟩ := by
  rfl

/-- Sliding-window Parikh-vector recurrence (`main.tex:60`):
advancing the length-`M` window from position `k` to `k + 1` removes the outgoing letter `T[k]`
and inserts the incoming letter `T[k + M]`. -/
theorem parikhVector_windowVec_succ [DecidableEq α] {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N)
    (k : ℕ) (hk : k + 1 < N - M + 1) (a : α) :
    parikhVector (List.ofFn (windowVec T hMN ⟨k + 1, hk⟩)) a +
        (if T ⟨k, by omega⟩ = a then 1 else 0) =
      parikhVector (List.ofFn (windowVec T hMN ⟨k, by omega⟩)) a +
        (if T ⟨k + M, by omega⟩ = a then 1 else 0) := by
  have h1 :
      List.ofFn (windowVec T hMN ⟨k, by omega⟩) ++ [T ⟨k + M, by omega⟩] =
        T ⟨k, by omega⟩ :: List.ofFn (windowVec T hMN ⟨k + 1, hk⟩) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      rcases i with _ | i
      · simp only [List.getElem_cons_zero]
        rcases Nat.eq_zero_or_pos M with rfl | hMpos
        · simp
        · rw [List.getElem_append_left (by simp [hMpos])]
          simp [windowVec]
      · simp only [List.getElem_cons_succ, List.getElem_ofFn, windowVec_apply]
        by_cases hi : i + 1 < M
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
          simp only [windowVec_apply]
          congr 1
          ext
          dsimp
          omega
        · have hiM : i + 1 = M := by
            simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi₁
            omega
          rw [List.getElem_append_right (by simp; omega)]
          have hidx : i + 1 - (List.ofFn (windowVec T hMN ⟨k, by omega⟩)).length = 0 := by
            simp [hiM]
          simp only [hidx, List.getElem_singleton]
          congr 1
          ext
          dsimp
          omega
  have hcount := congrArg (fun l ↦ parikhVector l a) h1
  simpa [parikhVector_append, parikhVector_cons, add_comm] using hcount.symm

/-- The set of starting indices in text `T` whose length-`M` substring has Parikh vector `p`
(`main.tex:56–57`). -/
def jpmMatchesOfParikh [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N)
    (p : α → ℕ) : Finset (Fin (N - M + 1)) :=
  univ.filter fun k ↦ parikhVector (List.ofFn (windowVec T hMN k)) = p

/-- Membership characterization for `jpmMatchesOfParikh`. -/
theorem mem_jpmMatchesOfParikh_iff [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α)
    (hMN : M ≤ N) (p : α → ℕ) (k : Fin (N - M + 1)) :
    k ∈ jpmMatchesOfParikh T hMN p ↔ parikhVector (List.ofFn (windowVec T hMN k)) = p := by
  simp [jpmMatchesOfParikh]

/-- The set of starting indices in text `T` whose length-`M` substring jumble-matches query
pattern `q` (`main.tex:41, 56–57`). -/
def jpmMatches [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N)
    (q : Fin M → α) : Finset (Fin (N - M + 1)) :=
  jpmMatchesOfParikh T hMN (parikhVector (List.ofFn q))

/-- Membership characterization for `jpmMatches` via Parikh vectors. -/
theorem mem_jpmMatches_iff [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N)
    (q : Fin M → α) (k : Fin (N - M + 1)) :
    k ∈ jpmMatches T hMN q ↔
      parikhVector (List.ofFn (windowVec T hMN k)) = parikhVector (List.ofFn q) :=
  mem_jpmMatchesOfParikh_iff T hMN (parikhVector (List.ofFn q)) k

/-- Membership characterization for `jpmMatches` via `JumbleMatch`. -/
theorem mem_jpmMatches_iff_jumbleMatch [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α)
    (hMN : M ≤ N) (q : Fin M → α) (k : Fin (N - M + 1)) :
    k ∈ jpmMatches T hMN q ↔ JumbleMatch (List.ofFn (windowVec T hMN k)) (List.ofFn q) :=
  (mem_jpmMatches_iff T hMN q k).trans parikhVector_eq_iff_jumbleMatch

/-- The alphabet `Σ'` of distinct Parikh vectors realized by the `N - M + 1` length-`M`
substrings of text `T` (`main.tex:281`). -/
def windowParikhAlphabet [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N) :
    Finset (α → ℕ) :=
  univ.image fun k : Fin (N - M + 1) ↦ parikhVector (List.ofFn (windowVec T hMN k))

/-- Every window's Parikh vector lies in `windowParikhAlphabet`. -/
theorem mem_windowParikhAlphabet [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α)
    (hMN : M ≤ N) (k : Fin (N - M + 1)) :
    parikhVector (List.ofFn (windowVec T hMN k)) ∈ windowParikhAlphabet T hMN :=
  mem_image_of_mem _ (mem_univ k)

/-- The alphabet of occurring window Parikh vectors has size at most `N - M + 1`
(`|Σ'| ≤ N - M + 1`, `main.tex:281`). -/
theorem card_windowParikhAlphabet_le [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α)
    (hMN : M ≤ N) :
    #(windowParikhAlphabet T hMN) ≤ N - M + 1 := by
  calc
    #(windowParikhAlphabet T hMN) ≤ #(univ : Finset (Fin (N - M + 1))) := card_image_le
    _ = N - M + 1 := by simp

/-- Witness clarifying `main.tex:352`: for an alphabet of size `3`
and pattern length `M = 2`, there are `6` distinct length-`2` Parikh vectors realized by a single
text of length `7`, strictly exceeding `|{0, ..., M}| = M + 1 = 3` (whereas `{0, ..., M}` is the
range of each individual coordinate of a Parikh vector). -/
theorem exists_text_card_windowParikhAlphabet_gt_patternLength_succ :
    ∃ (T : Fin 7 → Fin 3),
      3 < #(windowParikhAlphabet T (by omega : 2 ≤ 7)) := by
  let T : Fin 7 → Fin 3 := ![0, 0, 1, 1, 2, 2, 0]
  refine ⟨T, ?_⟩
  have hsub :
      ({parikhVector [0, 0], parikhVector [0, 1], parikhVector [1, 1],
        parikhVector [1, 2], parikhVector [2, 2], parikhVector [2, 0]} : Finset (Fin 3 → ℕ)) ⊆
        windowParikhAlphabet T (by omega : 2 ≤ 7) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, by decide⟩
    · exact mem_image.mpr ⟨⟨1, by omega⟩, mem_univ _, by decide⟩
    · exact mem_image.mpr ⟨⟨2, by omega⟩, mem_univ _, by decide⟩
    · exact mem_image.mpr ⟨⟨3, by omega⟩, mem_univ _, by decide⟩
    · exact mem_image.mpr ⟨⟨4, by omega⟩, mem_univ _, by decide⟩
    · exact mem_image.mpr ⟨⟨5, by omega⟩, mem_univ _, by decide⟩
  have hcard :
      #({parikhVector [0, 0], parikhVector [0, 1], parikhVector [1, 1],
        parikhVector [1, 2], parikhVector [2, 2], parikhVector [2, 0]} : Finset (Fin 3 → ℕ)) =
        6 := by
    decide
  have hle := card_le_card hsub
  omega

end SlidingWindow

section PrimeEncoding

/-- Prime alphabet encoding (`main.tex:308–320`): maps the `i`-th
symbol of a `k`-letter ordered alphabet `Fin k` to the `i`-th prime number
(`0 ↦ 2, 1 ↦ 3, 2 ↦ 5, ...`). -/
noncomputable def primeEncode {k : ℕ} (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime i.val

/-- Every encoded symbol is a prime number. -/
theorem prime_primeEncode {k : ℕ} (i : Fin k) : (primeEncode i).Prime :=
  Nat.prime_nth_prime i.val

/-- Every encoded symbol is strictly positive. -/
theorem primeEncode_pos {k : ℕ} (i : Fin k) : 0 < primeEncode i :=
  (prime_primeEncode i).pos

/-- The prime encoding is strictly increasing on `Fin k`. -/
theorem primeEncode_strictMono (k : ℕ) : StrictMono (@primeEncode k) :=
  fun _ _ h ↦ Nat.nth_strictMono Nat.infinite_setOfPred_prime h

/-- The prime encoding is injective on `Fin k`. -/
theorem primeEncode_injective (k : ℕ) : Function.Injective (@primeEncode k) :=
  (primeEncode_strictMono k).injective

/-- Every symbol of `Fin k` encodes to a prime strictly smaller than `Nat.nth Nat.Prime k`. -/
theorem primeEncode_lt_nth_prime {k : ℕ} (i : Fin k) :
    primeEncode i < Nat.nth Nat.Prime k :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime i.isLt

/-- The first three prime alphabet symbols are `2, 3, 5` (`main.tex:328`). -/
theorem primeEncode_zero_eq_two {k : ℕ} (hk : 0 < k) : primeEncode (⟨0, hk⟩ : Fin k) = 2 :=
  Nat.nth_prime_zero_eq_two

/-- The second prime alphabet symbol is `3` (`main.tex:328`). -/
theorem primeEncode_one_eq_three {k : ℕ} (hk : 1 < k) : primeEncode (⟨1, hk⟩ : Fin k) = 3 :=
  Nat.nth_prime_one_eq_three

/-- The third prime alphabet symbol is `5` (`main.tex:328`). -/
theorem primeEncode_two_eq_five {k : ℕ} (hk : 2 < k) : primeEncode (⟨2, hk⟩ : Fin k) = 5 :=
  Nat.nth_prime_two_eq_five

/-- The fourth prime alphabet symbol is `7`. -/
theorem primeEncode_three_eq_seven {k : ℕ} (hk : 3 < k) : primeEncode (⟨3, hk⟩ : Fin k) = 7 :=
  Nat.nth_prime_three_eq_seven

/-- The set `Σ = {2, 3, 5, ..., P_k}` of the first `k` prime numbers
(`main.tex:328`). -/
noncomputable def firstPrimes (k : ℕ) : Finset ℕ :=
  (range k).image (Nat.nth Nat.Prime)

/-- Membership in `firstPrimes k`. -/
theorem mem_firstPrimes_iff {k p : ℕ} :
    p ∈ firstPrimes k ↔ ∃ i < k, Nat.nth Nat.Prime i = p := by
  simp [firstPrimes]

/-- Every element of `firstPrimes k` is prime. -/
theorem prime_of_mem_firstPrimes {k p : ℕ} (hp : p ∈ firstPrimes k) : p.Prime := by
  obtain ⟨i, _, rfl⟩ := mem_firstPrimes_iff.mp hp
  exact Nat.prime_nth_prime i

/-- `firstPrimes k` has cardinality `k`. -/
theorem card_firstPrimes (k : ℕ) : #(firstPrimes k) = k := by
  rw [firstPrimes, card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
    card_range]

/-- Product of the prime-encoded characters of a string `α : List (Fin k)`
(`main.tex:331`). -/
noncomputable def primeWordProd {k : ℕ} (α : List (Fin k)) : ℕ :=
  (α.map primeEncode).prod

/-- Product of the prime-encoded characters of a fixed-length word `u : Fin M → Fin k`
(`main.tex:331, 341`). -/
noncomputable def primeVecProd {k M : ℕ} (u : Fin M → Fin k) : ℕ :=
  ∏ i : Fin M, primeEncode (u i)

/-- Explicit product formula for `primeVecProd`. -/
theorem primeVecProd_eq {k M : ℕ} (u : Fin M → Fin k) :
    primeVecProd u = ∏ i : Fin M, primeEncode (u i) := by
  rfl

/-- `primeWordProd` of `List.ofFn u` equals `primeVecProd u`. -/
theorem primeWordProd_ofFn {k M : ℕ} (u : Fin M → Fin k) :
    primeWordProd (List.ofFn u) = primeVecProd u := by
  simp [primeWordProd, primeVecProd, List.map_ofFn, List.prod_ofFn, Function.comp_def]

/-- Every `primeVecProd u` is strictly positive. -/
theorem primeVecProd_pos {k M : ℕ} (u : Fin M → Fin k) : 0 < primeVecProd u :=
  Finset.prod_pos fun i _ ↦ primeEncode_pos (u i)

/-- Strict upper bound `(Nat.nth Nat.Prime k)^M + 1` on the product of any `M` symbols from the
first `k` primes, usable as a finite register modulus with zero overflow. -/
noncomputable abbrev prodBound (k M : ℕ) : ℕ :=
  (Nat.nth Nat.Prime k) ^ M + 1

/-- `prodBound k M` is strictly positive for all `k, M`. -/
theorem prodBound_pos (k M : ℕ) : 0 < prodBound k M :=
  Nat.succ_pos _

/-- Every length-`M` word over `Fin k` has prime product strictly below `prodBound k M`. -/
theorem primeVecProd_lt_prodBound {k M : ℕ} (u : Fin M → Fin k) :
    primeVecProd u < prodBound k M := by
  have hle : primeVecProd u ≤ (Nat.nth Nat.Prime k) ^ M := by
    calc
      primeVecProd u = ∏ i : Fin M, primeEncode (u i) := rfl
      _ ≤ ∏ _i : Fin M, Nat.nth Nat.Prime k :=
        Finset.prod_le_prod fun i _ ↦ (primeEncode_lt_nth_prime (u i)).le
      _ = (Nat.nth Nat.Prime k) ^ M := by simp
  exact Nat.lt_succ_of_le hle

/-- General prime-list version of the Fundamental Theorem of Arithmetic characterization:
two strings of prime numbers have the same Parikh vector if and only if their products are equal.
-/
theorem parikhVector_eq_iff_prod_eq_of_prime {α β : List ℕ}
    (hα : ∀ p ∈ α, p.Prime) (hβ : ∀ p ∈ β, p.Prime) :
    parikhVector α = parikhVector β ↔ α.prod = β.prod := by
  rw [parikhVector_eq_iff_perm]
  constructor
  · exact List.Perm.prod_eq
  · intro hprod
    exact perm_of_prod_eq_prod hprod
      (fun p hp ↦ (Nat.prime_iff).mp (hα p hp))
      (fun p hp ↦ (Nat.prime_iff).mp (hβ p hp))

/-- **Theorem 1** (`main.tex:327–333`, literal prime-alphabet form):
For strings `α, β` over the alphabet `Σ = {2, 3, 5, ..., P_{|Σ|}}` of the first `k` primes,
their Parikh vectors are equal if and only if the products of their characters are equal. -/
theorem parikhVector_eq_iff_prod_eq_of_mem_firstPrimes {k : ℕ} {α β : List ℕ}
    (hα : ∀ p ∈ α, p ∈ firstPrimes k) (hβ : ∀ p ∈ β, p ∈ firstPrimes k) :
    parikhVector α = parikhVector β ↔ α.prod = β.prod :=
  parikhVector_eq_iff_prod_eq_of_prime
    (fun p hp ↦ prime_of_mem_firstPrimes (hα p hp))
    (fun p hp ↦ prime_of_mem_firstPrimes (hβ p hp))

/-- **Theorem 1** (`main.tex:327–333`, encoded-alphabet form):
For strings `α, β : List (Fin k)` over an ordered `k`-letter alphabet encoded by the first `k`
primes, `P(α) = P(β) ↔ ∏ᵢ primeEncode(αᵢ) = ∏ᵢ primeEncode(βᵢ)`. -/
theorem parikhVector_eq_iff_primeWordProd_eq {k : ℕ} (α β : List (Fin k)) :
    parikhVector α = parikhVector β ↔ primeWordProd α = primeWordProd β := by
  rw [parikhVector_eq_iff_perm]
  constructor
  · intro h
    exact (h.map primeEncode).prod_eq
  · intro hprod
    have hpermMap : (α.map primeEncode).Perm (β.map primeEncode) :=
      perm_of_prod_eq_prod hprod
        (fun p hp ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          exact (Nat.prime_iff).mp (prime_primeEncode i))
        (fun p hp ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          exact (Nat.prime_iff).mp (prime_primeEncode i))
    exact List.perm_iff_count.mpr fun a ↦ by
      have hc := hpermMap.count_eq (a := primeEncode a)
      rwa [List.count_map_of_injective α primeEncode (primeEncode_injective k) a,
        List.count_map_of_injective β primeEncode (primeEncode_injective k) a] at hc

/-- **Theorem 1** (`main.tex:327–333`, fixed-length window form):
two length-`M` strings over `Fin k` have equal Parikh vectors if and only if their prime products
are equal. -/
theorem parikhVector_ofFn_eq_iff_primeVecProd_eq {k M : ℕ} (u v : Fin M → Fin k) :
    parikhVector (List.ofFn u) = parikhVector (List.ofFn v) ↔
      primeVecProd u = primeVecProd v := by
  rw [← primeWordProd_ofFn u, ← primeWordProd_ofFn v]
  exact parikhVector_eq_iff_primeWordProd_eq (List.ofFn u) (List.ofFn v)

/-- A sliding window `r` is a JPM occurrence of `q` in `T` if and only if the prime product of
the window equals the prime product of `q`. -/
theorem mem_jpmMatches_iff_primeVecProd_eq {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) (r : Fin (N - M + 1)) :
    r ∈ jpmMatches T hMN q ↔ primeVecProd (windowVec T hMN r) = primeVecProd q :=
  (mem_jpmMatches_iff T hMN q r).trans (parikhVector_ofFn_eq_iff_primeVecProd_eq _ q)

end PrimeEncoding

end Papers.arxiv_2203_00164
