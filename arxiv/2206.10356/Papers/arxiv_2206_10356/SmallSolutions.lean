module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "Sums of Fibonacci
   numbers close to a power of 2", arXiv:2206.10356v1, https://arxiv.org/abs/2206.10356v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10356.Defs

import Mathlib.Tactic

/-!
# Small Solutions for `n ≤ 250` (Proposition 3.1)

This module proves Proposition 3.1 of Hasanalizade (`arXiv:2206.10356v1`): for `n ≤ 250`, the
Diophantine inequality `|F_n + F_m - 2^a| < 2^(a/2)` in positive integers `1 ≤ m ≤ n` and
`1 ≤ a` has exactly the 52 solutions listed in the Appendix (`fibSumSolutions`), all satisfying
`n ≤ 42` and `a ≤ 28`. It also derives the small-`n` classification for Lucas numbers
(`n ≤ 249`, `lucasSolutions`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_10356.a_eq_log2_or_succ_of_isCloseToPowTwo`: any closeness exponent `a`
  for `s ≥ 1` equals either `Nat.log 2 s` or `Nat.log 2 s + 1`.
- `Papers.arxiv_2206_10356.isFibSumCloseToPowTwo_le_250_iff`: complete classification of
  Fibonacci-sum solutions with `n ≤ 250`.
- `Papers.arxiv_2206_10356.proposition_3_1`: Proposition 3.1 combining the classification for
  `n ≤ 250`, the exact cardinality `52`, and the bounds `n ≤ 42` and `a ≤ 28`.
- `Papers.arxiv_2206_10356.isLucasCloseToPowTwo_le_249_iff`: complete classification of
  Lucas solutions with `n ≤ 249`.

## Source correspondence

Formalizes Proposition 3.1 (`main.tex`, Section 3.1), the
Appendix solution list (`main.tex`, Section 4), and the
small-`n` Lucas classification used in Corollary 1.2.
-/

public section

namespace Papers.arxiv_2206_10356

/-! ### Closeness Exponent Bounds -/

/-- Any closeness exponent `a ≥ 1` for `s ≥ 1` must equal `Nat.log 2 s` or `Nat.log 2 s + 1`. -/
theorem a_eq_log2_or_succ_of_isCloseToPowTwo {s a : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (h : IsCloseToPowTwo s a) : a = Nat.log 2 s ∨ a = Nat.log 2 s + 1 := by
  rw [isCloseToPowTwo_iff_sq_lt] at h
  have hs_lt : s < 2 ^ (a + 1) := by
    by_contra! hle
    have hleZ : (2 : ℤ) ^ (a + 1) ≤ (s : ℤ) := by exact_mod_cast hle
    have hpow2 : (2 : ℤ) ≤ (2 : ℤ) ^ a := by
      exact_mod_cast (show 2 ≤ 2 ^ a from Nat.le_self_pow (by omega) 2)
    have h2a : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by rw [pow_succ']
    have hdiff : (2 : ℤ) ^ a ≤ (s : ℤ) - (2 : ℤ) ^ a := by linarith
    nlinarith
  have hlog_lt : Nat.log 2 s < a + 1 := Nat.log_lt_of_lt_pow (by omega) hs_lt
  have hlog_ge : a - 1 ≤ Nat.log 2 s := by
    by_cases ha1 : a = 1
    · subst ha1
      exact Nat.zero_le _
    · have ha2 : 2 ≤ a := by omega
      have hpow_lt : 2 ^ (a - 1) < s := by
        by_contra! hle
        have hleZ : (s : ℤ) ≤ (2 : ℤ) ^ (a - 1) := by exact_mod_cast hle
        have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha]
        have hdiff : (2 : ℤ) ^ (a - 1) ≤ (2 : ℤ) ^ a - (s : ℤ) := by linarith
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (a - 1) := by positivity
        have hsq1 : ((2 : ℤ) ^ (a - 1)) ^ 2 ≤ ((s : ℤ) - (2 : ℤ) ^ a) ^ 2 := by nlinarith
        have hsq2 : (2 : ℤ) ^ a ≤ ((2 : ℤ) ^ (a - 1)) ^ 2 := by
          have hexp : a ≤ (a - 1) * 2 := by omega
          have hpow : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ ((a - 1) * 2) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
          simpa [pow_mul] using hpow
        linarith
      exact Nat.le_log_of_pow_le (by norm_num) (le_of_lt hpow_lt)
  omega

/-! ### Computable Verifier for `n ≤ 250` -/

private def fibSumExpectedList : List (ℕ × ℕ × ℕ) :=
  [ (1, 1, 1), (2, 1, 1), (2, 2, 1), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (3, 3, 2),
    (4, 1, 2), (4, 2, 2), (4, 3, 2), (4, 4, 3), (5, 1, 3), (5, 2, 3), (5, 3, 3), (5, 4, 3),
    (5, 5, 3), (6, 1, 3), (6, 2, 3), (6, 3, 3), (6, 5, 4), (6, 6, 4), (7, 1, 4), (7, 2, 4),
    (7, 3, 4), (7, 4, 4), (7, 5, 4), (8, 6, 5), (8, 7, 5), (9, 1, 5), (9, 2, 5), (9, 3, 5),
    (9, 4, 5), (9, 9, 6), (10, 3, 6), (10, 4, 6), (10, 5, 6), (10, 6, 6), (10, 7, 6),
    (11, 9, 7), (13, 6, 8), (13, 7, 8), (13, 8, 8), (13, 9, 8), (14, 12, 9), (16, 6, 10),
    (16, 7, 10), (16, 8, 10), (16, 9, 10), (16, 10, 10), (23, 19, 15), (42, 29, 28) ]

private def checkTriple (n m a s p : ℕ) : Bool :=
  let d := if p ≤ s then s - p else p - s
  if d * d < p then decide ((n, m, a) ∈ fibSumExpectedList) else true

private def checkPair (n fn k pk m fm : ℕ) : Bool :=
  let s := fn + fm
  checkTriple n m k s pk &&
    checkTriple n m (k + 1) s (2 * pk) &&
    checkTriple n m (k + 2) s (4 * pk)

private def verifyForN (n fn k pk : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (m, fm) :: rest => checkPair n fn k pk m fm && verifyForN n fn k pk rest

private def verifyFibSumRange : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, 0, _, _, _, _, _ => true
  | idx, rem + 1, fn, fn1, k, pk, prev =>
    let k' := if 2 * pk ≤ fn + 1 then k + 1 else k
    let pk' := if 2 * pk ≤ fn + 1 then 2 * pk else pk
    let prev' := (idx, fn) :: prev
    verifyForN idx fn k' pk' prev' &&
      verifyFibSumRange (idx + 1) rem fn1 (fn + fn1) k' pk' prev'

private def advanceFibState : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) →
    ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)
  | 0, idx, fn, fn1, k, pk, prev => (idx, fn, fn1, k, pk, prev)
  | rem + 1, idx, fn, fn1, k, pk, prev =>
    let k' := if 2 * pk ≤ fn + 1 then k + 1 else k
    let pk' := if 2 * pk ≤ fn + 1 then 2 * pk else pk
    advanceFibState rem (idx + 1) fn1 (fn + fn1) k' pk' ((idx, fn) :: prev)

private def verifyChunk (offset count : ℕ) : Bool :=
  let st := advanceFibState offset 1 1 1 1 2 []
  verifyFibSumRange st.1 count st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2

private lemma verifyFibSumRange_add (a b idx fn fn1 k pk : ℕ) (prev : List (ℕ × ℕ)) :
    verifyFibSumRange idx (a + b) fn fn1 k pk prev =
      (verifyFibSumRange idx a fn fn1 k pk prev &&
        let st := advanceFibState a idx fn fn1 k pk prev
        verifyFibSumRange st.1 b st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2) := by
  induction a generalizing idx fn fn1 k pk prev with
  | zero =>
    simp [verifyFibSumRange, advanceFibState]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [verifyFibSumRange, advanceFibState]
    rw [ih, Bool.and_assoc]

private lemma verifyChunk_0 : verifyChunk 0 25 = true := by decide +kernel
private lemma verifyChunk_25 : verifyChunk 25 25 = true := by decide +kernel
private lemma verifyChunk_50 : verifyChunk 50 25 = true := by decide +kernel
private lemma verifyChunk_75 : verifyChunk 75 25 = true := by decide +kernel
private lemma verifyChunk_100 : verifyChunk 100 25 = true := by decide +kernel
private lemma verifyChunk_125 : verifyChunk 125 25 = true := by decide +kernel
private lemma verifyChunk_150 : verifyChunk 150 25 = true := by decide +kernel
private lemma verifyChunk_175 : verifyChunk 175 25 = true := by decide +kernel
private lemma verifyChunk_200 : verifyChunk 200 25 = true := by decide +kernel
private lemma verifyChunk_225 : verifyChunk 225 25 = true := by decide +kernel

private lemma verifyFibSumRange_step_chunk {offset count next : ℕ}
    (hnext : offset + count = next)
    (h1 : verifyFibSumRange 1 offset 1 1 1 2 [] = true)
    (h2 : verifyChunk offset count = true) :
    verifyFibSumRange 1 next 1 1 1 2 [] = true := by
  subst hnext
  rw [verifyFibSumRange_add, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private lemma verifyFibSumRange_250 :
    verifyFibSumRange 1 250 1 1 1 2 [] = true := by
  have h0 : verifyFibSumRange 1 25 1 1 1 2 [] = true := verifyChunk_0
  have h1 := verifyFibSumRange_step_chunk (rfl : 25 + 25 = 50) h0 verifyChunk_25
  have h2 := verifyFibSumRange_step_chunk (rfl : 50 + 25 = 75) h1 verifyChunk_50
  have h3 := verifyFibSumRange_step_chunk (rfl : 75 + 25 = 100) h2 verifyChunk_75
  have h4 := verifyFibSumRange_step_chunk (rfl : 100 + 25 = 125) h3 verifyChunk_100
  have h5 := verifyFibSumRange_step_chunk (rfl : 125 + 25 = 150) h4 verifyChunk_125
  have h6 := verifyFibSumRange_step_chunk (rfl : 150 + 25 = 175) h5 verifyChunk_150
  have h7 := verifyFibSumRange_step_chunk (rfl : 175 + 25 = 200) h6 verifyChunk_175
  have h8 := verifyFibSumRange_step_chunk (rfl : 200 + 25 = 225) h7 verifyChunk_200
  exact verifyFibSumRange_step_chunk (rfl : 225 + 25 = 250) h8 verifyChunk_225

private lemma mem_fibSumSolutions_of_mem_expected :
    ∀ x ∈ fibSumExpectedList, x ∈ fibSumSolutions := by
  rw [fibSumSolutions_def]
  decide

private lemma abs_sub_sq_lt_iff_nat (s p : ℕ) :
    ((s : ℤ) - (p : ℤ)) ^ 2 < (p : ℤ) ↔
      (if p ≤ s then s - p else p - s) * (if p ≤ s then s - p else p - s) < p := by
  by_cases hps : p ≤ s
  · simp only [hps, ↓reduceIte]
    have hcast : ((s - p : ℕ) : ℤ) = (s : ℤ) - (p : ℤ) := Int.ofNat_sub hps
    have hsq : ((s : ℤ) - (p : ℤ)) ^ 2 = (((s - p) * (s - p) : ℕ) : ℤ) := by
      push_cast [← hcast]
      ring
    rw [hsq]
    exact_mod_cast Iff.rfl
  · have hsp : s ≤ p := by omega
    simp only [hps, ↓reduceIte]
    have hcast : ((p - s : ℕ) : ℤ) = (p : ℤ) - (s : ℤ) := Int.ofNat_sub hsp
    have hsq : ((s : ℤ) - (p : ℤ)) ^ 2 = (((p - s) * (p - s) : ℕ) : ℤ) := by
      have hsub : (s : ℤ) - (p : ℤ) = -((p - s : ℕ) : ℤ) := by
        rw [hcast]
        ring
      rw [hsub]
      push_cast
      ring
    rw [hsq]
    exact_mod_cast Iff.rfl

private lemma mem_expected_of_checkTriple {n m a s p : ℕ}
    (hchk : checkTriple n m a s p = true)
    (hlt : (if p ≤ s then s - p else p - s) * (if p ≤ s then s - p else p - s) < p) :
    (n, m, a) ∈ fibSumExpectedList := by
  simp only [checkTriple, hlt, ↓reduceIte, decide_eq_true_eq] at hchk
  exact hchk

private lemma checkPair_of_verifyForN {n fn k pk m fm : ℕ} {prev : List (ℕ × ℕ)}
    (hver : verifyForN n fn k pk prev = true) (hm : (m, fm) ∈ prev) :
    checkPair n fn k pk m fm = true := by
  induction prev with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨m', fm'⟩
    simp only [verifyForN, Bool.and_eq_true] at hver
    rcases List.mem_cons.mp hm with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hver.1
    · exact ih hver.2 htl

private lemma mem_expected_of_checkPair_of_sq_lt {n m fn fm k a : ℕ}
    (hchk : checkPair n fn k (2 ^ k) m fm = true)
    (ha : a = k ∨ a = k + 1 ∨ a = k + 2)
    (hsq : ((fn + fm : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a) :
    (n, m, a) ∈ fibSumExpectedList := by
  simp only [checkPair, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨h0, h1⟩, h2⟩
  rcases ha with rfl | rfl | rfl
  · refine mem_expected_of_checkTriple h0 ?_
    rw [← abs_sub_sq_lt_iff_nat]
    exact_mod_cast hsq
  · refine mem_expected_of_checkTriple h1 ?_
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) from by rw [pow_succ']]
    rw [← abs_sub_sq_lt_iff_nat]
    exact_mod_cast hsq
  · refine mem_expected_of_checkTriple h2 ?_
    rw [show 4 * 2 ^ k = 2 ^ (k + 2) from by rw [pow_add]; ring]
    rw [← abs_sub_sq_lt_iff_nat]
    exact_mod_cast hsq

private lemma mem_expected_of_verifyFibSumRange (rem idx k : ℕ) (prev : List (ℕ × ℕ))
    (hver :
      verifyFibSumRange idx rem (Nat.fib idx) (Nat.fib (idx + 1)) k (2 ^ k) prev = true)
    (hidx : 1 ≤ idx)
    (hk_lo : 2 ^ k ≤ Nat.fib idx + 1)
    (hk_hi : Nat.fib idx + 1 < 4 * 2 ^ k)
    (hprev : ∀ m, 1 ≤ m → m < idx → (m, Nat.fib m) ∈ prev)
    {n m a : ℕ} (hn_lo : idx ≤ n) (hn_hi : n < idx + rem)
    (hsol : IsFibSumCloseToPowTwo n m a) :
    (n, m, a) ∈ fibSumExpectedList := by
  induction rem generalizing idx k prev with
  | zero => omega
  | succ rem ih =>
    simp only [verifyFibSumRange, Bool.and_eq_true] at hver
    set k' := if 2 * 2 ^ k ≤ Nat.fib idx + 1 then k + 1 else k
    have hpk' : (if 2 * 2 ^ k ≤ Nat.fib idx + 1 then 2 * 2 ^ k else 2 ^ k) = 2 ^ k' := by
      dsimp only [k']
      split_ifs with hcond
      · rw [pow_succ']
      · rfl
    have hk'_lo : 2 ^ k' ≤ Nat.fib idx + 1 := by
      dsimp only [k']
      split_ifs with hcond
      · rw [pow_succ']; exact hcond
      · exact hk_lo
    have hk'_hi : Nat.fib idx + 1 < 2 * 2 ^ k' := by
      dsimp only [k']
      split_ifs with hcond
      · rw [pow_succ']; linarith
      · omega
    rw [hpk'] at hver
    rcases eq_or_lt_of_le hn_lo with h_eq | hlt
    · subst idx
      have hsol' := (isFibSumCloseToPowTwo_iff n m a).mp hsol
      obtain ⟨hm1, hmn, ha1, hclose⟩ := hsol'
      have hm_mem : (m, Nat.fib m) ∈ (n, Nat.fib n) :: prev := by
        rcases eq_or_lt_of_le hmn with rfl | hmn_lt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hprev m hm1 hmn_lt)
      have hs1 : 1 ≤ Nat.fib n + Nat.fib m := by
        have hfm : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
        omega
      have ha_log := a_eq_log2_or_succ_of_isCloseToPowTwo hs1 ha1 hclose
      have hfm_pos : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
      have hfm_le : Nat.fib m ≤ Nat.fib n := Nat.fib_mono hmn
      have hs_lo : 2 ^ k' ≤ Nat.fib n + Nat.fib m := by omega
      have hs_hi : Nat.fib n + Nat.fib m < 2 ^ (k' + 2) := by
        rw [pow_add]
        have : 2 ^ 2 = 4 := by norm_num
        omega
      have hlog_lo : k' ≤ Nat.log 2 (Nat.fib n + Nat.fib m) :=
        Nat.le_log_of_pow_le (by norm_num) hs_lo
      have hlog_hi : Nat.log 2 (Nat.fib n + Nat.fib m) < k' + 2 :=
        Nat.log_lt_of_lt_pow (by omega) hs_hi
      have ha_cand : a = k' ∨ a = k' + 1 ∨ a = k' + 2 := by omega
      have hsq : ((Nat.fib n + Nat.fib m : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a :=
        (isCloseToPowTwo_iff_sq_lt (Nat.fib n + Nat.fib m) a).mp hclose
      exact mem_expected_of_checkPair_of_sq_lt
        (checkPair_of_verifyForN hver.1 hm_mem) ha_cand hsq
    · have hfib2 : Nat.fib idx + Nat.fib (idx + 1) = Nat.fib (idx + 2) := by
        rw [Nat.fib_add_two]
      have hprev' : ∀ m', 1 ≤ m' → m' < idx + 1 →
          (m', Nat.fib m') ∈ (idx, Nat.fib idx) :: prev := by
        intro m' hm1' hm_lt'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm_lt' with hlt' | rfl
        · exact List.mem_cons_of_mem _ (hprev m' hm1' hlt')
        · exact List.mem_cons_self
      have hmono : Nat.fib idx ≤ Nat.fib (idx + 1) := Nat.fib_mono (Nat.le_succ idx)
      have hfib_le2 : Nat.fib (idx + 1) ≤ 2 * Nat.fib idx := by
        obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx ≠ 0)
        rw [hj_eq, Nat.succ_eq_add_one, Nat.fib_add_two]
        have hj : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (Nat.le_succ j)
        omega
      have hk'_lo_next : 2 ^ k' ≤ Nat.fib (idx + 1) + 1 := by omega
      have hk'_hi_next : Nat.fib (idx + 1) + 1 < 4 * 2 ^ k' := by omega
      have hver_next := hver.2
      rw [hfib2] at hver_next
      exact ih (idx + 1) k' ((idx, Nat.fib idx) :: prev) hver_next (by omega)
        hk'_lo_next hk'_hi_next hprev' (by omega) (by omega)

/-! ### Proposition 3.1 and Small-`n` Lucas Classification -/

/-- Classification of all solutions `(n, m, a)` to `|F_n + F_m - 2^a| < 2^(a/2)` with
`n ≤ 250`. -/
theorem isFibSumCloseToPowTwo_le_250_iff {n m a : ℕ} (hn : n ≤ 250) :
    IsFibSumCloseToPowTwo n m a ↔ (n, m, a) ∈ fibSumSolutions := by
  constructor
  · intro h
    have hn1 : 1 ≤ n := by
      have h' := (isFibSumCloseToPowTwo_iff n m a).mp h
      omega
    have hmem : (n, m, a) ∈ fibSumExpectedList := by
      refine mem_expected_of_verifyFibSumRange 250 1 1 [] ?_ (by omega) ?_ ?_ ?_
        hn1 (by omega) h
      · simpa [Nat.fib_one, Nat.fib_two] using verifyFibSumRange_250
      · norm_num [Nat.fib_one]
      · norm_num [Nat.fib_one]
      · intro m' hm1' hm_lt'
        omega
    exact mem_fibSumSolutions_of_mem_expected _ hmem
  · intro h
    exact isFibSumCloseToPowTwo_of_mem_fibSumSolutions h

/-- **Proposition 3.1** (Hasanalizade, `arXiv:2206.10356v1`): for `n ≤ 250`, the solutions of
`|F_n + F_m - 2^a| < 2^(a/2)` in positive integers `1 ≤ m ≤ n` and `1 ≤ a` are precisely the
52 triples in `fibSumSolutions`, all satisfying `n ≤ 42` and `a ≤ 28`. -/
theorem proposition_3_1 :
    (∀ n m a : ℕ, n ≤ 250 → (IsFibSumCloseToPowTwo n m a ↔ (n, m, a) ∈ fibSumSolutions)) ∧
      fibSumSolutions.card = 52 ∧
      (∀ n m a : ℕ, (n, m, a) ∈ fibSumSolutions → n ≤ 42 ∧ a ≤ 28) := by
  refine ⟨fun n m a hn ↦ isFibSumCloseToPowTwo_le_250_iff hn, card_fibSumSolutions, ?_⟩
  intro n m a hmem
  exact ⟨le_42_of_mem_fibSumSolutions hmem, le_28_of_mem_fibSumSolutions hmem⟩

private lemma lucas_mem_of_fibSum_mem :
    ∀ p ∈ fibSumSolutions, p.1 = p.2.1 + 2 → (p.1 - 1, p.2.2) ∈ lucasSolutions := by
  rw [fibSumSolutions_def, lucasSolutions_def]
  decide

/-- Classification of all solutions `(n, a)` to `|L_n - 2^a| < 2^(a/2)` with `n ≤ 249`. -/
theorem isLucasCloseToPowTwo_le_249_iff {n a : ℕ} (hn : n ≤ 249) :
    IsLucasCloseToPowTwo n a ↔ (n, a) ∈ lucasSolutions := by
  constructor
  · intro h
    have h' := (isLucasCloseToPowTwo_iff n a).mp h
    obtain ⟨hn1, ha1, hclose⟩ := h'
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [Nat.lucas_one, isCloseToPowTwo_iff_sq_lt] at hclose
      rcases eq_or_lt_of_le ha1 with rfl | ha2
      · rw [lucasSolutions_def]
        decide
      · exfalso
        have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha1]
        have hpow_ge : (2 : ℤ) ≤ (2 : ℤ) ^ (a - 1) := by
          exact_mod_cast (show 2 ≤ 2 ^ (a - 1) from Nat.le_self_pow (by omega) 2)
        have hdiff : (2 : ℤ) ^ (a - 1) ≤ (2 : ℤ) ^ a - 1 := by linarith
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (a - 1) := by positivity
        have hsq1 : ((2 : ℤ) ^ (a - 1)) ^ 2 ≤ ((1 : ℤ) - (2 : ℤ) ^ a) ^ 2 := by nlinarith
        have hsq2 : (2 : ℤ) ^ a ≤ ((2 : ℤ) ^ (a - 1)) ^ 2 := by
          have hexp : a ≤ (a - 1) * 2 := by omega
          have hpow : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ ((a - 1) * 2) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
          simpa [pow_mul] using hpow
        have hlt : ((1 : ℤ) - (2 : ℤ) ^ a) ^ 2 < (2 : ℤ) ^ a := by
          exact_mod_cast hclose
        linarith
    · have hm1 : 1 ≤ n - 1 := by omega
      have hn_eq : n = n - 1 + 1 := by omega
      rw [hn_eq] at h
      have hfib : IsFibSumCloseToPowTwo (n - 1 + 2) (n - 1) a :=
        (isLucasCloseToPowTwo_succ_iff_fibSum hm1).mp h
      have hmem : (n - 1 + 2, n - 1, a) ∈ fibSumSolutions :=
        (isFibSumCloseToPowTwo_le_250_iff (by omega)).mp hfib
      have hres := lucas_mem_of_fibSum_mem (n - 1 + 2, n - 1, a) hmem rfl
      simpa [show n - 1 + 2 - 1 = n by omega] using hres
  · intro h
    exact isLucasCloseToPowTwo_of_mem_lucasSolutions h

end Papers.arxiv_2206_10356
