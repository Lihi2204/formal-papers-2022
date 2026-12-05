module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "The appearance function for
   paper-folding words", arXiv:2210.14719 (v1, 2022-10-22), https://arxiv.org/abs/2210.14719.
   Original paper copyright (c) 2022 Rob Burns, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2210_14719.Defs

import Mathlib.Tactic.Ring

/-!
# Upper Bounds and Prefix Uniqueness for Paper-Folding Factors

This module formalizes the global upper bounds on factor appearance and the prefix-uniqueness
lemma of Rob Burns, *The appearance function for paper-folding words* (`arXiv:2210.14719v1`,
dated `2022-10-22`):

1. **Global upper bounds on first appearance**:
   - Every length-$n$ factor of $P_f$ ($n \ge 1$) appears starting at some index $j \le 6 \phi(n)$,
     yielding $S_f(n) \le 6 \phi(n)$ (the upper bound of Schaeffer's formula `\eqref{sfmax}`, valid
     for every $n \ge 1$).
   - When $n \ge 1$, $k = \lceil \log_2 n \rceil$, and $f_{k+1} \ne f_{k+2}$, every length-$n$
     factor appears starting at some index $j \le 4 \phi(n)$, yielding $S_f(n) \le 4 \phi(n)$.
2. **Prefix uniqueness (`\label{pfapp}`)**:
   - When $n \ge 7$, the factor $P_f[6\phi(n) : 6\phi(n) + n - 1]$ cannot occur at any index
     $1 \le i < 6\phi(n)$ other than $4\phi(n)$.
   - Consequently, its first appearance in $P_f$ starts at either $4\phi(n)$ or $6\phi(n)$, and it
     appears nowhere else in the prefix $P_f[1 : 6\phi(n) + n - 1]$.

## Main declarations

* `Papers.«arxiv-2210.14719».exists_le_six_mul_pfPhi_paperfoldingFactor_eq`,
  `Papers.«arxiv-2210.14719».pfStartApp_le_six_mul_pfPhi`.
* `Papers.«arxiv-2210.14719».exists_le_four_mul_pfPhi_paperfoldingFactor_eq`,
  `Papers.«arxiv-2210.14719».pfStartApp_le_four_mul_pfPhi_of_ne`.
* `Papers.«arxiv-2210.14719».eq_four_mul_pfPhi_of_paperfoldingFactor_eq`,
  `Papers.«arxiv-2210.14719».paperfoldingFactor_six_mul_pfPhi_first_occ`,
  `Papers.«arxiv-2210.14719».paperfoldingFactor_six_mul_pfPhi_unique_prefix`.

## Source correspondence

* Section 2 (`\label{sfmax}` upper bound):
  `Papers.«arxiv-2210.14719».pfStartApp_le_six_mul_pfPhi`.
* Section 3, Lemma `\label{pfapp}`:
  `Papers.«arxiv-2210.14719».eq_four_mul_pfPhi_of_paperfoldingFactor_eq`,
  `Papers.«arxiv-2210.14719».paperfoldingFactor_six_mul_pfPhi_first_occ`,
  `Papers.«arxiv-2210.14719».paperfoldingFactor_six_mul_pfPhi_unique_prefix`.
-/

public section

namespace Papers.arxiv_2210_14719

/-! ### 1. Global `6 * pfPhi n` and Conditional `4 * pfPhi n` Upper Bounds -/

section UpperBounds

private lemma paperfoldingFactor_shift_pow_eq (f : ℕ → ℤ) {n k i j₀ q q' : ℕ}
    (hi : 1 ≤ i) (hnk : n ≤ 2 ^ k) (hj₀ : j₀ < n) (hq' : 1 ≤ q') (hi_eq : i + j₀ = q * 2 ^ k)
    (hpar : q % 2 = q' % 2)
    (hval : paperfoldingSeq f (q' * 2 ^ k) = paperfoldingSeq f (q * 2 ^ k)) :
    1 ≤ q' * 2 ^ k - j₀ ∧ q' * 2 ^ k - j₀ ≤ q' * 2 ^ k ∧
      paperfoldingFactor f (q' * 2 ^ k - j₀) n = paperfoldingFactor f i n := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hj₀_lt_pow : j₀ < 2 ^ k := hj₀.trans_le hnk
  have hq'_mul : 2 ^ k ≤ q' * 2 ^ k := by
    calc
      2 ^ k = 1 * 2 ^ k := (one_mul _).symm
      _ ≤ q' * 2 ^ k := Nat.mul_le_mul_right _ hq'
  have hj₀_le : j₀ < q' * 2 ^ k := hj₀_lt_pow.trans_le hq'_mul
  refine ⟨by omega, Nat.sub_le _ _, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
  simp only [length_paperfoldingFactor] at ht
  rw [getElem_paperfoldingFactor, getElem_paperfoldingFactor]
  by_cases htj : t = j₀
  · subst htj
    have h1 : q' * 2 ^ k - t + t = q' * 2 ^ k := Nat.sub_add_cancel hj₀_le.le
    rw [h1, hi_eq, hval]
  · have hi1 : 1 ≤ i + t := by omega
    have hjt1 : 1 ≤ q' * 2 ^ k - j₀ + t := by omega
    have hndvd : ¬ 2 ^ k ∣ i + t := by
      intro hdvd
      obtain ⟨u, hu⟩ := hdvd
      have hu' : i + t = u * 2 ^ k := by rw [hu, mul_comm]
      rcases le_or_gt q u with hqu | hqu
      · have hdiff : (u - q) * 2 ^ k = t - j₀ := by
          zify [hqu, show j₀ ≤ t by
            by_contra! hlt
            have : q * 2 ^ k ≤ u * 2 ^ k := Nat.mul_le_mul_right _ hqu
            omega]
          have hu_z : (i : ℤ) + t = u * 2 ^ k := by exact_mod_cast hu'
          have hi_z : (i : ℤ) + j₀ = q * 2 ^ k := by exact_mod_cast hi_eq
          linarith
        rcases eq_or_lt_of_le hqu with rfl | hlt
        · simp at hdiff; omega
        · have hge : 1 * 2 ^ k ≤ (u - q) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          rw [one_mul, hdiff] at hge
          omega
      · have hdiff : (q - u) * 2 ^ k = j₀ - t := by
          have hjt : t ≤ j₀ := by
            by_contra! hlt
            have : u * 2 ^ k + 2 ^ k ≤ q * 2 ^ k := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ hqu
            omega
          zify [hqu.le, hjt]
          have hu_z : (i : ℤ) + t = u * 2 ^ k := by exact_mod_cast hu'
          have hi_z : (i : ℤ) + j₀ = q * 2 ^ k := by exact_mod_cast hi_eq
          linarith
        have hge : 1 * 2 ^ k ≤ (q - u) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        rw [one_mul, hdiff] at hge
        omega
    have hmod_eq : (i + t) % 2 ^ (k + 1) = (q' * 2 ^ k - j₀ + t) % 2 ^ (k + 1) := by
      have hi_add : (i + t) + j₀ = q * 2 ^ k + t := by omega
      have hj_add : (q' * 2 ^ k - j₀ + t) + j₀ = q' * 2 ^ k + t := by omega
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hdiv_parity : ∀ a : ℕ, (a * 2 ^ k) % 2 ^ (k + 1) = (a % 2) * 2 ^ k := by
        intro a
        have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
        have hmul : a * 2 ^ k = (a % 2) * 2 ^ k + (a / 2) * 2 ^ (k + 1) := by
          conv_lhs => rw [ha]
          rw [hpow2]
          ring
        rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        have hm2 : a % 2 < 2 := Nat.mod_lt a (by decide)
        rw [hpow2]
        nlinarith
      have hLHS : (q * 2 ^ k + t) % 2 ^ (k + 1) = (q' * 2 ^ k + t) % 2 ^ (k + 1) := by
        rw [Nat.add_mod, hdiv_parity q, hpar, ← hdiv_parity q', ← Nat.add_mod]
      have hsub_add : ∀ x y M : ℕ, (x + j₀) % M = (y + j₀) % M → x % M = y % M := by
        intro x y M heq
        exact Nat.ModEq.add_right_cancel' j₀ heq
      exact hsub_add (i + t) (q' * 2 ^ k - j₀ + t) (2 ^ (k + 1))
        (by rw [hi_add, hj_add, hLHS])
    exact paperfoldingSeq_congr_of_not_dvd f hjt1 hi1 (fun hdvd ↦ by
      have hpow_dvd : 2 ^ k ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hmodk : (q' * 2 ^ k - j₀ + t) % 2 ^ k = (i + t) % 2 ^ k := by
        rw [← Nat.mod_mod_of_dvd _ hpow_dvd, ← hmod_eq, Nat.mod_mod_of_dvd _ hpow_dvd]
      exact hndvd (Nat.dvd_of_mod_eq_zero (hmodk.symm.trans (Nat.mod_eq_zero_of_dvd hdvd))))
      hmod_eq.symm

/-- Core upper-bound engine: for `n ≥ 1`, every length-`n` factor at `i ≥ 1` already appears at
some index `1 ≤ j ≤ 6 * pfPhi n`; moreover, if `f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2)`,
there is such a `j ≤ 4 * pfPhi n`. -/
private lemma exists_le_pfPhi_paperfoldingFactor_eq_aux {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 * pfPhi n ∧
      paperfoldingFactor f j n = paperfoldingFactor f i n) ∧
    (f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 * pfPhi n ∧
        paperfoldingFactor f j n = paperfoldingFactor f i n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : paperfoldingSeq f 1 = f 0 := by
      simpa using paperfoldingSeq_two_pow_mul_mod_one f 0 odd_one (by decide)
    have h3 : paperfoldingSeq f 3 = -f 0 := by
      simpa using paperfoldingSeq_two_pow_mul_mod_three f 0 (by decide) (by decide)
    have hi_mem := paperfoldingSeq_mem hf hi
    have hf0 := hf 0
    have hex3 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ paperfoldingFactor f j 1 = paperfoldingFactor f i 1 := by
      have hsingle : ∀ a : ℕ, paperfoldingFactor f a 1 = [paperfoldingSeq f a] := fun a ↦ by
        simp [paperfoldingFactor_def]
      rcases hi_mem with hval | hval <;> rcases hf0 with h0 | h0
      · exact ⟨1, le_rfl, by decide, by rw [hsingle, hsingle, h1, h0, hval]⟩
      · exact ⟨3, by decide, le_rfl, by rw [hsingle, hsingle, h3, h0, hval]; norm_num⟩
      · exact ⟨3, by decide, le_rfl, by rw [hsingle, hsingle, h3, h0, hval]⟩
      · exact ⟨1, le_rfl, by decide, by rw [hsingle, hsingle, h1, h0, hval]⟩
    obtain ⟨j, hj1, hj3, heq⟩ := hex3
    have hphi1 : pfPhi 1 = 1 := by simp [pfPhi_def]
    rw [hphi1]
    exact ⟨⟨j, hj1, by omega, heq⟩, fun _ ↦ ⟨j, hj1, by omega, heq⟩⟩
  · set k := Nat.clog 2 n
    have hnk : n ≤ 2 ^ k := Nat.le_pow_clog one_lt_two n
    have hphi : pfPhi n = 2 ^ k := pfPhi_def n
    rw [hphi]
    by_cases hex : ∃ j₀ : ℕ, j₀ < n ∧ 2 ^ k ∣ i + j₀
    · obtain ⟨j₀, hj₀, ⟨q, hq_eq⟩⟩ := hex
      have hq_pos : 1 ≤ q := by
        by_contra! h0
        have : q = 0 := by omega
        subst this
        omega
      have hi_eq : i + j₀ = q * 2 ^ k := by rw [hq_eq, mul_comm]
      rcases Nat.mod_two_eq_zero_or_one q with hq_even | hq_odd
      · have hq_ge : 2 ≤ q := by omega
        have hqk_mem : paperfoldingSeq f (q * 2 ^ k) = 1 ∨ paperfoldingSeq f (q * 2 ^ k) = -1 :=
          paperfoldingSeq_mem hf (by have := Nat.two_pow_pos k; nlinarith)
        have hfk1 : f (k + 1) = 1 ∨ f (k + 1) = -1 := hf (k + 1)
        by_cases hpos_case : paperfoldingSeq f (q * 2 ^ k) = f (k + 1)
        · have h2val : paperfoldingSeq f (2 * 2 ^ k) = paperfoldingSeq f (q * 2 ^ k) := by
            have h2k : 2 * 2 ^ k = 2 ^ (k + 1) * 1 := by rw [pow_succ']; ring
            rw [h2k, paperfoldingSeq_two_pow_mul_mod_one f (k + 1) odd_one (by decide), hpos_case]
          obtain ⟨h1, h2, heq⟩ := paperfoldingFactor_shift_pow_eq f hi hnk hj₀ (by decide) hi_eq
            (by omega) h2val
          exact ⟨⟨2 * 2 ^ k - j₀, h1, by omega, heq⟩, fun _ ↦ ⟨2 * 2 ^ k - j₀, h1, by omega, heq⟩⟩
        · have hneg_case : paperfoldingSeq f (q * 2 ^ k) = -f (k + 1) := by
            rcases hqk_mem with hq1 | hq1 <;> rcases hfk1 with hf1 | hf1 <;> omega
          have h6val : paperfoldingSeq f (6 * 2 ^ k) = paperfoldingSeq f (q * 2 ^ k) := by
            rw [paperfoldingSeq_six_mul_pow, hneg_case]
          obtain ⟨h1, h2, heq6⟩ := paperfoldingFactor_shift_pow_eq f hi hnk hj₀ (by decide) hi_eq
            (by omega) h6val
          refine ⟨⟨6 * 2 ^ k - j₀, h1, by omega, heq6⟩, fun hne ↦ ?_⟩
          have h4val : paperfoldingSeq f (4 * 2 ^ k) = paperfoldingSeq f (q * 2 ^ k) := by
            rw [paperfoldingSeq_four_mul_pow, hneg_case]
            rcases hf (k + 1) with hf1 | hf1 <;> rcases hf (k + 2) with hf2 | hf2 <;> omega
          obtain ⟨h1', h2', heq4⟩ := paperfoldingFactor_shift_pow_eq f hi hnk hj₀ (by decide) hi_eq
            (by omega) h4val
          exact ⟨4 * 2 ^ k - j₀, h1', by omega, heq4⟩
      · have hodd_q : Odd q := Nat.odd_iff.2 hq_odd
        have hqmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases hqmod with hq1 | hq3
        · have h1val : paperfoldingSeq f (1 * 2 ^ k) = paperfoldingSeq f (q * 2 ^ k) := by
            rw [one_mul, mul_comm q (2 ^ k), paperfoldingSeq_two_pow_mul_mod_one f k hodd_q hq1]
            simpa using paperfoldingSeq_two_pow_mul_mod_one f k odd_one (by decide)
          obtain ⟨h1, h2, heq⟩ := paperfoldingFactor_shift_pow_eq f hi hnk hj₀ le_rfl hi_eq
            (by omega) h1val
          exact ⟨⟨1 * 2 ^ k - j₀, h1, by omega, heq⟩, fun _ ↦ ⟨1 * 2 ^ k - j₀, h1, by omega, heq⟩⟩
        · have h3val : paperfoldingSeq f (3 * 2 ^ k) = paperfoldingSeq f (q * 2 ^ k) := by
            rw [mul_comm 3 (2 ^ k), mul_comm q (2 ^ k),
              paperfoldingSeq_two_pow_mul_mod_three f k hodd_q hq3,
              paperfoldingSeq_two_pow_mul_mod_three f k (by decide) (by decide)]
          obtain ⟨h1, h2, heq⟩ := paperfoldingFactor_shift_pow_eq f hi hnk hj₀ (by decide) hi_eq
            (by omega) h3val
          exact ⟨⟨3 * 2 ^ k - j₀, h1, by omega, heq⟩, fun _ ↦ ⟨3 * 2 ^ k - j₀, h1, by omega, heq⟩⟩
    · push Not at hex
      let j := (i - 1) % 2 ^ (k + 1) + 1
      have hj1 : 1 ≤ j := by omega
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hj_le : j ≤ 2 ^ (k + 1) := by
        have hlt := Nat.mod_lt (i - 1) (Nat.two_pow_pos (k + 1))
        omega
      have hj_eq : paperfoldingFactor f j n = paperfoldingFactor f i n := by
        refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
        simp only [length_paperfoldingFactor] at ht
        rw [getElem_paperfoldingFactor, getElem_paperfoldingFactor]
        refine paperfoldingSeq_congr_of_not_dvd f (k := k) (by omega) (by omega) ?_ ?_
        · intro hdvd
          have hpow_dvd : 2 ^ k ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
          have hmodk : (j + t) % 2 ^ k = (i + t) % 2 ^ k := by
            have hadd : (j + t) % 2 ^ (k + 1) = (i + t) % 2 ^ (k + 1) := by
              have hij : j + t = (i - 1) % 2 ^ (k + 1) + (1 + t) := by omega
              have hmod1 : ((i - 1) % 2 ^ (k + 1) + (1 + t)) % 2 ^ (k + 1) =
                  ((i - 1) + (1 + t)) % 2 ^ (k + 1) := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hij, hmod1, show i - 1 + (1 + t) = i + t by omega]
            rw [← Nat.mod_mod_of_dvd _ hpow_dvd, hadd, Nat.mod_mod_of_dvd _ hpow_dvd]
          exact hex t ht (Nat.dvd_of_mod_eq_zero (hmodk.symm.trans (Nat.mod_eq_zero_of_dvd hdvd)))
        · have hij : j + t = (i - 1) % 2 ^ (k + 1) + (1 + t) := by omega
          have hmod1 : ((i - 1) % 2 ^ (k + 1) + (1 + t)) % 2 ^ (k + 1) =
              ((i - 1) + (1 + t)) % 2 ^ (k + 1) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hij, hmod1, show i - 1 + (1 + t) = i + t by omega]
      exact ⟨⟨j, hj1, by omega, hj_eq⟩, fun _ ↦ ⟨j, hj1, by omega, hj_eq⟩⟩

/-- For every `n ≥ 1`, every length-`n` factor of `paperfoldingSeq f` appears starting at some
`1 ≤ j ≤ 6 * pfPhi n`. -/
theorem exists_le_six_mul_pfPhi_paperfoldingFactor_eq {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 * pfPhi n ∧
      paperfoldingFactor f j n = paperfoldingFactor f i n :=
  (exists_le_pfPhi_paperfoldingFactor_eq_aux hf hn hi).1

/-- Universal upper bound: $S_f(n) \le 6 \cdot \phi(n)$ for all $n \ge 1$ and all folding
sequences $f$. -/
theorem pfStartApp_le_six_mul_pfPhi {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 1 ≤ n) : pfStartApp f n ≤ 6 * pfPhi n :=
  pfStartApp_le f fun _ hi ↦ exists_le_six_mul_pfPhi_paperfoldingFactor_eq hf hn hi

/-- Conditional `4 * pfPhi n` cover: if `n ≥ 1` and `f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2)`,
every length-`n` factor of `paperfoldingSeq f` appears starting at some `1 ≤ j ≤ 4 * pfPhi n`. -/
theorem exists_le_four_mul_pfPhi_paperfoldingFactor_eq {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i)
    (hne : f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 * pfPhi n ∧
      paperfoldingFactor f j n = paperfoldingFactor f i n :=
  (exists_le_pfPhi_paperfoldingFactor_eq_aux hf hn hi).2 hne

/-- Conditional `4 * pfPhi n` upper bound: if `n ≥ 1` and `f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n
+ 2)`, then $S_f(n) \le 4 \cdot \phi(n)$. -/
theorem pfStartApp_le_four_mul_pfPhi_of_ne {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 1 ≤ n) (hne : f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2)) :
    pfStartApp f n ≤ 4 * pfPhi n :=
  pfStartApp_le f fun _ hi ↦ exists_le_four_mul_pfPhi_paperfoldingFactor_eq hf hn hi hne

end UpperBounds

/-! ### 2. Prefix Uniqueness of `P_f[6 * pfPhi n : 6 * pfPhi n + n - 1]` (Lemma `\ref{pfapp}`) -/

section LemmaPfapp

/-- Key prefix-uniqueness step: when `n ≥ 7`, if `1 ≤ i < 6 * pfPhi n` and
`P_f[i : i + n - 1] = P_f[6 * pfPhi n : 6 * pfPhi n + n - 1]`, then `i = 4 * pfPhi n`. -/
theorem eq_four_mul_pfPhi_of_paperfoldingFactor_eq {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    {n i : ℕ} (hn : 7 ≤ n) (hi1 : 1 ≤ i) (hi6 : i < 6 * pfPhi n)
    (heq : paperfoldingFactor f i n = paperfoldingFactor f (6 * pfPhi n) n) :
    i = 4 * pfPhi n := by
  set k := Nat.clog 2 n
  have hk3 : 3 ≤ k := three_le_clog_two_of_seven_le hn
  have hphi : pfPhi n = 2 ^ k := pfPhi_def n
  rw [hphi] at hi6 heq ⊢
  have hpred_lt : 2 ^ (k - 1) < n :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
  have hget : ∀ j : ℕ, j < n → paperfoldingSeq f (i + j) = paperfoldingSeq f (6 * 2 ^ k + j) := by
    intro j hj
    have h1 := congrArg (·[j]?) heq
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem (by simp [hj]),
      getElem_paperfoldingFactor, getElem_paperfoldingFactor] at h1
    exact Option.some.inj h1
  obtain ⟨hi_eq, hm_odd⟩ := eq_two_pow_mul_ordCompl hi1
  set s := i.factorization 2
  set m := ordCompl[2] i
  by_cases hs0 : s = 0
  · exfalso
    have hi_odd : Odd i := by
      have hi_m : i = m := by simpa [hs0] using hi_eq
      exact hi_m ▸ hm_odd
    obtain ⟨t, rfl⟩ := hi_odd
    have h2 := hget 2 (by omega)
    have h6 := hget 6 (by omega)
    have hLHS : paperfoldingSeq f (2 * t + 1 + 2) = paperfoldingSeq f (2 * t + 1 + 6) := by
      rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring,
        show 2 * t + 1 + 6 = 2 * (t + 3) + 1 by ring,
        paperfoldingSeq_two_mul_add_one, paperfoldingSeq_two_mul_add_one]
      have hmod : (t + 1) % 2 = (t + 3) % 2 := by omega
      simp [hmod]
    have hpow3 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      rw [show k = 2 + (k - 2) by omega, pow_add]
      norm_num
    have hRHS2 : paperfoldingSeq f (6 * 2 ^ k + 2) = f 1 := by
      have hfac : 6 * 2 ^ k + 2 = 2 ^ 1 * (3 * 2 ^ k + 1) := by ring
      have hodd : Odd (3 * 2 ^ k + 1) := by
        rw [hpow3]
        exact ⟨6 * 2 ^ (k - 2), by ring⟩
      have hmod : (3 * 2 ^ k + 1) % 4 = 1 := by
        rw [hpow3]
        omega
      rw [hfac, paperfoldingSeq_two_pow_mul_mod_one f 1 hodd hmod]
    have hRHS6 : paperfoldingSeq f (6 * 2 ^ k + 6) = -f 1 := by
      have hfac : 6 * 2 ^ k + 6 = 2 ^ 1 * (3 * 2 ^ k + 3) := by ring
      have hodd : Odd (3 * 2 ^ k + 3) := by
        rw [hpow3]
        exact ⟨6 * 2 ^ (k - 2) + 1, by ring⟩
      have hmod : (3 * 2 ^ k + 3) % 4 = 3 := by
        rw [hpow3]
        omega
      rw [hfac, paperfoldingSeq_two_pow_mul_mod_three f 1 hodd hmod]
    rw [h2, h6, hRHS2, hRHS6] at hLHS
    rcases hf 1 with hf1 | hf1 <;> omega
  · by_cases hsk : s < k
    · exfalso
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hj_lt : 2 ^ (s - 1) < n := by
        have hpow_le : 2 ^ (s - 1) ≤ 2 ^ (k - 2) := pow_le_pow_right₀ one_le_two (by omega)
        have hpow_lt2 : 2 ^ (k - 2) < 2 ^ (k - 1) :=
          pow_lt_pow_right₀ one_lt_two (by omega)
        omega
      have hj_eq := hget (2 ^ (s - 1)) hj_lt
      have hLHS : paperfoldingSeq f (i + 2 ^ (s - 1)) = -f (s - 1) := by
        have h2s : 2 ^ s = 2 ^ (s - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hs1]
        have hfac : i + 2 ^ (s - 1) = 2 ^ (s - 1) * (2 * m + 1) := by
          conv_lhs => rw [hi_eq, h2s]
          ring
        have hodd : Odd (2 * m + 1) := odd_two_mul_add_one m
        have hmod : (2 * m + 1) % 4 = 3 := by
          obtain ⟨t, ht⟩ := hm_odd
          omega
        rw [hfac, paperfoldingSeq_two_pow_mul_mod_three f (s - 1) hodd hmod]
      have hRHS : paperfoldingSeq f (6 * 2 ^ k + 2 ^ (s - 1)) = f (s - 1) := by
        have hpowk : 2 ^ k = 2 ^ (s - 1) * 2 ^ (k - (s - 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have hfour : 4 ∣ 2 ^ (k - (s - 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide]
          exact Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨u, hu⟩ := hfour
        have hfac : 6 * 2 ^ k + 2 ^ (s - 1) = 2 ^ (s - 1) * (6 * (4 * u) + 1) := by
          conv_lhs => rw [hpowk, hu]
          ring
        have hodd : Odd (6 * (4 * u) + 1) := ⟨12 * u, by ring⟩
        have hmod : (6 * (4 * u) + 1) % 4 = 1 := by omega
        rw [hfac, paperfoldingSeq_two_pow_mul_mod_one f (s - 1) hodd hmod]
      rw [hLHS, hRHS] at hj_eq
      rcases hf (s - 1) with hf_eq | hf_eq <;> omega
    · have hks : k ≤ s := Nat.le_of_not_lt hsk
      have hdvd : 2 ^ k ∣ i := hi_eq ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hks) m
      obtain ⟨q, hq_eq⟩ := hdvd
      have hi_q : i = q * 2 ^ k := by rw [hq_eq, mul_comm]
      have hq1 : 1 ≤ q := by
        by_contra! h0
        have : q = 0 := by omega
        subst this
        omega
      have hq5 : q ≤ 5 := by
        by_contra! h6
        have : 6 * 2 ^ k ≤ q * 2 ^ k := Nat.mul_le_mul_right _ h6
        omega
      rcases Nat.mod_two_eq_zero_or_one q with hq_even | hq_odd
      · have hq24 : q = 2 ∨ q = 4 := by omega
        rcases hq24 with rfl | rfl
        · exfalso
          have h0 := hget 0 (by omega)
          rw [add_zero, add_zero, hi_q] at h0
          have h2k : 2 * 2 ^ k = 2 ^ (k + 1) * 1 := by rw [pow_succ']; ring
          rw [h2k, paperfoldingSeq_two_pow_mul_mod_one f (k + 1) odd_one (by decide),
            paperfoldingSeq_six_mul_pow] at h0
          rcases hf (k + 1) with hf1 | hf1 <;> omega
        · exact hi_q
      · exfalso
        have hodd_q : Odd q := Nat.odd_iff.2 hq_odd
        have hj_eq := hget (2 ^ (k - 1)) hpred_lt
        have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hLHS : paperfoldingSeq f (i + 2 ^ (k - 1)) = -f (k - 1) := by
          have hfac : i + 2 ^ (k - 1) = 2 ^ (k - 1) * (2 * q + 1) := by
            conv_lhs => rw [hi_q, h2k]
            ring
          have hodd : Odd (2 * q + 1) := odd_two_mul_add_one q
          have hmod : (2 * q + 1) % 4 = 3 := by
            obtain ⟨t, ht⟩ := hodd_q
            omega
          rw [hfac, paperfoldingSeq_two_pow_mul_mod_three f (k - 1) hodd hmod]
        have hRHS : paperfoldingSeq f (6 * 2 ^ k + 2 ^ (k - 1)) = f (k - 1) := by
          have hfac : 6 * 2 ^ k + 2 ^ (k - 1) = 2 ^ (k - 1) * 13 := by
            conv_lhs => rw [h2k]
            ring
          rw [hfac, paperfoldingSeq_two_pow_mul_mod_one f (k - 1) (by decide) (by decide)]
        rw [hLHS, hRHS] at hj_eq
        rcases hf (k - 1) with hf_eq | hf_eq <;> omega

/-- First-appearance dichotomy and prefix uniqueness: when `n ≥ 7`,
`P_f[6\phi(n) : 6\phi(n) + n - 1]` first appears starting at `4\phi(n)` (if `f_{k+1} ≠ f_{k+2}`)
or `6\phi(n)` (if `f_{k+1} = f_{k+2}`), and appears at no other starting index `i < 6\phi(n)` inside
`P_f[1 : 6\phi(n) + n - 1]`. -/
theorem paperfoldingFactor_six_mul_pfPhi_first_occ {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ} (hn : 7 ≤ n) :
    InfiniteWord.firstOccurrence (paperfoldingWord f)
        (paperfoldingFactor f (6 * pfPhi n) n) + 1 =
      if f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2) then 4 * pfPhi n else 6 * pfPhi n := by
  have hk_pos : 1 ≤ 6 * pfPhi n := by have := pfPhi_pos n; omega
  have hmem : paperfoldingFactor f (6 * pfPhi n) n ∈
      InfiniteWord.oneSidedWordFactors (paperfoldingWord f) := by
    rw [paperfoldingFactor_eq_infSlice f hk_pos n]
    exact ⟨6 * pfPhi n - 1, by simp⟩
  have hlen : (paperfoldingFactor f (6 * pfPhi n) n).length = n := length_paperfoldingFactor _ _ _
  split_ifs with hne
  · have h4_eq : paperfoldingFactor f (4 * pfPhi n) n = paperfoldingFactor f (6 * pfPhi n) n := by
      rw [pfPhi_def]
      exact (paperfoldingFactor_four_mul_eq_six_mul_iff hf (by omega)
        (Nat.le_pow_clog one_lt_two n)).2 hne
    have h4pos : 1 ≤ 4 * pfPhi n := by have := pfPhi_pos n; omega
    have hfirst : InfiniteWord.firstOccurrence (paperfoldingWord f)
        (paperfoldingFactor f (6 * pfPhi n) n) = 4 * pfPhi n - 1 := by
      rw [InfiniteWord.firstOccurrence_eq_iff hmem, hlen]
      refine ⟨?_, fun j hj hslice ↦ ?_⟩
      · rw [← paperfoldingFactor_eq_infSlice f h4pos n]
        exact h4_eq
      · have heq : paperfoldingFactor f (j + 1) n = paperfoldingFactor f (6 * pfPhi n) n := by
          rw [paperfoldingFactor_eq_infSlice f (Nat.succ_pos j) n, Nat.succ_sub_one]
          exact hslice
        have h4 := eq_four_mul_pfPhi_of_paperfoldingFactor_eq hf hn (Nat.succ_pos j)
          (by have := pfPhi_pos n; omega) heq
        omega
    omega
  · have h4_ne : paperfoldingFactor f (4 * pfPhi n) n ≠ paperfoldingFactor f (6 * pfPhi n) n := by
      rw [pfPhi_def, ne_eq, paperfoldingFactor_four_mul_eq_six_mul_iff hf (by omega)
        (Nat.le_pow_clog one_lt_two n)]
      exact hne
    have hfirst : InfiniteWord.firstOccurrence (paperfoldingWord f)
        (paperfoldingFactor f (6 * pfPhi n) n) = 6 * pfPhi n - 1 := by
      rw [InfiniteWord.firstOccurrence_eq_iff hmem, hlen]
      refine ⟨?_, fun j hj hslice ↦ ?_⟩
      · rw [← paperfoldingFactor_eq_infSlice f hk_pos n]
      · have heq : paperfoldingFactor f (j + 1) n = paperfoldingFactor f (6 * pfPhi n) n := by
          rw [paperfoldingFactor_eq_infSlice f (Nat.succ_pos j) n, Nat.succ_sub_one]
          exact hslice
        have h4 := eq_four_mul_pfPhi_of_paperfoldingFactor_eq hf hn (Nat.succ_pos j)
          (by omega) heq
        have h4' : j + 1 = 4 * pfPhi n := h4
        rw [h4'] at heq
        exact h4_ne heq
    omega

/-- Prefix-uniqueness criterion: for `n ≥ 7` and `1 ≤ i < 6 * pfPhi n` with `i ≠ 4 * pfPhi n`,
`P_f[i : i + n - 1] ≠ P_f[6 * pfPhi n : 6 * pfPhi n + n - 1]`. -/
theorem paperfoldingFactor_six_mul_pfPhi_unique_prefix {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n i : ℕ} (hn : 7 ≤ n) (hi1 : 1 ≤ i)
    (hi6 : i < 6 * pfPhi n) (hi4 : i ≠ 4 * pfPhi n) :
    paperfoldingFactor f i n ≠ paperfoldingFactor f (6 * pfPhi n) n :=
  fun heq ↦ hi4 (eq_four_mul_pfPhi_of_paperfoldingFactor_eq hf hn hi1 hi6 heq)

end LemmaPfapp

end Papers.arxiv_2210_14719
