module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Distribution of runs and
   patterns in four state trials", arXiv:2211.00774v2, https://arxiv.org/abs/2211.00774, DOI:
   https://doi.org/10.5666/KMJ.2024.64.2.287. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00774.MultinomialRunSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-`k` Binomial and Exact-Length Run Distributions in Four-State Trials

This module formalizes Section 2 of Jungtaek Oh,
*"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`):

1. **Binomial distribution of order `k` (`prob_nonoverlapRuns_eq`, Theorem 2.1)**: exact probability
   mass function of $N_n^k$, the number of nonoverlapping runs of `B`'s of order $k$ in $n$
   i.i.d. four-state trials, in terms of $(3k+1)$-nomial coefficients and probability ratios.
2. **Two-state Bernoulli specialization (`prob_nonoverlapRuns_twoState_eq`, Remark 1)**: collapse of
   Theorem 2.1 to $(k+1)$-nomial coefficients when $P_a = q$, $P_b = p$ ($p + q = 1$), and
   $P_c = P_d = 0$, recovering Philippou and Makri (1986), Theorem 2.1.
3. **Distribution of runs of exact length `k` (`prob_exactRuns_eq`, Theorem 2.2)**: exact
   probability mass function of $E_n^k$, the number of maximal runs of `B`'s of exact length $k$,
   incorporating the repaired block-length upper limit $t \le n$, trailing-run range
   $0 \le i \le n$, and ratio factor $(P_d / P_b)^{\sum z_t}$.

## Main declarations

- `prob_nonoverlapRuns_eq`, `prob_nonoverlapRuns_eq_zero_of_div_lt`,
  `prob_nonoverlapRuns_twoState_eq`.
- `prob_exactRuns_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2211_00774

/-! ### 1. Binomial Distribution of Order `k` (Section 2.1, Theorem 2.1 & Remark 1) -/

/-- Exact probability mass function of $N_n^k$, the number of nonoverlapping runs of `B`'s of
order $k$ in $n$ i.i.d. four-state trials (`arXiv:2211.00774v2`, Section 2.1, Theorem 2.1). -/
theorem prob_nonoverlapRuns_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    {k : ℕ} (hk : 0 < k) (n x : ℕ) :
    P.real {ω | nonoverlapRuns k n X ω = x} =
      Pb ^ n * ∑ i : Fin k,
        ∑ p ∈ tripleProfiles k n (fun x' y' z' ↦
          (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * x + i.1 = n),
          (orderKMultinomial p.1 p.2.1 p.2.2 x : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | nonoverlapRuns k n X ω = x} =
      {ω | List.nonoverlapRunCount .B k (prefixWord X n ω) = x} := rfl
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := fun w ↦ List.nonoverlapRunCount .B k w = x)]
  refine sum_orderKToken_fibers hPb hk n x
    (fun i x' y' z' ↦ (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * x + i.1 = n)
    (fun w ↦ List.nonoverlapRunCount .B k w = x)
    (fun _ _ _ _ h ↦ h) ?_
  intro tokens i hlen
  constructor
  · intro hcnt
    rw [List.nonoverlapRunCount_reconstructOrderK] at hcnt
    obtain ⟨x', y', z', htok⟩ := exists_orderKProfile tokens
    rw [hcnt] at htok
    have hlen' := length_reconstructOrderK_of_mem_orderKTokensOfProfile htok i
    exact ⟨x', y', z', htok, hlen'.symm.trans hlen⟩
  · rintro ⟨x', y', z', htok, _⟩
    rw [List.nonoverlapRunCount_reconstructOrderK,
      count_none_of_mem_orderKTokensOfProfile htok]

/-- For $x > \lfloor n / k \rfloor$, $N_n^k = x$ has probability zero. -/
theorem prob_nonoverlapRuns_eq_zero_of_div_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    {k : ℕ} (hk : 0 < k) {n x : ℕ} (hx : n / k < x) :
    P.real {ω | nonoverlapRuns k n X ω = x} = 0 := by
  rw [prob_nonoverlapRuns_eq hPa hPb hPc hPd hSum hMeas hIndep hIdent hk n x]
  have hemp : ∀ i : Fin k,
      tripleProfiles k n (fun x' y' z' ↦
        (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * x + i.1 = n) = ∅ := by
    intro i
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x', y', z'⟩ hp
    have hlen : (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * x + i.1 = n :=
      (Finset.mem_filter.mp hp).2
    have hkx : n < k * x := by
      have h1 : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk
      have h2 : k * (n / k + 1) ≤ k * x := Nat.mul_le_mul_left k hx
      omega
    omega
  simp [hemp]

/-- Two-state Bernoulli specialization ($P_a = q$, $P_b = p$ with $q + p = 1$, $P_c = P_d = 0$)
of Theorem 2.1, recovering Philippou and Makri (1986), Theorem 2.1 (`arXiv:2211.00774v2`,
Section 2.1, Remark 1). -/
theorem prob_nonoverlapRuns_twoState_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q p : ℝ}
    (hq : 0 ≤ q) (hp : 0 < p) (hpq : q + p = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb q p 0 0 s)
    {k : ℕ} (hk : 0 < k) (n x : ℕ) :
    P.real {ω | nonoverlapRuns k n X ω = x} =
      p ^ n * ∑ i : Fin k,
        ∑ x' ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
          (fun x' ↦ (∑ j : Fin k, (j.1 + 1) * x' j) + k * x + i.1 = n),
          (orderKMultinomial x' 0 0 x : ℝ) * (q / p) ^ (∑ j, x' j) := by
  have hSum : q + p + 0 + 0 = 1 := by linarith
  rw [prob_nonoverlapRuns_eq hq hp le_rfl le_rfl hSum hMeas hIndep hIdent hk n x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_tripleProfiles_twoState]
  congr 1

/-! ### 2. Distribution of Runs of Exact Length `k` (Section 2.2, Theorem 2.2) -/

/-- Exact probability mass function of $E_n^k$, the number of maximal runs of `B`'s of exact
length $k$ in $n$ i.i.d. four-state trials (`arXiv:2211.00774v2`, Section 2.2, Theorem 2.2;
repaired with block-length bound $t \le n$, trailing-run range $0 \le i \le n$, and ratio factor
$(P_d / P_b)^{\sum z_t}$). -/
theorem prob_exactRuns_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    {k : ℕ} (hk : 0 < k) (n x : ℕ) :
    P.real {ω | exactRuns k n X ω = x} =
      Pb ^ n * ∑ i ∈ Finset.Icc 0 n,
        ∑ p ∈ tripleProfiles n n (fun x' y' z' ↦
          (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
            (if hkn : k < n then x' ⟨k, hkn⟩ + y' ⟨k, hkn⟩ + z' ⟨k, hkn⟩ else 0) +
              (if i = k then 1 else 0) = x),
          (tripleMultinomial p.1 p.2.1 p.2.2 : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | exactRuns k n X ω = x} =
      {ω | List.exactRunCount .B k (prefixWord X n ω) = x} := rfl
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := fun w ↦ List.exactRunCount .B k w = x)]
  refine sum_sepToken_fibers hPb n n (Finset.Icc 0 n)
    (fun i x' y' z' ↦
      (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n ∧
        (if hkn : k < n then x' ⟨k, hkn⟩ + y' ⟨k, hkn⟩ + z' ⟨k, hkn⟩ else 0) +
          (if i = k then 1 else 0) = x)
    (fun w ↦ List.exactRunCount .B k w = x)
    (fun _ _ _ _ _ h ↦ h.1) ?_
  intro tokens i hlen
  rw [List.length_reconstructFromTokens] at hlen
  constructor
  · intro hcnt
    have hi_mem : i ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le i, by omega⟩
    have hlt : ∀ p ∈ tokens, p.1 < n := by
      intro p hp
      have hle : p.1 + 1 ≤ (tokens.map fun q ↦ q.1 + 1).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact Nat.lt_of_succ_le (hle.trans (Nat.le.intro hlen))
    obtain ⟨x', y', z', htok⟩ := exists_sepProfile_of_lt tokens hlt
    have hlen' : (∑ j : Fin n, (j.1 + 1) * (x' j + y' j + z' j)) + i = n := by
      have hl := length_reconstructFromTokens_of_mem_sepTokensOfProfile htok i
      rw [List.length_reconstructFromTokens] at hl
      omega
    rw [List.exactRunCount_reconstructFromTokens hk,
      count_fst_of_mem_sepTokensOfProfile htok k] at hcnt
    exact ⟨hi_mem, x', y', z', htok, hlen', hcnt⟩
  · rintro ⟨_, x', y', z', htok, _, hcnt⟩
    rw [List.exactRunCount_reconstructFromTokens hk,
      count_fst_of_mem_sepTokensOfProfile htok k]
    exact hcnt

end Papers.arxiv_2211_00774
