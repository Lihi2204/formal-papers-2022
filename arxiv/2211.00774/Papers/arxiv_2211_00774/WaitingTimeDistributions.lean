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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-`k` Geometric and Negative Binomial Waiting-Time Distributions

This module formalizes Section 3 of Jungtaek Oh,
*"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`):

1. **Negative binomial distribution of order `k` (`prob_waitingTime_eq`, Theorem 3.2)**: exact
   probability mass function of $W_r^k$, the waiting time for the $r$-th nonoverlapping run of
   `B`'s of length $k$ in i.i.d. four-state trials, in terms of $(3k+1)$-nomial coefficients.
2. **Geometric distribution of order `k` (`prob_firstWaitingTime_eq`, Theorem 3.1)**: exact
   probability mass function of $W_1^k$, the waiting time for the first run of `B`'s of length $k$,
   obtained at $r = 1$ in terms of $(3k)$-nomial coefficients, together with a concrete four-state
   kernel witness (`witness_firstWaitingTime_eq`).
3. **Two-state Bernoulli specializations (`prob_firstWaitingTime_twoState_eq`,
   `prob_waitingTime_twoState_eq`, Remarks 2 and 3)**: reduction when $P_a = q$, $P_b = p$
   ($q + p = 1$), and $P_c = P_d = 0$ to Philippou and Muwafi (1982), Theorem 3.1, and
   Philippou (1984), Theorem 3.1(a).

## Main declarations

- `prob_waitingTime_eq`, `prob_firstWaitingTime_eq`, `witness_firstWaitingTime_eq`.
- `prob_firstWaitingTime_twoState_eq`, `prob_waitingTime_twoState_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2211_00774

/-! ### 1. Negative Binomial and Geometric Distributions of Order `k` (Section 3, Theorems
3.1–3.2) -/

/-- Exact probability mass function of $W_r^k$, the waiting time for the $r$-th nonoverlapping
run of `B`'s of length $k$ in i.i.d. four-state trials (`arXiv:2211.00774v2`, Section 3.2,
Theorem 3.2). -/
theorem prob_waitingTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (n : ℕ) :
    P.real {ω | waitingTime k r X ω = (n : ℕ∞)} =
      Pb ^ n *
        ∑ p ∈ tripleProfiles k n (fun x' y' z' ↦
          (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * r = n),
          (orderKMultinomial p.1 p.2.1 p.2.2 (r - 1) : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  have hev : {ω | waitingTime k r X ω = (n : ℕ∞)} =
      {ω | List.FinishesRthRunAtEnd .B k r (prefixWord X n ω)} := by
    ext ω
    exact waitingTime_eq_natCast_iff hr X n ω
  rw [hev, prob_prefixWord_pred_eq_sum hPa hPb.le hPc hPd hSum hMeas hIndep hIdent n
    (Q := List.FinishesRthRunAtEnd .B k r)]
  refine sum_orderKWaiting_fibers hPb hk hr n
    (fun x' y' z' ↦ (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * r = n)
    (List.FinishesRthRunAtEnd .B k r)
    (fun _ _ _ h ↦ h) ?_
  intro w hlen
  rw [List.finishesRthRunAtEnd_iff_exists_orderKTokens .B hk hr w]
  constructor
  · rintro ⟨tokens, hcnt, hw⟩
    obtain ⟨x', y', z', htok⟩ := exists_orderKProfile tokens
    rw [hcnt] at htok
    have hlen' : (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k * r = n := by
      have h1 := length_reconstructOrderK_of_mem_orderKTokensOfProfile htok ⟨0, hk⟩
      have h2 : w.length = (List.reconstructOrderK TrialState.B tokens ⟨0, hk⟩).length + k := by
        rw [hw, List.reconstructOrderK_append TrialState.B hk, List.length_append]
        simp
      have hkr : k * (r - 1) + k = k * r := by
        calc k * (r - 1) + k = k * ((r - 1) + 1) := by ring
          _ = k * r := by rw [Nat.sub_add_cancel hr]
      have h0 : (⟨0, hk⟩ : Fin k).1 = 0 := rfl
      rw [h0] at h1
      omega
    exact ⟨tokens, x', y', z', htok, hw, hlen'⟩
  · rintro ⟨tokens, x', y', z', htok, hw, _⟩
    exact ⟨tokens, count_none_of_mem_orderKTokensOfProfile htok, hw⟩

/-- Exact probability mass function of $W_1^k$, the waiting time for the first run of `B`'s of
length $k$ in i.i.d. four-state trials (`arXiv:2211.00774v2`, Section 3.1, Theorem 3.1). -/
theorem prob_firstWaitingTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 < Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    P.real {ω | firstWaitingTime k X ω = (n : ℕ∞)} =
      Pb ^ n *
        ∑ p ∈ tripleProfiles k n (fun x' y' z' ↦
          (∑ j : Fin k, (j.1 + 1) * (x' j + y' j + z' j)) + k = n),
          (orderKMultinomial p.1 p.2.1 p.2.2 0 : ℝ) *
            ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  simpa [firstWaitingTime_def] using
    prob_waitingTime_eq hPa hPb hPc hPd hSum hMeas hIndep hIdent hk Nat.one_pos n

/-- Concrete four-state kernel witness instantiating Theorem 3.1 (`prob_firstWaitingTime_eq`) on
`canonicalMeasure` at $(k, n) = (2, 3)$ with $(P_a, P_b, P_c, P_d) = (1/10, 1/5, 3/10, 2/5)$:
$P(W_1^2 = 3) = (1/10 + 3/10 + 2/5)(1/5)^2 = 4/125$. -/
theorem witness_firstWaitingTime_eq :
    (canonicalMeasure (Pa := 1 / 10) (Pb := 1 / 5) (Pc := 3 / 10) (Pd := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).real
        {ω | firstWaitingTime 2 canonicalTrial ω = (3 : ℕ∞)} = 4 / 125 := by
  have hmain := prob_firstWaitingTime_eq (Pa := 1 / 10) (Pb := 1 / 5) (Pc := 3 / 10) (Pd := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    measurable_canonicalTrial
    (iIndepFun_canonicalTrial (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (prob_canonicalTrial_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num : 0 < 2) 3
  simp only [Nat.cast_ofNat] at hmain
  rw [hmain]
  let e0 : Fin 2 → ℕ := fun j ↦ if j.1 = 0 then 1 else 0
  let z0 : Fin 2 → ℕ := fun _ ↦ 0
  have he0_0 : e0 0 = 1 := rfl
  have he0_1 : e0 1 = 0 := rfl
  have hz0_0 : z0 0 = 0 := rfl
  have hz0_1 : z0 1 = 0 := rfl
  have hforall2 : ∀ (P : Fin 2 → Prop), (∀ j : Fin 2, P j) ↔ P 0 ∧ P 1 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ⟨j, hj⟩ ↦ by
      match j, hj with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | _ + 2, h => omega⟩
  have hv0 : (0 : Fin 2).1 = 0 := rfl
  have hv1 : (1 : Fin 2).1 = 1 := rfl
  have hprof : tripleProfiles 2 3 (fun x' y' z' ↦
      (∑ j : Fin 2, (j.1 + 1) * (x' j + y' j + z' j)) + 2 = 3) =
      {(e0, z0, z0), (z0, e0, z0), (z0, z0, e0)} := by
    ext ⟨x', y', z'⟩
    simp only [mem_tripleProfiles, Fin.sum_univ_two, hv0, hv1,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, funext_iff, hforall2,
      he0_0, he0_1, hz0_0, hz0_1]
    omega
  have hm1 : orderKMultinomial e0 z0 z0 0 = 1 := by
    have h := orderKMultinomial_mul_prod_factorial e0 z0 z0 0
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, he0_0, he0_1, hz0_0, hz0_1,
      Nat.factorial_zero, Nat.factorial_one, Nat.add_zero, Nat.mul_one] at h
    exact h
  have hm2 : orderKMultinomial z0 e0 z0 0 = 1 := by
    have h := orderKMultinomial_mul_prod_factorial z0 e0 z0 0
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, he0_0, he0_1, hz0_0, hz0_1,
      Nat.factorial_zero, Nat.factorial_one, Nat.add_zero, Nat.zero_add, Nat.mul_one] at h
    exact h
  have hm3 : orderKMultinomial z0 z0 e0 0 = 1 := by
    have h := orderKMultinomial_mul_prod_factorial z0 z0 e0 0
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, he0_0, he0_1, hz0_0, hz0_1,
      Nat.factorial_zero, Nat.factorial_one, Nat.add_zero, Nat.zero_add, Nat.mul_one] at h
    exact h
  have hs_e0 : (∑ j : Fin 2, e0 j) = 1 := by
    simp [Fin.sum_univ_two, he0_0, he0_1]
  have hs_z0 : (∑ j : Fin 2, z0 j) = 0 := by
    simp [Fin.sum_univ_two, hz0_0, hz0_1]
  have hne1 : (e0, z0, z0) ∉ ({(z0, e0, z0), (z0, z0, e0)} :
      Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ) × (Fin 2 → ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ by have := congrFun h.1 0; simp [he0_0, hz0_0] at this,
      fun h ↦ by have := congrFun h.1 0; simp [he0_0, hz0_0] at this⟩
  have hne2 : (z0, e0, z0) ∉ ({(z0, z0, e0)} :
      Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ) × (Fin 2 → ℕ))) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    intro h
    have := congrFun h.2.1 0
    simp [he0_0, hz0_0] at this
  rw [hprof, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  simp only [hm1, hm2, hm3, hs_e0, hs_z0, ratioWeight_def]
  norm_num

/-! ### 2. Two-State Bernoulli Specializations (Remarks 2 and 3) -/

/-- Two-state Bernoulli specialization ($P_a = q$, $P_b = p$ with $q + p = 1$, $P_c = P_d = 0$)
of Theorem 3.1, recovering Philippou and Muwafi (1982), Theorem 3.1 (`arXiv:2211.00774v2`,
Section 3.1, Remark 2). -/
theorem prob_firstWaitingTime_twoState_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q p : ℝ}
    (hq : 0 ≤ q) (hp : 0 < p) (hpq : q + p = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb q p 0 0 s)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    P.real {ω | firstWaitingTime k X ω = (n : ℕ∞)} =
      p ^ n *
        ∑ x' ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
          (fun x' ↦ (∑ j : Fin k, (j.1 + 1) * x' j) + k = n),
          (orderKMultinomial x' 0 0 0 : ℝ) * (q / p) ^ (∑ j, x' j) := by
  have hSum : q + p + 0 + 0 = 1 := by linarith
  rw [prob_firstWaitingTime_eq hq hp le_rfl le_rfl hSum hMeas hIndep hIdent hk n,
    sum_tripleProfiles_twoState]
  congr 1

/-- Two-state Bernoulli specialization ($P_a = q$, $P_b = p$ with $q + p = 1$, $P_c = P_d = 0$)
of Theorem 3.2, recovering Philippou (1984), Theorem 3.1(a) (`arXiv:2211.00774v2`, Section 3.2,
Remark 3). -/
theorem prob_waitingTime_twoState_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q p : ℝ}
    (hq : 0 ≤ q) (hp : 0 < p) (hpq : q + p = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb q p 0 0 s)
    {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (n : ℕ) :
    P.real {ω | waitingTime k r X ω = (n : ℕ∞)} =
      p ^ n *
        ∑ x' ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
          (fun x' ↦ (∑ j : Fin k, (j.1 + 1) * x' j) + k * r = n),
          (orderKMultinomial x' 0 0 (r - 1) : ℝ) * (q / p) ^ (∑ j, x' j) := by
  have hSum : q + p + 0 + 0 = 1 := by linarith
  rw [prob_waitingTime_eq hq hp le_rfl le_rfl hSum hMeas hIndep hIdent hk hr n,
    sum_tripleProfiles_twoState]
  congr 1

end Papers.arxiv_2211_00774
