module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v2), https://arxiv.org/abs/2209.13423v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.MultiScalePartition
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Unknown-Contention Lower Bound (Section 3, Lemma 3.4, and Theorem 1.2)

This module completes the probabilistic lower bound for deterministic non-adaptive contention
resolution with unknown contention size from Section 3 of De Marco, Kowalski,
and Stachowiak (`arXiv:2209.13423v2`), under standard Lean axioms:

1. **Uniform product wake-up jamming** (`DetCR.tex`, lines 1842–1862): exact identity between
   uniform product wake-up draws on `uniformWakeupSpace` and `probAtMostOne`
   (`uniformWakeupSpace_filter_card_div_eq_probAtMostOne`), sub-inverse-quadratic exponential tail
   decay (`two_add_eta_log_mul_exp_lt_inv_sq`), and the union-bound existence of wake-up draws
   jamming all rounds in any sub-window of `[m + 1, ⌊c * k^2 / log k⌋₊]`
   (`exists_uniform_wakeup_jamming`).
2. **Lemma 3.4 (`\label{lem:lb-final}`, `exists_wakeUpPattern_no_success_up_to`)**: combining
   deterministic initial pair-jamming (`exists_initial_pair_jamming`) with multi-scale uniform
   wake-up jamming (`exists_uniform_wakeup_jamming`) produces a wake-up pattern of `k` stations
   (with earliest activation at round `1`) on which no successful transmission occurs in rounds
   `[1, ⌊c * k^2 / log k⌋₊]` for `c = (1 - 2 * ε) / (4 + 2 * ε)` in both the `no-ack` and `ack`
   models.
3. **Theorem 1.2**: no deterministic non-adaptive schedule or algorithm
   family achieves maximum latency `⌊(1 / (4 + δ)) * k^2 / log k⌋₊` (or `⌊c * k^2 / log k⌋₊` for
   any `c < 1 / 4`, or any latency eventually bounded by `(1 / (4 + δ)) * k^2 / log k`) across all
   sufficiently large contention sizes `k ≤ N`, even with acknowledgments
   (`no_schedule_resolves_ack_within_one_div_four_add_delta`,
   `no_algorithm_family_latency_lt_quarter_sq_div_log`,
   `no_algorithm_family_latency_eventually_le_one_div_four_add_delta`).
4. **Channel utilization upper bound** (`DetCR.tex`, lines 826–827): no schedule sustains channel
   utilization at least `(4 + δ) * log k / k` across all sufficiently large `k ≤ N`
   (`not_channelUtilization_ge_four_add_delta_log_div_k`).

## Main declarations

* `Papers.arxiv_2209_13423.uniformWakeupSpace`,
  `Papers.arxiv_2209_13423.card_uniformWakeupSpace`,
  `Papers.arxiv_2209_13423.uniformWakeupSpace_filter_card_div_eq_probAtMostOne`,
  `Papers.arxiv_2209_13423.two_add_eta_log_mul_exp_lt_inv_sq`,
  `Papers.arxiv_2209_13423.exists_uniform_wakeup_jamming`: uniform product wake-up space,
  reduction to `probAtMostOne`, and multi-scale union-bound jamming witness.
* `Papers.arxiv_2209_13423.exists_wakeUpPattern_no_success_up_to`: Lemma 3.4.
* `Papers.arxiv_2209_13423.no_schedule_resolves_ack_within_one_div_four_add_delta`,
  `Papers.arxiv_2209_13423.no_algorithm_family_latency_lt_quarter_sq_div_log`,
  `Papers.arxiv_2209_13423.no_algorithm_family_latency_eventually_le_one_div_four_add_delta`:
  Theorem 1.2.
* `Papers.arxiv_2209_13423.not_channelUtilization_ge_four_add_delta_log_div_k`: channel
  utilization `O(log k / k)` upper bound corollary.

## Source correspondence

* Uniform wake-up union bound (`DetCR.tex`, lines 1842–1862): `uniformWakeupSpace`,
  `uniformWakeupSpace_filter_card_div_eq_probAtMostOne`, `two_add_eta_log_mul_exp_lt_inv_sq`,
  `exists_uniform_wakeup_jamming`.
* `\label{lem:lb-final}` (Lemma 3.4, `DetCR.tex`, lines 1685–1865):
  `exists_wakeUpPattern_no_success_up_to`.
* `\label{lb:unknown_k}` (Theorem 1.2, `DetCR.tex`, lines 697–707 and 1515–1530):
  `no_schedule_resolves_ack_within_one_div_four_add_delta`,
  `no_algorithm_family_latency_lt_quarter_sq_div_log`,
  `no_algorithm_family_latency_eventually_le_one_div_four_add_delta`.
* Channel utilization upper bound (`DetCR.tex`, lines 826–827):
  `not_channelUtilization_ge_four_add_delta_log_div_k`.

## Formalization Notes

* Lemma 3.4 is proved for the exact constant `c = (1 - 2 * ε) / (4 + 2 * ε)` via the repaired
  internal step parameter `η = ε / 6` and effective pool `k_eff = k * (1 - ε / 2)` established in
  `MultiScalePartition.lean`, correcting the same-`ε` constant check on line 1862 of `DetCR.tex`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Uniform product wake-up space and multi-round jamming -/

private lemma one_lt_log_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < Real.log x := by
  have h := Real.log_lt_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at h

private lemma log_le_mul_add {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ α * x - 1 - Real.log α := by
  have hprod : Real.log (α * x) ≤ α * x - 1 := Real.log_le_sub_one_of_pos (mul_pos hα hx)
  rw [Real.log_mul hα.ne' hx.ne'] at hprod
  linarith

/-- Finite product space of wake-up draws `ω : Fin N → ℕ` choosing `ω u` uniformly in
`Finset.Icc 1 (W_max u)` for `u ∈ U_rand` and fixing `ω u = 1` outside `U_rand`. -/
def uniformWakeupSpace {N : ℕ} (U_rand : Finset (Fin N)) (W_max : Fin N → ℕ) :
    Finset (Fin N → ℕ) :=
  Fintype.piFinset fun u : Fin N ↦ if u ∈ U_rand then Finset.Icc 1 (W_max u) else {1}

theorem uniformWakeupSpace_def {N : ℕ} (U_rand : Finset (Fin N)) (W_max : Fin N → ℕ) :
    uniformWakeupSpace U_rand W_max =
      Fintype.piFinset fun u : Fin N ↦ if u ∈ U_rand then Finset.Icc 1 (W_max u) else {1} := by rfl

/-- Cardinality of `uniformWakeupSpace` equals `∏ u ∈ U_rand, W_max u`. -/
theorem card_uniformWakeupSpace {N : ℕ} (U_rand : Finset (Fin N)) (W_max : Fin N → ℕ) :
    (uniformWakeupSpace U_rand W_max).card = ∏ u ∈ U_rand, W_max u := by
  rw [uniformWakeupSpace_def, Fintype.card_piFinset]
  have hterm : ∀ u : Fin N,
      (if u ∈ U_rand then Finset.Icc 1 (W_max u) else ({1} : Finset ℕ)).card =
        if u ∈ U_rand then W_max u else 1 := by
    intro u
    by_cases hu : u ∈ U_rand <;> simp [hu]
  simp only [hterm, Finset.prod_ite_mem, Finset.univ_inter]

private lemma probAtMostOne_congr {ι : Type*} [DecidableEq ι] (I : Finset ι) {p q : ι → ℝ}
    (h : ∀ i ∈ I, p i = q i) : probAtMostOne I p = probAtMostOne I q := by
  rw [probAtMostOne_def, probAtMostOne_def]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by rw [h j hj]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [h j hj]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [h i (Finset.mem_of_mem_erase hi)]

/-- Under uniform draws from `uniformWakeupSpace U_rand W_max` (with `1 ≤ W_max u` on `U_rand`),
the fraction of draws in which at most one station of `U_rand` transmits at round `t'` equals
`probAtMostOne U_rand (fun u ↦ uniformWakeupTxProb S u (W_max u) t')`. -/
theorem uniformWakeupSpace_filter_card_div_eq_probAtMostOne {N : ℕ} (S : Schedule N)
    (U_rand : Finset (Fin N)) (W_max : Fin N → ℕ) (t' : ℕ)
    (hW : ∀ u ∈ U_rand, 1 ≤ W_max u) :
    (((uniformWakeupSpace U_rand W_max).filter fun ω ↦
        (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true).card ≤ 1).card : ℝ) /
      ((uniformWakeupSpace U_rand W_max).card : ℝ) =
      probAtMostOne U_rand (fun u ↦ uniformWakeupTxProb S u (W_max u) t') := by
  let A : Fin N → Finset ℕ := fun u ↦ if u ∈ U_rand then Finset.Icc 1 (W_max u) else {1}
  let p : Fin N → ℝ := fun u ↦
    if u ∈ U_rand then uniformWakeupTxProb S u (W_max u) t' else 0
  let txBit : Fin N → ℕ → Bool := fun u τ ↦
    if u ∈ U_rand then decide (τ ≤ t' ∧ S u (t' - τ + 1) = true) else false
  have hΩ_card : ((uniformWakeupSpace U_rand W_max).card : ℝ) =
      ∏ u : Fin N, ((A u).card : ℝ) := by
    rw [uniformWakeupSpace_def, Fintype.card_piFinset, Nat.cast_prod]
  have hfiber_sum : ∀ (u : Fin N) (b : Bool),
      (∑ τ ∈ A u, if txBit u τ = b then (1 : ℝ) else 0) / ((A u).card : ℝ) =
        if b then p u else 1 - p u := by
    intro u b
    by_cases hu : u ∈ U_rand
    · have hAu : A u = Finset.Icc 1 (W_max u) := ite_eq_left_iff.mpr fun h ↦ (h hu).elim
      have hIcc_card : ((Finset.Icc 1 (W_max u)).card : ℝ) = (W_max u : ℝ) := by
        rw [Nat.card_Icc]
        have := hW u hu
        exact_mod_cast (show W_max u + 1 - 1 = W_max u by omega)
      have hpu : p u = uniformWakeupTxProb S u (W_max u) t' :=
        ite_eq_left_iff.mpr fun h ↦ (h hu).elim
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hpu, uniformWakeupTxProb_def, hAu, hIcc_card]
        have hW_ne : (W_max u : ℝ) ≠ 0 := by
          have := hW u hu; exact_mod_cast (show W_max u ≠ 0 by omega)
        have hpart :
            (∑ τ ∈ Finset.Icc 1 (W_max u),
                if txBit u τ = false then (1 : ℝ) else 0) +
              (((Finset.Icc 1 (W_max u)).filter fun τ ↦
                τ ≤ t' ∧ S u (t' - τ + 1) = true).card : ℝ) =
              (W_max u : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
          have hsum_one :
              (∑ x ∈ Finset.Icc 1 (W_max u),
                ((if txBit u x = false then (1 : ℝ) else 0) +
                  ((if x ≤ t' ∧ S u (t' - x + 1) = true then 1 else 0 : ℕ) : ℝ))) =
                ∑ _x ∈ Finset.Icc 1 (W_max u), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp [txBit]
            simp only [hu, ↓reduceIte]
            by_cases hx : x ≤ t' ∧ S u (t' - x + 1) = true <;> simp [hx]
          rw [hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one, hIcc_card]
        field_simp
        linarith
      · simp only [↓reduceIte, hpu, uniformWakeupTxProb_def, hAu, hIcc_card]
        congr 1
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [txBit]
        simp only [hu, ↓reduceIte]
        by_cases hx : x ≤ t' ∧ S u (t' - x + 1) = true <;> simp [hx]
    · have hAu : A u = {1} := ite_eq_right_iff.mpr fun h ↦ (hu h).elim
      have hpu : p u = 0 := ite_eq_right_iff.mpr fun h ↦ (hu h).elim
      cases b <;> simp [hAu, hpu, txBit, hu]
  have hpi_weight : ∀ σ : Fin N → Bool,
      (∑ ω ∈ uniformWakeupSpace U_rand W_max,
          if (fun u ↦ txBit u (ω u)) = σ then (1 : ℝ) else 0) /
        ((uniformWakeupSpace U_rand W_max).card : ℝ) =
        prodBernoulliWeight p σ := by
    intro σ
    have hprod_ind : ∀ ω : Fin N → ℕ,
        (if (fun u ↦ txBit u (ω u)) = σ then (1 : ℝ) else 0) =
          ∏ u : Fin N, if txBit u (ω u) = σ u then (1 : ℝ) else 0 := by
      intro ω
      by_cases h : (fun u ↦ txBit u (ω u)) = σ
      · subst h; simp
      · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
        have hex : ∃ u : Fin N, txBit u (ω u) ≠ σ u := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨u, hu⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ u)
          (ite_eq_right_iff.mpr fun h' ↦ (hu h').elim)
    have hsum_pi :
        (∑ ω ∈ uniformWakeupSpace U_rand W_max,
            ∏ u : Fin N, if txBit u (ω u) = σ u then (1 : ℝ) else 0) =
          ∏ u : Fin N, ∑ τ ∈ A u, if txBit u τ = σ u then (1 : ℝ) else 0 := by
      rw [uniformWakeupSpace_def]
      exact (Finset.prod_univ_sum A fun u τ ↦ if txBit u τ = σ u then (1 : ℝ) else 0).symm
    rw [Finset.sum_congr rfl fun ω _ ↦ hprod_ind ω, hsum_pi, hΩ_card, ← Finset.prod_div_distrib,
      prodBernoulliWeight_def]
    exact Finset.prod_congr rfl fun u _ ↦ hfiber_sum u (σ u)
  let E_bool : (Fin N → Bool) → Prop := fun σ ↦
    (U_rand.filter fun u ↦ σ u = true).card ≤ 1
  have hfilter_eq : ∀ ω : Fin N → ℕ,
      (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true) =
        U_rand.filter fun u ↦ txBit u (ω u) = true := by
    intro ω
    ext u
    simp only [Finset.mem_filter]
    refine and_congr_right fun hu ↦ ?_
    simp [txBit, hu]
  have hnum_decomp :
      (((uniformWakeupSpace U_rand W_max).filter fun ω ↦
          (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true).card ≤ 1).card : ℝ) =
        ∑ σ : Fin N → Bool,
          if E_bool σ then
            ∑ ω ∈ uniformWakeupSpace U_rand W_max,
              if (fun u ↦ txBit u (ω u)) = σ then (1 : ℝ) else 0
          else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hpoint : ∀ ω : Fin N → ℕ,
        ((if (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true).card ≤ 1
            then 1 else 0 : ℕ) : ℝ) =
          ∑ σ : Fin N → Bool,
            if E_bool σ then
              (if (fun u ↦ txBit u (ω u)) = σ then (1 : ℝ) else 0)
            else 0 := by
      intro ω
      rw [hfilter_eq ω, Finset.sum_eq_single (fun u ↦ txBit u (ω u))]
      · dsimp [E_bool]
        by_cases hE : (U_rand.filter fun u ↦ txBit u (ω u) = true).card ≤ 1 <;> simp [hE]
      · intro σ _ hne
        have hfalse : (fun u ↦ txBit u (ω u)) ≠ σ := hne.symm
        simp [hfalse]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [Finset.sum_congr rfl fun ω _ ↦ hpoint ω, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hE : E_bool σ <;> simp [hE]
  calc
    (((uniformWakeupSpace U_rand W_max).filter fun ω ↦
        (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true).card ≤ 1).card : ℝ) /
      ((uniformWakeupSpace U_rand W_max).card : ℝ)
        = ∑ σ : Fin N → Bool,
            (if E_bool σ then
              (∑ ω ∈ uniformWakeupSpace U_rand W_max,
                if (fun u ↦ txBit u (ω u)) = σ then (1 : ℝ) else 0) /
              ((uniformWakeupSpace U_rand W_max).card : ℝ)
            else 0) := by
      rw [hnum_decomp, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hE : E_bool σ <;> simp [hE, div_eq_mul_inv]
    _ = ∑ σ : Fin N → Bool, if E_bool σ then prodBernoulliWeight p σ else 0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hE : E_bool σ
      · simp only [hE, ↓reduceIte]; exact hpi_weight σ
      · simp only [hE, ↓reduceIte]
    _ = prodProb p E_bool := (prodProb_def p E_bool).symm
    _ = probAtMostOne U_rand p := prodProb_card_filter_le_one_eq_probAtMostOne U_rand p
    _ = probAtMostOne U_rand (fun u ↦ uniformWakeupTxProb S u (W_max u) t') :=
      probAtMostOne_congr U_rand fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ (h hu).elim

/-- Sub-inverse-quadratic exponential tail bound: for `0 < η`, `2 ≤ k`, and
`exp (4 * exp 1 * (3 + η) / η^2 + 1) ≤ k`, we have
`((2 + η) * log k + 1) * exp (1 - (2 + η) * log k) < 1 / k^2`. -/
theorem two_add_eta_log_mul_exp_lt_inv_sq {η : ℝ} {k : ℕ} (hη0 : 0 < η) (hk2 : 2 ≤ k)
    (hk_exp : Real.exp (4 * Real.exp 1 * (3 + η) / η ^ 2 + 1) ≤ (k : ℝ)) :
    ((2 + η) * Real.log (k : ℝ) + 1) * Real.exp (1 - (2 + η) * Real.log (k : ℝ)) <
      1 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_ge : 4 * Real.exp 1 * (3 + η) / η ^ 2 + 1 ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hk_exp
    rwa [Real.log_exp] at h
  have hterm_nn : 0 ≤ 4 * Real.exp 1 * (3 + η) / η ^ 2 := by positivity
  have hlog_ge_one : 1 ≤ Real.log (k : ℝ) := by linarith
  let y : ℝ := η * Real.log (k : ℝ)
  have hy_pos : 0 < y := mul_pos hη0 (lt_of_lt_of_le zero_lt_one hlog_ge_one)
  have hexp_y_ge : 1 + y + y ^ 2 / 4 ≤ Real.exp y := by
    have hhalf : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have hsq : (1 + y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhalf 2
    have hexp_sq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]; ring_nf
    linarith
  have hnum_lt_ey : Real.exp 1 * ((2 + η) * Real.log (k : ℝ) + 1) < Real.exp y := by
    have h1 : Real.exp 1 * ((2 + η) * Real.log (k : ℝ) + 1) ≤
        Real.exp 1 * (3 + η) * Real.log (k : ℝ) := by nlinarith
    have h2 : 4 * Real.exp 1 * (3 + η) < η ^ 2 * Real.log (k : ℝ) := by
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη0
      have hlt : 4 * Real.exp 1 * (3 + η) / η ^ 2 < Real.log (k : ℝ) := by linarith
      linarith [(div_lt_iff₀ hη2).mp hlt]
    have h3 : Real.exp 1 * (3 + η) * Real.log (k : ℝ) < y ^ 2 / 4 := by
      have hy_sq : y ^ 2 / 4 = (η ^ 2 * Real.log (k : ℝ)) * (Real.log (k : ℝ) / 4) := by
        dsimp [y]; ring
      rw [hy_sq]
      have hmul := mul_lt_mul_of_pos_right h2 (show 0 < Real.log (k : ℝ) / 4 by linarith)
      linarith
    linarith
  have hexp_decomp :
      Real.exp (1 - (2 + η) * Real.log (k : ℝ)) =
        Real.exp 1 / ((k : ℝ) ^ 2 * Real.exp y) := by
    have hksq : (k : ℝ) ^ 2 = Real.exp (2 * Real.log (k : ℝ)) := by
      have hk_exp_log : (k : ℝ) = Real.exp (Real.log (k : ℝ)) := (Real.exp_log hk_pos).symm
      conv_lhs => rw [hk_exp_log, sq, ← Real.exp_add]
      ring_nf
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hk_pos.ne') (Real.exp_pos y).ne'), hksq,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [y]
    ring
  rw [hexp_decomp]
  have hden_pos : 0 < (k : ℝ) ^ 2 * Real.exp y := mul_pos (sq_pos_of_pos hk_pos) (Real.exp_pos y)
  have hrew :
      ((2 + η) * Real.log (k : ℝ) + 1) * (Real.exp 1 / ((k : ℝ) ^ 2 * Real.exp y)) =
        (Real.exp 1 * ((2 + η) * Real.log (k : ℝ) + 1)) / ((k : ℝ) ^ 2 * Real.exp y) := by ring
  rw [hrew, div_lt_div_iff₀ hden_pos (sq_pos_of_pos hk_pos)]
  nlinarith [sq_pos_of_pos hk_pos]

/-- Multi-scale uniform wake-up jamming: for any `0 < ε < 1 / 2` and `κ₀ : ℕ`, let
`c = (1 - 2 * ε) / (4 + 2 * ε)` and `η = ε / 6`. There exists `k₀ : ℕ` (depending only on `ε`
and `κ₀`) such that for every `k > k₀` (with `m = ⌈(k : ℝ) * η⌉₊`), we have `1 ≤ m` and
`2 * m ≤ k`, and for every `N ≥ k`, every `S : Schedule N` resolving all `κ ∈ (κ₀, k)` within
`⌊c * κ^2 / log κ⌋₊` under `ack`, every station subset `U` of size `k - 2 * m`, and every round
subset `I' ⊆ Finset.Icc (m + 1) ⌊c * k^2 / log k⌋₊`, there exist `U_rand ⊆ U` and wake-up draws
`ω : Fin N → ℕ` with `1 ≤ ω u` on `U_rand` such that at every round `t' ∈ I'` at least two
distinct stations in `U_rand` transmit. -/
theorem exists_uniform_wakeup_jamming {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (κ₀ : ℕ) :
    let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
    let η : ℝ := ε / 6
    ∃ k₀ : ℕ, ∀ {k N : ℕ}, k₀ < k → k ≤ N →
      let m : ℕ := ⌈(k : ℝ) * η⌉₊
      1 ≤ m ∧ 2 * m ≤ k ∧
      ∀ (S : Schedule N),
        (∀ κ, κ₀ < κ → κ < k →
          IsContentionResolutionAck S κ ⌊c * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊) →
        ∀ (U : Finset (Fin N)), U.card = k - 2 * m →
        ∀ (I' : Finset ℕ), I' ⊆ Finset.Icc (m + 1) ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊ →
          ∃ (U_rand : Finset (Fin N)) (ω : Fin N → ℕ),
            U_rand ⊆ U ∧
            (∀ u ∈ U_rand, 1 ≤ ω u) ∧
            ∀ t' ∈ I', ∃ a ∈ U_rand, ∃ b ∈ U_rand, a ≠ b ∧
              (ω a ≤ t' ∧ S a (t' - ω a + 1) = true) ∧
              (ω b ≤ t' ∧ S b (t' - ω b + 1) = true) := by
  classical
  dsimp only
  let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
  let η : ℝ := ε / 6
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by dsimp [η]; linarith
  have hc_pos : 0 < c := by dsimp [c]; exact div_pos (by linarith) (by linarith)
  have hc_lt_one : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by linarith)]
    linarith
  let B₀ : ℝ := max (max (max (Real.exp 1 + 1) ((κ₀ : ℝ) + 2)) (1 / η)) (2 / c)
  let B : ℝ := max B₀ (Real.exp (-Real.log (1 - η) / η ^ 2))
  have hB_ge_e : Real.exp 1 ≤ B := by
    have : Real.exp 1 + 1 ≤ B :=
      (le_max_left _ _).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    linarith
  let R₁ : ℝ := max (3 / η) ((2 / η) * ((-1 - Real.log (η ^ 2 / 2)) / η + 5))
  let R₂ : ℝ := max (Real.exp 1 / (1 - η) + 1) (c * (Real.exp 1 / (1 - η)) ^ 2 / η)
  let R₃ : ℝ := max (c * B ^ 2 / (η * (1 - η) ^ 2))
    (Real.exp (4 * Real.exp 1 * (3 + η) / η ^ 2 + 1))
  let R₄ : ℝ := (4 * η / c) * max 0 (-Real.log (c / (4 * η))) + 4
  let k₀ : ℕ := max 4 ⌈max (max R₁ R₂) (max R₃ R₄)⌉₊
  refine ⟨k₀, ?_⟩
  intro k N hk_gt hkN
  let m : ℕ := ⌈(k : ℝ) * η⌉₊
  have hk4 : 4 ≤ k := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hk_gt)
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt_R : max (max R₁ R₂) (max R₃ R₄) < (k : ℝ) := by
    have hceil_lt : ⌈max (max R₁ R₂) (max R₃ R₄)⌉₊ < k :=
      lt_of_le_of_lt (le_max_right _ _) hk_gt
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil_lt)
  have hR₁ : R₁ < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hk_gt_R
  have hR₂ : R₂ < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hk_gt_R
  have hR₃ : R₃ < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_gt_R
  have hR₄ : R₄ < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_gt_R
  have hk_3η : 3 ≤ (k : ℝ) * η := by
    have hlt : 3 / η < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR₁
    exact le_of_lt ((div_lt_iff₀ hη0).mp hlt)
  have hm_ge_one : 1 ≤ m := by
    have : (0 : ℝ) < (k : ℝ) * η := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have hk_gt_e : Real.exp 1 < (k : ℝ) := by
    have h1 : Real.exp 1 / (1 - η) + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR₂
    have h2 : Real.exp 1 ≤ Real.exp 1 / (1 - η) :=
      le_div_self (Real.exp_pos 1).le (by linarith) (by linarith)
    linarith
  have hlog_k_gt_one : 1 < Real.log (k : ℝ) := one_lt_log_of_exp_one_lt hk_gt_e
  have hlog_k_pos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog_k_gt_one
  have hk_top : m + 1 < scaleWindow c k η 0 := by
    let α : ℝ := c / (4 * η)
    have hα_pos : 0 < α := by positivity
    have hlog_bd := log_le_mul_add hα_pos hk_pos
    have hαk : -Real.log α < α * (k : ℝ) := by
      have hmax_lt : (4 * η / c) * max 0 (-Real.log α) < (k : ℝ) := by
        dsimp [R₄, α] at hR₄ ⊢; linarith
      have hmul := mul_lt_mul_of_pos_left hmax_lt hα_pos
      have hcancel : α * ((4 * η / c) * max 0 (-Real.log α)) = max 0 (-Real.log α) := by
        dsimp [α]; have := hc_pos.ne'; have := hη0.ne'; field_simp
      have hle_max : -Real.log α ≤ max 0 (-Real.log α) := le_max_right _ _
      linarith
    have hlog_lt : Real.log (k : ℝ) < (c / (2 * η)) * (k : ℝ) := by
      have h2α : 2 * α = c / (2 * η) := by dsimp [α]; ring
      rw [← h2α]
      linarith
    have hm_lt : (m : ℝ) + 2 < ((k : ℝ) * η + 3) := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) * η by positivity)
      linarith
    have hprod_lt : ((k : ℝ) * η + 3) * Real.log (k : ℝ) < c * (k : ℝ) ^ 2 := by
      have h1 : (k : ℝ) * η + 3 ≤ 2 * η * (k : ℝ) := by linarith
      calc
        ((k : ℝ) * η + 3) * Real.log (k : ℝ)
            ≤ (2 * η * (k : ℝ)) * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlog_k_pos.le
        _ < (2 * η * (k : ℝ)) * ((c / (2 * η)) * (k : ℝ)) :=
          mul_lt_mul_of_pos_left hlog_lt (by positivity)
        _ = c * (k : ℝ) ^ 2 := by
          have := hη0.ne'; field_simp
    have hsw_real : (m : ℝ) + 2 < scaleWindowReal c k η 0 := by
      rw [scaleWindowReal_zero, lt_div_iff₀ hlog_k_pos]
      exact lt_trans (mul_lt_mul_of_pos_right hm_lt hlog_k_pos) hprod_lt
    have hfl_gt : (m : ℝ) + 1 < (scaleWindow c k η 0 : ℝ) := by
      rw [scaleWindow_def]
      linarith [Nat.sub_one_lt_floor (scaleWindowReal c k η 0)]
    exact_mod_cast hfl_gt
  have hk_safe1 : Real.exp 1 / (1 - η) < (k : ℝ) := by
    have := lt_of_le_of_lt (le_max_left _ _) hR₂; linarith
  have hk_safe2 : c * (Real.exp 1 / (1 - η)) ^ 2 ≤ (k : ℝ) * η := by
    have hlt : c * (Real.exp 1 / (1 - η)) ^ 2 / η < (k : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hR₂
    exact le_of_lt ((div_lt_iff₀ hη0).mp hlt)
  have hk_B : c * B ^ 2 / (η * (1 - η) ^ 2) ≤ (k : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hR₃)
  have hk_exp : Real.exp (4 * Real.exp 1 * (3 + η) / η ^ 2 + 1) ≤ (k : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR₃)
  rcases exists_cutoff_scale hη0 hη1 hc_pos hB_ge_e hk2 hk_safe1 hk_safe2 hk_top hk_B with
    ⟨j', hj'1, hj'_ub, hx_B, hq_gt, hj'_le, hcover⟩
  have hB_e_j' : Real.exp 1 ≤ (k : ℝ) * (1 - η) ^ j' := hB_ge_e.trans (hx_B j' le_rfl)
  have hB_η_j' : Real.exp (-Real.log (1 - η) / η ^ 2) ≤ (k : ℝ) * (1 - η) ^ j' :=
    (le_max_right _ _).trans (hx_B j' le_rfl)
  have hk_budget_large :
      (2 / η) * ((-1 - Real.log (η ^ 2 / 2)) / η + 5) ≤ (k : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR₁)
  have hbudget := two_mul_ceil_add_sum_scalePartSize_le hε0 hε1 hk2 hj'_ub hB_e_j' hB_η_j'
    hk_budget_large
  refine ⟨hm_ge_one, by omega, ?_⟩
  intro S hCR U hU I' hI'_sub
  rcases exists_disjoint_scale_partition hU hbudget with ⟨part, hdisj_all, hbi_all, hcard_all⟩
  have hdisj : ((Finset.range (j' + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint part :=
    hdisj_all.subset (Finset.coe_subset.mpr (Finset.range_mono (by omega)))
  let U_rand : Finset (Fin N) := (Finset.range (j' + 1)).biUnion part
  have hU_rand_sub : U_rand ⊆ U := by
    rw [← hbi_all]
    exact Finset.biUnion_subset_biUnion_of_subset_left part (Finset.range_mono (by omega))
  let W_max : Fin N → ℕ := fun u ↦
    ∑ q ∈ Finset.range (j' + 1), if u ∈ part q then scaleWindow c k η q else 0
  have hW_pos : ∀ u ∈ U_rand, 1 ≤ W_max u := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨q, hq_mem, hu_q⟩
    have hq_le : q ≤ j' := by simp only [Finset.mem_range] at hq_mem; omega
    have hW_u : W_max u = scaleWindow c k η q := by
      dsimp [W_max]
      rw [Finset.sum_eq_single q]
      · simp [hu_q]
      · intro q' hq' hne
        have hdis := hdisj (Finset.mem_coe.mpr hq_mem) (Finset.mem_coe.mpr hq') hne.symm
        simp [Finset.disjoint_left.mp hdis hu_q]
      · intro hnot; exact False.elim (hnot hq_mem)
    rw [hW_u]
    by_cases hqj' : q < j'
    · have := hq_gt q hqj'; omega
    · have hqe : q = j' := by omega
      subst hqe
      have hxj' : Real.exp 1 + 1 ≤ (k : ℝ) * (1 - η) ^ q :=
        (le_max_left _ _).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans
            ((le_max_left _ _).trans (hx_B q le_rfl))))
      have hxj'_c : 2 / c ≤ (k : ℝ) * (1 - η) ^ q :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (hx_B q le_rfl))
      have h1 : 1 ≤ scaleWindowReal c k η q := by
        rw [scaleWindowReal_def]
        have hx_pos : 0 < (k : ℝ) * (1 - η) ^ q := by linarith [Real.exp_pos 1]
        have hlog_pos : 0 < Real.log ((k : ℝ) * (1 - η) ^ q) :=
          lt_trans zero_lt_one (one_lt_log_of_exp_one_lt (by linarith))
        rw [one_le_div hlog_pos]
        have hlog_le : Real.log ((k : ℝ) * (1 - η) ^ q) ≤ (k : ℝ) * (1 - η) ^ q :=
          (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
        have hcx : 2 ≤ c * ((k : ℝ) * (1 - η) ^ q) := by
          have := (div_le_iff₀ hc_pos).mp hxj'_c
          linarith
        have hnum_eq :
            c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * q) =
              (c * ((k : ℝ) * (1 - η) ^ q)) * ((k : ℝ) * (1 - η) ^ q) := by ring
        rw [hnum_eq]
        nlinarith
      rw [scaleWindow_def]
      exact Nat.le_floor (by exact_mod_cast h1)
  have hx_B_sum :
      ∀ j ≤ j',
        max (max (Real.exp 1 + 1) ((κ₀ : ℝ) + 2)) (1 / (ε / 6)) ≤ (k : ℝ) * (1 - ε / 6) ^ j :=
    fun j hj ↦ (le_max_left _ _).trans ((le_max_left _ _).trans (hx_B j hj))
  have hsum_ge := sum_uniformWakeupTxProb_ge_two_add_eta_mul_log hε0 hε1 hk2 hkN hj'1
    hx_B_sum hq_gt hcover hdisj (fun q hq ↦ hcard_all q (by omega)) hCR
  let Ω : Finset (Fin N → ℕ) := uniformWakeupSpace U_rand W_max
  have hΩ_pos : 0 < Ω.card := by
    dsimp [Ω]
    rw [card_uniformWakeupSpace]
    exact Finset.prod_pos fun u hu ↦ lt_of_lt_of_le zero_lt_one (hW_pos u hu)
  have hΩ_pos_real : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩ_pos
  let bad : ℕ → Finset (Fin N → ℕ) := fun t' ↦
    Ω.filter fun ω ↦ (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true).card ≤ 1
  have hbad_lt : ∀ t' ∈ I', ((bad t').card : ℝ) < (Ω.card : ℝ) / (k : ℝ) ^ 2 := by
    intro t' ht'
    have ht'_Icc : t' ∈ Finset.Icc (m + 1) (scaleWindow c k η 0) := by
      rw [scaleWindow_zero]; exact hI'_sub ht'
    have hfrac : ((bad t').card : ℝ) / (Ω.card : ℝ) =
        probAtMostOne U_rand (fun u ↦ uniformWakeupTxProb S u (W_max u) t') :=
      uniformWakeupSpace_filter_card_div_eq_probAtMostOne S U_rand W_max t' hW_pos
    have hs1 : 1 ≤ (2 + η) * Real.log (k : ℝ) := by nlinarith
    have hprob_le :
        probAtMostOne U_rand (fun u ↦ uniformWakeupTxProb S u (W_max u) t') ≤
          ((2 + η) * Real.log (k : ℝ) + 1) * Real.exp (1 - (2 + η) * Real.log (k : ℝ)) :=
      probAtMostOne_le_mul_exp
        (fun u _ ↦ uniformWakeupTxProb_nonneg S u (W_max u) t')
        (fun u _ ↦ uniformWakeupTxProb_le_one S u (W_max u) t')
        hs1 (hsum_ge t' ht'_Icc)
    have htail :
        ((2 + η) * Real.log (k : ℝ) + 1) * Real.exp (1 - (2 + η) * Real.log (k : ℝ)) <
          1 / (k : ℝ) ^ 2 :=
      two_add_eta_log_mul_exp_lt_inv_sq hη0 hk2 hk_exp
    have hfrac_lt : ((bad t').card : ℝ) / (Ω.card : ℝ) < 1 / (k : ℝ) ^ 2 :=
      lt_of_le_of_lt (hfrac ▸ hprob_le) htail
    have hmul := (div_lt_iff₀ hΩ_pos_real).mp hfrac_lt
    simpa [div_eq_mul_inv, mul_comm] using hmul
  have hI'_lt_ksq : (I'.card : ℝ) < (k : ℝ) ^ 2 := by
    have hcard_le : I'.card ≤ scaleWindow c k η 0 := by
      have h1 := Finset.card_le_card hI'_sub
      rw [Nat.card_Icc, ← scaleWindow_zero c k η] at h1
      omega
    have hreal_le : (scaleWindow c k η 0 : ℝ) ≤ scaleWindowReal c k η 0 := by
      rw [scaleWindow_def]
      refine Nat.floor_le ?_
      rw [scaleWindowReal_zero]
      exact div_nonneg (by positivity) hlog_k_pos.le
    have hsw_lt : scaleWindowReal c k η 0 < (k : ℝ) ^ 2 := by
      rw [scaleWindowReal_zero, div_lt_iff₀ hlog_k_pos]
      have hk_sq_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      nlinarith
    exact lt_of_le_of_lt ((by exact_mod_cast hcard_le : (I'.card : ℝ) ≤ _).trans hreal_le) hsw_lt
  have hunion_lt : (I'.biUnion bad).card < Ω.card := by
    have hreal_lt : ((I'.biUnion bad).card : ℝ) < (Ω.card : ℝ) := by
      calc
        ((I'.biUnion bad).card : ℝ)
            ≤ ∑ t' ∈ I', ((bad t').card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t' ∈ I', ((Ω.card : ℝ) / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum fun t' ht' ↦ le_of_lt (hbad_lt t' ht')
        _ = (I'.card : ℝ) * ((Ω.card : ℝ) / (k : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ < (k : ℝ) ^ 2 * ((Ω.card : ℝ) / (k : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right hI'_lt_ksq (div_pos hΩ_pos_real (sq_pos_of_pos hk_pos))
        _ = (Ω.card : ℝ) := mul_div_cancel₀ _ (sq_pos_of_pos hk_pos).ne'
    exact_mod_cast hreal_lt
  have hsub_Ω : I'.biUnion bad ⊆ Ω :=
    Finset.biUnion_subset.mpr fun t' _ ↦ Finset.filter_subset _ _
  rcases Finset.exists_mem_notMem_of_card_lt_card hunion_lt with ⟨ω, hω_mem, hω_not_bad⟩
  refine ⟨U_rand, ω, hU_rand_sub, ?_, ?_⟩
  · intro u hu
    have hmem_pi : ω ∈ Fintype.piFinset fun v : Fin N ↦
        if v ∈ U_rand then Finset.Icc 1 (W_max v) else {1} := by
      simpa only [Ω, uniformWakeupSpace_def] using hω_mem
    have hωu := Fintype.mem_piFinset.mp hmem_pi u
    simp only [hu, ↓reduceIte, Finset.mem_Icc] at hωu
    exact hωu.1
  · intro t' ht'
    have hnot : ω ∉ bad t' := fun h ↦ hω_not_bad (Finset.mem_biUnion.mpr ⟨t', ht', h⟩)
    have hgt : 1 < (U_rand.filter fun u ↦ ω u ≤ t' ∧ S u (t' - ω u + 1) = true).card := by
      by_contra hle
      push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨hω_mem, hle⟩)
    rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_filter.mp ha with ⟨haU, haTx⟩
    rcases Finset.mem_filter.mp hb with ⟨hbU, hbTx⟩
    exact ⟨a, haU, b, hbU, hab, haTx, hbTx⟩

/-! ### Lemma 3.4: adversarial wake-up pattern blocking success up to `⌊c * k^2 / log k⌋₊` -/

/-- Lemma 3.4: for any `0 < ε < 1 / 2` and `κ₀ : ℕ`, let
`c = (1 - 2 * ε) / (4 + 2 * ε)`. There exists `k₀ : ℕ` such that for all `k > k₀` and `N ≥ k`,
every schedule `S : Schedule N` resolving all strictly smaller contention sizes `κ ∈ (κ₀, k)`
within `⌊c * κ^2 / log κ⌋₊` rounds (with acknowledgments) admits a wake-up pattern `W` of `k`
stations (with earliest wake-up at round `1`) on which no station transmits successfully in any
round `t ≤ ⌊c * k^2 / log k⌋₊` in either the `no-ack` or `ack` model, so `S` fails to resolve `W`
within `⌊c * k^2 / log k⌋₊` rounds. -/
theorem exists_wakeUpPattern_no_success_up_to {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (κ₀ : ℕ) :
    let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
    ∃ k₀ : ℕ, ∀ {k N : ℕ}, k₀ < k → k ≤ N →
      ∀ (S : Schedule N),
        (∀ κ, κ₀ < κ → κ < k →
          IsContentionResolutionAck S κ ⌊c * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊) →
        ∃ W : WakeUpPattern N,
          W.active.card = k ∧
          (∃ v ∈ W.active, W.wakeTime v = 1) ∧
          (∀ u ∈ W.active, 1 ≤ W.wakeTime u) ∧
          (∀ t ≤ ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊, ∀ u, ¬ succeedsAtNoAck S W u t) ∧
          (∀ t ≤ ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊, ∀ u, ¬ succeedsAtAck S W u t) ∧
          ¬ resolvesWithinAck S W ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊ := by
  classical
  dsimp only
  let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
  have hc_pos : 0 < c := by dsimp [c]; exact div_pos (by linarith) (by linarith)
  rcases exists_uniform_wakeup_jamming hε0 hε1 κ₀ with ⟨k₀', hk₀'⟩
  refine ⟨max k₀' (max (κ₀ + 1) 3), ?_⟩
  intro k N hk_gt hkN S hCR
  have hk_gt' : k₀' < k := lt_of_le_of_lt (le_max_left _ _) hk_gt
  have hk_gt_κ₀_succ : κ₀ + 1 < k :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_gt
  have hk_ge_four : 4 ≤ k := by
    have : 3 < k := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_gt
    omega
  rcases hk₀' hk_gt' hkN with ⟨hm1, h2m_le, hjam_rand⟩
  let m : ℕ := ⌈(k : ℝ) * (ε / 6)⌉₊
  change 1 ≤ m at hm1
  change 2 * m ≤ k at h2m_le
  let L : ℕ := ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊
  let X : Finset (Fin N) := Finset.univ.image (Fin.castLE hkN)
  have hX_card : X.card = k := by
    dsimp [X]
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkN), Finset.card_univ,
      Fintype.card_fin]
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hpos : ∀ u : Fin N, 0 < scheduledTransmissionCount S u L := by
    let L' : ℕ := ⌊c * ((k - 1 : ℕ) : ℝ) ^ 2 / Real.log ((k - 1 : ℕ) : ℝ)⌋₊
    have hpos' : ∀ u : Fin N, 0 < scheduledTransmissionCount S u L' :=
      scheduledTransmissionCount_pos_of_isContentionResolutionAck (by omega)
        (hCR (k - 1) (by omega) (by omega))
    have hL'_le_L : L' ≤ L := by
      dsimp only [L', L]
      refine Nat.floor_mono ?_
      set a : ℝ := ((k - 1 : ℕ) : ℝ)
      have ha2 : (2 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 2 ≤ k - 1)
      have ha_pos : 0 < a := by linarith
      have hk_eq : (k : ℝ) = a + 1 := by
        have h : k = k - 1 + 1 := by omega
        dsimp only [a]; exact_mod_cast h
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact hexp
      have hlog_a : (1 / 2 : ℝ) ≤ Real.log a := hlog2.trans (Real.log_le_log (by norm_num) ha2)
      have hlog_a_pos : 0 < Real.log a := by linarith
      have hlog_k_pos : 0 < Real.log (a + 1) :=
        lt_of_lt_of_le hlog_a_pos (Real.log_le_log ha_pos (by linarith))
      have hdiff : Real.log (a + 1) - Real.log a ≤ 1 / a := by
        rw [← Real.log_div (by linarith) ha_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a + 1) ha_pos)
        have heq : (a + 1) / a - 1 = 1 / a := by field_simp [ha_pos.ne']; ring
        linarith
      have hcross : a ^ 2 * Real.log (a + 1) ≤ (a + 1) ^ 2 * Real.log a := by
        have hmul : a ^ 2 * (Real.log (a + 1) - Real.log a) ≤ a := by
          have := mul_le_mul_of_nonneg_left hdiff (sq_nonneg a)
          have heq : a ^ 2 * (1 / a) = a := by field_simp [ha_pos.ne']
          linarith
        nlinarith
      rw [hk_eq, div_le_div_iff₀ hlog_a_pos hlog_k_pos]
      have hmul := mul_le_mul_of_nonneg_left hcross hc_pos.le
      linarith
    intro u
    refine lt_of_lt_of_le (hpos' u) ?_
    rw [scheduledTransmissionCount_def, scheduledTransmissionCount_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hL'_le_L))
  rcases Finset.exists_max_image X (fun u ↦ firstTxIn S u L) hX_ne with ⟨v, hvX, hv_max⟩
  have hle_erase : 2 * m - 1 ≤ (X.erase v).card := by
    rw [Finset.card_erase_of_mem hvX, hX_card]
    omega
  rcases Finset.exists_subset_card_eq hle_erase with ⟨Y', hY'_sub, hY'_card⟩
  have hv_notMem_Y' : v ∉ Y' := fun h ↦ Finset.notMem_erase v X (hY'_sub h)
  let Y : Finset (Fin N) := insert v Y'
  have hvY : v ∈ Y := Finset.mem_insert_self v Y'
  have hYX : Y ⊆ X := Finset.insert_subset hvX (hY'_sub.trans (Finset.erase_subset v X))
  have hY_card : Y.card = 2 * m := by
    dsimp [Y]
    rw [Finset.card_insert_of_notMem hv_notMem_Y', hY'_card]
    omega
  let U : Finset (Fin N) := X \ Y
  have hU_card : U.card = k - 2 * m := by
    have hsum : U.card + Y.card = X.card := Finset.card_sdiff_add_card_eq_card hYX
    omega
  rcases exists_initial_pair_jamming hm1 hvY hY_card (fun u _ ↦ hpos u)
      (fun u hu ↦ hv_max u (hYX hu)) with ⟨τY, hτY_v, hτY_ge, hτY_jam⟩
  rcases hjam_rand S hCR U hU_card (Finset.Icc (m + 1) L) (Finset.Subset.refl _) with
    ⟨U_rand, ω, hU_rand_sub, hω_ge, hω_jam⟩
  have hU_rand_X : U_rand ⊆ X := hU_rand_sub.trans Finset.sdiff_subset
  have hU_rand_notY : ∀ u ∈ U_rand, u ∉ Y := fun u hu ↦ (Finset.mem_sdiff.mp (hU_rand_sub hu)).2
  let W : WakeUpPattern N :=
    { active := X
      wakeTime := fun u ↦
        if u ∈ Y then τY u
        else if u ∈ U_rand then ω u + (firstTxIn S v L - 1)
        else L + 1 }
  have hW_Y : ∀ u ∈ Y, W.wakeTime u = τY u := fun u hu ↦ by
    change (if u ∈ Y then τY u else _) = τY u
    simp [hu]
  have hW_Urand : ∀ u ∈ U_rand, W.wakeTime u = ω u + (firstTxIn S v L - 1) := fun u hu ↦ by
    have hu_notY := hU_rand_notY u hu
    change (if u ∈ Y then τY u else if u ∈ U_rand then ω u + (firstTxIn S v L - 1) else _) = _
    simp [hu_notY, hu]
  have hW_v : W.wakeTime v = 1 := by rw [hW_Y v hvY, hτY_v]
  have hW_ge_one : ∀ u ∈ W.active, 1 ≤ W.wakeTime u := by
    intro u _
    change 1 ≤ if u ∈ Y then τY u else if u ∈ U_rand then ω u + (firstTxIn S v L - 1) else L + 1
    by_cases huY : u ∈ Y
    · simp only [huY, ↓reduceIte]; exact hτY_ge u huY
    · by_cases huR : u ∈ U_rand
      · simp only [huY, huR, ↓reduceIte]; have := hω_ge u huR; omega
      · simp [huY, huR]
  rcases hτY_jam W hYX hW_Y with ⟨hY_before, hY_pair⟩
  have hfv1 : 1 ≤ firstTxIn S v L := one_le_firstTxIn S v L
  have hno_noack : ∀ t ≤ L, ∀ u, ¬ succeedsAtNoAck S W u t := by
    intro t htL u hs
    rw [succeedsAtNoAck_iff] at hs
    rcases lt_or_ge t (firstTxIn S v L) with ht_lt | ht_ge
    · have hwt_le : W.wakeTime u ≤ t := ((transmitsNoAck_iff S W u t).mp hs.1).1.2
      by_cases huY : u ∈ Y
      · exact hY_before u huY t ht_lt hs.1
      · by_cases huR : u ∈ U_rand
        · rw [hW_Urand u huR] at hwt_le
          have := hω_ge u huR
          omega
        · have hwt_other : W.wakeTime u = L + 1 := by
            change (if u ∈ Y then _ else if u ∈ U_rand then _ else L + 1) = L + 1
            simp [huY, huR]
          omega
    · rcases lt_or_ge t (firstTxIn S v L + m) with ht_mid | ht_hi
      · rcases hY_pair t (Finset.mem_Ico.mpr ⟨ht_ge, ht_mid⟩) with
          ⟨a, _, b, _, hab, ha_tx, hb_tx⟩
        by_cases hau : a = u
        · exact hs.2 b (fun hbu ↦ hab (hau.trans hbu.symm)) hb_tx
        · exact hs.2 a hau ha_tx
      · let t' : ℕ := t - (firstTxIn S v L - 1)
        have ht'_mem : t' ∈ Finset.Icc (m + 1) L := by
          rw [Finset.mem_Icc]
          dsimp [t']
          omega
        rcases hω_jam t' ht'_mem with ⟨a, haR, b, hbR, hab, ha_tx', hb_tx'⟩
        have htx_of_R : ∀ w ∈ U_rand,
            (ω w ≤ t' ∧ S w (t' - ω w + 1) = true) → transmitsNoAck S W w t := by
          intro w hwR ⟨hωw, hSw⟩
          rw [transmitsNoAck_iff, WakeUpPattern.localRound_def, hW_Urand w hwR]
          have hwt_le : ω w + (firstTxIn S v L - 1) ≤ t := by dsimp [t'] at hωw; omega
          have hlr_eq : t - (ω w + (firstTxIn S v L - 1)) + 1 = t' - ω w + 1 := by
            dsimp [t']; omega
          exact ⟨⟨hU_rand_X hwR, hwt_le⟩, hlr_eq ▸ hSw⟩
        have ha_tx := htx_of_R a haR ha_tx'
        have hb_tx := htx_of_R b hbR hb_tx'
        by_cases hau : a = u
        · exact hs.2 b (fun hbu ↦ hab (hau.trans hbu.symm)) hb_tx
        · exact hs.2 a hau ha_tx
  have hno_ack := not_succeedsAtAck_of_forall_not_succeedsAtNoAck hno_noack
  have hnot_res : ¬ resolvesWithinAck S W L := by
    intro hres
    rcases (succeedsWithinAck_iff S W v L).mp ((resolvesWithinAck_iff S W L).mp hres v hvX) with
      ⟨t, hwt, hlr, hs⟩
    rw [WakeUpPattern.localRound_def, hW_v] at hlr
    rw [hW_v] at hwt
    exact hno_ack t (by omega) v hs
  exact ⟨W, hX_card, ⟨v, hvX, hW_v⟩, hW_ge_one, hno_noack, hno_ack, hnot_res⟩

/-! ### Theorem 1.2: unknown-contention latency lower bound and channel utilization corollary -/

/-- Theorem 1.2 (`\label{lb:unknown_k}`, schedule form): for every `δ > 0` and threshold `κ₀ : ℕ`,
there exists `k₀ : ℕ` such that for every `N > k₀` no deterministic non-adaptive schedule
`S : Schedule N` resolves all contention sizes `κ ∈ (κ₀, N]` within
`⌊(1 / (4 + δ)) * κ^2 / log κ⌋₊` rounds, even with acknowledgments. -/
theorem no_schedule_resolves_ack_within_one_div_four_add_delta {δ : ℝ} (hδ : 0 < δ) (κ₀ : ℕ) :
    ∃ k₀ : ℕ, ∀ {N : ℕ}, k₀ < N → ∀ (S : Schedule N),
      ¬ (∀ κ, κ₀ < κ → κ ≤ N →
        IsContentionResolutionAck S κ
          ⌊(1 / (4 + δ)) * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊) := by
  let ε : ℝ := δ / (10 + 2 * δ)
  have hε0 : 0 < ε := by dsimp [ε]; exact div_pos hδ (by linarith)
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
    linarith
  have hc_eq : (1 - 2 * ε) / (4 + 2 * ε) = 1 / (4 + δ) := by
    dsimp [ε]
    have h1 : (10 + 2 * δ : ℝ) ≠ 0 := by linarith
    have h2 : (4 + δ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rcases exists_wakeUpPattern_no_success_up_to hε0 hε1 κ₀ with ⟨k₀', hk₀'⟩
  refine ⟨max k₀' κ₀, ?_⟩
  intro N hN S hCR
  have hN_gt' : k₀' < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_gt_κ₀ : κ₀ < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hCR' : ∀ κ, κ₀ < κ → κ ≤ N →
      IsContentionResolutionAck S κ
        ⌊((1 - 2 * ε) / (4 + 2 * ε)) * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊ := by
    simpa only [hc_eq] using hCR
  rcases hk₀' hN_gt' le_rfl S (fun κ h1 h2 ↦ hCR' κ h1 h2.le) with
    ⟨W, hW_card, _, _, _, _, hnot_res⟩
  have hres := (isContentionResolutionAck_iff S N _).mp (hCR' N hN_gt_κ₀ le_rfl) W (by omega)
  exact hnot_res hres

/-- Theorem 1.2 (`\label{lb:unknown_k}`, algorithm-family constant form): for every constant
`c < 1 / 4`, no deterministic non-adaptive algorithm family `A : ∀ N, Schedule N` achieves maximum
latency `⌊c * k^2 / log k⌋₊` for all sufficiently large contention sizes `k ≤ N`, even with
acknowledgments. -/
theorem no_algorithm_family_latency_lt_quarter_sq_div_log (A : ∀ N : ℕ, Schedule N)
    {c : ℝ} (hc : c < 1 / 4) :
    ¬ ∃ κ₀ : ℕ, ∀ (N k : ℕ), κ₀ < k → k ≤ N →
      IsContentionResolutionAck (A N) k ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊ := by
  rintro ⟨κ₀, hA⟩
  let c' : ℝ := max c (1 / 8)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right c _)
  have hc'_lt : c' < 1 / 4 := max_lt hc (by norm_num)
  have hc_le_c' : c ≤ c' := le_max_left _ _
  let δ : ℝ := 1 / c' - 4
  have hδ : 0 < δ := by
    dsimp [δ]
    have : 4 < 1 / c' := by rw [lt_div_iff₀ hc'_pos]; linarith
    linarith
  have hinv_eq : 1 / (4 + δ) = c' := by
    dsimp [δ]
    have := hc'_pos.ne'
    field_simp
    ring
  rcases no_schedule_resolves_ack_within_one_div_four_add_delta hδ (max κ₀ 2) with ⟨k₀, hk₀⟩
  refine hk₀ (Nat.lt_succ_self k₀) (A (k₀ + 1)) fun κ hκ_gt hκ_le ↦ ?_
  have hκ_gt₀ : κ₀ < κ := lt_of_le_of_lt (le_max_left _ _) hκ_gt
  have hκ2 : 2 ≤ κ := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hκ_gt)
  have hlog_pos : 0 < Real.log (κ : ℝ) := Real.log_pos (by exact_mod_cast hκ2)
  have hL_le :
      ⌊c * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊ ≤
        ⌊(1 / (4 + δ)) * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊ := by
    rw [hinv_eq]
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le_c' (sq_nonneg _)) hlog_pos.le
  rw [isContentionResolutionAck_iff]
  exact fun W hW ↦
    resolvesWithinAck_mono hL_le ((isContentionResolutionAck_iff _ _ _).mp
      (hA (k₀ + 1) κ hκ_gt₀ hκ_le) W hW)

/-- Theorem 1.2 (`\label{lb:unknown_k}`, asymptotic upper-bound form): for any latency bound
`f : ℕ → ℝ` eventually bounded above by `(1 / (4 + δ)) * k^2 / log k` for some `δ > 0`, no
deterministic non-adaptive algorithm family `A : ∀ N, Schedule N` achieves maximum latency `⌊f k⌋₊`
for all sufficiently large contention sizes `k ≤ N`, even with acknowledgments. -/
theorem no_algorithm_family_latency_eventually_le_one_div_four_add_delta
    (A : ∀ N : ℕ, Schedule N) {f : ℕ → ℝ}
    (hf : ∃ δ > 0, ∀ᶠ k in Filter.atTop,
      f k ≤ (1 / (4 + δ)) * (k : ℝ) ^ 2 / Real.log (k : ℝ)) :
    ¬ ∃ κ₀ : ℕ, ∀ (N k : ℕ), κ₀ < k → k ≤ N →
      IsContentionResolutionAck (A N) k ⌊f k⌋₊ := by
  rintro ⟨κ₀, hA⟩
  rcases hf with ⟨δ, hδ, hev⟩
  rcases Filter.eventually_atTop.mp hev with ⟨K₁, hK₁⟩
  let κ₁ : ℕ := max κ₀ K₁
  rcases no_schedule_resolves_ack_within_one_div_four_add_delta hδ κ₁ with ⟨k₀, hk₀⟩
  refine hk₀ (Nat.lt_succ_self k₀) (A (k₀ + 1)) fun κ hκ_gt hκ_le ↦ ?_
  have hκ_gt₀ : κ₀ < κ := lt_of_le_of_lt (le_max_left _ _) hκ_gt
  have hκ_ge₁ : K₁ ≤ κ := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hκ_gt)
  have hL_le : ⌊f κ⌋₊ ≤ ⌊(1 / (4 + δ)) * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊ :=
    Nat.floor_mono (hK₁ κ hκ_ge₁)
  rw [isContentionResolutionAck_iff]
  exact fun W hW ↦
    resolvesWithinAck_mono hL_le ((isContentionResolutionAck_iff _ _ _).mp
      (hA (k₀ + 1) κ hκ_gt₀ hκ_le) W hW)

/-- Channel utilization `O(log k / k)` upper bound corollary (`DetCR.tex`, lines 826–827): for
every `δ > 0` and threshold `κ₀ : ℕ`, there exists `k₀ : ℕ` such that for every `N > k₀`, no
schedule `S : Schedule N` can solve contention resolution (with acknowledgments) with channel
utilization at least `(4 + δ) * log k / k` for all contention sizes `k ∈ (κ₀, N]`. -/
theorem not_channelUtilization_ge_four_add_delta_log_div_k {δ : ℝ} (hδ : 0 < δ) (κ₀ : ℕ) :
    ∃ k₀ : ℕ, ∀ {N : ℕ}, k₀ < N → ∀ (S : Schedule N),
      ¬ (∀ k, κ₀ < k → k ≤ N →
        ∃ L, 1 ≤ L ∧ IsContentionResolutionAck S k L ∧
          (4 + δ) * Real.log (k : ℝ) / (k : ℝ) ≤ channelUtilization k L) := by
  rcases no_schedule_resolves_ack_within_one_div_four_add_delta hδ (max κ₀ 2) with ⟨k₀, hk₀⟩
  refine ⟨k₀, ?_⟩
  intro N hN S hutil
  refine hk₀ hN S fun k hk_gt hk_le ↦ ?_
  have hk_gt₀ : κ₀ < k := lt_of_le_of_lt (le_max_left _ _) hk_gt
  have hk2 : 2 ≤ k := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hk_gt)
  rcases hutil k hk_gt₀ hk_le with ⟨L, hL1, hCR_L, hcu⟩
  have hL_ne : L ≠ 0 := by omega
  rw [channelUtilization_of_ne_zero k hL_ne] at hcu
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
  have h4δ_pos : 0 < 4 + δ := by linarith
  have hprod : (4 + δ) * Real.log (k : ℝ) * (L : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := (div_le_div_iff₀ hk_pos hL_pos).mp hcu
    nlinarith
  have hL_real : (L : ℝ) ≤ (1 / (4 + δ)) * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
    have hrew : (1 / (4 + δ)) * (k : ℝ) ^ 2 / Real.log (k : ℝ) =
        (k : ℝ) ^ 2 / ((4 + δ) * Real.log (k : ℝ)) := by
      have := h4δ_pos.ne'; have := hlog_pos.ne'; field_simp
    rw [hrew, le_div_iff₀ (mul_pos h4δ_pos hlog_pos)]
    linarith
  have hL_le : L ≤ ⌊(1 / (4 + δ)) * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊ := Nat.le_floor hL_real
  rw [isContentionResolutionAck_iff]
  exact fun W hW ↦
    resolvesWithinAck_mono hL_le ((isContentionResolutionAck_iff S k L).mp hCR_L W hW)

end Papers.arxiv_2209_13423
end
