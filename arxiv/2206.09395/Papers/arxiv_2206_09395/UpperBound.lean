module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09395.MiniChainTester
import Mathlib.Tactic

/-!
# Sequential Absorption Analysis and Minimax Memory Upper Bound (Theorem 1)

This module formalizes the sequential absorption error analysis of the $(2n + 1)$-mini-chain
uniformity tester and Theorem 1 of Berg, Ordentlich, and Shayevitz (*On The Memory Complexity of
Uniformity Testing*, `arXiv:2206.09395v1`, Sections 1 and 4.1) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.09395».lazy_runsStateAbsorb_harmonic`, `one_sub_exp_neg_half_le_one_sub_pow`,
  `one_sub_exp_neg_half_lt_one_sub_pow_counterexample`, `one_sub_one_sub_subErrorProb_pow_le`:
  lazy harmonic invariance and union-bound inequalities.
- `Papers.«arxiv-2206.09395».miniChainAcceptH0Prob`, `miniChainRejectH0Prob`,
  `miniChainRejectH0Prob_uniformDist_le_delta`,
  `miniChainAcceptH0Prob_le_subErrorProb_of_mem_altHypothesisSet`: Type-I / Type-II bounds.
- `Papers.«arxiv-2206.09395».miniChainHarmonicH0`, `miniChainTester_asymptoticDecisionProb_eq`,
  `miniChainTester_errorProbH0_le_delta`, `miniChainTester_errorProbH1_le_subErrorProb`:
  harmonic potential and Cesàro absorption probabilities of `miniChainTester`.
- `Papers.«arxiv-2206.09395».trivialOneStateTester`, `detTesterSet_nonempty`,
  `randTesterSet_nonempty`, `thm_upper_bound`, `minimaxMemory_upper_bound_all_n`:
  $1$-state tester for $n = 1$, tester-set non-emptiness, and minimax memory upper bounds.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 1, Theorem 1 (`\label{thm:upper_bound}`, lines 100–106): `thm_upper_bound`,
  `minimaxMemory_upper_bound_all_n`.
- Section 4.1, Eq. (21) and sequential error analysis (lines 275–286):
  `one_sub_one_sub_subErrorProb_pow_le`, `miniChainTester_asymptoticDecisionProb_eq`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2206_09395

private theorem isProbDist_apply_le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (i : Fin n) :
    p i ≤ 1 := by
  rw [← hp.sum_eq_one]; exact Finset.single_le_sum (fun j _ ↦ hp.nonneg j) (Finset.mem_univ i)

/-! ### 1. Lazy Harmonic Invariance, Union-Bound Inequalities, and Closed-Form Error Bounds -/

/-- When a pairwise mini-chain transitions only on $i$ (`true`, probability $p_i \ge 0$) or $j$
(`false`, probability $p_j \ge 0$) with $p_i + p_j > 0$ and self-loops otherwise,
`runsStateAbsorbH0 N s (condPairProb p i j)` satisfies the lazy one-step harmonic equation. -/
theorem lazy_runsStateAbsorb_harmonic {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) (hsum : 0 < p i + p j)
    {N s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1) (x : ℕ) :
    runsStateAbsorbH0 N s (condPairProb p i j) x =
      p i * runsStateAbsorbH0 N s (condPairProb p i j) (runsStepNat N s x true) +
        p j * runsStateAbsorbH0 N s (condPairProb p i j) (runsStepNat N s x false) +
        (1 - (p i + p j)) * runsStateAbsorbH0 N s (condPairProb p i j) x := by
  have hharm := runsStateAbsorbH0_harmonic_all hs1 hs2 x
    (condPairProb_nonneg hi hj) (condPairProb_le_one hi hj)
  have hpi : (p i + p j) * condPairProb p i j = p i := by
    rw [condPairProb_apply, mul_div_cancel₀ _ hsum.ne']
  have hpj : (p i + p j) * (1 - condPairProb p i j) = p j := by
    rw [condPairProb_apply]; field_simp [hsum.ne']; ring
  linear_combination (p i + p j) * hharm +
    runsStateAbsorbH0 N s (condPairProb p i j) (runsStepNat N s x true) * hpi +
    runsStateAbsorbH0 N s (condPairProb p i j) (runsStepNat N s x false) * hpj
private theorem bernoulli_one_sub_mul_le_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * u ≤ (1 - u) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_one_sub_mul_le_pow hu0 hu1 m
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - u)
    nlinarith [show 0 ≤ (m : ℝ) * u ^ 2 by positivity]
/-- Lower comparison $1 - e^{-\delta / 2} \le 1 - (1 - \mathsf{P_e})^{2n}$ when $n \ge 1$ and
$0 \le \delta \le 4n$. -/
theorem one_sub_exp_neg_half_le_one_sub_pow {n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 4 * (n : ℝ)) :
    1 - Real.exp (-(δ / 2)) ≤ 1 - (1 - subErrorProb n δ) ^ (2 * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpe0 := subErrorProb_nonneg (n := n) hδ0
  have hu0 : 0 ≤ 1 - subErrorProb n δ := by
    rw [subErrorProb_eq_div_four_mul, sub_nonneg, div_le_one (by positivity)]; exact hδ1
  have hstep : 1 - subErrorProb n δ ≤ Real.exp (-subErrorProb n δ) := by
    linarith [Real.add_one_le_exp (-subErrorProb n δ)]
  have hpow := pow_le_pow_left₀ (by linarith [hu0, hpe0]) hstep (2 * n)
  have hexp : (Real.exp (-subErrorProb n δ)) ^ (2 * n) = Real.exp (-(δ / 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [subErrorProb_def]; push_cast; field_simp [hn_pos.ne']
  linarith
/-- Strict counterexample at $n = 2$, $\delta = 1 / 4 \in (0, 1 / 2)$ showing eq. (17) is
reversed: $1 - e^{-\delta / 2} < 1 - (1 - \mathsf{P_e})^{2n}$. -/
theorem one_sub_exp_neg_half_lt_one_sub_pow_counterexample :
    1 - Real.exp (-((1 / 4 : ℝ) / 2)) < 1 - (1 - subErrorProb 2 (1 / 4)) ^ (2 * 2) := by
  have hpe : subErrorProb 2 (1 / 4) = 1 / 32 := by rw [subErrorProb_def]; norm_num
  have hpow4 : (31 / 32 : ℝ) ^ 4 < ((63 / 64 : ℝ) ^ 2) ^ 4 :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
  have hexp1 : (63 / 64 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
  have hexp8 : (63 / 64 : ℝ) ^ 8 ≤ Real.exp (-((1 / 4 : ℝ) / 2)) := by
    have h := pow_le_pow_left₀ (by norm_num) hexp1 8
    rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-(1 / 64 : ℝ)) = -((1 / 4 : ℝ) / 2) by
      norm_num] at h
  rw [hpe]; linarith [show ((63 / 64 : ℝ) ^ 2) ^ 4 = (63 / 64 : ℝ) ^ 8 by norm_num]
/-- Union-bound inequality $1 - (1 - \mathsf{P_e})^{2n} \le \delta / 2$ and
$1 - e^{-\delta / 2} \le \delta / 2$ for $n \ge 1$ and $0 \le \delta \le 2$. -/
theorem one_sub_one_sub_subErrorProb_pow_le {n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2) :
    1 - (1 - subErrorProb n δ) ^ (2 * n) ≤ δ / 2 ∧ 1 - Real.exp (-(δ / 2)) ≤ δ / 2 := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu1 : subErrorProb n δ ≤ 1 := by
    rw [subErrorProb_eq_div_four_mul, div_le_one (by linarith)]; linarith
  have hbern := bernoulli_one_sub_mul_le_pow (subErrorProb_nonneg hδ0) hu1 (2 * n)
  rw [show ((2 * n : ℕ) : ℝ) * subErrorProb n δ = δ / 2 by
    rw [subErrorProb_def]; push_cast; field_simp [hn_pos.ne']] at hbern
  exact ⟨by linarith, by linarith [Real.add_one_le_exp (-(δ / 2))]⟩
/-- Probability that $\mathcal{S}_1$ passes to $\mathcal{S}_2$ under distribution $p$. -/
noncomputable def firstMiniChainPassProb (n : ℕ) (δ : ℝ) (p : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    runsDecideH0Prob (firstMiniChainStates n δ) (1 / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))) (p ⟨0, h⟩)
  else 0
@[simp] theorem firstMiniChainPassProb_eq (n : ℕ) [NeZero n] (δ : ℝ) (p : Fin n → ℝ) :
    firstMiniChainPassProb n δ p = runsDecideH0Prob (firstMiniChainStates n δ)
      (1 / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))) (p 0) := by
  simp [firstMiniChainPassProb, NeZero.pos n]
/-- Probability that $\mathcal{S}_1$ rejects $\mathcal{H}_0$ under distribution $p$. -/
noncomputable def firstMiniChainRejectProb (n : ℕ) (δ : ℝ) (p : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    runsDecideH1Prob (firstMiniChainStates n δ) (1 / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))) (p ⟨0, h⟩)
  else 1
@[simp] theorem firstMiniChainRejectProb_eq (n : ℕ) [NeZero n] (δ : ℝ) (p : Fin n → ℝ) :
    firstMiniChainRejectProb n δ p = runsDecideH1Prob (firstMiniChainStates n δ)
      (1 / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))) (p 0) := by
  simp [firstMiniChainRejectProb, NeZero.pos n]
/-- When $p_0 = 0$, $\mathcal{S}_1$ passes to $\mathcal{S}_2$ with probability $0$. -/
theorem firstMiniChainPassProb_of_apply_zero_eq_zero {n : ℕ} [NeZero n] {δ : ℝ}
    {p : Fin n → ℝ} (hp0 : p 0 = 0) : firstMiniChainPassProb n δ p = 0 := by simp [hp0]
/-- Probability that a pairwise mini-chain $\mathcal{S}_j$ testing bias $\theta$ passes. -/
noncomputable def pairMiniChainPassProb (n : ℕ) (ε δ θ : ℝ) : ℝ :=
  runsDecideH1Prob (pairMiniChainStates n ε δ) (1 / 2 + tildeEps ε) (1 / 2 + tildeEps ε / 2) θ
theorem pairMiniChainPassProb_def (n : ℕ) (ε δ θ : ℝ) :
    pairMiniChainPassProb n ε δ θ = runsDecideH1Prob (pairMiniChainStates n ε δ)
      (1 / 2 + tildeEps ε) (1 / 2 + tildeEps ε / 2) θ := by rfl
/-- Probability that a pairwise mini-chain $\mathcal{S}_j$ testing bias $\theta$ rejects. -/
noncomputable def pairMiniChainRejectProb (n : ℕ) (ε δ θ : ℝ) : ℝ :=
  runsDecideH0Prob (pairMiniChainStates n ε δ) (1 / 2 + tildeEps ε) (1 / 2 + tildeEps ε / 2) θ
theorem pairMiniChainRejectProb_def (n : ℕ) (ε δ θ : ℝ) :
    pairMiniChainRejectProb n ε δ θ = runsDecideH0Prob (pairMiniChainStates n ε δ)
      (1 / 2 + tildeEps ε) (1 / 2 + tildeEps ε / 2) θ := by rfl
/-- Overall probability that the $(2n + 1)$-mini-chain machine outputs $\mathcal{H}_0$ under $p$. -/
noncomputable def miniChainAcceptH0Prob (n : ℕ) (ε δ : ℝ) (p : Fin n → ℝ) : ℝ :=
  firstMiniChainPassProb n δ p *
    ∏ i : Fin n,
      (pairMiniChainPassProb n ε δ
          (if h : 0 < n then
            let _ : NeZero n := ⟨Nat.ne_of_gt h⟩; condPairProb p ⟨0, h⟩ (pairPartner i)
          else 0) *
        pairMiniChainPassProb n ε δ
          (if h : 0 < n then
            let _ : NeZero n := ⟨Nat.ne_of_gt h⟩; condPairProb p (pairPartner i) ⟨0, h⟩
          else 0))
/-- Unfolding formula for `miniChainAcceptH0Prob` when `[NeZero n]`. -/
theorem miniChainAcceptH0Prob_def (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ) :
    miniChainAcceptH0Prob n ε δ p =
      firstMiniChainPassProb n δ p *
        ∏ i : Fin n, (pairMiniChainPassProb n ε δ (condPairProb p 0 (pairPartner i)) *
          pairMiniChainPassProb n ε δ (condPairProb p (pairPartner i) 0)) := by
  have h0 : 0 < n := NeZero.pos n
  rw [miniChainAcceptH0Prob]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [h0]
/-- Overall probability that the $(2n + 1)$-mini-chain machine outputs $\mathcal{H}_1$ under $p$. -/
noncomputable def miniChainRejectH0Prob (n : ℕ) (ε δ : ℝ) (p : Fin n → ℝ) : ℝ :=
  1 - miniChainAcceptH0Prob n ε δ p
theorem miniChainRejectH0Prob_def (n : ℕ) (ε δ : ℝ) (p : Fin n → ℝ) :
    miniChainRejectH0Prob n ε δ p = 1 - miniChainAcceptH0Prob n ε δ p := by rfl
/-- Under $n \ge 1$, $\varepsilon > 0$, $0 < \delta < 1$, and $\theta \in [0, 1]$,
`pairMiniChainPassProb n ε δ θ ∈ [0, 1]` and pass + reject probabilities sum to $1$. -/
theorem pairMiniChainPassProb_bounds {n : ℕ} {ε δ θ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ pairMiniChainPassProb n ε δ θ ∧ pairMiniChainPassProb n ε δ θ ≤ 1 ∧
      pairMiniChainRejectProb n ε δ θ + pairMiniChainPassProb n ε δ θ = 1 := by
  rcases pairMiniChain_runs_params hn hε hδ0 hδ1 with ⟨hp0, hp1, hq0, hq1, hN2, _, _⟩
  rw [pairMiniChainPassProb_def, pairMiniChainRejectProb_def]
  exact ⟨runsDecideH1Prob_nonneg_of_mem_Icc hp0 hp1 hq0 hq1 hN2 hθ0 hθ1,
    runsDecideH1Prob_le_one_of_mem_Icc hp0 hp1 hq0 hq1 hN2 hθ0 hθ1,
    runsDecideH0Prob_add_runsDecideH1Prob hp0 hp1 hq0 hq1 hN2 hθ0 hθ1⟩
/-- Under $n \ge 1$, $0 < \delta < 1$, and any probability distribution $p$,
`firstMiniChainPassProb n δ p ∈ [0, 1]` and pass + reject probabilities sum to $1$. -/
theorem firstMiniChainPassProb_bounds {n : ℕ} [NeZero n] {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) {p : Fin n → ℝ} (hp : IsProbDist p) :
    0 ≤ firstMiniChainPassProb n δ p ∧ firstMiniChainPassProb n δ p ≤ 1 ∧
      firstMiniChainPassProb n δ p + firstMiniChainRejectProb n δ p = 1 := by
  rcases firstMiniChain_runs_params hn hδ0 hδ1 with ⟨hp1_pos, hp1_lt, hq1_pos, hq1_lt, hN1, _, _⟩
  have hp0_nonneg := hp.nonneg 0; have hp0_le := isProbDist_apply_le_one hp 0
  rw [firstMiniChainPassProb_eq, firstMiniChainRejectProb_eq]
  exact ⟨runsDecideH0Prob_nonneg_of_mem_Icc _ _ _ hp0_nonneg hp0_le,
    runsDecideH0Prob_le_one_of_mem_Icc hp1_pos hp1_lt hq1_pos hq1_lt hN1 hp0_nonneg hp0_le,
    runsDecideH0Prob_add_runsDecideH1Prob hp1_pos hp1_lt hq1_pos hq1_lt hN1 hp0_nonneg hp0_le⟩
/-- Under `uniformDist n`, $\mathcal{S}_1$ falsely outputs $\mathcal{H}_1$ with probability
$\le \delta / 2$. -/
theorem firstMiniChainRejectProb_uniformDist_le {n : ℕ} [NeZero n] {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    firstMiniChainRejectProb n δ (uniformDist n) ≤ δ / 2 := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases firstMiniChain_params_valid hn with ⟨hK, hp_low, hp_high, hq_eq⟩
  have hu_ge : 1 / (2 * (n : ℝ)) ≤ uniformDist n 0 := by
    rw [uniformDist_apply]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [firstMiniChainRejectProb_eq, firstMiniChainStates_def, ← hq_eq]
  have hle := runsDecideH1Prob_le_half_delta_of_le_one hK hp_low hp_high (half_pos hδ0)
    (by linarith) hu_ge (isProbDist_apply_le_one (isProbDist_uniformDist n) 0)
  linarith
/-- At $\theta = 1 / 2$, each $\mathcal{S}_j$ falsely rejects $\mathcal{H}_0$ with probability
$\le \mathsf{P_e}$. -/
theorem pairMiniChainRejectProb_half_le {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    pairMiniChainRejectProb n ε δ (1 / 2) ≤ subErrorProb n δ := by
  have ht_pos := tildeEps_pos hε
  rcases pairMiniChain_params_valid hε with ⟨hK, hp_low, hp_high, hq_eq⟩
  rw [pairMiniChainRejectProb_def, pairMiniChainStates_def, ← hq_eq]
  have hle := runsDecideH0Prob_le_half_delta_of_nonneg hK hp_low hp_high
    (subErrorProb_pos hn hδ0) (subErrorProb_lt_half hn (hδ1.trans one_lt_two))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by rw [hq_eq]; linarith)
  linarith [subErrorProb_pos hn hδ0]
/-- For $n \ge 1$, $\varepsilon > 0$, $0 < \delta < 1 / 2$, the total Type-I error under
`uniformDist n` is at most $\delta$. -/
theorem miniChainRejectH0Prob_uniformDist_le_delta {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    miniChainRejectH0Prob n ε δ (uniformDist n) ≤ δ := by
  have hδ_lt1 : δ < 1 := by linarith
  have h1_bounds := firstMiniChainPassProb_bounds hn hδ0 hδ_lt1 (isProbDist_uniformDist n)
  have h1_rej := firstMiniChainRejectProb_uniformDist_le hn hδ0 hδ_lt1
  have h2_bounds := pairMiniChainPassProb_bounds hn hε hδ0 hδ_lt1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h2_rej := pairMiniChainRejectProb_half_le hn hε hδ0 hδ_lt1
  have hpe_le1 : 0 ≤ 1 - subErrorProb n δ := by
    linarith [subErrorProb_lt_half hn (hδ_lt1.trans one_lt_two)]
  have hprod_eq : (∏ i : Fin n,
      (pairMiniChainPassProb n ε δ (condPairProb (uniformDist n) 0 (pairPartner i)) *
        pairMiniChainPassProb n ε δ (condPairProb (uniformDist n) (pairPartner i) 0))) =
      (pairMiniChainPassProb n ε δ (1 / 2)) ^ (2 * n) := by
    have hfactor (i : Fin n) :
        pairMiniChainPassProb n ε δ (condPairProb (uniformDist n) 0 (pairPartner i)) *
          pairMiniChainPassProb n ε δ (condPairProb (uniformDist n) (pairPartner i) 0) =
          (pairMiniChainPassProb n ε δ (1 / 2)) ^ 2 := by
      rw [condPairProb_uniformDist, condPairProb_uniformDist, sq]
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have h2_ge : 1 - subErrorProb n δ ≤ pairMiniChainPassProb n ε δ (1 / 2) := by
    linarith [h2_bounds.2.2, h2_rej]
  have hpow_ge := pow_le_pow_left₀ hpe_le1 h2_ge (2 * n)
  have hpow_le1 := pow_le_one₀ h2_bounds.1 h2_bounds.2.1 (n := 2 * n)
  have heq17 := (one_sub_one_sub_subErrorProb_pow_le hn hδ0.le (by linarith)).1
  rw [miniChainRejectH0Prob_def, miniChainAcceptH0Prob_def, hprod_eq]
  set P1 := firstMiniChainPassProb n δ (uniformDist n)
  set P2 := (pairMiniChainPassProb n ε δ (1 / 2)) ^ (2 * n)
  have : 0 ≤ (1 - P1) * (1 - P2) := mul_nonneg (by linarith [h1_bounds.2.1]) (by linarith)
  linarith [h1_bounds.2.2]
/-- Whenever $\frac{1}{2} + \tilde{\varepsilon} \le \theta \le 1$, the pairwise mini-chain passes
with probability at most $\mathsf{P_e}$. -/
theorem pairMiniChainPassProb_le_subErrorProb_of_ge {n : ℕ} {ε δ θ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθ_low : 1 / 2 + tildeEps ε ≤ θ) (hθ_high : θ ≤ 1) :
    pairMiniChainPassProb n ε δ θ ≤ subErrorProb n δ := by
  rcases pairMiniChain_params_valid hε with ⟨hK, hp_low, hp_high, hq_eq⟩
  rw [pairMiniChainPassProb_def, pairMiniChainStates_def, ← hq_eq]
  have hle := runsDecideH1Prob_le_half_delta_of_le_one hK hp_low hp_high
    (subErrorProb_pos hn hδ0) (subErrorProb_lt_half hn (hδ1.trans one_lt_two)) hθ_low hθ_high
  linarith [subErrorProb_pos hn hδ0]
private theorem prod_le_apply_of_mem_Icc {α : Type*} {s : Finset α}
    {f : α → ℝ} {a : α} (ha : a ∈ s) (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have hprod : ∏ x ∈ s.erase a, f x ≤ 1 := Finset.prod_le_one₀
    (fun x hx ↦ h0 x (Finset.mem_of_mem_erase hx)) (fun x hx ↦ h1 x (Finset.mem_of_mem_erase hx))
  exact (mul_le_mul_of_nonneg_left hprod (h0 a ha)).trans_eq (mul_one _)
/-- For $n \ge 1$, $\varepsilon > 0$, $0 < \delta < 1$, and any
$p \in \mathrm{altHypothesisSet}\ n\ \varepsilon$, the probability of falsely outputting
$\mathcal{H}_0$ is at most $\mathsf{P_e}$. -/
theorem miniChainAcceptH0Prob_le_subErrorProb_of_mem_altHypothesisSet
    {n : ℕ} [NeZero n] {ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p : Fin n → ℝ} (hp : p ∈ altHypothesisSet n ε) :
    miniChainAcceptH0Prob n ε δ p ≤ subErrorProb n δ := by
  rcases mem_altHypothesisSet_iff.mp hp with ⟨hp_prob, htv⟩
  obtain ⟨i₀, hi₀_ne, _, hbias⟩ := lem_biased hp_prob hε.le htv
  have h1_bounds := firstMiniChainPassProb_bounds hn hδ0 hδ1 hp_prob
  have hpb (a b : Fin n) := pairMiniChainPassProb_bounds hn hε hδ0 hδ1
    (condPairProb_nonneg (hp_prob.nonneg a) (hp_prob.nonneg b))
    (condPairProb_le_one (hp_prob.nonneg a) (hp_prob.nonneg b))
  have hfactor_bounds (i : Fin n) :
      0 ≤ pairMiniChainPassProb n ε δ (condPairProb p 0 (pairPartner i)) *
          pairMiniChainPassProb n ε δ (condPairProb p (pairPartner i) 0) ∧
        pairMiniChainPassProb n ε δ (condPairProb p 0 (pairPartner i)) *
          pairMiniChainPassProb n ε δ (condPairProb p (pairPartner i) 0) ≤ 1 := by
    have hb1 := hpb 0 (pairPartner i); have hb2 := hpb (pairPartner i) 0
    exact ⟨mul_nonneg hb1.1 hb2.1, by nlinarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]⟩
  have hprod_le_single := prod_le_apply_of_mem_Icc (Finset.mem_univ i₀)
    (fun i _ ↦ (hfactor_bounds i).1) (fun i _ ↦ (hfactor_bounds i).2)
  rw [pairPartner_of_ne_zero hi₀_ne] at hprod_le_single
  have hb1_i0 := hpb 0 i₀; have hb2_i0 := hpb i₀ 0
  have hsingle_le : pairMiniChainPassProb n ε δ (condPairProb p 0 i₀) *
      pairMiniChainPassProb n ε δ (condPairProb p i₀ 0) ≤ subErrorProb n δ := by
    rcases lt_max_iff.mp hbias with h0 | hi0
    · have hle := pairMiniChainPassProb_le_subErrorProb_of_ge hn hε hδ0 hδ1 h0.le
        (condPairProb_le_one (hp_prob.nonneg 0) (hp_prob.nonneg i₀))
      nlinarith [hb1_i0.1, hb2_i0.2.1]
    · have hle := pairMiniChainPassProb_le_subErrorProb_of_ge hn hε hδ0 hδ1 hi0.le
        (condPairProb_le_one (hp_prob.nonneg i₀) (hp_prob.nonneg 0))
      nlinarith [hb2_i0.1, hb1_i0.2.1]
  rw [miniChainAcceptH0Prob_def]
  have hprod_nonneg := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hfactor_bounds i).1
  nlinarith [h1_bounds.2.1, hprod_le_single, hsingle_le]
/-- Strict Type-II error bound `< δ` for any $p \in \mathrm{altHypothesisSet}\ n\ \varepsilon$. -/
theorem miniChainAcceptH0Prob_lt_delta_of_mem_altHypothesisSet
    {n : ℕ} [NeZero n] {ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p : Fin n → ℝ} (hp : p ∈ altHypothesisSet n ε) : miniChainAcceptH0Prob n ε δ p < δ :=
  (miniChainAcceptH0Prob_le_subErrorProb_of_mem_altHypothesisSet hn hε hδ0 hδ1 hp).trans_lt
    (subErrorProb_lt_delta hn hδ0)

/-! ### 2. Automaton Absorption Bridge for `miniChainTester` -/

/-- Effective conditional bias parameter $\theta_j$ tested by pairwise mini-chain $j$. -/
noncomputable def pairChainTheta {n : ℕ} [NeZero n] (p : Fin n → ℝ) (j : Fin (2 * n)) : ℝ :=
  if j.val % 2 = 0 then condPairProb p 0 (pairPartner ⟨j.val / 2, by omega⟩)
  else condPairProb p (pairPartner ⟨j.val / 2, by omega⟩) 0
/-- Pass probability of pairwise mini-chain $j \in \mathrm{Fin}\,(2n)$ under distribution $p$. -/
noncomputable def singlePairPassProb (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ)
    (j : Fin (2 * n)) : ℝ := pairMiniChainPassProb n ε δ (pairChainTheta p j)
/-- Product of pass probabilities of all pairwise mini-chains $k$ with $j \le k$. -/
noncomputable def pairPassSuffixProd (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ j ≤ k.val), singlePairPassProb n ε δ p k
private theorem pairPassSuffixProd_two_mul (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ) :
    pairPassSuffixProd n ε δ p (2 * n) = 1 := by
  rw [pairPassSuffixProd]
  have hemp : Finset.univ.filter (fun k : Fin (2 * n) ↦ 2 * n ≤ k.val) = ∅ := by
    ext k; simp [Nat.not_le.mpr k.isLt]
  rw [hemp, Finset.prod_empty]
private theorem pairPassSuffixProd_eq_mul_succ (n : ℕ) [NeZero n] (ε δ : ℝ)
    (p : Fin n → ℝ) (j : Fin (2 * n)) :
    pairPassSuffixProd n ε δ p j.val =
      singlePairPassProb n ε δ p j * pairPassSuffixProd n ε δ p (j.val + 1) := by
  rw [pairPassSuffixProd, pairPassSuffixProd]
  have hmem : j ∉ Finset.univ.filter (fun k : Fin (2 * n) ↦ j.val + 1 ≤ k.val) := by simp
  have hins : Finset.univ.filter (fun k : Fin (2 * n) ↦ j.val ≤ k.val) =
      insert j (Finset.univ.filter (fun k : Fin (2 * n) ↦ j.val + 1 ≤ k.val)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hins, Finset.prod_insert hmem]
private def finProdBoolEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun q := ⟨2 * q.1.val + if q.2 then 1 else 0, by cases q.2 <;> dsimp <;> omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
  left_inv q := by
    rcases q with ⟨i, b⟩; cases b
    · exact Prod.ext (by ext; dsimp; omega) (decide_eq_false_iff_not.mpr (by dsimp; omega))
    · exact Prod.ext (by ext; dsimp; omega) (decide_eq_true_eq.mpr (by dsimp; omega))
  right_inv j := by ext; dsimp; by_cases h : j.val % 2 = 1 <;> simp [h] <;> omega
private theorem pairPassSuffixProd_zero (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ) :
    pairPassSuffixProd n ε δ p 0 =
      ∏ i : Fin n, (pairMiniChainPassProb n ε δ (condPairProb p 0 (pairPartner i)) *
        pairMiniChainPassProb n ε δ (condPairProb p (pairPartner i) 0)) := by
  rw [pairPassSuffixProd]
  have huniv : Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 ≤ k.val) = Finset.univ := by ext k; simp
  rw [huniv, ← Equiv.prod_comp (finProdBoolEquiv n) (singlePairPassProb n ε δ p),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  have h0 : ((finProdBoolEquiv n (i, false)).val) % 2 = 0 := by dsimp [finProdBoolEquiv]; omega
  have h1 : ((finProdBoolEquiv n (i, true)).val) % 2 ≠ 0 := by dsimp [finProdBoolEquiv]; omega
  have hd0 : (⟨(finProdBoolEquiv n (i, false)).val / 2, by omega⟩ : Fin n) = i := by
    ext; dsimp [finProdBoolEquiv]; omega
  have hd1 : (⟨(finProdBoolEquiv n (i, true)).val / 2, by omega⟩ : Fin n) = i := by
    ext; dsimp [finProdBoolEquiv]; omega
  dsimp [singlePairPassProb, pairChainTheta]; simp only [h0, ↓reduceIte, hd0, h1, hd1]
/-- Exact state-by-state harmonic probability of absorbing in $\mathcal{H}_0$ under $p$. -/
noncomputable def miniChainHarmonicH0 (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ) :
    MiniChainState n ε δ → ℝ
  | .chain1 s =>
    runsStateAbsorbH0 (firstMiniChainStates n δ) (sInit1 n δ) (p 0) (s.val + 1) *
      pairPassSuffixProd n ε δ p 0
  | .pairChain j s =>
    (1 - runsStateAbsorbH0 (pairMiniChainStates n ε δ) (sInit2 n ε δ)
        (pairChainTheta p j) (s.val + 1)) * pairPassSuffixProd n ε δ p (j.val + 1)
/-- At `miniChainInit n ε δ`, `miniChainHarmonicH0` equals `miniChainAcceptH0Prob n ε δ p`. -/
theorem miniChainHarmonicH0_init {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (p : Fin n → ℝ) :
    miniChainHarmonicH0 n ε δ p (miniChainInit n ε δ) = miniChainAcceptH0Prob n ε δ p := by
  rcases firstMiniChain_runs_params hn hδ0 hδ1 with ⟨_, _, _, _, _, hs1, hs2⟩
  rw [miniChainInit_eq]; dsimp [miniChainHarmonicH0]
  rw [firstMiniChainStartFin_val_add_one hn hδ0 hδ1, runsStateAbsorbH0_start hs1 hs2,
    pairPassSuffixProd_zero, miniChainAcceptH0Prob_def, firstMiniChainPassProb_eq,
    runsDecideH0Prob_def, runsOnesTarget_def, runsZerosTarget_def, sInit1_def]
private theorem miniChainHarmonicH0_pairChain_start {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p : Fin n → ℝ} (hp : IsProbDist p) (j : Fin (2 * n)) :
    miniChainHarmonicH0 n ε δ p (.pairChain j (pairMiniChainStartFin n ε δ)) =
      pairPassSuffixProd n ε δ p j.val := by
  rcases pairMiniChain_runs_params hn hε hδ0 hδ1 with ⟨hp0, hp1, hq0, hq1, hN2, _, _⟩
  have hθ0 : 0 ≤ pairChainTheta p j := by
    dsimp [pairChainTheta]; split_ifs <;> exact condPairProb_nonneg (hp.nonneg _) (hp.nonneg _)
  have hθ1 : pairChainTheta p j ≤ 1 := by
    dsimp [pairChainTheta]; split_ifs <;> exact condPairProb_le_one (hp.nonneg _) (hp.nonneg _)
  dsimp [miniChainHarmonicH0]
  rw [pairMiniChainStartFin_val_add_one hn hε hδ0 hδ1, sInit2_def,
    one_sub_runsStateAbsorbH0_start_eq_runsDecideH1Prob hp0 hp1 hq0 hq1 hN2 hθ0 hθ1]
  exact (pairPassSuffixProd_eq_mul_succ n ε δ p j).symm
private theorem sum_mul_beq_zero {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : IsProbDist p)
    (g : Bool → ℝ) : ∑ m : Fin n, p m * g (m == 0) = p 0 * g true + (1 - p 0) * g false := by
  have hpt (m : Fin n) : p m * g (m == 0) =
      p m * g false + if m = 0 then p m * (g true - g false) else 0 := by
    by_cases hm : m = 0
    · subst hm; simp; ring
    · simp only [hm, beq_false_of_ne hm, ↓reduceIte]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one,
    Finset.sum_ite_eq' Finset.univ (0 : Fin n)]; simp only [Finset.mem_univ, ↓reduceIte]; ring
private theorem sum_mul_pair_ite {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : IsProbDist p)
    {i : Fin n} (hi : i ≠ 0) (a b c : ℝ) :
    ∑ m : Fin n, p m * (if m = 0 then a else if m = i then b else c) =
      p 0 * a + p i * b + (1 - (p 0 + p i)) * c := by
  have hpt (m : Fin n) : p m * (if m = 0 then a else if m = i then b else c) =
      p m * c + (if m = 0 then p m * (a - c) else 0) +
        (if m = i then p m * (b - c) else 0) := by
    split_ifs with hm0 hmi hmi
    · exact absurd (hmi.symm.trans hm0) hi
    · ring
    · ring
    · ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one,
    Finset.sum_ite_eq' Finset.univ (0 : Fin n), Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]; ring
/-- When $2 \le n$, $\varepsilon > 0$, $0 < \delta < 1$, and $p$ is a probability distribution with
$p_0 > 0$, `miniChainHarmonicH0 n ε δ p` is harmonic for `miniChainStep n ε δ` under $p$. -/
theorem miniChainHarmonicH0_step {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p : Fin n → ℝ} (hp : IsProbDist p) (hp0 : 0 < p 0) (st : MiniChainState n ε δ) :
    ∑ m : Fin n, p m * miniChainHarmonicH0 n ε δ p (miniChainStep n ε δ st m) =
      miniChainHarmonicH0 n ε δ p st := by
  have hn1 : 1 ≤ n := by omega
  match st with
  | .chain1 s =>
    rcases firstMiniChain_runs_params hn1 hδ0 hδ1 with ⟨_, _, _, _, hN1, hs1, hs2⟩
    have hstep_val (m : Fin n) :
        miniChainHarmonicH0 n ε δ p (miniChainStep n ε δ (.chain1 s) m) =
          runsStateAbsorbH0 (firstMiniChainStates n δ) (sInit1 n δ) (p 0)
            (runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) (m == 0)) *
            pairPassSuffixProd n ε δ p 0 := by
      have hb := runsStepNat_bounds hs1 hs2 (x := s.val + 1) (m == 0)
      rw [miniChainStep_chain1]; dsimp only []; split_ifs with hge
      · rw [show runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) (m == 0) =
          firstMiniChainStates n δ by omega, runsStateAbsorbH0_self_of_two_le (by omega), one_mul]
        exact miniChainHarmonicH0_pairChain_start hn1 hε hδ0 hδ1 hp ⟨0, by omega⟩
      · dsimp [miniChainHarmonicH0]
        rw [show min (runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) (m == 0) - 1)
          (firstMiniChainStates n δ - 1) + 1 =
          runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) (m == 0) by omega]
    simp_rw [hstep_val]
    rw [sum_mul_beq_zero hp (fun b ↦ runsStateAbsorbH0 (firstMiniChainStates n δ) (sInit1 n δ)
      (p 0) (runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) b) *
      pairPassSuffixProd n ε δ p 0)]
    have hharm := runsStateAbsorbH0_harmonic_all hs1 hs2 (s.val + 1)
      (hp.nonneg 0) (isProbDist_apply_le_one hp 0)
    dsimp [miniChainHarmonicH0]; linear_combination -(pairPassSuffixProd n ε δ p 0) * hharm
  | .pairChain j s =>
    let i' : Fin n := pairPartner ⟨j.val / 2, by omega⟩
    have hi'_ne : i' ≠ 0 := pairPartner_ne_zero hn _
    rcases pairMiniChain_runs_params hn1 hε hδ0 hδ1 with ⟨_, _, _, _, hN2, hs1, hs2⟩
    have hstep_active (m : Fin n) (hm : m = 0 ∨ m = i') :
        miniChainHarmonicH0 n ε δ p (miniChainStep n ε δ (.pairChain j s) m) =
          (1 - runsStateAbsorbH0 (pairMiniChainStates n ε δ) (sInit2 n ε δ) (pairChainTheta p j)
              (runsStepNat (pairMiniChainStates n ε δ) (sInit2 n ε δ)
                (s.val + 1) (pairChainBit j m))) *
            pairPassSuffixProd n ε δ p (j.val + 1) := by
      have hb := runsStepNat_bounds hs1 hs2 (x := s.val + 1) (pairChainBit j m)
      have hcond : m = 0 ∨ m = pairPartner ⟨j.val / 2, by omega⟩ := hm
      simp only [miniChainStep_pairChain, hcond, ↓reduceIte]; split_ifs with hle1 hlt
      · rw [show runsStepNat (pairMiniChainStates n ε δ) (sInit2 n ε δ) (s.val + 1)
          (pairChainBit j m) = 1 by omega, runsStateAbsorbH0_one, sub_zero, one_mul]
        exact miniChainHarmonicH0_pairChain_start hn1 hε hδ0 hδ1 hp ⟨j.val + 1, hlt⟩
      · rw [show runsStepNat (pairMiniChainStates n ε δ) (sInit2 n ε δ) (s.val + 1)
          (pairChainBit j m) = 1 by omega]; rfl
      · dsimp [miniChainHarmonicH0]
        rw [show min (runsStepNat (pairMiniChainStates n ε δ) (sInit2 n ε δ)
          (s.val + 1) (pairChainBit j m) - 1) (pairMiniChainStates n ε δ - 1) + 1 =
          runsStepNat (pairMiniChainStates n ε δ) (sInit2 n ε δ)
            (s.val + 1) (pairChainBit j m) by omega]
    have hite :
        (∑ m : Fin n, p m * miniChainHarmonicH0 n ε δ p (miniChainStep n ε δ (.pairChain j s) m)) =
          ∑ m : Fin n, p m *
            (if m = 0 then miniChainHarmonicH0 n ε δ p (miniChainStep n ε δ (.pairChain j s) 0)
            else if m = i' then
              miniChainHarmonicH0 n ε δ p (miniChainStep n ε δ (.pairChain j s) i')
            else miniChainHarmonicH0 n ε δ p (.pairChain j s)) :=
      Finset.sum_congr rfl fun m _ ↦ by
        split_ifs with hm0 hmi
        · rw [hm0]
        · rw [hmi]
        · rw [miniChainStep_pairChain_self_loop n ε δ j s m hm0 hmi]
    rw [hite, sum_mul_pair_ite hp hi'_ne, hstep_active 0 (Or.inl rfl), hstep_active i' (Or.inr rfl),
      pairChainBit_def, pairChainBit_def]
    dsimp only [miniChainHarmonicH0, pairChainTheta]
    have h0_ne : (i' == (0 : Fin n)) = false := beq_false_of_ne hi'_ne
    have h0_ne' : ((0 : Fin n) == pairPartner ⟨j.val / 2, by omega⟩) = false :=
      beq_false_of_ne hi'_ne.symm
    have hi_self : (i' == pairPartner ⟨j.val / 2, by omega⟩) = true := beq_self_eq_true i'
    by_cases hj : j.val % 2 = 0
    · simp only [hj, ↓reduceIte, beq_self_eq_true, h0_ne]
      have hlazy := lazy_runsStateAbsorb_harmonic (hp.nonneg 0) (hp.nonneg i')
        (add_pos_of_pos_of_nonneg hp0 (hp.nonneg i')) hs1 hs2 (s.val + 1)
      linear_combination (pairPassSuffixProd n ε δ p (j.val + 1)) * hlazy
    · simp only [hj, ↓reduceIte, hi_self, h0_ne']
      have hlazy := lazy_runsStateAbsorb_harmonic (hp.nonneg i') (hp.nonneg 0)
        (add_pos_of_nonneg_of_pos (hp.nonneg i') hp0) hs1 hs2 (s.val + 1)
      linear_combination (pairPassSuffixProd n ε δ p (j.val + 1)) * hlazy
private theorem isMiniChainAbs_harmonic_eq (n : ℕ) [NeZero n] (ε δ : ℝ) (p : Fin n → ℝ)
    {st : MiniChainState n ε δ} (hst : IsMiniChainAbs n ε δ st) :
    miniChainHarmonicH0 n ε δ p st = if miniChainDecide n ε δ st = false then 1 else 0 := by
  match st with
  | .chain1 s =>
    rw [isMiniChainAbs_chain1_iff] at hst
    rw [miniChainDecide_chain1]; dsimp [miniChainHarmonicH0]; rw [hst]; simp
  | .pairChain j s =>
    rw [isMiniChainAbs_pairChain_iff] at hst
    rcases hst with htop | ⟨hj, h0⟩
    · have hN2 := three_le_pairMiniChainStates n ε δ
      have hs : s = ⟨pairMiniChainStates n ε δ - 1,
          Nat.sub_lt (NeZero.pos _) Nat.zero_lt_one⟩ := Fin.ext htop
      subst hs; rw [(miniChainStep_pairChain_absorb_H1 n ε δ j 0).2]; dsimp [miniChainHarmonicH0]
      rw [show pairMiniChainStates n ε δ - 1 + 1 = pairMiniChainStates n ε δ by omega,
        runsStateAbsorbH0_self_of_two_le (by omega)]; simp
    · have hs : s = ⟨0, NeZero.pos _⟩ := Fin.ext h0
      subst hs; rw [(miniChainStep_pairChain_final_absorb_H0 n ε δ j hj 0).2]
      dsimp [miniChainHarmonicH0]; rw [hj, pairPassSuffixProd_two_mul]; simp
private noncomputable def zeroCaseHarmonic (n : ℕ) (ε δ : ℝ) : MiniChainState n ε δ → ℝ
  | .chain1 s => if s.val + 1 < firstMiniChainStates n δ then 0 else 1
  | .pairChain _ _ => 1
/-- For $n \ge 2$, $\varepsilon > 0$, $0 < \delta < 1$, and any probability distribution $p$, the
asymptotic decision probabilities of `miniChainTester n ε δ` equal `miniChainAcceptH0Prob n ε δ p`
and `miniChainRejectH0Prob n ε δ p`. -/
theorem miniChainTester_asymptoticDecisionProb_eq {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {p : Fin n → ℝ} (hp : IsProbDist p) :
    ((miniChainTester n ε δ).toRandTester).asymptoticDecisionProb p false =
        miniChainAcceptH0Prob n ε δ p ∧
      ((miniChainTester n ε δ).toRandTester).asymptoticDecisionProb p true =
        miniChainRejectH0Prob n ε δ p := by
  have hn1 : 1 ≤ n := by omega
  rcases eq_or_lt_of_le (hp.nonneg 0) with hp0_zero | hp0_pos
  · have hp0 : p 0 = 0 := hp0_zero.symm
    have hacc0 : miniChainAcceptH0Prob n ε δ p = 0 := by
      rw [miniChainAcceptH0Prob_def, firstMiniChainPassProb_of_apply_zero_eq_zero hp0, zero_mul]
    have hrej1 : miniChainRejectH0Prob n ε δ p = 1 := by
      rw [miniChainRejectH0Prob_def, hacc0, sub_zero]
    rw [hacc0, hrej1]
    refine (miniChainTester n ε δ).asymptoticDecisionProb_eq_zero_of_harmonic_upper hp
      (fun i ↦ zeroCaseHarmonic n ε δ ((miniChainStateEquivFin n ε δ).symm i))
      (fun i ↦ ?_) ?_ (fun i ↦ ?_) (fun i hdec ↦ ?_)
    · simp only [miniChainTester_step, Equiv.symm_apply_apply]
      match (miniChainStateEquivFin n ε δ).symm i with
      | .pairChain j s =>
        have h1 (m : Fin n) :
            zeroCaseHarmonic n ε δ (miniChainStep n ε δ (.pairChain j s) m) = 1 := by
          rw [miniChainStep_pairChain]; dsimp only []; split_ifs <;> rfl
        simp_rw [h1, mul_one, hp.sum_eq_one]; rfl
      | .chain1 s =>
        rcases firstMiniChain_runs_params hn1 hδ0 hδ1 with ⟨_, _, _, _, _, hs1, hs2⟩
        have hstep_b (m : Fin n) :
            zeroCaseHarmonic n ε δ (miniChainStep n ε δ (.chain1 s) m) =
              if firstMiniChainStates n δ ≤
                runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) (m == 0)
              then 1 else 0 := by
          have hb := runsStepNat_bounds hs1 hs2 (x := s.val + 1) (m == 0)
          rw [miniChainStep_chain1]; dsimp only []; split_ifs with hge
          · rfl
          · dsimp [zeroCaseHarmonic]
            simp only [show min (runsStepNat (firstMiniChainStates n δ) (sInit1 n δ)
              (s.val + 1) (m == 0) - 1) (firstMiniChainStates n δ - 1) + 1 <
              firstMiniChainStates n δ by omega, ↓reduceIte]
        simp_rw [hstep_b]
        rw [sum_mul_beq_zero hp (fun b ↦ if firstMiniChainStates n δ ≤
          runsStepNat (firstMiniChainStates n δ) (sInit1 n δ) (s.val + 1) b then 1 else 0)]
        rw [hp0, zero_mul, sub_zero, zero_add, one_mul]; dsimp [zeroCaseHarmonic]
        by_cases hlt : s.val + 1 < firstMiniChainStates n δ
        · simp only [hlt, Nat.not_le.mpr (runsStepNat_false_lt hs1 hs2 hlt), ↓reduceIte]
        · rw [show s.val + 1 = firstMiniChainStates n δ by have := s.isLt; omega,
            runsStepNat_self_of_two_le (by omega : 2 ≤ firstMiniChainStates n δ)]; simp
    · rw [miniChainTester_sInit, Equiv.symm_apply_apply, miniChainInit_eq]
      rcases firstMiniChain_runs_params hn1 hδ0 hδ1 with ⟨_, _, _, _, _, _, hs2⟩
      dsimp [zeroCaseHarmonic]; rw [firstMiniChainStartFin_val_add_one hn1 hδ0 hδ1]
      simp only [show sInit1 n δ < firstMiniChainStates n δ by omega, ↓reduceIte]
    · match (miniChainStateEquivFin n ε δ).symm i with
      | .chain1 _ => dsimp [zeroCaseHarmonic]; split_ifs <;> norm_num
      | .pairChain _ _ => dsimp [zeroCaseHarmonic]; norm_num
    · rw [miniChainTester_decide] at hdec
      match hst : (miniChainStateEquivFin n ε δ).symm i with
      | .chain1 _ => rw [hst, miniChainDecide_chain1] at hdec; contradiction
      | .pairChain _ _ => dsimp [zeroCaseHarmonic]; exact le_rfl
  · obtain ⟨K, hK⟩ := exists_isMiniChainAbs_iterate_step0 (ε := ε) hn hε hδ0 hδ1
    have hinit : miniChainHarmonicH0 n ε δ p
        ((miniChainStateEquivFin n ε δ).symm (miniChainTester n ε δ).sInit) =
        miniChainAcceptH0Prob n ε δ p := by
      rw [miniChainTester_sInit, Equiv.symm_apply_apply]
      exact miniChainHarmonicH0_init hn1 hδ0 hδ1 p
    have hiter (k : ℕ) (i : Fin (totalMiniChainStates n ε δ)) :
        (miniChainStateEquivFin n ε δ).symm (((fun x ↦ (miniChainTester n ε δ).step x 0)^[k]) i) =
          ((fun x ↦ miniChainStep n ε δ x 0)^[k]) ((miniChainStateEquivFin n ε δ).symm i) := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
          miniChainTester_step, Equiv.symm_apply_apply]
    have hres := (miniChainTester n ε δ).asymptoticDecisionProb_eq_of_harmonic hp
      (fun i ↦ miniChainHarmonicH0 n ε δ p ((miniChainStateEquivFin n ε δ).symm i))
      (fun i ↦ by
        simp only [miniChainTester_step, Equiv.symm_apply_apply]
        exact miniChainHarmonicH0_step hn hε hδ0 hδ1 hp hp0_pos
          ((miniChainStateEquivFin n ε δ).symm i))
      (fun i ↦ IsMiniChainAbs n ε δ ((miniChainStateEquivFin n ε δ).symm i))
      (fun i hi m ↦ by
        rw [miniChainTester_step, isMiniChainAbs_step n ε δ hi m, Equiv.apply_symm_apply])
      (fun i hi ↦ by rw [miniChainTester_decide]; exact isMiniChainAbs_harmonic_eq n ε δ p hi)
      hp0_pos (K := K)
      (fun i ↦ by rw [hiter K i]; exact hK ((miniChainStateEquivFin n ε δ).symm i))
    rw [hinit, ← miniChainRejectH0Prob_def] at hres; exact hres
/-- `(miniChainTester n ε δ).errorProbH0` equals `miniChainRejectH0Prob n ε δ (uniformDist n)`. -/
theorem miniChainTester_errorProbH0_eq {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (miniChainTester n ε δ).errorProbH0 = miniChainRejectH0Prob n ε δ (uniformDist n) := by
  rw [DetUniformityTester.errorProbH0_def, RandUniformityTester.errorProbH0_def]
  exact (miniChainTester_asymptoticDecisionProb_eq hn hε hδ0 hδ1 (isProbDist_uniformDist n)).2
/-- For $n \ge 2$, $\varepsilon > 0$, $0 < \delta < 1 / 2$, `(miniChainTester n ε δ).errorProbH0 ≤
δ`. -/
theorem miniChainTester_errorProbH0_le_delta {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (miniChainTester n ε δ).errorProbH0 ≤ δ := by
  rw [miniChainTester_errorProbH0_eq hn hε hδ0 (by linarith)]
  exact miniChainRejectH0Prob_uniformDist_le_delta (by omega) hε hδ0 hδ1
/-- For every $p \in \mathrm{altHypothesisSet}\ n\ \varepsilon$ ($n \ge 2$, $\varepsilon > 0$,
$0 < \delta < 1$), the Type-II error under $p$ is at most $\mathsf{P_e} < \delta$. -/
theorem miniChainTester_asymptoticDecisionProb_false_le_of_mem_altHypothesisSet
    {n : ℕ} [NeZero n] {ε δ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p : Fin n → ℝ} (hp : p ∈ altHypothesisSet n ε) :
    ((miniChainTester n ε δ).toRandTester).asymptoticDecisionProb p false ≤ subErrorProb n δ ∧
      ((miniChainTester n ε δ).toRandTester).asymptoticDecisionProb p false < δ := by
  have hp_prob := (mem_altHypothesisSet_iff.mp hp).1
  rw [(miniChainTester_asymptoticDecisionProb_eq hn hε hδ0 hδ1 hp_prob).1]
  exact ⟨miniChainAcceptH0Prob_le_subErrorProb_of_mem_altHypothesisSet (by omega) hε hδ0 hδ1 hp,
    miniChainAcceptH0Prob_lt_delta_of_mem_altHypothesisSet (by omega) hε hδ0 hδ1 hp⟩
/-- For $n \ge 2$, $\varepsilon > 0$, $0 < \delta < 1$, `(miniChainTester n ε δ).errorProbH1 ε ≤
subErrorProb n δ < δ`. -/
theorem miniChainTester_errorProbH1_le_subErrorProb
    {n : ℕ} [NeZero n] {ε δ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (miniChainTester n ε δ).errorProbH1 ε ≤ subErrorProb n δ ∧
      (miniChainTester n ε δ).errorProbH1 ε < δ := by
  have hn1 : 1 ≤ n := by omega
  have hle : (miniChainTester n ε δ).errorProbH1 ε ≤ subErrorProb n δ := by
    rw [DetUniformityTester.errorProbH1_def, RandUniformityTester.errorProbH1_def]
    refine Real.sSup_le ?_ (subErrorProb_pos hn1 hδ0).le
    rintro _ ⟨p, hp, rfl⟩
    exact (miniChainTester_asymptoticDecisionProb_false_le_of_mem_altHypothesisSet
      hn hε hδ0 hδ1 hp).1
  exact ⟨hle, hle.trans_lt (subErrorProb_lt_delta hn1 hδ0)⟩

/-! ### 3. Degenerate $n = 1$ Tester and Minimax Memory Complexity Upper Bounds -/

/-- Trivial $1$-state deterministic tester on $\mathrm{Fin}\,n$ that always decides `false`. -/
def trivialOneStateTester (n : ℕ) : DetUniformityTester 1 n where
  sInit := 0
  step _ _ := 0
  decide _ := false
theorem trivialOneStateTester_def (n : ℕ) :
    trivialOneStateTester n = { sInit := 0, step := fun _ _ ↦ 0, decide := fun _ ↦ false } := by rfl
@[simp] theorem trivialOneStateTester_decide (n : ℕ) (s : Fin 1) :
    (trivialOneStateTester n).decide s = false := by rfl
/-- Because `trivialOneStateTester n` never outputs `true`, its asymptotic Type-I error is $0$. -/
theorem trivialOneStateTester_errorProbH0 (n : ℕ) :
    (trivialOneStateTester n).errorProbH0 = 0 := by
  rw [DetUniformityTester.errorProbH0_def, RandUniformityTester.errorProbH0_def,
    RandUniformityTester.asymptoticDecisionProb_def]
  have hces : (fun N : ℕ ↦
      (trivialOneStateTester n).toRandTester.cesaroDecisionProb (uniformDist n) true N) =
      fun _ ↦ 0 := by
    ext N
    simp [RandUniformityTester.cesaroDecisionProb_def, RandUniformityTester.stepDecisionProb_def]
  rw [hces]; exact tendsto_const_nhds.limUnder_eq
/-- For $n = 1$ and $\varepsilon \ge 0$, `altHypothesisSet 1 ε` is empty. -/
theorem altHypothesisSet_one_eq_empty {ε : ℝ} (hε : 0 ≤ ε) : altHypothesisSet 1 ε = ∅ := by
  ext q; simp only [mem_altHypothesisSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq; have hq0 : q 0 = 1 := by rw [← hq.sum_eq_one, Fin.sum_univ_one]
  rw [tvDistVec_apply, Fin.sum_univ_one, hq0, uniformDist_apply]; norm_num; linarith
/-- For $n = 1$ and $\varepsilon \ge 0$, `(trivialOneStateTester 1).errorProbH1 ε = 0`. -/
theorem trivialOneStateTester_errorProbH1_one {ε : ℝ} (hε : 0 ≤ ε) :
    (trivialOneStateTester 1).errorProbH1 ε = 0 := by
  rw [DetUniformityTester.errorProbH1_def, RandUniformityTester.errorProbH1_def,
    altHypothesisSet_one_eq_empty hε, Set.image_empty, Real.sSup_empty]
/-- For $n = 1$, $\varepsilon \ge 0$, and $\delta \ge 0$, `detMinimaxMemory 1 ε δ ≤ 1` and
`randMinimaxMemory 1 ε δ ≤ 1`. -/
theorem minimaxMemory_one_le_one {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    detMinimaxMemory 1 ε δ ≤ 1 ∧ randMinimaxMemory 1 ε δ ≤ 1 := by
  have hdet : detMinimaxMemory 1 ε δ ≤ 1 :=
    detMinimaxMemory_le_of_tester (trivialOneStateTester 1)
      (by rw [trivialOneStateTester_errorProbH0]; exact hδ)
      (by rw [trivialOneStateTester_errorProbH1_one hε]; exact hδ)
  refine ⟨hdet, (randMinimaxMemory_le_detMinimaxMemory ⟨1, trivialOneStateTester 1,
    by rw [trivialOneStateTester_errorProbH0]; exact hδ,
    by rw [trivialOneStateTester_errorProbH1_one hε]; exact hδ⟩).trans hdet⟩
/-- For all $1 \le n$, $\varepsilon > 0$, $0 < \delta < 1 / 2$, a valid deterministic tester
exists. -/
theorem detTesterSet_nonempty {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ({S : ℕ | ∃ T : DetUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨1, trivialOneStateTester 1,
      by rw [trivialOneStateTester_errorProbH0]; exact hδ0.le,
      by rw [trivialOneStateTester_errorProbH1_one hε.le]; exact hδ0.le⟩
  · have : NeZero n := ⟨by omega⟩
    exact ⟨totalMiniChainStates n ε δ, miniChainTester n ε δ,
      miniChainTester_errorProbH0_le_delta hn2 hε hδ0 hδ1,
      (miniChainTester_errorProbH1_le_subErrorProb hn2 hε hδ0 (by linarith)).2.le⟩
/-- For all $1 \le n$, $\varepsilon > 0$, $0 < \delta < 1 / 2$, a valid randomized tester exists. -/
theorem randTesterSet_nonempty {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ({S : ℕ | ∃ T : RandUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty := by
  obtain ⟨S, T, h0, h1⟩ := detTesterSet_nonempty hn hε hδ0 hδ1
  rw [DetUniformityTester.errorProbH0_def] at h0; rw [DetUniformityTester.errorProbH1_def] at h1
  exact ⟨S, T.toRandTester, h0, h1⟩
/-- **Upper Bound on the Minimax Memory Complexity of Uniformity Testing**:
for all $2 \le n$, $0 < \varepsilon \le 1$, and $0 < \delta < 1 / 2$, both randomized and
deterministic minimax memory complexities satisfy $S^*_{\mathrm{rand}}(n, \varepsilon) \le
S^*(n, \varepsilon) \le S \le 12n + \frac{312n}{\varepsilon}\log\frac{40n}{\delta}$, where
$S = \mathrm{totalMiniChainStates}\ n\ \varepsilon\ \delta$ is achieved by `miniChainTester n ε δ`
with Type-I error $\le \delta$ and Type-II error $\le \mathsf{P_e} < \delta$. -/
theorem thm_upper_bound {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let _ : NeZero n := ⟨by omega⟩
    let S := totalMiniChainStates n ε δ
    (randMinimaxMemory n ε δ : ℝ) ≤ (detMinimaxMemory n ε δ : ℝ) ∧
      (detMinimaxMemory n ε δ : ℝ) ≤ (S : ℝ) ∧
      (detMinimaxMemory n ε δ : ℝ) ≤
        12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) ∧
      (S : ℝ) ≤ 12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) ∧
      (4 ≤ n → ε ≤ 2 / 5 →
        (S : ℝ) ≤ 9 * (n : ℝ) + (10 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ)) ∧
      (miniChainTester n ε δ).errorProbH0 = miniChainRejectH0Prob n ε δ (uniformDist n) ∧
      (miniChainTester n ε δ).errorProbH0 ≤ δ ∧
      (miniChainTester n ε δ).errorProbH1 ε ≤ subErrorProb n δ ∧
      (miniChainTester n ε δ).errorProbH1 ε < δ ∧
      ∀ p ∈ altHypothesisSet n ε,
        ((miniChainTester n ε δ).toRandTester).asymptoticDecisionProb p false =
            miniChainAcceptH0Prob n ε δ p ∧
          miniChainAcceptH0Prob n ε δ p ≤ subErrorProb n δ ∧
          miniChainAcceptH0Prob n ε δ p < δ := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hδ_lt1 : δ < 1 := by linarith
  have h0_le := miniChainTester_errorProbH0_le_delta hn hε0 hδ0 hδ1
  have h1_pair := miniChainTester_errorProbH1_le_subErrorProb hn hε0 hδ0 hδ_lt1
  have hdet_le_S := detMinimaxMemory_le_of_tester (miniChainTester n ε δ) h0_le h1_pair.2.le
  have hrand_le_det := randMinimaxMemory_le_detMinimaxMemory (detTesterSet_nonempty hn1 hε0 hδ0 hδ1)
  have hS_le := totalMiniChainStates_le_eq16_of_le_one hn1 hε0 hε1 hδ0 hδ1
  have hdet_le_R : (detMinimaxMemory n ε δ : ℝ) ≤ (totalMiniChainStates n ε δ : ℝ) := by
    exact_mod_cast hdet_le_S
  refine ⟨by exact_mod_cast hrand_le_det, hdet_le_R, hdet_le_R.trans hS_le, hS_le,
    fun hn4 hε25 ↦ totalMiniChainStates_le_eq16 hn4 hε0 hε25 hδ0 hδ1,
    miniChainTester_errorProbH0_eq hn hε0 hδ0 hδ_lt1, h0_le, h1_pair.1, h1_pair.2,
    fun p hp ↦ ⟨(miniChainTester_asymptoticDecisionProb_eq hn hε0 hδ0 hδ_lt1
        (mem_altHypothesisSet_iff.mp hp).1).1,
      miniChainAcceptH0Prob_le_subErrorProb_of_mem_altHypothesisSet hn1 hε0 hδ0 hδ_lt1 hp,
      miniChainAcceptH0Prob_lt_delta_of_mem_altHypothesisSet hn1 hε0 hδ0 hδ_lt1 hp⟩⟩
/-- Explicit $O((n / \varepsilon) \log(n / \delta))$ upper bound on `randMinimaxMemory` and
`detMinimaxMemory` valid for all $1 \le n$, $0 < \varepsilon \le 1$, and $0 < \delta < 1 / 2$. -/
theorem minimaxMemory_upper_bound_all_n {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (randMinimaxMemory n ε δ : ℝ) ≤ (detMinimaxMemory n ε δ : ℝ) ∧
      (detMinimaxMemory n ε δ : ℝ) ≤
        12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hdet1 : (detMinimaxMemory 1 ε δ : ℝ) ≤ 1 := by
      exact_mod_cast (minimaxMemory_one_le_one hε0.le hδ0.le).1
    have hrand_le :=
      randMinimaxMemory_le_detMinimaxMemory (detTesterSet_nonempty le_rfl hε0 hδ0 hδ1)
    have hlog_pos := Real.log_pos ((one_lt_div hδ0).mpr (by linarith : δ < 40 * (1 : ℝ)))
    have : 0 ≤ (13 * 24 * (1 : ℝ) / ε) * Real.log (40 * (1 : ℝ) / δ) := by positivity
    exact ⟨by exact_mod_cast hrand_le, by push_cast; linarith⟩
  · have h := thm_upper_bound hn2 hε0 hε1 hδ0 hδ1; exact ⟨h.1, h.2.2.1⟩

end Papers.arxiv_2206_09395
