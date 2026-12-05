module

public import Papers.arxiv_2206_09390.BlockParams
public import Papers.arxiv_2206_09390.RunsExcursion

/-!
# Nested Block Parameters, Holding Times, and Sampled Chain Decay

Defines the $K$-block parameters (`blockHighParam`, `blockLowParam`, `blockEst`, `blockLen`,
`blockInit`), proves the expected holding-time comparison (Lemma 5 / `lem:wait_time`), and
proves exponential stationary decay of the $K$-state sampled birth-death chain (Lemma 4 /
`lem:trans_prob`). The full `NestedState` machine and unichain ergodicity continue in
`Papers.arxiv_2206_09390.NestedMachine`.

## Main declarations

* `Papers.arxiv_2206_09390.blockHighParam`, `blockLowParam`, `blockEst`, `blockLen`, `blockInit`:
  parameters of the $k$-th $\mathrm{RUNS}$ mini-chain $\mathcal{S}_k$.
* `Papers.arxiv_2206_09390.blockExpectedHoldTime_ge_left` and
  `Papers.arxiv_2206_09390.blockExpectedHoldTime_ge_right`: holding-time comparison
  (Lemma 5 / `lem:wait_time`).
* `Papers.arxiv_2206_09390.sampledChainP`, `sampledChainStat`,
  `sampledChainStat_decay_left`, `sampledChainStat_decay_right`: sampled birth-death Markov chain
  (Figure 1 / `fig:sample_chain`) and exponential stationary decay (Lemma 4 / `lem:trans_prob`).

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 2 (`Figure 1` / `fig:sample_chain`, Lemma 4 / `lem:trans_prob`, Lemma 5 /
  `lem:wait_time`, lines 216–260 & 345–360): `sampledChainP`, `sampledChainStat_decay_left`,
  `sampledChainStat_decay_right`, `blockExpectedHoldTime_ge_left`,
  `blockExpectedHoldTime_ge_right`.
* Section 3 (Proofs of Lemma 4 and Lemma 5, lines 479–538):
  `sampledChainStat_decay_left`, `sampledChainStat_decay_right`,
  `blockExpectedHoldTime_ge_left`, `blockExpectedHoldTime_ge_right`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390

/-! ### 1. Mini-Chain Block Parameters and Drift Guarantees -/

/-- Upper threshold $p_k = \frac{k + 2}{K + 2}$ for $0$-indexed block $k \in \mathrm{Fin}\, K$
(corresponding to 1-indexed block $k + 1$). -/
@[expose] noncomputable def blockHighParam (K : ℕ) (k : Fin K) : ℝ :=
  ((k.val : ℝ) + 2) / ((K : ℝ) + 2)

/-- Lower threshold $q_k = \frac{k + 1}{K + 2}$ for $0$-indexed block $k \in \mathrm{Fin}\, K$. -/
@[expose] noncomputable def blockLowParam (K : ℕ) (k : Fin K) : ℝ :=
  ((k.val : ℝ) + 1) / ((K : ℝ) + 2)

/-- Constant bias estimate $\hat{\theta}_k = \frac{k + 1}{K + 2}$ for $k \in \mathrm{Fin}\, K$. -/
@[expose] noncomputable def blockEst (K : ℕ) (k : Fin K) : ℝ :=
  ((k.val : ℝ) + 1) / ((K : ℝ) + 2)

/-- State count $N_k = N(\varepsilon, \frac{k+2}{K+2}, K+2)$ of the $k$-th mini-chain. -/
@[expose] noncomputable def blockLen (K : ℕ) (ε : ℝ) (k : Fin K) : ℕ :=
  blockStates K ε (k.val + 1)

/-- Entry state $s_k = f(N_k, \frac{k+2}{K+2}, \frac{k+1}{K+2})$ of the $k$-th mini-chain. -/
@[expose] noncomputable def blockInit (K : ℕ) (ε : ℝ) (k : Fin K) : ℕ :=
  blockStart K ε (k.val + 1)

lemma blockHighParam_def (K : ℕ) (k : Fin K) :
    blockHighParam K k = ((k.val : ℝ) + 2) / ((K : ℝ) + 2) := rfl

lemma blockLowParam_def (K : ℕ) (k : Fin K) :
    blockLowParam K k = ((k.val : ℝ) + 1) / ((K : ℝ) + 2) := rfl

lemma blockEst_def (K : ℕ) (k : Fin K) :
    blockEst K k = ((k.val : ℝ) + 1) / ((K : ℝ) + 2) := rfl

lemma blockLen_def (K : ℕ) (ε : ℝ) (k : Fin K) :
    blockLen K ε k = blockStates K ε (k.val + 1) := rfl

lemma blockInit_def (K : ℕ) (ε : ℝ) (k : Fin K) :
    blockInit K ε k = blockStart K ε (k.val + 1) := rfl

lemma blockLowParam_pos (K : ℕ) (k : Fin K) : 0 < blockLowParam K k := by
  dsimp [blockLowParam]; positivity

lemma blockLowParam_lt_blockHighParam (K : ℕ) (k : Fin K) :
    blockLowParam K k < blockHighParam K k := by
  dsimp [blockLowParam, blockHighParam]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (K : ℝ) + 2 by positivity]

lemma blockHighParam_lt_one (K : ℕ) (k : Fin K) : blockHighParam K k < 1 := by
  dsimp [blockHighParam]
  rw [div_lt_one (by positivity)]
  exact_mod_cast (by have := k.isLt; omega : k.val + 2 < K + 2)

lemma blockEst_mem_unit (K : ℕ) (k : Fin K) : blockEst K k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by dsimp [blockEst]; positivity, ?_⟩
  exact (blockLowParam_lt_blockHighParam K k).le.trans (blockHighParam_lt_one K k).le

/-- Valid initial-state bounds and boundary exit error guarantees for every block
$k \in \mathrm{Fin}\, K$ (`lem:N_eps`, line 345). -/
theorem blockParams_valid {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) :
    (4 ≤ blockInit K ε k ∧ blockInit K ε k ≤ blockLen K ε k - 2) ∧
      runsExitLeftProb (blockLen K ε k) (blockInit K ε k) (blockHighParam K k) < ε ∧
      runsExitRightProb (blockLen K ε k) (blockInit K ε k) (blockLowParam K k) < ε := by
  have hK2 : 3 ≤ K + 2 := by omega
  have hMpos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_eq : ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 := by push_cast; ring
  have hp_lo : 2 / ((K + 2 : ℕ) : ℝ) ≤ blockHighParam K k := by
    dsimp [blockHighParam]; rw [hM_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k.val, show (0 : ℝ) < (K : ℝ) + 2 by positivity]
  have hp_hi : blockHighParam K k ≤ 1 - 1 / ((K + 2 : ℕ) : ℝ) := by
    dsimp [blockHighParam]; rw [hM_eq]
    have h1 : 1 - 1 / ((K : ℝ) + 2) = ((K : ℝ) + 1) / ((K : ℝ) + 2) := by
      field_simp [show (K : ℝ) + 2 ≠ 0 by positivity]; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk_le : ((k.val : ℝ) + 2) ≤ (K : ℝ) + 1 := by
      exact_mod_cast (by have := k.isLt; omega : k.val + 2 ≤ K + 1)
    nlinarith [show (0 : ℝ) < (K : ℝ) + 2 by positivity]
  have hq_eq : blockLowParam K k = blockHighParam K k - 1 / ((K + 2 : ℕ) : ℝ) := by
    dsimp [blockLowParam, blockHighParam]; rw [hM_eq]; ring
  have hN_eq : blockLen K ε k = minStatesForEps ε (blockHighParam K k) (K + 2) := by
    rw [blockLen, blockStates_def, blockHighParam]
    congr 1; push_cast; ring
  have hs_eq : blockInit K ε k =
      2 + Int.toNat (round (runsStartRatio (blockHighParam K k) (blockLowParam K k) *
        ((blockLen K ε k : ℝ) - 3))) := by
    have h1 : blockHighParam K k = (((k.val + 1 : ℕ) : ℝ) + 1) / ((K + 2 : ℕ) : ℝ) := by
      rw [blockHighParam]; push_cast; ring
    have h2 : blockLowParam K k = ((k.val + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) := by
      rw [blockLowParam]; push_cast; ring
    rw [blockInit, blockStart_def, blockLen, h1, h2]
    push_cast
    rfl
  have hbound := runs_error_bound_of_N_ge hK2 hp_lo hp_hi hq_eq hε₀ hε₁ hN_eq.symm.le
  dsimp only at hbound
  rw [← hs_eq] at hbound
  obtain ⟨hs_b, _, _, herrL, herrR⟩ := hbound
  refine ⟨hs_b, ?_, ?_⟩
  · rw [runsExitLeftProb_def]; exact herrL
  · rw [runsExitRightProb_def]; exact herrR

lemma blockLen_ge_nine {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) : 6 ≤ blockLen K ε k := by
  have hs := (blockParams_valid hK hε₀ hε₁ k).1; omega

lemma blockInit_ge_two {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) : 2 ≤ blockInit K ε k := by
  have hs := (blockParams_valid hK hε₀ hε₁ k).1; omega

lemma blockInit_le_sub_one {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) : blockInit K ε k ≤ blockLen K ε k - 1 := by
  have hs := (blockParams_valid hK hε₀ hε₁ k).1; omega

/-- When $\theta \ge \frac{k + 2}{K + 2}$, block $k$ moves right with probability
$> 1 - \varepsilon$ and left with probability $< \varepsilon$ (`line 220`). -/
theorem block_drift_right {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) {θ : ℝ} (hθ_lo : blockHighParam K k ≤ θ) (hθ₁ : θ < 1) :
    runsExitLeftProb (blockLen K ε k) (blockInit K ε k) θ < ε ∧
      1 - ε < runsExitRightProb (blockLen K ε k) (blockInit K ε k) θ := by
  have hN := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k)
  have hs1 := blockInit_ge_two hK hε₀ hε₁ k
  have hs2 := blockInit_le_sub_one hK hε₀ hε₁ k
  have hp0 : 0 < blockHighParam K k :=
    (blockLowParam_pos K k).trans (blockLowParam_lt_blockHighParam K k)
  have hanti := runsExitLeftProb_antitone hN hs1 hs2 hp0 hθ_lo hθ₁
  have herr := (blockParams_valid hK hε₀ hε₁ k).2.1
  have hsum := runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 (hp0.trans_le hθ_lo) hθ₁
  exact ⟨hanti.trans_lt herr, by linarith⟩

/-- When $\theta \le \frac{k + 1}{K + 2}$, block $k$ moves left with probability
$> 1 - \varepsilon$ and right with probability $< \varepsilon$ (`line 220`). -/
theorem block_drift_left {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) {θ : ℝ} (hθ₀ : 0 < θ) (hθ_hi : θ ≤ blockLowParam K k) :
    runsExitRightProb (blockLen K ε k) (blockInit K ε k) θ < ε ∧
      1 - ε < runsExitLeftProb (blockLen K ε k) (blockInit K ε k) θ := by
  have hN := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k)
  have hs1 := blockInit_ge_two hK hε₀ hε₁ k
  have hs2 := blockInit_le_sub_one hK hε₀ hε₁ k
  have hq1 : blockLowParam K k < 1 :=
    (blockLowParam_lt_blockHighParam K k).trans (blockHighParam_lt_one K k)
  have hmono := runsExitRightProb_monotone hN hs1 hs2 hθ₀ hθ_hi hq1
  have herr := (blockParams_valid hK hε₀ hε₁ k).2.2
  have hsum := runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 hθ₀ (hθ_hi.trans_lt hq1)
  exact ⟨hmono.trans_lt herr, by linarith⟩

/-! ### 2. Expected Holding-Time Comparison (Lemma 5 / `lem:wait_time`) -/

/-- Expected holding time $\mathbb{E}[T_k]$ of mini-chain $k \in \mathrm{Fin}\, K$ under
$\mathrm{Bern}(\theta)$. -/
@[expose] noncomputable def blockExpectedHoldTime (K : ℕ) (ε : ℝ) (k : Fin K) (θ : ℝ) : ℝ :=
  runsExpectedExitTime (blockLen K ε k) (blockInit K ε k) θ

lemma blockExpectedHoldTime_def (K : ℕ) (ε : ℝ) (k : Fin K) (θ : ℝ) :
    blockExpectedHoldTime K ε k θ =
      runsExpectedExitTime (blockLen K ε k) (blockInit K ε k) θ := rfl

lemma blockExpectedHoldTime_pos {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : Fin K) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    0 < blockExpectedHoldTime K ε k θ :=
  runsExpectedExitTime_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k))
    (blockInit_ge_two hK hε₀ hε₁ k) (blockInit_le_sub_one hK hε₀ hε₁ k) hθ₀ hθ₁

private lemma blockInit_anti_fin {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {j i : Fin K} (hji : j.val ≤ i.val) :
    blockInit K ε i ≤ blockInit K ε j := by
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hji
  induction d generalizing i with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have hd : j.val + d < K := by have := i.isLt; omega
    have hstep := blockStart_antitone (by omega : 2 ≤ K) hε₀ hε₁
      (by omega : 1 ≤ j.val + d + 1) (by omega : j.val + d + 1 < K)
    have h1 : blockInit K ε i = blockStart K ε ((j.val + d + 1) + 1) := by
      dsimp [blockInit]; congr 1; omega
    have h2 : blockInit K ε ⟨j.val + d, hd⟩ = blockStart K ε (j.val + d + 1) := rfl
    have hle : j.val ≤ (⟨j.val + d, hd⟩ : Fin K).val := by dsimp; omega
    rw [h1]
    exact hstep.trans (by rw [← h2]; exact @ih ⟨j.val + d, hd⟩ hle rfl)

private lemma blockRightRun_mono_fin {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {i j : Fin K} (hij : i.val ≤ j.val) :
    blockLen K ε i - blockInit K ε i ≤ blockLen K ε j - blockInit K ε j := by
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have hd : i.val + d < K := by have := j.isLt; omega
    have hstep := blockRightRun_mono (by omega : 2 ≤ K) hε₀ hε₁
      (by omega : 1 ≤ i.val + d + 1) (by omega : i.val + d + 1 < K)
    have h1 : blockLen K ε j - blockInit K ε j =
        blockStates K ε ((i.val + d + 1) + 1) - blockStart K ε ((i.val + d + 1) + 1) := by
      dsimp [blockLen, blockInit]; congr 2 <;> omega
    have h2 : blockLen K ε ⟨i.val + d, hd⟩ - blockInit K ε ⟨i.val + d, hd⟩ =
        blockStates K ε (i.val + d + 1) - blockStart K ε (i.val + d + 1) := rfl
    have hle : i.val ≤ (⟨i.val + d, hd⟩ : Fin K).val := by dsimp; omega
    have ih' : blockLen K ε i - blockInit K ε i ≤
        blockLen K ε ⟨i.val + d, hd⟩ - blockInit K ε ⟨i.val + d, hd⟩ :=
      @ih ⟨i.val + d, hd⟩ hle rfl
    rw [h1]
    exact ih'.trans hstep

/-- **Lemma 5 (`lem:wait_time`, eq. `uppbound1`)**: if $0 < \theta \le \frac{j + 1}{K + 2}$, then
$(1 - \varepsilon)\,\mathbb{E}[T_i] \le \mathbb{E}[T_j]$ for all $i \ge j$. -/
theorem blockExpectedHoldTime_ge_left {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {j i : Fin K} (hji : j.val ≤ i.val) {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ_hi : θ ≤ blockLowParam K j) :
    (1 - ε) * blockExpectedHoldTime K ε i θ ≤ blockExpectedHoldTime K ε j θ := by
  have hθ₁ : θ < 1 :=
    hθ_hi.trans_lt ((blockLowParam_lt_blockHighParam K j).trans (blockHighParam_lt_one K j))
  have hNi := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i)
  have hNj := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ j)
  have hsi1 := blockInit_ge_two hK hε₀ hε₁ i
  have hsi2 := blockInit_le_sub_one hK hε₀ hε₁ i
  have hsj1 := blockInit_ge_two hK hε₀ hε₁ j
  have hsj2 := blockInit_le_sub_one hK hε₀ hε₁ j
  have h1 : blockExpectedHoldTime K ε i θ ≤ runZerosExpectedTime (blockInit K ε i - 1) θ :=
    runsExpectedExitTime_le_zeros hNi hsi1 hsi2 hθ₀ hθ₁
  have h2 : runZerosExpectedTime (blockInit K ε i - 1) θ ≤
      runZerosExpectedTime (blockInit K ε j - 1) θ :=
    runZerosExpectedTime_mono (Nat.sub_le_sub_right (blockInit_anti_fin hK hε₀ hε₁ hji) 1) hθ₁.le
  have hdrift := (block_drift_left hK hε₀ hε₁ j hθ₀ hθ_hi).2
  have h3 : (1 - ε) * runZerosExpectedTime (blockInit K ε j - 1) θ ≤
      blockExpectedHoldTime K ε j θ := by
    rw [blockExpectedHoldTime_def, runsExpectedExitTime_eq_left_mul hNj hsj1 hsj2 hθ₀ hθ₁]
    exact mul_le_mul_of_nonneg_right hdrift.le
      (runZerosExpectedTime_nonneg (blockInit K ε j - 1) hθ₁.le)
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)).trans h3

/-- **Lemma 5 (`lem:wait_time`, eq. `uppbound2`)**: if $\frac{j + 2}{K + 2} \le \theta < 1$, then
$(1 - \varepsilon)\,\mathbb{E}[T_i] \le \mathbb{E}[T_j]$ for all $i \le j$. -/
theorem blockExpectedHoldTime_ge_right {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {i j : Fin K} (hij : i.val ≤ j.val) {θ : ℝ} (hθ_lo : blockHighParam K j ≤ θ)
    (hθ₁ : θ < 1) :
    (1 - ε) * blockExpectedHoldTime K ε i θ ≤ blockExpectedHoldTime K ε j θ := by
  have hθ₀ : 0 < θ :=
    ((blockLowParam_pos K j).trans (blockLowParam_lt_blockHighParam K j)).trans_le hθ_lo
  have hNi := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i)
  have hNj := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ j)
  have hsi1 := blockInit_ge_two hK hε₀ hε₁ i
  have hsi2 := blockInit_le_sub_one hK hε₀ hε₁ i
  have hsj1 := blockInit_ge_two hK hε₀ hε₁ j
  have hsj2 := blockInit_le_sub_one hK hε₀ hε₁ j
  have h1 : blockExpectedHoldTime K ε i θ ≤
      runOnesExpectedTime (blockLen K ε i - blockInit K ε i) θ :=
    runsExpectedExitTime_le_ones hNi hsi1 hsi2 hθ₀ hθ₁
  have h2 : runOnesExpectedTime (blockLen K ε i - blockInit K ε i) θ ≤
      runOnesExpectedTime (blockLen K ε j - blockInit K ε j) θ :=
    runOnesExpectedTime_mono (blockRightRun_mono_fin hK hε₀ hε₁ hij) hθ₀.le
  have hdrift := (block_drift_right hK hε₀ hε₁ j hθ_lo hθ₁).2
  have h3 : (1 - ε) * runOnesExpectedTime (blockLen K ε j - blockInit K ε j) θ ≤
      blockExpectedHoldTime K ε j θ := by
    rw [blockExpectedHoldTime_def, runsExpectedExitTime_eq_right_mul hNj hsj1 hsj2 hθ₀ hθ₁]
    exact mul_le_mul_of_nonneg_right hdrift.le
      (runOnesExpectedTime_nonneg (blockLen K ε j - blockInit K ε j) hθ₀.le)
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)).trans h3

/-! ### 3. Sampled Birth-Death Chain and Exponential Decay (Lemma 4 / `lem:trans_prob`) -/

/-- Transition matrix $P_{\mathrm{samp}}$ of the $K$-state sampled birth-death chain
(`Figure 1` / `fig:sample_chain`), with $p_0 = 1$, $q_{K-1} = 1$, and interior transition
probabilities $p_k, q_k$. -/
@[expose] def sampledChainP (K : ℕ) (p q : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 1 then 1 else 0)
    else if i.val + 1 = K then (if j.val + 2 = K then 1 else 0)
    else (if j.val + 1 = i.val then q i else 0) + (if j.val = i.val + 1 then p i else 0)

lemma sampledChainP_apply (K : ℕ) (p q : Fin K → ℝ) (i j : Fin K) :
    sampledChainP K p q i j =
      if i.val = 0 then (if j.val = 1 then 1 else 0)
      else if i.val + 1 = K then (if j.val + 2 = K then 1 else 0)
      else (if j.val + 1 = i.val then q i else 0) + (if j.val = i.val + 1 then p i else 0) :=
  rfl

lemma sampledChainP_diag_zero (K : ℕ) (p q : Fin K → ℝ) (i : Fin K) :
    sampledChainP K p q i i = 0 := by
  simp only [sampledChainP_apply]
  split_ifs <;> first | omega | simp

lemma isStochasticMatrix_sampledChainP {K : ℕ} (hK : 3 ≤ K) {p q : Fin K → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i) (hpq : ∀ i, p i + q i = 1) :
    IsStochasticMatrix (sampledChainP K p q) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [sampledChainP_apply]
    split_ifs <;> linarith [hp0 i, hq0 i]
  · simp only [sampledChainP_apply]
    split_ifs with hi0 hiK
    · have h1 : (⟨1, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin K)) _ h1]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ (Finset.univ : Finset (Fin K)).erase ⟨1, by omega⟩,
          (if x.val = 1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have : x.val ≠ 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
          simp [this]
      rw [hrest, add_zero]
    · have h2 : (⟨K - 2, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin K)) _ h2]
      have hc : (K - 2) + 2 = K := by omega
      simp only [hc, ↓reduceIte]
      have hrest : ∑ x ∈ (Finset.univ : Finset (Fin K)).erase ⟨K - 2, by omega⟩,
          (if x.val + 2 = K then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hne : x.val ≠ K - 2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
          have : x.val + 2 ≠ K := by omega
          simp [this]
      rw [hrest, add_zero]
    · rw [Finset.sum_add_distrib]
      have hl : (⟨i.val - 1, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) :=
        Finset.mem_univ _
      have hr : (⟨i.val + 1, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) :=
        Finset.mem_univ _
      have hsum1 : ∑ x : Fin K, (if x.val + 1 = i.val then q i else 0) = q i := by
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin K)) _ hl]
        have hcl : (i.val - 1) + 1 = i.val := by omega
        simp only [hcl, ↓reduceIte]
        have hrest : ∑ x ∈ (Finset.univ : Finset (Fin K)).erase ⟨i.val - 1, by omega⟩,
            (if x.val + 1 = i.val then q i else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hne : x.val ≠ i.val - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
            have : x.val + 1 ≠ i.val := by omega
            simp [this]
        rw [hrest, add_zero]
      have hsum2 : ∑ x : Fin K, (if x.val = i.val + 1 then p i else 0) = p i := by
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin K)) _ hr]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ (Finset.univ : Finset (Fin K)).erase ⟨i.val + 1, by omega⟩,
            (if x.val = i.val + 1 then p i else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hne : x.val ≠ i.val + 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
            simp [hne]
        rw [hrest, add_zero]
      rw [hsum1, hsum2, add_comm, hpq i]

/-- Recursive unnormalized detailed-balance weight $w_m$ for `sampledChainP K p q`. -/
noncomputable def sampledChainWeight (K : ℕ) (p q : Fin K → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    if hm : m + 1 < K then
      (sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, hm⟩ /
        sampledChainP K p q ⟨m + 1, hm⟩ ⟨m, by omega⟩) * sampledChainWeight K p q m
    else 0

private lemma sampledChainP_step_right_pos {K : ℕ} {p q : Fin K → ℝ}
    (hp0 : ∀ i, 0 < p i) {m : ℕ} (hm : m + 1 < K) :
    0 < sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
  simp only [sampledChainP_apply]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hmK : m + 1 ≠ K := by omega
    simp only [hm0, hmK, ↓reduceIte]
    have h1 : ¬ (m + 1) + 1 = m := by omega
    simp [h1, hp0 ⟨m, by omega⟩]

private lemma sampledChainP_step_left_pos {K : ℕ} {p q : Fin K → ℝ}
    (hq0 : ∀ i, 0 < q i) {m : ℕ} (hm : m + 1 < K) :
    0 < sampledChainP K p q ⟨m + 1, hm⟩ ⟨m, by omega⟩ := by
  simp only [sampledChainP_apply]
  have hm10 : m + 1 ≠ 0 := by omega
  simp only [hm10, ↓reduceIte]
  by_cases hmK : m + 1 + 1 = K
  · simp [hmK]
  · have h1 : ¬ m = m + 1 + 1 := by omega
    simp [hmK, h1, hq0 ⟨m + 1, hm⟩]

private lemma sampledChainWeight_pos {K : ℕ} {p q : Fin K → ℝ}
    (hp0 : ∀ i, 0 < p i) (hq0 : ∀ i, 0 < q i) :
    ∀ m : ℕ, m < K → 0 < sampledChainWeight K p q m
  | 0, _ => zero_lt_one
  | m + 1, hm => by
    simp only [sampledChainWeight, hm, ↓reduceDIte]
    exact mul_pos (div_pos (sampledChainP_step_right_pos (q := q) hp0 hm)
      (sampledChainP_step_left_pos (p := p) hq0 hm))
      (sampledChainWeight_pos hp0 hq0 m (by omega))

private lemma sampledChainWeight_balance {K : ℕ} {p q : Fin K → ℝ}
    (hq0 : ∀ i, 0 < q i) {m : ℕ} (hm : m + 1 < K) :
    sampledChainWeight K p q (m + 1) * sampledChainP K p q ⟨m + 1, hm⟩ ⟨m, by omega⟩ =
      sampledChainWeight K p q m * sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
  simp only [sampledChainWeight, hm, ↓reduceDIte]
  have hne := (sampledChainP_step_left_pos (p := p) hq0 hm).ne'
  rw [mul_comm _ (sampledChainWeight K p q m), mul_assoc, div_mul_cancel₀ _ hne]

/-- Unique stationary probability distribution $\mu$ of the sampled birth-death chain
`sampledChainP K p q` (`Figure 1`). -/
@[expose] noncomputable def sampledChainStat (K : ℕ) (p q : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ sampledChainWeight K p q k.val / ∑ j : Fin K, sampledChainWeight K p q j.val

lemma sampledChainStat_pos {K : ℕ} (hK : 3 ≤ K) {p q : Fin K → ℝ}
    (hp0 : ∀ i, 0 < p i) (hq0 : ∀ i, 0 < q i) (k : Fin K) :
    0 < sampledChainStat K p q k := by
  dsimp [sampledChainStat]
  exact div_pos (sampledChainWeight_pos hp0 hq0 k.val k.isLt)
    (Finset.sum_pos (fun j _ ↦ sampledChainWeight_pos hp0 hq0 j.val j.isLt)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)

lemma isProbDist_sampledChainStat {K : ℕ} (hK : 3 ≤ K) {p q : Fin K → ℝ}
    (hp0 : ∀ i, 0 < p i) (hq0 : ∀ i, 0 < q i) :
    IsProbDist (sampledChainStat K p q) := by
  refine ⟨fun k ↦ (sampledChainStat_pos hK hp0 hq0 k).le, ?_⟩
  simp only [sampledChainStat, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ sampledChainWeight_pos hp0 hq0 j.val j.isLt)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).ne'

lemma isStationaryMeasure_sampledChainStat {K : ℕ} (hK : 3 ≤ K) {p q : Fin K → ℝ}
    (hp0 : ∀ i, 0 < p i) (hq0 : ∀ i, 0 < q i) (hpq : ∀ i, p i + q i = 1) :
    IsStationaryMeasure (sampledChainP K p q) (sampledChainStat K p q) := by
  have hstoch := isStochasticMatrix_sampledChainP hK (fun i ↦ (hp0 i).le) (fun i ↦ (hq0 i).le) hpq
  ext j
  simp only [Matrix.vecMul, dotProduct, sampledChainStat, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hrev : ∀ i : Fin K,
      sampledChainWeight K p q i.val * sampledChainP K p q i j =
        sampledChainWeight K p q j.val * sampledChainP K p q j i := by
    intro i
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hadj1 : i.val + 1 = j.val
      · have hj_lt : i.val + 1 < K := by have := j.isLt; omega
        have hj_eq : j = ⟨i.val + 1, hj_lt⟩ := Fin.ext hadj1.symm
        rw [hj_eq]
        exact (sampledChainWeight_balance (p := p) hq0 hj_lt).symm
      · by_cases hadj2 : j.val + 1 = i.val
        · have hi_lt : j.val + 1 < K := by have := i.isLt; omega
          have hi_eq : i = ⟨j.val + 1, hi_lt⟩ := Fin.ext hadj2.symm
          rw [hi_eq]
          exact sampledChainWeight_balance (p := p) hq0 hi_lt
        · have h0_ij : sampledChainP K p q i j = 0 := by
            simp only [sampledChainP_apply]
            split_ifs <;> (first | omega | simp)
          have h0_ji : sampledChainP K p q j i = 0 := by
            simp only [sampledChainP_apply]
            split_ifs <;> (first | omega | simp)
          rw [h0_ij, h0_ji, mul_zero, mul_zero]
  simp_rw [hrev, ← Finset.mul_sum, hstoch.2 j, mul_one]

/-- **Lemma 4 (`lem:trans_prob`, left decay)**: if $q_m \le \varepsilon$ and
$1 - \varepsilon \le p_m$ for all $m < k$, then for $1 \le i \le k$,
$\mu_{k - i} \le \mu_{k - 1}\left(\frac{\varepsilon}{1 - \varepsilon}\right)^{i - 1}$. -/
theorem sampledChainStat_decay_left {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {p q : Fin K → ℝ} (hp0 : ∀ m, 0 < p m) (hq0 : ∀ m, 0 < q m)
    {k : Fin K} (hdrift : ∀ m : Fin K, m.val < k.val → q m ≤ ε ∧ 1 - ε ≤ p m) :
    ∀ i : ℕ, (hi1 : 1 ≤ i) → (hik : i ≤ k.val) →
      sampledChainStat K p q ⟨k.val - i, by omega⟩ ≤
        sampledChainStat K p q ⟨k.val - 1, by omega⟩ * (ε / (1 - ε)) ^ (i - 1) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hratio_nn : 0 ≤ ε / (1 - ε) := div_nonneg hε₀.le h1ε.le
  have hstep_le : ∀ m : ℕ, (hm : m + 1 < k.val) →
      sampledChainStat K p q ⟨m, by omega⟩ ≤
        (ε / (1 - ε)) * sampledChainStat K p q ⟨m + 1, by omega⟩ := by
    intro m hm
    have hbal := sampledChainWeight_balance (p := p) hq0
      (show m + 1 < K by have := k.isLt; omega)
    have hZ : 0 < ∑ j : Fin K, sampledChainWeight K p q j.val :=
      Finset.sum_pos (fun j _ ↦ sampledChainWeight_pos hp0 hq0 j.val j.isLt)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    dsimp [sampledChainStat]
    rw [div_mul_div_comm, div_le_div_iff₀ hZ (mul_pos h1ε hZ)]
    have hq_le : sampledChainP K p q ⟨m + 1, by omega⟩ ⟨m, by omega⟩ ≤ ε := by
      simp only [sampledChainP_apply]
      have hm10 : m + 1 ≠ 0 := by omega
      have hm1K : m + 1 + 1 ≠ K := by have := k.isLt; omega
      have hne : m ≠ m + 1 + 1 := by omega
      simp only [hm10, hm1K, hne, ↓reduceIte, add_zero]
      have hlt1 : (⟨m + 1, by omega⟩ : Fin K).val < k.val := hm
      exact (hdrift ⟨m + 1, by omega⟩ hlt1).1
    have hp_ge : 1 - ε ≤ sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
      simp only [sampledChainP_apply]
      by_cases hm0 : m = 0
      · subst hm0; simp; linarith
      · have hmK : m + 1 ≠ K := by have := k.isLt; omega
        have hne : ¬ (m + 1) + 1 = m := by omega
        simp only [hm0, hmK, hne, ↓reduceIte, zero_add]
        have hlt2 : (⟨m, by omega⟩ : Fin K).val < k.val := by dsimp; omega
        exact (hdrift ⟨m, by omega⟩ hlt2).2
    have hw_pos : 0 < sampledChainWeight K p q m :=
      sampledChainWeight_pos hp0 hq0 m (by have := k.isLt; omega)
    have hw1_pos : 0 < sampledChainWeight K p q (m + 1) :=
      sampledChainWeight_pos hp0 hq0 (m + 1) (by have := k.isLt; omega)
    have h1 : sampledChainWeight K p q m * (1 - ε) ≤
        sampledChainWeight K p q (m + 1) * ε := by
      calc sampledChainWeight K p q m * (1 - ε)
          ≤ sampledChainWeight K p q m * sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, by omega⟩ :=
            mul_le_mul_of_nonneg_left hp_ge hw_pos.le
        _ = sampledChainWeight K p q (m + 1) *
              sampledChainP K p q ⟨m + 1, by omega⟩ ⟨m, by omega⟩ := hbal.symm
        _ ≤ sampledChainWeight K p q (m + 1) * ε :=
            mul_le_mul_of_nonneg_left hq_le hw1_pos.le
    linarith [mul_le_mul_of_nonneg_right h1 hZ.le,
      show sampledChainWeight K p q m * ((1 - ε) * ∑ j : Fin K, sampledChainWeight K p q j.val) =
        (sampledChainWeight K p q m * (1 - ε)) *
          ∑ j : Fin K, sampledChainWeight K p q j.val by ring,
      show (ε * sampledChainWeight K p q (m + 1)) * ∑ j : Fin K, sampledChainWeight K p q j.val =
        (sampledChainWeight K p q (m + 1) * ε) *
          ∑ j : Fin K, sampledChainWeight K p q j.val by ring]
  intro i hi1 hik
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi1' : 1 ≤ i := by omega
      have hstep := hstep_le (k.val - (i + 1)) (by omega)
      have hidx : (⟨k.val - (i + 1) + 1, by omega⟩ : Fin K) = ⟨k.val - i, by omega⟩ := by
        ext; simp; omega
      rw [hidx] at hstep
      have hrec := ih hi1' (by omega)
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, pow_succ']
      calc sampledChainStat K p q ⟨k.val - (i + 1), by omega⟩
          ≤ (ε / (1 - ε)) * sampledChainStat K p q ⟨k.val - i, by omega⟩ := hstep
        _ ≤ (ε / (1 - ε)) *
              (sampledChainStat K p q ⟨k.val - 1, by omega⟩ * (ε / (1 - ε)) ^ (i - 1)) :=
            mul_le_mul_of_nonneg_left hrec hratio_nn
        _ = sampledChainStat K p q ⟨k.val - 1, by omega⟩ *
              ((ε / (1 - ε)) * (ε / (1 - ε)) ^ (i - 1)) := by ring

/-- **Lemma 4 (`lem:trans_prob`, right decay, and Appendix C `eq:664`)**: if $p_m \le \varepsilon$
and $1 - \varepsilon \le q_m$ for all $m > k$, then for $1 \le i \le K - 1 - k$,
$\mu_{k + i} \le \mu_{k + 1}\left(\frac{\varepsilon}{1 - \varepsilon}\right)^{i - 1}$. -/
theorem sampledChainStat_decay_right {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {p q : Fin K → ℝ} (hp0 : ∀ m, 0 < p m) (hq0 : ∀ m, 0 < q m)
    {k : Fin K} (hdrift : ∀ m : Fin K, k.val < m.val → p m ≤ ε ∧ 1 - ε ≤ q m) :
    ∀ i : ℕ, (hi1 : 1 ≤ i) → (hik : k.val + i < K) →
      sampledChainStat K p q ⟨k.val + i, hik⟩ ≤
        sampledChainStat K p q ⟨k.val + 1, by omega⟩ * (ε / (1 - ε)) ^ (i - 1) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hratio_nn : 0 ≤ ε / (1 - ε) := div_nonneg hε₀.le h1ε.le
  have hstep_le : ∀ m : ℕ, (hkm : k.val < m) → (hm : m + 1 < K) →
      sampledChainStat K p q ⟨m + 1, hm⟩ ≤
        (ε / (1 - ε)) * sampledChainStat K p q ⟨m, by omega⟩ := by
    intro m hkm hm
    have hbal := sampledChainWeight_balance (p := p) hq0 hm
    have hZ : 0 < ∑ j : Fin K, sampledChainWeight K p q j.val :=
      Finset.sum_pos (fun j _ ↦ sampledChainWeight_pos hp0 hq0 j.val j.isLt)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    dsimp [sampledChainStat]
    rw [div_mul_div_comm, div_le_div_iff₀ hZ (mul_pos h1ε hZ)]
    have hp_le : sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, hm⟩ ≤ ε := by
      simp only [sampledChainP_apply]
      have hm0 : m ≠ 0 := by omega
      have hmK : m + 1 ≠ K := by omega
      have hne : ¬ (m + 1) + 1 = m := by omega
      simp only [hm0, hmK, hne, ↓reduceIte, zero_add]
      have hlt1 : k.val < (⟨m, by omega⟩ : Fin K).val := hkm
      exact (hdrift ⟨m, by omega⟩ hlt1).1
    have hq_ge : 1 - ε ≤ sampledChainP K p q ⟨m + 1, hm⟩ ⟨m, by omega⟩ := by
      simp only [sampledChainP_apply]
      have hm10 : m + 1 ≠ 0 := by omega
      simp only [hm10, ↓reduceIte]
      by_cases hmK : m + 1 + 1 = K
      · simp [hmK]; linarith
      · have hne : m ≠ m + 1 + 1 := by omega
        simp only [hmK, hne, ↓reduceIte, add_zero]
        have hlt2 : k.val < (⟨m + 1, hm⟩ : Fin K).val := by dsimp; omega
        exact (hdrift ⟨m + 1, hm⟩ hlt2).2
    have hw_pos : 0 < sampledChainWeight K p q m :=
      sampledChainWeight_pos hp0 hq0 m (by omega)
    have hw1_pos : 0 < sampledChainWeight K p q (m + 1) :=
      sampledChainWeight_pos hp0 hq0 (m + 1) hm
    have h1 : sampledChainWeight K p q (m + 1) * (1 - ε) ≤
        sampledChainWeight K p q m * ε := by
      calc sampledChainWeight K p q (m + 1) * (1 - ε)
          ≤ sampledChainWeight K p q (m + 1) *
              sampledChainP K p q ⟨m + 1, hm⟩ ⟨m, by omega⟩ :=
            mul_le_mul_of_nonneg_left hq_ge hw1_pos.le
        _ = sampledChainWeight K p q m * sampledChainP K p q ⟨m, by omega⟩ ⟨m + 1, hm⟩ := hbal
        _ ≤ sampledChainWeight K p q m * ε :=
            mul_le_mul_of_nonneg_left hp_le hw_pos.le
    linarith [mul_le_mul_of_nonneg_right h1 hZ.le,
      show sampledChainWeight K p q (m + 1) *
          ((1 - ε) * ∑ j : Fin K, sampledChainWeight K p q j.val) =
        (sampledChainWeight K p q (m + 1) * (1 - ε)) *
          ∑ j : Fin K, sampledChainWeight K p q j.val by ring,
      show (ε * sampledChainWeight K p q m) * ∑ j : Fin K, sampledChainWeight K p q j.val =
        (sampledChainWeight K p q m * ε) * ∑ j : Fin K, sampledChainWeight K p q j.val by ring]
  intro i hi1 hik
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi1' : 1 ≤ i := by omega
      have hstep := hstep_le (k.val + i) (by omega) (by omega)
      have hrec := ih hi1' (by omega)
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, pow_succ']
      calc sampledChainStat K p q ⟨k.val + (i + 1), hik⟩
          ≤ (ε / (1 - ε)) * sampledChainStat K p q ⟨k.val + i, by omega⟩ := hstep
        _ ≤ (ε / (1 - ε)) *
              (sampledChainStat K p q ⟨k.val + 1, by omega⟩ * (ε / (1 - ε)) ^ (i - 1)) :=
            mul_le_mul_of_nonneg_left hrec hratio_nn
        _ = sampledChainStat K p q ⟨k.val + 1, by omega⟩ *
              ((ε / (1 - ε)) * (ε / (1 - ε)) ^ (i - 1)) := by ring

end Papers.arxiv_2206_09390
