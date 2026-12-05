module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Çalıkyılmaz, Sadi Turgut, "Quantum
   search in sets with prior knowledge", arXiv:2207.10770, https://arxiv.org/abs/2207.10770.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10770.QuantumStep

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sections 2.2–2.4: Expected Iterations, Modified Method, and Constraints

Formalizes Sections 2.2, 2.3, and 2.4 (`main.tex:169-218`) of Umut Çalıkyılmaz and Sadi Turgut,
*"Quantum search in sets with prior knowledge"* (`arXiv:2207.10770`).

## Main results

* `Papers.arxiv_2207_10770.sum_hitProb_eq_one_sub_failPrefixProb`: telescoping sum of
  first-hit probabilities.
* `Papers.arxiv_2207_10770.sum_cumulativeIters_mul_hitProb`: finite-horizon Abel-summation
  identity equating cumulative expected Grover iterations to `∑_j m_j ∏_{k<j} cos² θ_i^{(k)}`.
* `Papers.arxiv_2207_10770.hasSum_cumulativeIters_mul_hitProb_eq_expectedItersAt`:
  infinite-horizon stopping-time derivation of Eq. (10) (`\label{ei}`, `main.tex:175,185`).
* `Papers.arxiv_2207_10770.sum_modCumulativeIters_mul_modHitProb_eq_modExpectedItersAt`:
  exact finite-horizon derivation of Eq. (13) (`\label{expected}`, `main.tex:200`).
* `Papers.arxiv_2207_10770.modExpectedIters_embed` and
  `Papers.arxiv_2207_10770.isFeasibleConfig_embed`: embedding `K` optimizable steps into `K + 1`
  steps preserves feasibility and `E`, establishing monotonicity in `n` (`main.tex:260`).
* `Papers.arxiv_2207_10770.sum_sq_eq_four_mul_sq_of_linearized` and
  `Papers.arxiv_2207_10770.isFeasibleConfig_of_linearized`: derivation of Eq. (15)
  (`\label{const}`, `main.tex:214`) from the linearized relation Eq. (14) (`main.tex:209`).
* `Papers.arxiv_2207_10770.sum_sin_sq_finalAngle_div_eq_one` and
  `Papers.arxiv_2207_10770.four_mul_sq_le_sum_finalAngle_sq`: exact trigonometric normalization
  and exact lower bound comparing Eq. (7) to Eq. (15).
-/

public section

namespace Papers.arxiv_2207_10770

open Filter Finset Real
open scoped Topology

noncomputable section

/-! ### Section 2.2: Stopping-Time Derivation of `E_i` and `E` -/

/-- Cumulative number of Grover iterations `∑_{r=0}^j m_r` executed if the search terminates at
step `j` (0-based indexing). -/
def cumulativeIters (m : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), m r

/-- Telescoping sum of first-hit probabilities:
`∑_{j=0}^{n-1} P(T_i = j) = 1 - ∏_{k=0}^{n-1} cos² θ_i^{(k)}`. -/
theorem sum_hitProb_eq_one_sub_failPrefixProb {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (n : ℕ) :
    ∑ j ∈ Finset.range n, hitProb θ i j = 1 - failPrefixProb θ i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hitProb_eq_sub]
    ring

/-- Finite-horizon Abel-summation identity connecting the cumulative stopping-time cost to the
tail-probability sum of Eq. (10) (`main.tex:175,185`). -/
theorem sum_cumulativeIters_mul_hitProb {N : ℕ} (m : ℕ → ℝ) (θ : ℕ → Fin N → ℝ) (i : Fin N)
    (n : ℕ) :
    (∑ j ∈ Finset.range n, cumulativeIters m j * hitProb θ i j) +
        (∑ r ∈ Finset.range n, m r) * failPrefixProb θ i n =
      ∑ j ∈ Finset.range n, m j * failPrefixProb θ i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hcum : cumulativeIters m n = (∑ r ∈ Finset.range n, m r) + m n := by
      rw [cumulativeIters, Finset.sum_range_succ]
    rw [hitProb_eq_sub, hcum]
    linarith

/-- `failPrefixProb` is antitone in the step index `j`. -/
theorem failPrefixProb_antitone {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) :
    Antitone (failPrefixProb θ i) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [failPrefixProb_succ]
  have hcos : Real.cos (θ j i) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ j i), sq_nonneg (Real.sin (θ j i))]
  nlinarith [failPrefixProb_nonneg θ i j]

/-- Under almost-sure termination `∏_{k=0}^{n-1} cos² θ_i^{(k)} → 0`, the hitting probabilities
`hitProb θ i j` sum to `1`. -/
theorem hasSum_hitProb_one {N : ℕ} {θ : ℕ → Fin N → ℝ} {i : Fin N}
    (hterm : Tendsto (failPrefixProb θ i) atTop (𝓝 0)) :
    HasSum (hitProb θ i) 1 := by
  have hnonneg : ∀ j, 0 ≤ hitProb θ i j := fun j ↦ by
    rw [hitProb_eq_mul]
    exact mul_nonneg (failPrefixProb_nonneg θ i j) (sq_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hrew : (fun n ↦ ∑ j ∈ Finset.range n, hitProb θ i j) =
      fun n ↦ 1 - failPrefixProb θ i n :=
    funext (sum_hitProb_eq_one_sub_failPrefixProb θ i)
  rw [hrew]
  simpa using tendsto_const_nhds.sub hterm

/-- Under nonnegative step counts, summable expected cost, and almost-sure termination, the
boundary term `(∑_{r<n} m_r) ∏_{k<n} cos² θ_i^{(k)}` vanishes as `n → ∞`. -/
theorem tendsto_cumulative_mul_failPrefixProb_zero {N : ℕ} {m : ℕ → ℝ} {θ : ℕ → Fin N → ℝ}
    {i : Fin N} (hm : ∀ j, 0 ≤ m j) (hsum : Summable (fun j ↦ m j * failPrefixProb θ i j))
    (hterm : Tendsto (failPrefixProb θ i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∑ r ∈ Finset.range n, m r) * failPrefixProb θ i n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, m j * failPrefixProb θ i j) atTop
      (𝓝 (∑' j, m j * failPrefixProb θ i j)) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htsum (ε / 4) (by positivity)
  set S₀ : ℝ := ∑ r ∈ Finset.range N₀, m r
  have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun r _ ↦ hm r
  have hhead : Tendsto (fun n ↦ S₀ * failPrefixProb θ i n) atTop (𝓝 0) := by
    simpa using hterm.const_mul S₀
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (by positivity)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : N₁ ≤ n := le_of_max_le_right hn
  have hnonneg : 0 ≤ (∑ r ∈ Finset.range n, m r) * failPrefixProb θ i n :=
    mul_nonneg (Finset.sum_nonneg fun r _ ↦ hm r) (failPrefixProb_nonneg θ i n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsplit : ∑ r ∈ Finset.range n, m r = S₀ + ∑ r ∈ Finset.Ico N₀ n, m r := by
    simpa [S₀] using (Finset.sum_range_add_sum_Ico m hn0).symm
  have htail_le :
      (∑ r ∈ Finset.Ico N₀ n, m r) * failPrefixProb θ i n ≤
        ∑ r ∈ Finset.Ico N₀ n, m r * failPrefixProb θ i r := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrn : r ≤ n := (Finset.mem_Ico.mp hr).2.le
    exact mul_le_mul_of_nonneg_left (failPrefixProb_antitone θ i hrn) (hm r)
  have hico_eq :
      ∑ r ∈ Finset.Ico N₀ n, m r * failPrefixProb θ i r =
        (∑ r ∈ Finset.range n, m r * failPrefixProb θ i r) -
          (∑ r ∈ Finset.range N₀, m r * failPrefixProb θ i r) := by
    linarith [Finset.sum_range_add_sum_Ico (fun r ↦ m r * failPrefixProb θ i r) hn0]
  have hdist_n := hN₀ n hn0
  have hdist_N₀ := hN₀ N₀ le_rfl
  rw [Real.dist_eq] at hdist_n hdist_N₀
  have htail_lt : ∑ r ∈ Finset.Ico N₀ n, m r * failPrefixProb θ i r < ε / 2 := by
    rw [hico_eq]
    have h1 := (abs_lt.mp hdist_n).2
    have h2 := (abs_lt.mp hdist_N₀).1
    linarith
  have hhead_lt : S₀ * failPrefixProb θ i n < ε / 2 := by
    have h := hN₁ n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hS₀_nonneg
      (failPrefixProb_nonneg θ i n))] at h
    exact h
  calc
    (∑ r ∈ Finset.range n, m r) * failPrefixProb θ i n
      = S₀ * failPrefixProb θ i n + (∑ r ∈ Finset.Ico N₀ n, m r) * failPrefixProb θ i n := by
        rw [hsplit, add_mul]
    _ ≤ S₀ * failPrefixProb θ i n + ∑ r ∈ Finset.Ico N₀ n, m r * failPrefixProb θ i r := by
        linarith
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Exact infinite-horizon stopping-time derivation of Eq. (10) (`\label{ei}`,
`main.tex:175,185`): the expected cumulative number of Grover iterations until finding solution
`i` equals `expectedItersAt m θ i = ∑'_{j ≥ 0} m_j ∏_{k < j} cos² θ_i^{(k)}`. -/
theorem hasSum_cumulativeIters_mul_hitProb_eq_expectedItersAt {N : ℕ} {m : ℕ → ℝ}
    {θ : ℕ → Fin N → ℝ} {i : Fin N} (hm : ∀ j, 0 ≤ m j)
    (hsum : Summable (fun j ↦ m j * failPrefixProb θ i j))
    (hterm : Tendsto (failPrefixProb θ i) atTop (𝓝 0)) :
    HasSum (fun j ↦ cumulativeIters m j * hitProb θ i j) (expectedItersAt m θ i) := by
  have hnonneg : ∀ j, 0 ≤ cumulativeIters m j * hitProb θ i j := fun j ↦ by
    rw [hitProb_eq_mul]
    exact mul_nonneg (Finset.sum_nonneg fun r _ ↦ hm r)
      (mul_nonneg (failPrefixProb_nonneg θ i j) (sq_nonneg _))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hrew : (fun n ↦ ∑ j ∈ Finset.range n, cumulativeIters m j * hitProb θ i j) =
      fun n ↦ (∑ j ∈ Finset.range n, m j * failPrefixProb θ i j) -
        (∑ r ∈ Finset.range n, m r) * failPrefixProb θ i n := by
    funext n
    linarith [sum_cumulativeIters_mul_hitProb m θ i n]
  rw [hrew, expectedItersAt_eq_tsum]
  simpa using
    hsum.hasSum.tendsto_sum_nat.sub (tendsto_cumulative_mul_failPrefixProb_zero hm hsum hterm)

/-- `tsum` form of Eq. (10) (`\label{ei}`, `main.tex:175`):
`∑' j, cumulativeIters m j * hitProb θ i j = expectedItersAt m θ i`. -/
theorem tsum_cumulativeIters_mul_hitProb_eq_expectedItersAt {N : ℕ} {m : ℕ → ℝ}
    {θ : ℕ → Fin N → ℝ} {i : Fin N} (hm : ∀ j, 0 ≤ m j)
    (hsum : Summable (fun j ↦ m j * failPrefixProb θ i j))
    (hterm : Tendsto (failPrefixProb θ i) atTop (𝓝 0)) :
    ∑' j, cumulativeIters m j * hitProb θ i j = expectedItersAt m θ i :=
  (hasSum_cumulativeIters_mul_hitProb_eq_expectedItersAt hm hsum hterm).tsum_eq

/-- Weighted total expectation Eq. (12) (`main.tex:189`): averaging the per-solution cumulative
stopping-time expectations under prior `p` equals `expectedIters p m θ`. -/
theorem sum_prior_cumulative_eq_expectedIters {N : ℕ} (p : Fin N → ℝ) {m : ℕ → ℝ}
    {θ : ℕ → Fin N → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hsum : ∀ i, Summable (fun j ↦ m j * failPrefixProb θ i j))
    (hterm : ∀ i, Tendsto (failPrefixProb θ i) atTop (𝓝 0)) :
    ∑ i : Fin N, p i * (∑' j, cumulativeIters m j * hitProb θ i j) = expectedIters p m θ := by
  rw [expectedIters_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_cumulativeIters_mul_hitProb_eq_expectedItersAt hm (hsum i) (hterm i)]

/-! ### Section 2.3: Modified Finite-Horizon Method and Monotonicity -/

/-- Stopping-time probability distribution for the `(K + 1)`-step modified method when the
solution is `i`: step `k < K` succeeds with probability `modFailPrefixProb θ i k * sin² θ_i^{(k)}`,
and the final step `Fin.last K` succeeds with certainty upon being reached (`main.tex:196`). -/
def modHitProb {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) (j : Fin (K + 1)) : ℝ :=
  Fin.lastCases (modFailPrefixProb θ i (Fin.last K))
    (fun k ↦ modFailPrefixProb θ i k.castSucc * Real.sin (θ k i) ^ 2) j

/-- Every modified-method stopping probability is nonnegative. -/
theorem modHitProb_nonneg {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) (j : Fin (K + 1)) :
    0 ≤ modHitProb θ i j := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [modHitProb, Fin.lastCases_last]
    exact modFailPrefixProb_nonneg θ i (Fin.last K)
  · simp only [modHitProb, Fin.lastCases_castSucc]
    exact mul_nonneg (modFailPrefixProb_nonneg θ i k.castSucc) (sq_nonneg _)

/-- Cumulative Grover iterations `∑_{r ≤ j} modStepCount m mLast r` up to step `j` in the
`(K + 1)`-step modified method. -/
def modCumulativeIters {K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (j : Fin (K + 1)) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (K + 1) ↦ (r : ℕ) ≤ (j : ℕ)), modStepCount m mLast r

private def extendStep {K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (j : ℕ) : ℝ :=
  if h : j < K + 1 then modStepCount m mLast ⟨j, h⟩ else 0

private def extendAngle {N K : ℕ} (θ : Fin K → Fin N → ℝ) (k : ℕ) (i : Fin N) : ℝ :=
  if h : k < K then θ ⟨k, h⟩ i else 0

private lemma failPrefixProb_extendAngle {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N)
    (j : Fin (K + 1)) :
    failPrefixProb (extendAngle θ) i j = modFailPrefixProb θ i j := by
  rw [failPrefixProb_eq_prod, modFailPrefixProb_eq_prod]
  refine Finset.prod_bij (fun (k : ℕ) hk ↦ ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.lt_succ_iff.mp j.isLt)⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp [Finset.mem_range.mp hk]
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro k hk
    have hkj : (k : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hk).2
    exact ⟨k.val, Finset.mem_range.mpr hkj, rfl⟩
  · intro k hk
    have hkK : k < K := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp j.isLt)
    simp [extendAngle, hkK]

private lemma cumulativeIters_extendStep {K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (j : Fin (K + 1)) :
    cumulativeIters (extendStep m mLast) j = modCumulativeIters m mLast j := by
  rw [cumulativeIters, modCumulativeIters]
  refine Finset.sum_bij (fun (r : ℕ) hr ↦ ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr)
      j.isLt⟩) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro r hr
    have hrj : (r : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hr).2
    exact ⟨r.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hrj), rfl⟩
  · intro r hr
    have hrK : r < K + 1 := lt_of_lt_of_le (Finset.mem_range.mp hr) j.isLt
    simp [extendStep, hrK]

/-- The stopping-time probabilities of the `(K + 1)`-step modified method sum to `1`. -/
theorem sum_modHitProb_eq_one {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin (K + 1), modHitProb θ i j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [modHitProb, Fin.lastCases_last, Fin.lastCases_castSucc]
  have hsum :
      ∑ k : Fin K, modFailPrefixProb θ i k.castSucc * Real.sin (θ k i) ^ 2 =
        ∑ k ∈ Finset.range K, hitProb (extendAngle θ) i k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ hitProb (extendAngle θ) i k) K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hitProb_eq_mul, ← failPrefixProb_extendAngle θ i k.castSucc]
    simp [extendAngle, k.isLt]
  have hlast := failPrefixProb_extendAngle θ i (Fin.last K)
  simp only [Fin.val_last] at hlast
  rw [hsum, sum_hitProb_eq_one_sub_failPrefixProb, hlast]
  ring

/-- Exact derivation of Eq. (13) (`\label{expected}`, `main.tex:200`) for each solution index `i`:
the expected cumulative Grover iterations of the `(K + 1)`-step modified stopping rule equals
`modExpectedItersAt m mLast θ i`. -/
theorem sum_modCumulativeIters_mul_modHitProb_eq_modExpectedItersAt {N K : ℕ}
    (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin (K + 1), modCumulativeIters m mLast j * modHitProb θ i j =
      modExpectedItersAt m mLast θ i := by
  rw [Fin.sum_univ_castSucc, modExpectedItersAt_eq_sum, Fin.sum_univ_castSucc]
  simp only [modHitProb, Fin.lastCases_last, Fin.lastCases_castSucc, modStepCount_last,
    modStepCount_castSucc]
  have hfirst :
      ∑ k : Fin K, modCumulativeIters m mLast k.castSucc *
          (modFailPrefixProb θ i k.castSucc * Real.sin (θ k i) ^ 2) =
        ∑ k ∈ Finset.range K,
          cumulativeIters (extendStep m mLast) k * hitProb (extendAngle θ) i k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      cumulativeIters (extendStep m mLast) k * hitProb (extendAngle θ) i k) K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hitProb_eq_mul, ← cumulativeIters_extendStep m mLast k.castSucc,
      ← failPrefixProb_extendAngle θ i k.castSucc]
    simp [extendAngle, k.isLt]
  have hlast_cum :
      modCumulativeIters m mLast (Fin.last K) =
        (∑ r ∈ Finset.range K, extendStep m mLast r) + mLast := by
    rw [← cumulativeIters_extendStep m mLast (Fin.last K), cumulativeIters]
    change ∑ r ∈ Finset.range (K + 1), extendStep m mLast r = _
    rw [Finset.sum_range_succ]
    have hK : extendStep m mLast K = mLast := by
      simp only [extendStep, Nat.lt_succ_self, ↓reduceDIte]
      exact modStepCount_last m mLast
    rw [hK]
  have hrhs :
      ∑ k : Fin K, m k * modFailPrefixProb θ i k.castSucc =
        ∑ k ∈ Finset.range K, extendStep m mLast k * failPrefixProb (extendAngle θ) i k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      extendStep m mLast k * failPrefixProb (extendAngle θ) i k) K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkK1 : (k : ℕ) < K + 1 := Nat.lt_succ_of_lt k.isLt
    have hstep : extendStep m mLast k = m k := by
      simp only [extendStep, hkK1, ↓reduceDIte]
      exact modStepCount_castSucc m mLast k
    rw [hstep, ← failPrefixProb_extendAngle θ i k.castSucc]
    rfl
  have habel := sum_cumulativeIters_mul_hitProb (extendStep m mLast) (extendAngle θ) i K
  have hlast := failPrefixProb_extendAngle θ i (Fin.last K)
  simp only [Fin.val_last] at hlast
  rw [hfirst, hlast_cum, hrhs, ← hlast]
  linarith

/-- Weighted total stopping-time expectation identity for Eq. (13) (`\label{expected}`,
`main.tex:200`). -/
theorem expected_modStoppingCost_eq_modExpectedIters {N K : ℕ} (p : Fin N → ℝ)
    (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ) :
    ∑ i : Fin N, p i * (∑ j : Fin (K + 1), modCumulativeIters m mLast j * modHitProb θ i j) =
      modExpectedIters p m mLast θ := by
  rw [modExpectedIters_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_modCumulativeIters_mul_modHitProb_eq_modExpectedItersAt]

/-- Embedding a `K`-step iteration schedule into a `(K + 1)`-step schedule by appending a zero
step (`m_K = 0`). -/
def embedStep {K : ℕ} (m : Fin K → ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc m 0

/-- Embedding a `K`-step angle schedule into a `(K + 1)`-step schedule by appending zero angles
(`θ_i^{(K)} = 0`). -/
def embedAngle {N K : ℕ} (θ : Fin K → Fin N → ℝ) : Fin (K + 1) → Fin N → ℝ :=
  Fin.snoc θ (fun _ ↦ 0)

/-- Appending a zero step preserves feasibility Eq. (15). -/
theorem isFeasibleConfig_embed {N K : ℕ} {m : Fin K → ℝ} {θ : Fin K → Fin N → ℝ}
    (hfeas : IsFeasibleConfig m θ) :
    IsFeasibleConfig (embedStep m) (embedAngle θ) := by
  rw [isFeasibleConfig_iff_defect_zero] at hfeas ⊢
  intro j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [constraintDefect_eq, embedStep, embedAngle]
  · simpa [constraintDefect_eq, embedStep, embedAngle] using hfeas k

/-- Appending a zero step leaves `modExpectedItersAt` unchanged (`main.tex:260`). -/
theorem modExpectedItersAt_embed {N K : ℕ} (m : Fin K → ℝ) (mLast : ℝ)
    (θ : Fin K → Fin N → ℝ) (i : Fin N) :
    modExpectedItersAt (embedStep m) mLast (embedAngle θ) i =
      modExpectedItersAt m mLast θ i := by
  rw [modExpectedItersAt_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    modExpectedItersAt_eq_sum, Fin.sum_univ_castSucc]
  simp only [modStepCount_castSucc, modStepCount_last, embedStep, Fin.snoc_last, Fin.snoc_castSucc,
    zero_mul, add_zero]
  have hpref_k : ∀ k : Fin K,
      modFailPrefixProb (embedAngle θ) i k.castSucc.castSucc =
        modFailPrefixProb θ i k.castSucc := by
    intro k
    rw [modFailPrefixProb_eq_prod, modFailPrefixProb_eq_prod]
    refine Finset.prod_bij (fun (r : Fin (K + 1)) hr ↦ (⟨r.val, lt_trans
        (Finset.mem_filter.mp hr).2 k.isLt⟩ : Fin K)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      exact (Finset.mem_filter.mp hr).2
    · intro a _ b _ h
      exact Fin.ext (congrArg (Fin.val (n := K)) h)
    · intro r hr
      have hrk : (r : ℕ) < (k : ℕ) := (Finset.mem_filter.mp hr).2
      exact ⟨r.castSucc, by simp [hrk], rfl⟩
    · intro r hr
      have hrK : (r : ℕ) < K := lt_trans (Finset.mem_filter.mp hr).2 k.isLt
      simp only [embedAngle, Fin.snoc, hrK, ↓reduceDIte, cast_eq]
      rfl
  have hpref_last :
      modFailPrefixProb (embedAngle θ) i (Fin.last (K + 1)) =
        modFailPrefixProb θ i (Fin.last K) := by
    rw [modFailPrefixProb_last, modFailPrefixProb_last, Fin.prod_univ_castSucc]
    simp [embedAngle, Real.cos_zero]
  rw [hpref_last]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpref_k k]

/-- Appending a zero step leaves `modExpectedIters` unchanged, so increasing the step budget `n`
cannot increase the optimal expected number of iterations (`main.tex:260`). -/
theorem modExpectedIters_embed {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ) (mLast : ℝ)
    (θ : Fin K → Fin N → ℝ) :
    modExpectedIters p (embedStep m) mLast (embedAngle θ) = modExpectedIters p m mLast θ := by
  rw [modExpectedIters_eq_sum, modExpectedIters_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modExpectedItersAt_embed]

/-! ### Section 2.4: Constraint Equations -/

/-- Single-step derivation of Eq. (15) (`\label{const}`, `main.tex:214`) from the linearized
small-angle relation `θ_i = 2 m c_i` (Eq. (14), `main.tex:209`) and normalization
`∑_i c_i² = 1`. -/
theorem sum_sq_eq_four_mul_sq_of_linearized {N : ℕ} {c θ : Fin N → ℝ} {m : ℝ}
    (hc : ∑ i : Fin N, c i ^ 2 = 1) (hlin : ∀ i : Fin N, θ i = 2 * m * c i) :
    ∑ i : Fin N, θ i ^ 2 = 4 * m ^ 2 := by
  have hsum : ∑ i : Fin N, θ i ^ 2 = (4 * m ^ 2) * ∑ i : Fin N, c i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlin i]
    ring
  rw [hsum, hc, mul_one]

/-- Multi-step derivation of `IsFeasibleConfig` (Eq. (15), `main.tex:214`) from
the linearized approximation Eq. (14) (`main.tex:209`). -/
theorem isFeasibleConfig_of_linearized {N K : ℕ} {c θ : Fin K → Fin N → ℝ} {m : Fin K → ℝ}
    (hc : ∀ j : Fin K, ∑ i : Fin N, c j i ^ 2 = 1)
    (hlin : ∀ (j : Fin K) (i : Fin N), θ j i = 2 * m j * c j i) :
    IsFeasibleConfig m θ := by
  rw [isFeasibleConfig_iff]
  intro j
  exact sum_sq_eq_four_mul_sq_of_linearized (hc j) (hlin j)

/-- Exact trigonometric normalization constraint corresponding to Eq. (7) (`\label{restoreci}`,
`main.tex:148`): `∑_i sin²(θ_i / (2m + 1)) = 1`. -/
theorem sum_sin_sq_finalAngle_div_eq_one {N : ℕ} (m : ℕ) {c : Fin N → ℝ}
    (hc_nonneg : ∀ i : Fin N, 0 ≤ c i) (hc_norm : ∑ i : Fin N, c i ^ 2 = 1) :
    ∑ i : Fin N, Real.sin (finalAngle m c i / (2 * (m : ℝ) + 1)) ^ 2 = 1 := by
  have hle : ∀ i : Fin N, c i ≤ 1 := by
    intro i
    have hsq : c i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ i)
      linarith
    nlinarith [hc_nonneg i]
  calc
    ∑ i : Fin N, Real.sin (finalAngle m c i / (2 * (m : ℝ) + 1)) ^ 2
      = ∑ i : Fin N, c i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [amplitude_eq_sin_finalAngle_div m (by linarith [hc_nonneg i]) (hle i)]
    _ = 1 := hc_norm

/-- Exact comparison between the linearized angle Eq. (14) and the true final angle Eq. (7):
`2 m c_i ≤ (2m + 1) arcsin c_i` for `c_i ∈ [0, 1]`. -/
theorem two_mul_le_finalAngle {N : ℕ} (m : ℕ) {c : Fin N → ℝ} {i : Fin N}
    (h0 : 0 ≤ c i) (h1 : c i ≤ 1) :
    2 * (m : ℝ) * c i ≤ finalAngle m c i := by
  have harcsin_nonneg : 0 ≤ Real.arcsin (c i) := Real.arcsin_nonneg.mpr h0
  have hle : c i ≤ Real.arcsin (c i) := by
    have hsin := Real.sin_le harcsin_nonneg
    rwa [Real.sin_arcsin (by linarith) h1] at hsin
  rw [finalAngle_eq_mul_arcsin]
  nlinarith

/-- Exact comparison between Eq. (15) and the true final angles Eq. (7):
`4 m² ≤ ∑_i θ_i²` for every normalized nonnegative initial state. -/
theorem four_mul_sq_le_sum_finalAngle_sq {N : ℕ} (m : ℕ) {c : Fin N → ℝ}
    (hc_nonneg : ∀ i : Fin N, 0 ≤ c i) (hc_norm : ∑ i : Fin N, c i ^ 2 = 1) :
    4 * (m : ℝ) ^ 2 ≤ ∑ i : Fin N, finalAngle m c i ^ 2 := by
  have hle : ∀ i : Fin N, c i ≤ 1 := by
    intro i
    have hsq : c i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ i)
      linarith
    nlinarith [hc_nonneg i]
  have hlin := sum_sq_eq_four_mul_sq_of_linearized hc_norm (θ := fun i ↦ 2 * (m : ℝ) * c i)
    (fun _ ↦ rfl)
  rw [← hlin]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : 0 ≤ 2 * (m : ℝ) * c i :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) (hc_nonneg i)
  have h2 := two_mul_le_finalAngle m (hc_nonneg i) (hle i)
  nlinarith

end

end Papers.arxiv_2207_10770
