module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07782.AllocationConvergence
public import Papers.arxiv_2201_07782.RateFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Multi-Alternative Multi-Context Counterexample to the Adaptive Exponential Rate

This module constructs an explicit `Fin 3 × Fin 2` counterexample refuting the optimal exponential
convergence-rate claim for adaptive sequential GP-C-OCBA from finite initial sample counts in
Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes*
(`arXiv:2201.07782v1`, Section 6.2) in Lean with standard axioms.

## Main declarations

- **Counterexample instance (`Fin 3 × Fin 2`)**: `ceRateF`, `ceRateSigmaSq`, `ceRatePiStar`,
  `ceRateInitCounts`, `ceRateWeights`, `ceRateF_isUniqueBest`, `ceRateSigmaSq_pos`,
  `ceRateInitCounts_pos`, `ceRateWeights_pos`, `sum_ceRateWeights`.
- **Static rate lower bounds and trapping event**: `ceRate_optimalRate_ge`,
  `ceRate_optimalEta_ge`, `ceRateTrapEvent`, `ceRateTrapEvent_def`,
  `ceRate_uninfGpCOcbaCounts_eq_one_of_mem_trapEvent`,
  `ceRate_predictedBest_eq_one_of_mem_trapEvent`.
- **Sub-optimal exponential decay under adaptive GP-C-OCBA**: `ceRate_eventually_exp_le_pfs`,
  `not_logEquiv_pfsWorstCase_uninfGpCOcba`, `not_logEquiv_pfsExpected_uninfGpCOcba`,
  `not_logEquiv_pfs_uninfGpCOcba_totalBudget`, `counterexample_adaptive_uninfGpCOcba_rate`.

## Source correspondence

- Section 6.2 (Theorem 6.10): counterexample `counterexample_adaptive_uninfGpCOcba_rate` (see
  `Papers.arxiv_2201_07782.RateFunction` for the repaired non-adaptive optimal exponential
  convergence-rate theorems).

## Mathematical notes

In Theorem 6.10, applying the fixed-sample Gaussian CDF identity
`P(μ_n(π*(c), c) < μ_n(k, c)) = Φ(-√(η̂_n(k, c) n))` to the adaptive sequential GP-C-OCBA sample
counts `N_n` treats `N_n` as deterministic. Starting from any fixed finite initialization `N₀ > 0`,
an extreme negative initial draw on the true best arm `(π*(c), c)` causes GP-C-OCBA to misidentify
the leader and starve `(π*(c), c)` of further samples over `t` steps with probability decaying
strictly slower than `exp(-η* t / 2)`, even though `empFracGlobal(N_t) → p*` holds almost surely.
The explicit `Fin 3 × Fin 2` instance (`ceRateF = ![200, 20, 0]`, `σ² = 1`, `N₀ = 1`) has
`η* / 2 ≥ 1350`, while both `pfsWorstCase` and `pfsExpected` exceed `exp(-615 t)` for all
sufficiently large `t`, refuting `LogEquiv` under both step-budget and total-budget indexing.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### Multi-Alternative Multi-Context Counterexample to the Adaptive Exponential Rate -/

section AdaptiveRateCounterexample

/-- True reward table on `Fin 3 × Fin 2` for the adaptive convergence-rate counterexample:
`F(0, c) = 200`, `F(1, c) = 20`, and `F(2, c) = 0` for both contexts `c : Fin 2`. -/
def ceRateF : Fin 3 → Fin 2 → ℝ := fun k _ ↦ ![200, 20, 0] k

/-- Definitional unfolding of `ceRateF`. -/
theorem ceRateF_def (k : Fin 3) (c : Fin 2) : ceRateF k c = ![200, 20, 0] k := by rfl

/-- Evaluation of `ceRateF` at alternative `0`. -/
@[simp] theorem ceRateF_zero (c : Fin 2) : ceRateF 0 c = 200 := by rfl

/-- Evaluation of `ceRateF` at alternative `1`. -/
@[simp] theorem ceRateF_one (c : Fin 2) : ceRateF 1 c = 20 := by rfl

/-- Evaluation of `ceRateF` at alternative `2`. -/
@[simp] theorem ceRateF_two (c : Fin 2) : ceRateF 2 c = 0 := by rfl

/-- Unit observation noise variance table on `Fin 3 × Fin 2`. -/
def ceRateSigmaSq : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Pointwise evaluation of `ceRateSigmaSq`. -/
@[simp] theorem ceRateSigmaSq_apply (k : Fin 3) (c : Fin 2) : ceRateSigmaSq k c = 1 := by rfl

/-- Unique optimal decision policy selecting alternative `0` at both contexts on `Fin 2`. -/
def ceRatePiStar : Fin 2 → Fin 3 := fun _ ↦ 0

/-- Pointwise evaluation of `ceRatePiStar`. -/
@[simp] theorem ceRatePiStar_apply (c : Fin 2) : ceRatePiStar c = 0 := by rfl

/-- Unit initial sample-count table (`1` initial observation per pair, total initial count `6`). -/
def ceRateInitCounts : Fin 3 → Fin 2 → ℕ := fun _ _ ↦ 1

/-- Pointwise evaluation of `ceRateInitCounts`. -/
@[simp] theorem ceRateInitCounts_apply (k : Fin 3) (c : Fin 2) :
    ceRateInitCounts k c = 1 := by rfl

/-- Uniform context weights `1 / 2` on `Fin 2`. -/
def ceRateWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Pointwise evaluation of `ceRateWeights`. -/
@[simp] theorem ceRateWeights_apply (c : Fin 2) : ceRateWeights c = 1 / 2 := by rfl

/-- `ceRatePiStar` is the strictly unique best policy for `ceRateF`. -/
theorem ceRateF_isUniqueBest : IsUniqueBest ceRateF ceRatePiStar := by
  rw [isUniqueBest_iff]; intro c k hk
  fin_cases k <;> first | exact absurd rfl hk | norm_num

/-- Strict positivity of `ceRateSigmaSq`. -/
theorem ceRateSigmaSq_pos (k : Fin 3) (c : Fin 2) : 0 < ceRateSigmaSq k c := by simp

/-- Strict positivity of `ceRateInitCounts`. -/
theorem ceRateInitCounts_pos (k : Fin 3) (c : Fin 2) : 0 < ceRateInitCounts k c := by simp

/-- Strict positivity of `ceRateWeights`. -/
theorem ceRateWeights_pos (c : Fin 2) : 0 < ceRateWeights c := by norm_num

/-- `ceRateWeights` sums to `1` across `Fin 2`. -/
theorem sum_ceRateWeights : ∑ c : Fin 2, ceRateWeights c = 1 := by simp

/-- On `(ceRateF, ceRateSigmaSq, ceRatePiStar)`, the optimal static minimax rate `optimalRate` is
at least `1350` (witnessed at `uniformAllocation = 1 / 6`). -/
theorem ceRate_optimalRate_ge :
    1350 ≤ optimalRate ceRateF ceRateSigmaSq ceRatePiStar
      ceRateF_isUniqueBest ceRateSigmaSq_pos := by
  refine le_trans ?_ (contextualRate_le_optimalRate ceRateF_isUniqueBest ceRateSigmaSq_pos
    (isPositiveAllocation_uniformAllocation (K := Fin 3) (C := Fin 2)))
  rw [contextualRate_def]
  refine Finset.le_inf' _ _ fun kc hkc ↦ ?_
  have hk : kc.1 ≠ 0 := by simpa using (mem_suboptimalPairs ceRatePiStar kc).mp hkc
  rcases kc with ⟨k, c⟩
  fin_cases k <;> fin_cases c <;>
    first | exact absurd rfl hk | (simp [rateTerm_apply, uniformAllocation_apply]; norm_num)

/-- On `(ceRateF, ceRateSigmaSq, ceRatePiStar)`, `optimalEta` is at least `2700`. -/
theorem ceRate_optimalEta_ge :
    2700 ≤ optimalEta ceRateF ceRateSigmaSq ceRatePiStar
      ceRateF_isUniqueBest ceRateSigmaSq_pos := by
  have h := ceRate_optimalRate_ge
  rw [optimalRate_eq_optimalEta_div_two ceRateF ceRateSigmaSq ceRatePiStar
    ceRateF_isUniqueBest ceRateSigmaSq_pos] at h
  linarith

/-- Initial-draw trapping event at step budget `t`: the single initial draw at `(0, 0)` is at most
`-20 - 35 * √t` while the first `t + 1` draws at `(1, 0)` and `(2, 0)` lie in `[18, 22]` and
`[-2, 2]`, respectively. -/
def ceRateTrapEvent (t : ℕ) : Set (ObsSpace (Fin 3) (Fin 2)) :=
  {ω | ω 0 (0, 0) ≤ -20 - 35 * Real.sqrt (t : ℝ) ∧
    (∀ m ∈ Finset.range (t + 1), ω m (1, 0) ∈ Set.Icc (18 : ℝ) 22) ∧
    (∀ m ∈ Finset.range (t + 1), ω m (2, 0) ∈ Set.Icc (-2 : ℝ) 2)}

/-- Definitional unfolding of `ceRateTrapEvent`. -/
theorem ceRateTrapEvent_def (t : ℕ) :
    ceRateTrapEvent t = {ω | ω 0 (0, 0) ≤ -20 - 35 * Real.sqrt (t : ℝ) ∧
      (∀ m ∈ Finset.range (t + 1), ω m (1, 0) ∈ Set.Icc (18 : ℝ) 22) ∧
      (∀ m ∈ Finset.range (t + 1), ω m (2, 0) ∈ Set.Icc (-2 : ℝ) 2)} := by rfl

private lemma uninfGpCOcbaCounts_bounds {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (σSq : K → C → ℝ) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) (s : ℕ) (k : K) (c : C) :
    N₀ k c ≤ uninfGpCOcbaCounts σSq N₀ ω s k c ∧
      uninfGpCOcbaCounts σSq N₀ ω s k c ≤ N₀ k c + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [uninfGpCOcbaCounts_succ]
    exact ⟨ih.1.trans (le_incrementCount _ _ k c),
      (incrementCount_le_add_one _ _ k c).trans (by omega)⟩

private lemma measurable_uninformativeMean_uninfGpCOcbaCounts {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    (σSq : K → C → ℝ) (N₀ : K → C → ℕ) (t : ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦ uninformativeMean
      (sampleSum ω (uninfGpCOcbaCounts σSq N₀ ω t) k)
      (uninfGpCOcbaCounts σSq N₀ ω t k) c) := by
  have hcnt := measurable_uninfGpCOcbaCounts σSq N₀ t k c
  have heq : (fun ω : ObsSpace K C ↦ uninformativeMean
      (sampleSum ω (uninfGpCOcbaCounts σSq N₀ ω t) k) (uninfGpCOcbaCounts σSq N₀ ω t k) c) =
      fun ω ↦ (∑ m ∈ Finset.range (N₀ k c + t + 1),
        if m < uninfGpCOcbaCounts σSq N₀ ω t k c then ω m (k, c) else 0) /
        (uninfGpCOcbaCounts σSq N₀ ω t k c : ℝ) := by
    ext ω; rw [uninformativeMean_def, sampleSum_def]; congr 1
    rw [← Finset.sum_filter]; congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]
    have hb := (uninfGpCOcbaCounts_bounds σSq N₀ ω t k c).2; omega
  rw [heq]
  exact (Finset.measurable_sum _ fun m _ ↦ Measurable.ite
    (measurableSet_lt measurable_const hcnt)
    ((measurable_pi_apply (k, c)).comp (measurable_pi_apply m)) measurable_const).div
    (measurable_of_countable (Nat.cast : ℕ → ℝ) |>.comp hcnt)

private lemma ceRate_mean_bounds_of_eq_one {t s : ℕ} (hst : s ≤ t)
    {ω : ObsSpace (Fin 3) (Fin 2)} (hω : ω ∈ ceRateTrapEvent t)
    (hN0 : uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω s 0 0 = 1) :
    let N := uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω s
    let μ (k : Fin 3) (c : Fin 2) := uninformativeMean (sampleSum ω N k) (N k) c
    μ 0 0 ≤ -20 - 35 * Real.sqrt (t : ℝ) ∧
      μ 1 0 ∈ Set.Icc (18 : ℝ) 22 ∧ μ 2 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ predictedBest μ 0 = 1 := by
  intro N μ
  rw [ceRateTrapEvent_def] at hω
  have hμ0 : μ 0 0 ≤ -20 - 35 * Real.sqrt (t : ℝ) := by
    dsimp only [μ, N]; rw [uninformativeMean_def, sampleSum_def, hN0]; simpa using hω.1
  have hIcc : ∀ (k : Fin 3) (lo hi : ℝ),
      (∀ m ∈ Finset.range (t + 1), ω m (k, 0) ∈ Set.Icc lo hi) → μ k 0 ∈ Set.Icc lo hi := by
    intro k lo hi hmem
    obtain ⟨hge1, hle_s⟩ := uninfGpCOcbaCounts_bounds ceRateSigmaSq ceRateInitCounts ω s k 0
    simp only [ceRateInitCounts_apply] at hge1 hle_s
    have hle_t : N k 0 ≤ t + 1 := by dsimp only [N]; omega
    have hNR_pos : (0 : ℝ) < (N k 0 : ℝ) := Nat.cast_pos.mpr hge1
    have hsub : ∀ m ∈ Finset.range (N k 0), ω m (k, 0) ∈ Set.Icc lo hi := fun m hm ↦
      hmem m (Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans_le hle_t))
    dsimp only [μ]; rw [uninformativeMean_def, sampleSum_def]
    refine ⟨(le_div_iff₀ hNR_pos).mpr ?_, (div_le_iff₀ hNR_pos).mpr ?_⟩
    · calc lo * (N k 0 : ℝ) = ∑ _m ∈ Finset.range (N k 0), lo := by simp [mul_comm]
        _ ≤ ∑ m ∈ Finset.range (N k 0), ω m (k, 0) := Finset.sum_le_sum fun m hm ↦ (hsub m hm).1
    · calc ∑ m ∈ Finset.range (N k 0), ω m (k, 0)
          ≤ ∑ _m ∈ Finset.range (N k 0), hi := Finset.sum_le_sum fun m hm ↦ (hsub m hm).2
        _ = hi * (N k 0 : ℝ) := by simp [mul_comm]
  have hμ1 := hIcc 1 18 22 hω.2.1; have hμ2 := hIcc 2 (-2) 2 hω.2.2
  refine ⟨hμ0, hμ1, hμ2, predictedBest_eq_of_strict fun k hk ↦ ?_⟩
  have hsq_nn : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
  fin_cases k
  · change μ 0 0 < μ 1 0; linarith [hμ1.1]
  · exact absurd rfl hk
  · change μ 2 0 < μ 1 0; linarith [hμ1.1, hμ2.2]

/-- On `ceRateTrapEvent t` (`1 ≤ t`), adaptive `uninfGpCOcbaCounts` never allocates an additional
sample to the true best pair `(0, 0)` at any step `s ≤ t`: `N_s(0, 0) = 1`. -/
theorem ceRate_uninfGpCOcbaCounts_eq_one_of_mem_trapEvent {t s : ℕ} (ht : 1 ≤ t) (hst : s ≤ t)
    {ω : ObsSpace (Fin 3) (Fin 2)} (hω : ω ∈ ceRateTrapEvent t) :
    uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω s 0 0 = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_lt : s < t := Nat.lt_of_succ_le hst
    have hN0 := ih hs_lt.le
    let N := uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω s
    let μ (k : Fin 3) (c : Fin 2) := uninformativeMean (sampleSum ω N k) (N k) c
    let v (k : Fin 3) (c : Fin 2) := uninformativeVar ceRateSigmaSq k (N k) c
    obtain ⟨hμ0, hμ1, hμ2, hpb0⟩ := ceRate_mean_bounds_of_eq_one hs_lt.le hω hN0
    obtain ⟨hN1_ge, _⟩ := uninfGpCOcbaCounts_bounds ceRateSigmaSq ceRateInitCounts ω s 1 0
    obtain ⟨hN2_ge, hN2_le⟩ := uninfGpCOcbaCounts_bounds ceRateSigmaSq ceRateInitCounts ω s 2 0
    simp only [ceRateInitCounts_apply] at hN1_ge hN2_ge hN2_le
    have hv1_pos : 0 < v 1 0 := by
      dsimp only [v]; rw [uninformativeVar_def, ceRateSigmaSq_apply]; positivity
    have hv1_le1 : v 1 0 ≤ 1 := by
      dsimp only [v]; rw [uninformativeVar_def, ceRateSigmaSq_apply]
      exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hN1_ge) (Nat.cast_nonneg _)
    have hv0_eq1 : v 0 0 = 1 := by
      dsimp only [v, N]; rw [uninformativeVar_def, ceRateSigmaSq_apply, hN0]; norm_num
    have hv2_pos : 0 < v 2 0 := by
      dsimp only [v]; rw [uninformativeVar_def, ceRateSigmaSq_apply]; positivity
    have hN2_le_t : (N 2 0 : ℝ) ≤ (t : ℝ) := by
      dsimp only [N]
      exact_mod_cast (show uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω s 2 0 ≤ t by omega)
    have hz2_le : gpCOcbaZeta μ v 2 0 ≤ 576 * (t : ℝ) := by
      rw [gpCOcbaZeta_def, hpb0]
      have hgap_sq : (μ 1 0 - μ 2 0) ^ 2 ≤ 576 := by nlinarith [hμ1.1, hμ1.2, hμ2.1, hμ2.2]
      calc (μ 1 0 - μ 2 0) ^ 2 / (v 1 0 + v 2 0)
          ≤ 576 / v 2 0 := (div_le_div_of_nonneg_right hgap_sq (by positivity)).trans
              (div_le_div_of_nonneg_left (by norm_num) hv2_pos (by linarith))
        _ = 576 * (N 2 0 : ℝ) := by
            dsimp only [v]; rw [uninformativeVar_def, ceRateSigmaSq_apply]; field_simp
        _ ≤ 576 * (t : ℝ) := mul_le_mul_of_nonneg_left hN2_le_t (by norm_num)
    have hz0_gt : (1225 / 2 : ℝ) * (t : ℝ) < gpCOcbaZeta μ v 0 0 := by
      rw [gpCOcbaZeta_def, hpb0]
      have hsq_nn : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
      have hsq_gt : 1225 * (t : ℝ) < (μ 1 0 - μ 0 0) ^ 2 := by
        have hp : (35 * Real.sqrt (t : ℝ)) ^ 2 < (μ 1 0 - μ 0 0) ^ 2 :=
          pow_lt_pow_left₀ (by linarith [hμ1.1]) (by positivity) (by decide : 2 ≠ 0)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)] at hp; linarith
      calc (1225 / 2 : ℝ) * (t : ℝ) < (μ 1 0 - μ 0 0) ^ 2 / 2 := by linarith
        _ ≤ (μ 1 0 - μ 0 0) ^ 2 / (v 1 0 + v 0 0) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    have htR_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have hz_lt : gpCOcbaZeta μ v 2 0 < gpCOcbaZeta μ v 0 0 := by linarith
    have hmin_ne : gpCOcbaMinPair μ v ≠ (0, 0) := fun heq ↦ by
      have hle := gpCOcbaZeta_gpCOcbaMinPair_le μ v (c := 0) (k := 2) (by rw [hpb0]; decide)
      rw [heq] at hle; exact hz_lt.not_ge hle
    have hch_ne : (0, 0) ≠ gpCOcbaChoice μ v N := fun heq ↦ by
      symm at heq; rw [gpCOcbaChoice_def] at heq; dsimp only at heq
      split_ifs at heq with hpsi
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h2, hpb0] at h1; exact absurd h1 (by decide)
      · exact hmin_ne heq
    rw [uninfGpCOcbaCounts_succ, incrementCount_of_ne _ hch_ne, hN0]

/-- On `ceRateTrapEvent t` (`1 ≤ t`), the plug-in sample-mean decision rule at step `t` selects
suboptimal alternative `1 ≠ 0` in context `0`. -/
theorem ceRate_predictedBest_eq_one_of_mem_trapEvent {t : ℕ} (ht : 1 ≤ t)
    {ω : ObsSpace (Fin 3) (Fin 2)} (hω : ω ∈ ceRateTrapEvent t) :
    predictedBest (fun k c ↦ uninformativeMean
      (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
      (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c) 0 = 1 :=
  (ceRate_mean_bounds_of_eq_one le_rfl hω
    (ceRate_uninfGpCOcbaCounts_eq_one_of_mem_trapEvent ht le_rfl hω)).2.2.2

private lemma gaussianReal_unit_Iic (μ z : ℝ) :
    (gaussianReal μ 1).real (Set.Iic (μ - z)) = ProbabilityTheory.gaussianQ z := by
  let _ : IsProbabilityMeasure (gaussianReal μ 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ 1
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ one_ne_zero (μ - z)]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, show μ - z - μ = -z by ring,
    ← ProbabilityTheory.gaussianQ_eq_cdf_neg]

private lemma gaussianReal_unit_Icc_ge_exp_neg_one (μ : ℝ) :
    Real.exp (-1) ≤ (gaussianReal μ 1).real (Set.Icc (μ - 2) (μ + 2)) := by
  let ν := gaussianReal μ 1
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ 1
  have hcov : (Set.univ : Set ℝ) ⊆ Set.Icc (μ - 2) (μ + 2) ∪ Set.Iic (μ - 2) ∪ Set.Ioi (μ + 2) :=
    fun x _ ↦ by
      by_cases h1 : x ≤ μ - 2 <;> [exact Or.inl (Or.inr h1);
        by_cases h2 : μ + 2 < x <;>
          [exact Or.inr h2; exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)]]
  have huniv : 1 ≤ ν.real (Set.Icc (μ - 2) (μ + 2)) + ν.real (Set.Iic (μ - 2)) +
      ν.real (Set.Ioi (μ + 2)) :=
    probReal_univ.symm.trans_le ((measureReal_mono hcov).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)))
  have hlo : ν.real (Set.Iic (μ - 2)) = ProbabilityTheory.gaussianQ 2 := gaussianReal_unit_Iic μ 2
  have hhi : ν.real (Set.Ioi (μ + 2)) = ProbabilityTheory.gaussianQ 2 := by
    have hcomp : Set.Ioi (μ + 2) = (Set.Iic (μ + 2))ᶜ := by ext x; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ one_ne_zero (μ + 2)]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, show μ + 2 - μ = (2 : ℝ) by ring,
      ← ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  have hQ2 : 2 * ProbabilityTheory.gaussianQ 2 ≤ 1 / 3 := by
    have hch :=
      ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) ≤ 2)
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith [Real.add_one_le_exp (2 : ℝ)])
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num] at hch; linarith
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  linarith

private lemma ceRate_trapEvent_prob_ge (t : ℕ) :
    ProbabilityTheory.gaussianQ (220 + 35 * Real.sqrt (t : ℝ)) *
        Real.exp (-2 * ((t : ℝ) + 1)) ≤
      (obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos).real (ceRateTrapEvent t) := by
  classical
  let P := obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos
  let X (p : ℕ × Fin 3 × Fin 2) (ω : ObsSpace (Fin 3) (Fin 2)) : ℝ := ω p.1 (p.2.1, p.2.2)
  let f₁ (m : ℕ) : ℕ × Fin 3 × Fin 2 := (m, (1, 0))
  let f₂ (m : ℕ) : ℕ × Fin 3 × Fin 2 := (m, (2, 0))
  let s₁ := (Finset.range (t + 1)).image f₁; let s₂ := (Finset.range (t + 1)).image f₂
  let sAll : Finset (ℕ × Fin 3 × Fin 2) := insert (0, (0, 0)) (s₁ ∪ s₂)
  let A (p : ℕ × Fin 3 × Fin 2) : Set ℝ :=
    if p.2.1 = 0 then Set.Iic (-20 - 35 * Real.sqrt (t : ℝ))
    else if p.2.1 = 1 then Set.Icc 18 22 else Set.Icc (-2) 2
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
    exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  have hnot_mem : ((0 : ℕ), ((0 : Fin 3), (0 : Fin 2))) ∉ s₁ ∪ s₂ := fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with hp | hp <;>
    · rcases Finset.mem_image.mp hp with ⟨_, _, h⟩
      exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (by decide)
  have hA_meas : ∀ p ∈ sAll, MeasurableSet (A p) := fun p _ ↦ by
    dsimp only [A]
    split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Icc; exact measurableSet_Icc]
  have hset_eq : ceRateTrapEvent t = ⋂ p ∈ sAll, (X p) ⁻¹' A p := by
    ext ω; rw [ceRateTrapEvent_def]
    change (ω 0 (0, 0) ≤ -20 - 35 * Real.sqrt (t : ℝ) ∧
      (∀ m ∈ Finset.range (t + 1), ω m (1, 0) ∈ Set.Icc (18 : ℝ) 22) ∧
      (∀ m ∈ Finset.range (t + 1), ω m (2, 0) ∈ Set.Icc (-2 : ℝ) 2)) ↔ _
    simp only [Set.mem_iInter]
    refine ⟨fun ⟨h0, h1, h2⟩ p hp ↦ ?_, fun hall ↦ ⟨hall _ (Finset.mem_insert_self _ _),
      fun m hm ↦ hall _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ hm))),
      fun m hm ↦ hall _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ hm)))⟩⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact h0
    · rcases Finset.mem_union.mp hp' with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨m, hm, rfl⟩; exact h1 m hm
      · rcases Finset.mem_image.mp hp2 with ⟨m, hm, rfl⟩; exact h2 m hm
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos)) sAll hA_meas
  have hprod_real : P.real (ceRateTrapEvent t) =
      P.real ((X (0, (0, 0))) ⁻¹' A (0, (0, 0))) *
        (∏ m ∈ Finset.range (t + 1), P.real ((X (m, (1, 0))) ⁻¹' Set.Icc 18 22)) *
        (∏ m ∈ Finset.range (t + 1), P.real ((X (m, (2, 0))) ⁻¹' Set.Icc (-2) 2)) := by
    rw [hset_eq, measureReal_def, hind, ENNReal.toReal_prod, Finset.prod_insert hnot_mem,
      Finset.prod_union hdisj, Finset.prod_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1,
      Finset.prod_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1, mul_assoc]; rfl
  have hvar1 : ∀ k c, (⟨ceRateSigmaSq k c, (ceRateSigmaSq_pos k c).le⟩ : ℝ≥0) = 1 :=
    fun _ _ ↦ by ext; simp
  have hf0 : P.real ((X (0, (0, 0))) ⁻¹' A (0, (0, 0))) =
      ProbabilityTheory.gaussianQ (220 + 35 * Real.sqrt (t : ℝ)) := by
    have hlaw := hasLaw_coord_obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos 0 0 0
    change P.real {ω | ω 0 (0, 0) ≤ -20 - 35 * Real.sqrt (t : ℝ)} = _
    rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ y ≤ -20 - 35 * Real.sqrt (t : ℝ)) measurableSet_Iic,
      ceRateF_zero, hvar1]
    change (gaussianReal 200 1).real (Set.Iic (-20 - 35 * Real.sqrt (t : ℝ))) = _
    rw [show -20 - 35 * Real.sqrt (t : ℝ) = 200 - (220 + 35 * Real.sqrt (t : ℝ)) by ring]
    exact gaussianReal_unit_Iic 200 (220 + 35 * Real.sqrt (t : ℝ))
  have hf12 : ∀ (k : Fin 3) (m : ℕ), Real.exp (-1) ≤
      P.real ((X (m, (k, 0))) ⁻¹' Set.Icc (ceRateF k 0 - 2) (ceRateF k 0 + 2)) := fun k m ↦ by
    have hlaw := hasLaw_coord_obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos m k 0
    change Real.exp (-1) ≤ P.real {ω | ω m (k, 0) ∈ Set.Icc (ceRateF k 0 - 2) (ceRateF k 0 + 2)}
    rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ y ∈ Set.Icc (ceRateF k 0 - 2) (ceRateF k 0 + 2))
      measurableSet_Icc, hvar1]
    exact gaussianReal_unit_Icc_ge_exp_neg_one (ceRateF k 0)
  have hf1 : ∀ m, Real.exp (-1) ≤ P.real ((X (m, (1, 0))) ⁻¹' Set.Icc 18 22) := fun m ↦ by
    simpa [ceRateF_one, show (20 : ℝ) - 2 = 18 by norm_num,
      show (20 : ℝ) + 2 = 22 by norm_num] using hf12 1 m
  have hf2 : ∀ m, Real.exp (-1) ≤ P.real ((X (m, (2, 0))) ⁻¹' Set.Icc (-2) 2) := fun m ↦ by
    simpa [ceRateF_two] using hf12 2 m
  have hexp_prod : ∀ {f : ℕ → ℝ}, (∀ m, Real.exp (-1) ≤ f m) →
      Real.exp (-((t : ℝ) + 1)) ≤ ∏ m ∈ Finset.range (t + 1), f m := fun {f} hf ↦
    calc Real.exp (-((t : ℝ) + 1)) = ∏ _m ∈ Finset.range (t + 1), Real.exp (-1) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ ∏ m ∈ Finset.range (t + 1), f m := by gcongr with m _; exact hf m
  rw [hprod_real, hf0, show -2 * ((t : ℝ) + 1) = -((t : ℝ) + 1) + -((t : ℝ) + 1) by ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_prod hf1)
    (ProbabilityTheory.gaussianQ_pos _).le) (hexp_prod hf2) (Real.exp_pos _).le
    (mul_nonneg (ProbabilityTheory.gaussianQ_pos _).le (Finset.prod_nonneg fun m _ ↦
      (Real.exp_pos _).le.trans (hf1 m)))

/-- For all sufficiently large step budgets `t`, both `pfsExpected` and `pfsWorstCase` under
adaptive `uninfGpCOcbaCounts` on the counterexample instance are at least `exp(-615 * t)`. -/
theorem ceRate_eventually_exp_le_pfs :
    let P := obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos
    let πHat (t : ℕ) (ω : ObsSpace (Fin 3) (Fin 2)) :=
      predictedBest (fun k c ↦ uninformativeMean
        (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
        (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c)
    ∀ᶠ t : ℕ in atTop,
      Real.exp (-615 * (t : ℝ)) ≤ pfsExpected P ceRateWeights ceRatePiStar (πHat t) ∧
        Real.exp (-615 * (t : ℝ)) ≤ pfsWorstCase P ceRatePiStar (πHat t) := by
  intro P πHat
  let z (t : ℕ) : ℝ := 220 + 35 * Real.sqrt (t : ℝ)
  have hsq : Tendsto (fun t : ℕ ↦ (z t) ^ 2 / (t : ℝ)) atTop (𝓝 (2 * (1225 / 2 : ℝ))) := by
    have hsum : Tendsto (fun t : ℕ ↦ (48400 : ℝ) / (t : ℝ) + (15400 : ℝ) / Real.sqrt (t : ℝ) +
        (1225 : ℝ)) atTop (𝓝 (0 + 0 + 1225)) :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
          tendsto_natCast_atTop_atTop))).add tendsto_const_nhds
    rw [show (0 : ℝ) + 0 + 1225 = 2 * (1225 / 2 : ℝ) by norm_num] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hsqt : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htR).ne'
    dsimp only [z]
    rw [show (220 + 35 * Real.sqrt (t : ℝ)) ^ 2 =
      48400 + 15400 * Real.sqrt (t : ℝ) + 1225 * (Real.sqrt (t : ℝ)) ^ 2 by ring,
      Real.sq_sqrt htR.le, add_div, add_div, mul_div_cancel_right₀ _ htR.ne']
    congr 1; congr 1
    rw [div_eq_div_iff hsqt htR.ne', mul_assoc, Real.mul_self_sqrt htR.le]
  have hlogQ := tendsto_log_gaussianQ_div
    (Eventually.of_forall fun t ↦ by dsimp only [z]; positivity) hsq
  let L (t : ℕ) : ℝ := (1 / 2) * ProbabilityTheory.gaussianQ (z t) * Real.exp (-2 * ((t : ℝ) + 1))
  have hlogL : Tendsto (fun t : ℕ ↦ Real.log (L t) / (t : ℝ)) atTop (𝓝 (-614.5)) := by
    have hsub : Tendsto (fun t : ℕ ↦ (-2 : ℝ) - (2 : ℝ) / (t : ℝ)) atTop (𝓝 (-2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hcomb : Tendsto (fun t : ℕ ↦ Real.log (1 / 2 : ℝ) / (t : ℝ) +
        Real.log (ProbabilityTheory.gaussianQ (z t)) / (t : ℝ) + ((-2 : ℝ) - (2 : ℝ) / (t : ℝ)))
        atTop (𝓝 (0 + -(1225 / 2 : ℝ) + (-2 - 0))) :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlogQ).add hsub
    rw [show (0 : ℝ) + -(1225 / 2 : ℝ) + (-2 - 0) = -614.5 by norm_num] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [L]
    rw [Real.log_mul (mul_pos (by norm_num) (ProbabilityTheory.gaussianQ_pos (z t))).ne'
      (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (ProbabilityTheory.gaussianQ_pos (z t)).ne', Real.log_exp]
    field_simp [htR]; ring
  filter_upwards [eventually_ge_atTop 1,
    hlogL.eventually (eventually_ge_nhds (by norm_num : (-615 : ℝ) < -614.5))] with t ht hgt
  have hL_pos : 0 < L t := by
    dsimp only [L]; have h1 : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    exact mul_pos (mul_pos h1 (ProbabilityTheory.gaussianQ_pos _)) (Real.exp_pos _)
  have hexp_le_L : Real.exp (-615 * (t : ℝ)) ≤ L t := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) hL_pos, Real.log_exp]
    exact (le_div_iff₀ (Nat.cast_pos.mpr ht)).mp hgt
  have hm0 : MeasurableSet {ω : ObsSpace (Fin 3) (Fin 2) | πHat t ω 0 = ceRatePiStar 0} :=
    measurableSet_predictedBest_eq 0 (ceRatePiStar 0) fun k ↦
      measurable_uninformativeMean_uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts t k 0
  have hpfs0 : ProbabilityTheory.gaussianQ (z t) * Real.exp (-2 * ((t : ℝ) + 1)) ≤
      pfsContext P ceRatePiStar (πHat t) 0 := by
    rw [pfsContext_eq_measureReal_compl P hm0]
    refine (ceRate_trapEvent_prob_ge t).trans (measureReal_mono fun ω hω heq ↦ ?_)
    have h1 := ceRate_predictedBest_eq_one_of_mem_trapEvent ht hω
    change πHat t ω 0 = 1 at h1; rw [h1, ceRatePiStar_apply] at heq; exact absurd heq (by decide)
  have hpfsE : L t ≤ pfsExpected P ceRateWeights ceRatePiStar (πHat t) := by
    rw [pfsExpected_eq_sum P sum_ceRateWeights, Fin.sum_univ_two]; simp only [ceRateWeights_apply]
    have hnn1 : 0 ≤ pfsContext P ceRatePiStar (πHat t) 1 := pfsContext_nonneg P _ _ 1
    dsimp only [L]; linarith
  exact ⟨hexp_le_L.trans hpfsE, (hexp_le_L.trans hpfsE).trans
    (pfsExpected_le_pfsWorstCase P (fun c ↦ (ceRateWeights_pos c).le) sum_ceRateWeights _ _)⟩

private lemma not_logEquiv_of_exp_lb {S : ℕ → ℝ} {η : ℝ} (hη : 2700 ≤ η)
    (hS : ∀ᶠ t : ℕ in atTop, Real.exp (-615 * (t : ℝ)) ≤ S t) (c_off : ℕ) :
    ¬ LogEquiv S (fun t ↦ Real.exp (-η * ((c_off + t : ℕ) : ℝ) / 2)) := by
  intro hlog
  rw [logEquiv_iff] at hlog
  have hev : ∀ᶠ t : ℕ in atTop,
      (735 : ℝ) ≤ Real.log (S t / Real.exp (-η * ((c_off + t : ℕ) : ℝ) / 2)) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hS] with t ht hSt
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hrat : Real.exp (735 * (t : ℝ)) ≤
        S t / Real.exp (-η * ((c_off + t : ℕ) : ℝ) / 2) := by
      rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans hSt
      have hc_nn : (0 : ℝ) ≤ (c_off : ℝ) := Nat.cast_nonneg c_off
      push_cast; nlinarith
    have hlg := Real.log_le_log (Real.exp_pos _) hrat
    rw [Real.log_exp] at hlg; exact (le_div_iff₀ htR).mpr hlg
  obtain ⟨t, hge, hlt⟩ :=
    (hev.and (hlog.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  linarith

/-- Adaptive `uninfGpCOcbaCounts` fails to achieve the optimal exponential decay rate
`exp(-optimalEta * t / 2)` in `LogEquiv` for worst-case contextual false-selection probability
`pfsWorstCase` on `(ceRateF, ceRateSigmaSq, ceRatePiStar, ceRateInitCounts)`. -/
theorem not_logEquiv_pfsWorstCase_uninfGpCOcba :
    ¬ LogEquiv
      (fun t ↦ pfsWorstCase (obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos) ceRatePiStar
        (fun ω ↦ predictedBest (fun k c ↦ uninformativeMean
          (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
          (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c)))
      (fun t ↦ Real.exp (-optimalEta ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
        ceRateSigmaSq_pos * (t : ℝ) / 2)) := by
  simpa using not_logEquiv_of_exp_lb ceRate_optimalEta_ge
    (ceRate_eventually_exp_le_pfs.mono fun _ h ↦ h.2) 0

/-- Adaptive `uninfGpCOcbaCounts` fails to achieve the optimal exponential decay rate
`exp(-optimalEta * t / 2)` in `LogEquiv` for expected contextual false-selection probability
`pfsExpected` on `(ceRateF, ceRateSigmaSq, ceRatePiStar, ceRateInitCounts, ceRateWeights)`. -/
theorem not_logEquiv_pfsExpected_uninfGpCOcba :
    ¬ LogEquiv
      (fun t ↦ pfsExpected (obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos) ceRateWeights
        ceRatePiStar (fun ω ↦ predictedBest (fun k c ↦ uninformativeMean
          (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
          (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c)))
      (fun t ↦ Real.exp (-optimalEta ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
        ceRateSigmaSq_pos * (t : ℝ) / 2)) := by
  simpa using not_logEquiv_of_exp_lb ceRate_optimalEta_ge
    (ceRate_eventually_exp_le_pfs.mono fun _ h ↦ h.1) 0

/-- Adaptive `uninfGpCOcbaCounts` also fails `LogEquiv` when indexed by the exact total sample
budget `totalCount ceRateInitCounts + t` for both `pfsWorstCase` and `pfsExpected`. -/
theorem not_logEquiv_pfs_uninfGpCOcba_totalBudget :
    let P := obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos
    let ηStar := optimalEta ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
      ceRateSigmaSq_pos
    let πHat (t : ℕ) (ω : ObsSpace (Fin 3) (Fin 2)) :=
      predictedBest (fun k c ↦ uninformativeMean
        (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
        (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c)
    ¬ LogEquiv (fun t ↦ pfsWorstCase P ceRatePiStar (πHat t))
        (fun t ↦ Real.exp (-ηStar * ((totalCount ceRateInitCounts + t : ℕ) : ℝ) / 2)) ∧
      ¬ LogEquiv (fun t ↦ pfsExpected P ceRateWeights ceRatePiStar (πHat t))
        (fun t ↦ Real.exp (-ηStar * ((totalCount ceRateInitCounts + t : ℕ) : ℝ) / 2)) :=
  ⟨not_logEquiv_of_exp_lb ceRate_optimalEta_ge
    (ceRate_eventually_exp_le_pfs.mono fun _ h ↦ h.2) (totalCount ceRateInitCounts),
   not_logEquiv_of_exp_lb ceRate_optimalEta_ge
    (ceRate_eventually_exp_le_pfs.mono fun _ h ↦ h.1) (totalCount ceRateInitCounts)⟩

/-- Complete counterexample on `Fin 3 × Fin 2` demonstrating that under all standing hypotheses
(`IsUniqueBest`, positive noise variances, positive initial counts, positive context weights summing
to `1`), adaptive `uninfGpCOcbaCounts` satisfies almost-sure empirical allocation convergence to
`optimalAllocation` yet fails `LogEquiv` at rate `optimalEta / 2` for both `pfsWorstCase` and
`pfsExpected`. -/
theorem counterexample_adaptive_uninfGpCOcba_rate :
    (∀ᵐ ω ∂obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos, ∀ (k : Fin 3) (c : Fin 2),
      Tendsto (fun t ↦ empFracGlobal (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k c)
        atTop (𝓝 (optimalAllocation ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
          ceRateSigmaSq_pos k c))) ∧
    1350 ≤ optimalEta ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
      ceRateSigmaSq_pos / 2 ∧
    (∀ᶠ t : ℕ in atTop,
      Real.exp (-615 * (t : ℝ)) ≤ pfsExpected
        (obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos) ceRateWeights ceRatePiStar
        (fun ω ↦ predictedBest (fun k c ↦ uninformativeMean
          (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
          (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c))) ∧
    ¬ LogEquiv
      (fun t ↦ pfsWorstCase (obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos) ceRatePiStar
        (fun ω ↦ predictedBest (fun k c ↦ uninformativeMean
          (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
          (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c)))
      (fun t ↦ Real.exp (-optimalEta ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
        ceRateSigmaSq_pos * (t : ℝ) / 2)) ∧
    ¬ LogEquiv
      (fun t ↦ pfsExpected (obsMeasure ceRateF ceRateSigmaSq ceRateSigmaSq_pos) ceRateWeights
        ceRatePiStar (fun ω ↦ predictedBest (fun k c ↦ uninformativeMean
          (sampleSum ω (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t) k)
          (uninfGpCOcbaCounts ceRateSigmaSq ceRateInitCounts ω t k) c)))
      (fun t ↦ Real.exp (-optimalEta ceRateF ceRateSigmaSq ceRatePiStar ceRateF_isUniqueBest
        ceRateSigmaSq_pos * (t : ℝ) / 2)) :=
  ⟨ae_tendsto_empFracGlobal_uninfGpCOcba ceRateF_isUniqueBest ceRateSigmaSq_pos
    ceRateInitCounts_pos,
   by linarith [ceRate_optimalEta_ge],
   ceRate_eventually_exp_le_pfs.mono fun _ h ↦ h.1,
   not_logEquiv_pfsWorstCase_uninfGpCOcba,
   not_logEquiv_pfsExpected_uninfGpCOcba⟩

end AdaptiveRateCounterexample

end Papers.arxiv_2201_07782
end
