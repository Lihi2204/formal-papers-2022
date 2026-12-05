module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15418.BostonMechanisms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Positional Scoring Rules, Expected Rank Distributions, and Stochastic Dominance

This module formalizes positional scoring rules (`IsPositionalScoringRule`, `kApprovalScore`,
`bordaScore`), expected rank distributions, expected agent utility, order bias, and stochastic
dominance of earlier tiebreak positions over later positions for Serial Dictatorship, Naive Boston,
and Adaptive Boston in Pritchard and Wilson (`arXiv:2205.15418v1`, Sections 6 and 7.1) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_15418.IsPositionalScoringRule`, `kApprovalScore`, `bordaScore`,
  `tendsto_bordaScore`: Positional scoring rules, $k$-approval, and normalized Borda utilities.
- `Papers.arxiv_2205_15418.nbPrefRank_bounds`, `abPrefRank_bounds`:
  1-based preference-rank bounds $1 \le \text{rank} \le n$ for Naive and Adaptive Boston.
- `Papers.arxiv_2205_15418.expectedRankDist`, `expectedAgentUtility`, `orderBias`,
  `orderBias_eq_first_sub_last_div`: Expected rank distribution $D_{\mathcal{A}}(p, j)$, expected
  utility $U(p)$, and order bias $\beta_n(\mathcal{A}; u)$.
- `Papers.arxiv_2205_15418.swapAgents`, `sdPrefRank_le_swapAgents`, `nbPrefRank_le_swapAgents`,
  `abPrefRank_le_swapAgents`, `prob_sdPrefRank_gt_mono`, `prob_nbPrefRank_gt_mono`,
  `prob_abPrefRank_gt_mono`: Consecutive-agent preference-exchange coupling and stochastic
  dominance under Impartial Culture preferences.
- `Papers.arxiv_2205_15418.expectedAgentUtility_eq_add_sum_prob_gt`,
  `expectedAgentUtility_sd_anti`, `expectedAgentUtility_nb_anti`, `expectedAgentUtility_ab_anti`:
  Summation-by-parts formula and antitonicity of expected utility in agent position.

## Source correspondence

- `arxiv.tex`, Section 6 and Section 7.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Preference-rank bounds and relative-position monotonicity -/

/-- For every agent `a : Fin n`, `1 ≤ nbPrefRank n π a ≤ n` in Naive Boston. -/
theorem nbPrefRank_bounds (n : ℕ) (π : Profile n) (a : Fin n) :
    1 ≤ nbPrefRank n π a ∧ nbPrefRank n π a ≤ n := by
  rw [nbPrefRank_def]; exact nbExitRound_bounds n π a

/-- For every agent `a : Fin n`, `1 ≤ abPrefRank n π a ≤ n` in Adaptive Boston. -/
theorem abPrefRank_bounds (n : ℕ) (π : Profile n) (a : Fin n) :
    1 ≤ abPrefRank n π a ∧ abPrefRank n π a ≤ n := by
  let r := abExitRound n π a
  have hr1 : 1 ≤ r := (abExitRound_bounds n π a).1
  have ha : a ∈ abUnmatched n π r := (mem_abUnmatched_iff_le_abExitRound n π a hr1).mpr le_rfl
  have hA : (abAvail n π r).Nonempty := abAvail_nonempty_of_mem_abUnmatched n π ha
  rw [abPrefRank_def, abAgentBidRank_def, dite_eq_left ⟨ha, hA⟩]
  have := (bestRankIdx (π a) (abAvail n π r) hA).isLt; omega

/-- Relative position `relPos n` is order-preserving and order-reflecting on `Fin n`. -/
theorem relPos_le_relPos_iff (n : ℕ) (a₁ a₂ : Fin n) : relPos n a₁ ≤ relPos n a₂ ↔ a₁ ≤ a₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := a₁.isLt; omega)
  have h_def : ∀ a : Fin n, relPos n a = ((a : ℕ) + 1 : ℝ) / (n : ℝ) := fun _ ↦ rfl
  rw [h_def, h_def, div_le_div_iff_of_pos_right hn_pos, add_le_add_iff_right, Nat.cast_le,
    Fin.le_iff_val_le_val]

/-! ### Positional scoring rules (`IsPositionalScoringRule`, `kApprovalScore`, `bordaScore`) -/

/-- A positional scoring rule for `n` items assigns a score `σ s ∈ [0, 1]` to each 1-based rank
`1 ≤ s ≤ n` that is nonincreasing in `s` (`σ s ≤ σ (s - 1)` for `2 ≤ s ≤ n`). -/
def IsPositionalScoringRule (n : ℕ) (σ : ℕ → ℝ) : Prop :=
  (∀ s, 1 ≤ s → s ≤ n → 0 ≤ σ s ∧ σ s ≤ 1) ∧ (∀ s, 2 ≤ s → s ≤ n → σ s ≤ σ (s - 1))
/-- Unfolding lemma for `IsPositionalScoringRule`. -/
theorem isPositionalScoringRule_def (n : ℕ) (σ : ℕ → ℝ) :
    IsPositionalScoringRule n σ ↔
      (∀ s, 1 ≤ s → s ≤ n → 0 ≤ σ s ∧ σ s ≤ 1) ∧ (∀ s, 2 ≤ s → s ≤ n → σ s ≤ σ (s - 1)) := Iff.rfl
/-- Under `IsPositionalScoringRule n σ`, `σ (s + 1) ≤ σ s` whenever `1 ≤ s < n`. -/
theorem IsPositionalScoringRule.succ_le {n : ℕ} {σ : ℕ → ℝ} (hσ : IsPositionalScoringRule n σ)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) : σ (s + 1) ≤ σ s := by
  simpa using hσ.2 (s + 1) (by omega) (by omega)
/-- Under `IsPositionalScoringRule n σ`, `σ` is antitone on `1 ≤ s₁ ≤ s₂ ≤ n`. -/
theorem IsPositionalScoringRule.le_of_le {n : ℕ} {σ : ℕ → ℝ} (hσ : IsPositionalScoringRule n σ)
    {s₁ s₂ : ℕ} (hs1 : 1 ≤ s₁) (hle : s₁ ≤ s₂) (hs2 : s₂ ≤ n) : σ s₂ ≤ σ s₁ := by
  induction s₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hle ih => exact (hσ.succ_le (hs1.trans hle) (by omega)).trans (ih (by omega))

/-- The $k$-approval scoring rule, assigning `1` to ranks `1 ≤ s ≤ k` and `0` otherwise. -/
def kApprovalScore (k s : ℕ) : ℝ := if 1 ≤ s ∧ s ≤ k then 1 else 0
/-- Unfolding lemma for `kApprovalScore`. -/
theorem kApprovalScore_def (k s : ℕ) : kApprovalScore k s = if 1 ≤ s ∧ s ≤ k then 1 else 0 := rfl
@[simp] theorem kApprovalScore_zero (k : ℕ) : kApprovalScore k 0 = 0 := ite_eq_right (by omega)
/-- Evaluation of `kApprovalScore k s` for `1 ≤ s ≤ k`. -/
theorem kApprovalScore_of_le {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) : kApprovalScore k s = 1 :=
  ite_eq_left ⟨hs1, hsk⟩
/-- Evaluation of `kApprovalScore k s` for `k < s`. -/
theorem kApprovalScore_of_gt {k s : ℕ} (hks : k < s) : kApprovalScore k s = 0 :=
  ite_eq_right (by omega)
/-- `kApprovalScore k` is a positional scoring rule for every `n` and `k`. -/
theorem isPositionalScoringRule_kApprovalScore (n k : ℕ) :
    IsPositionalScoringRule n (kApprovalScore k) := by
  refine ⟨fun s _ _ ↦ by dsimp [kApprovalScore]; split_ifs <;> norm_num, fun s hs2 _ ↦ ?_⟩
  dsimp [kApprovalScore]; split_ifs with h1 h2
  · exact le_rfl
  · exfalso; omega
  · norm_num
  · exact le_rfl

/-- Normalized Borda scoring rule $\sigma_n(s) = \frac{n - s}{n - 1}$ for `1 ≤ s ≤ n` (`0` else). -/
noncomputable def bordaScore (n s : ℕ) : ℝ :=
  if 1 ≤ s ∧ s ≤ n then ((n - s : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) else 0
/-- Unfolding lemma for `bordaScore`. -/
theorem bordaScore_def (n s : ℕ) :
    bordaScore n s = if 1 ≤ s ∧ s ≤ n then ((n - s : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) else 0 := rfl
@[simp] theorem bordaScore_zero (n : ℕ) : bordaScore n 0 = 0 := ite_eq_right (by omega)
/-- Evaluation of `bordaScore n s` for `1 ≤ s ≤ n`. -/
theorem bordaScore_of_le {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    bordaScore n s = ((n - s : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := ite_eq_left ⟨hs1, hsn⟩
/-- Evaluation of `bordaScore n s` for `n < s`. -/
theorem bordaScore_of_gt {n s : ℕ} (hns : n < s) : bordaScore n s = 0 := ite_eq_right (by omega)
/-- For `2 ≤ n`, the top preference rank `s = 1` has normalized Borda score `1`. -/
theorem bordaScore_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : bordaScore n 1 = 1 := by
  rw [bordaScore_of_le le_rfl (by omega)]; exact div_self (Nat.cast_ne_zero.mpr (by omega))
@[simp] theorem bordaScore_self (n : ℕ) : bordaScore n n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact bordaScore_zero 0
  · rw [bordaScore_of_le hn le_rfl, Nat.sub_self, Nat.cast_zero, zero_div]
/-- `bordaScore n` is a positional scoring rule for every market size `n`. -/
theorem isPositionalScoringRule_bordaScore (n : ℕ) : IsPositionalScoringRule n (bordaScore n) := by
  refine ⟨fun s hs1 hsn ↦ ?_, fun s hs2 hsn ↦ ?_⟩
  · rw [bordaScore_of_le hs1 hsn]; refine ⟨by positivity, ?_⟩
    rcases le_or_gt n 1 with hn1 | hn2
    · rw [show n - s = 0 by omega, Nat.cast_zero, zero_div]; exact zero_le_one
    · exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (by positivity)
  · rw [bordaScore_of_le (by omega) hsn, bordaScore_of_le (by omega) (by omega)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

/-- For every fixed preference rank `s ≥ 1`, `bordaScore n s → 1` as `n → ∞`. -/
theorem tendsto_bordaScore {s : ℕ} (hs : 1 ≤ s) :
    Filter.Tendsto (fun n : ℕ ↦ bordaScore n s) Filter.atTop (nhds 1) := by
  have h_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop
  have h_div : Tendsto (fun n : ℕ ↦ ((s : ℝ) - 1) / ((n : ℝ) - 1)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h_sub)
  refine (show Tendsto (fun n : ℕ ↦ 1 - ((s : ℝ) - 1) / ((n : ℝ) - 1)) atTop (nhds 1) by
    simpa using tendsto_const_nhds.sub h_div).congr' ?_
  filter_upwards [eventually_ge_atTop (max s 2)] with n hn
  have hsn : s ≤ n := (le_max_left s 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right s 2).trans hn
  rw [bordaScore_of_le hs hsn, Nat.cast_sub hsn, Nat.cast_sub (by omega : 1 ≤ n)]
  have hne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
  field_simp [hne]; ring

/-! ### Expected rank distribution, expected agent utility, and order bias -/

private lemma icMeasure_real_eq_sum_filter {n : ℕ} (Q : Profile n → Prop) [DecidablePred Q] :
    (icMeasure n).real {π : Profile n | Q π} =
      ∑ π ∈ Finset.univ.filter Q, (icMeasure n).real {π} := by
  have h_union : {π : Profile n | Q π} = ⋃ π ∈ Finset.univ.filter Q, ({π} : Set (Profile n)) := by
    ext π; simp
  have h_disj : Set.PairwiseDisjoint (Finset.univ.filter Q : Set (Profile n))
      (fun π ↦ ({π} : Set (Profile n))) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [h_union, measureReal_biUnion_finset h_disj (fun _ _ ↦ trivial)]

/-- Expected rank distribution $D_{\mathcal{A}}(p, j)$: probability under `icMeasure n` that an
assignment mechanism with preference-rank map `prefRank` assigns agent `p` his `j`-th choice. -/
noncomputable def expectedRankDist (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (p : Fin n) (j : ℕ) : ℝ := (icMeasure n).real {π : Profile n | prefRank π p = j}
/-- Unfolding lemma for `expectedRankDist`. -/
theorem expectedRankDist_def (n : ℕ) (prefRank : Profile n → Fin n → ℕ) (p : Fin n) (j : ℕ) :
    expectedRankDist n prefRank p j = (icMeasure n).real {π : Profile n | prefRank π p = j} := rfl
/-- Entries of `expectedRankDist` are nonnegative probabilities. -/
theorem expectedRankDist_nonneg (n : ℕ) (prefRank : Profile n → Fin n → ℕ) (p : Fin n) (j : ℕ) :
    0 ≤ expectedRankDist n prefRank p j := measureReal_nonneg

/-- Tail probability $\mathbb{P}(\text{prefRank}(\pi, p) > s)$ as the row sum of `expectedRankDist`
over `j ∈ Finset.Icc (s + 1) n`. -/
theorem prob_prefRank_gt_eq_sum_expectedRankDist (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (p : Fin n) (hb : ∀ π : Profile n, 1 ≤ prefRank π p ∧ prefRank π p ≤ n) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < prefRank π p} =
      ∑ j ∈ Finset.Icc (s + 1) n, expectedRankDist n prefRank p j := by
  have h_union : {π : Profile n | s < prefRank π p} =
      ⋃ j ∈ Finset.Icc (s + 1) n, {π : Profile n | prefRank π p = j} := by
    ext π; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun _ ↦ ⟨prefRank π p, ⟨by omega, (hb π).2⟩, rfl⟩, fun ⟨_, ⟨_, _⟩, _⟩ ↦ by omega⟩
  have h_disj : Set.PairwiseDisjoint (Finset.Icc (s + 1) n : Set ℕ)
      (fun j ↦ {π : Profile n | prefRank π p = j}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [h_union, measureReal_biUnion_finset h_disj (fun _ _ ↦ trivial)]; rfl

/-- Each row of `expectedRankDist` sums to `1` over `Finset.Icc 1 n` when ranks lie in `[1, n]`. -/
theorem sum_expectedRankDist_eq_one (n : ℕ) (prefRank : Profile n → Fin n → ℕ) (p : Fin n)
    (hb : ∀ π : Profile n, 1 ≤ prefRank π p ∧ prefRank π p ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, expectedRankDist n prefRank p j = 1 := by
  rw [← prob_prefRank_gt_eq_sum_expectedRankDist n prefRank p hb 0,
    show {π : Profile n | 0 < prefRank π p} = Set.univ from
      Set.eq_univ_of_forall fun π ↦ Nat.pos_of_ne_zero (by have := (hb π).1; omega), probReal_univ]

/-- Expected utility $U(p) = \sum_{j=1}^n D_{\mathcal{A}}(p, j)\, u(j)$ of agent `p`. -/
noncomputable def expectedAgentUtility (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (u : ℕ → ℝ) (p : Fin n) : ℝ := ∑ j ∈ Finset.Icc 1 n, expectedRankDist n prefRank p j * u j
/-- Unfolding lemma for `expectedAgentUtility`. -/
theorem expectedAgentUtility_def (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (u : ℕ → ℝ) (p : Fin n) : expectedAgentUtility n prefRank u p =
      ∑ j ∈ Finset.Icc 1 n, expectedRankDist n prefRank p j * u j := rfl

/-- When preference ranks lie in `[1, n]`, `expectedAgentUtility` equals the Bochner integral
`∫ π, u (prefRank π p) ∂(icMeasure n)`. -/
theorem expectedAgentUtility_eq_integral (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (u : ℕ → ℝ) (p : Fin n) (hb : ∀ π : Profile n, 1 ≤ prefRank π p ∧ prefRank π p ≤ n) :
    expectedAgentUtility n prefRank u p = ∫ π, u (prefRank π p) ∂(icMeasure n) := by
  classical
  rw [integral_fintype (Integrable.of_finite), ← Finset.sum_fiberwise_of_maps_to
    (fun π (_ : π ∈ Finset.univ) ↦ Finset.mem_Icc.mpr (hb π))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expectedRankDist_def, icMeasure_real_eq_sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [smul_eq_mul, (Finset.mem_filter.mp hπ).2]

/-- If the first agent `⟨0, hn⟩` always receives rank `1`, then his expected utility is `u 1`. -/
theorem expectedAgentUtility_zero_eq (n : ℕ) (hn : 0 < n) (prefRank : Profile n → Fin n → ℕ)
    (u : ℕ → ℝ) (h0 : ∀ π : Profile n, prefRank π ⟨0, hn⟩ = 1) :
    expectedAgentUtility n prefRank u ⟨0, hn⟩ = u 1 := by
  rw [expectedAgentUtility_eq_integral n prefRank u ⟨0, hn⟩
    (fun π ↦ by rw [h0 π]; exact ⟨le_rfl, hn⟩)]
  simp_rw [h0, integral_const, probReal_univ, one_smul]
/-- In Serial Dictatorship, the first agent has expected utility `u 1`. -/
theorem expectedAgentUtility_sd_zero (n : ℕ) (hn : 0 < n) (u : ℕ → ℝ) :
    expectedAgentUtility n (sdPrefRank n) u ⟨0, hn⟩ = u 1 :=
  expectedAgentUtility_zero_eq n hn (sdPrefRank n) u (fun π ↦ sdPrefRank_zero n π hn)
/-- In Naive Boston, the first agent has expected utility `u 1`. -/
theorem expectedAgentUtility_nb_zero (n : ℕ) (hn : 0 < n) (u : ℕ → ℝ) :
    expectedAgentUtility n (nbPrefRank n) u ⟨0, hn⟩ = u 1 :=
  expectedAgentUtility_zero_eq n hn (nbPrefRank n) u (fun π ↦ nbPrefRank_zero n π hn)
/-- In Adaptive Boston, the first agent has expected utility `u 1`. -/
theorem expectedAgentUtility_ab_zero (n : ℕ) (hn : 0 < n) (u : ℕ → ℝ) :
    expectedAgentUtility n (abPrefRank n) u ⟨0, hn⟩ = u 1 :=
  expectedAgentUtility_zero_eq n hn (abPrefRank n) u (fun π ↦ abPrefRank_zero n π hn)

/-- Under $k$-approval utilities with `k ≤ n`, expected utility equals $\sum_{j=1}^k D(p, j)$. -/
theorem expectedAgentUtility_kApprovalScore_eq_sum (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    {k : ℕ} (hk : k ≤ n) (p : Fin n) : expectedAgentUtility n prefRank (kApprovalScore k) p =
      ∑ j ∈ Finset.Icc 1 k, expectedRankDist n prefRank p j := by
  rw [expectedAgentUtility_def, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hk)]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [kApprovalScore_of_le hj.1 hj.2, mul_one]
  · intro j hj hjk; rw [Finset.mem_Icc] at hj hjk; rw [kApprovalScore_of_gt (by omega), mul_zero]

/-- Under $k$-approval utilities (`k ≤ n`) and ranks in `[1, n]`, expected utility equals
$1 - \mathbb{P}(\text{prefRank}(\pi, p) > k)$. -/
theorem expectedAgentUtility_kApprovalScore_eq_one_sub_prob_gt (n : ℕ)
    (prefRank : Profile n → Fin n → ℕ) {k : ℕ} (hk : k ≤ n) (p : Fin n)
    (hb : ∀ π : Profile n, 1 ≤ prefRank π p ∧ prefRank π p ≤ n) :
    expectedAgentUtility n prefRank (kApprovalScore k) p =
      1 - (icMeasure n).real {π : Profile n | k < prefRank π p} := by
  rw [expectedAgentUtility_kApprovalScore_eq_sum n prefRank hk p,
    prob_prefRank_gt_eq_sum_expectedRankDist n prefRank p hb k,
    ← sum_expectedRankDist_eq_one n prefRank p hb]
  have h_part : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h_disj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by rw [Finset.mem_Icc] at hj1 hj2; omega
  rw [h_part, Finset.sum_union h_disj]; ring

/-- Order bias $\beta_n(\mathcal{A}; u) = \frac{\max_{p, q} |U(p) - U(q)|}{u(1) - u(n)}$. -/
noncomputable def orderBias (n : ℕ) [NeZero n] (prefRank : Profile n → Fin n → ℕ) (u : ℕ → ℝ) : ℝ :=
  ((Finset.univ ×ˢ Finset.univ).sup' ⟨(⟨0, NeZero.pos n⟩, ⟨0, NeZero.pos n⟩), by simp⟩
    (fun pq : Fin n × Fin n ↦
      |expectedAgentUtility n prefRank u pq.1 - expectedAgentUtility n prefRank u pq.2|)) /
    (u 1 - u n)
/-- Unfolding lemma for `orderBias`. -/
theorem orderBias_def (n : ℕ) [NeZero n] (prefRank : Profile n → Fin n → ℕ) (u : ℕ → ℝ) :
    orderBias n prefRank u =
      ((Finset.univ ×ˢ Finset.univ).sup' ⟨(⟨0, NeZero.pos n⟩, ⟨0, NeZero.pos n⟩), by simp⟩
        (fun pq : Fin n × Fin n ↦
          |expectedAgentUtility n prefRank u pq.1 - expectedAgentUtility n prefRank u pq.2|)) /
        (u 1 - u n) := rfl

/-- When `expectedAgentUtility n prefRank u` is nonincreasing on `Fin n`, the maximum absolute
utility gap is attained between the first agent `0` and the last agent `n - 1`. -/
theorem orderBias_eq_first_sub_last_div (n : ℕ) [NeZero n] (prefRank : Profile n → Fin n → ℕ)
    (u : ℕ → ℝ) (hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n prefRank u p₂ ≤ expectedAgentUtility n prefRank u p₁) :
    orderBias n prefRank u =
      (expectedAgentUtility n prefRank u ⟨0, NeZero.pos n⟩ -
        expectedAgentUtility n prefRank u ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) /
        (u 1 - u n) := by
  rw [orderBias_def]; congr 1
  let first : Fin n := ⟨0, NeZero.pos n⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have h_last_le : ∀ p : Fin n,
      expectedAgentUtility n prefRank u last ≤ expectedAgentUtility n prefRank u p :=
    fun p ↦ hanti p last (Fin.le_iff_val_le_val.mpr (by dsimp [last]; have := p.isLt; omega))
  have h_le_first : ∀ p : Fin n,
      expectedAgentUtility n prefRank u p ≤ expectedAgentUtility n prefRank u first :=
    fun p ↦ hanti first p (Fin.zero_le p)
  refine le_antisymm (Finset.sup'_le _ _ fun pq _ ↦ abs_le.mpr
    ⟨by linarith [h_last_le pq.1, h_le_first pq.2],
     by linarith [h_le_first pq.1, h_last_le pq.2]⟩) ?_
  have h_le := Finset.le_sup' (fun pq : Fin n × Fin n ↦
    |expectedAgentUtility n prefRank u pq.1 - expectedAgentUtility n prefRank u pq.2|)
    (show (first, last) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)) by simp)
  rwa [abs_of_nonneg (sub_nonneg.mpr (h_last_le first))] at h_le

/-! ### Consecutive-agent swap coupling and stochastic dominance -/

/-- Preference profile obtained from `π` by exchanging the preferences of agents `a₁` and `a₂`. -/
def swapAgents {n : ℕ} (a₁ a₂ : Fin n) (π : Profile n) : Profile n := fun b ↦ π (Equiv.swap a₁ a₂ b)
/-- Unfolding lemma for `swapAgents`. -/
theorem swapAgents_def {n : ℕ} (a₁ a₂ : Fin n) (π : Profile n) :
    swapAgents a₁ a₂ π = fun b ↦ π (Equiv.swap a₁ a₂ b) := rfl
@[simp] theorem swapAgents_apply {n : ℕ} (a₁ a₂ : Fin n) (π : Profile n) (b : Fin n) :
    swapAgents a₁ a₂ π b = π (Equiv.swap a₁ a₂ b) := rfl
@[simp] theorem swapAgents_swapAgents {n : ℕ} (a₁ a₂ : Fin n) (π : Profile n) :
    swapAgents a₁ a₂ (swapAgents a₁ a₂ π) = π := by funext b; simp
private lemma icMeasure_eq_uniformOn (n : ℕ) :
    icMeasure n = ProbabilityTheory.uniformOn Set.univ := rfl

/-- Exchanging the preference orders of two agents preserves `icMeasure n`. -/
theorem icMeasure_real_swapAgents {n : ℕ} (a₁ a₂ : Fin n) (P : Profile n → Prop) :
    (icMeasure n).real {π : Profile n | P (swapAgents a₁ a₂ π)} =
      (icMeasure n).real {π : Profile n | P π} := by
  classical
  have h_sing : ∀ π : Profile n, (icMeasure n).real {π} = (Fintype.card (Profile n) : ℝ)⁻¹ :=
    fun _ ↦ by rw [icMeasure_eq_uniformOn, Measure.real_def, ProbabilityTheory.uniformOn_univ,
      Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
      one_div]
  rw [icMeasure_real_eq_sum_filter, icMeasure_real_eq_sum_filter]
  simp_rw [h_sing, Finset.sum_const, nsmul_eq_mul]; congr 2
  refine Finset.card_bij (fun π _ ↦ swapAgents a₁ a₂ π)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩)
    (fun _ _ _ _ h ↦ by simpa using congrArg (swapAgents a₁ a₂) h)
    (fun π hπ ↦ ⟨swapAgents a₁ a₂ π, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hπ).2⟩,
      swapAgents_swapAgents a₁ a₂ π⟩)

private lemma bestRankIdx_le_of_subset {n : ℕ} {σ σ' : Equiv.Perm (Fin n)} (hσ : σ' = σ)
    {S S' : Finset (Fin n)} (hS : S.Nonempty) (hS' : S'.Nonempty) (hsub : S' ⊆ S) :
    bestRankIdx σ S hS ≤ bestRankIdx σ' S' hS' := by
  subst hσ; simpa using bestRankIdx_le_symm_of_mem σ' S hS (hsub (bestItem_mem σ' S' hS'))

private lemma sdAvailBefore_congr_lt {n : ℕ} {π₁ π₂ : Profile n} {k : ℕ}
    (h : ∀ b : Fin n, (b : ℕ) < k → π₁ b = π₂ b) :
    sdAvailBefore n π₁ k = sdAvailBefore n π₂ k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have ih_j := ih fun b hb ↦ h b (Nat.lt_succ_of_lt hb)
    rw [sdAvailBefore_succ, sdAvailBefore_succ]
    by_cases hj : j < n ∧ (sdAvailBefore n π₁ j).Nonempty
    · rw [dite_eq_left hj, dite_eq_left ⟨hj.1, ih_j ▸ hj.2⟩]
      simp_rw [ih_j, h ⟨j, hj.1⟩ (Nat.lt_succ_self j)]
    · rw [dite_eq_right hj, dite_eq_right (by rwa [← ih_j]), ih_j]

/-- Deterministic consecutive-agent coupling for Serial Dictatorship: if `(a₂ : ℕ) = (a₁ : ℕ) + 1`,
then `sdPrefRank n π a₁ ≤ sdPrefRank n (swapAgents a₁ a₂ π) a₂`. -/
theorem sdPrefRank_le_swapAgents (n : ℕ) (π : Profile n) {a₁ a₂ : Fin n}
    (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1) :
    sdPrefRank n π a₁ ≤ sdPrefRank n (swapAgents a₁ a₂ π) a₂ := by
  have h_avail_eq : sdAvailBefore n (swapAgents a₁ a₂ π) (a₁ : ℕ) = sdAvailBefore n π (a₁ : ℕ) :=
    sdAvailBefore_congr_lt fun b hb ↦ by
      rw [swapAgents_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt hb)
        (Fin.ne_of_lt (Fin.lt_def.mpr (by omega)))]
  have h_sub : sdAvailBefore n (swapAgents a₁ a₂ π) (a₂ : ℕ) ⊆ sdAvailBefore n π (a₁ : ℕ) := by
    rw [ha, sdAvailBefore_succ, dite_eq_left ⟨a₁.isLt, sdAvailBefore_nonempty n _ a₁⟩, ← h_avail_eq]
    exact Finset.erase_subset _ _
  rw [sdPrefRank_def, sdPrefRank_def, sdMatch_def, sdMatch_def,
    symm_bestItem_eq_bestRankIdx, symm_bestItem_eq_bestRankIdx]
  exact Nat.add_le_add_right (bestRankIdx_le_of_subset (by simp) _ _ h_sub) 1

private def priorityMatched {n : ℕ} (U A : Finset (Fin n)) (bid : Fin n → Fin n) : Finset (Fin n) :=
  U.filter (fun b ↦ bid b ∈ A ∧ ∀ c ∈ U, c < b → bid c ≠ bid b)
private lemma mem_map_swap_iff {n : ℕ} (a₁ a₂ : Fin n) (S : Finset (Fin n)) (x : Fin n) :
    x ∈ S.map (Equiv.swap a₁ a₂).toEmbedding ↔ Equiv.swap a₁ a₂ x ∈ S := by
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
private lemma image_map_swap {n : ℕ} (a₁ a₂ : Fin n) (M : Finset (Fin n))
    {bid bid' : Fin n → Fin n} (hbid : ∀ b, bid' (Equiv.swap a₁ a₂ b) = bid b) :
    (M.map (Equiv.swap a₁ a₂).toEmbedding).image bid' = M.image bid := by
  ext i; simp only [Finset.mem_image, mem_map_swap_iff]
  exact ⟨fun ⟨x, hx, hi⟩ ↦ ⟨Equiv.swap a₁ a₂ x, hx, by rwa [← hbid, Equiv.swap_apply_self]⟩,
    fun ⟨b, hb, hi⟩ ↦ ⟨Equiv.swap a₁ a₂ b, by rwa [Equiv.swap_apply_self], by rwa [hbid]⟩⟩
private lemma swap_lt_iff_of_ne_second {n : ℕ} {a₁ a₂ b : Fin n} (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1)
    (hb2 : b ≠ a₂) (c : Fin n) : Equiv.swap a₁ a₂ c < b ↔ c < b := by
  have hval2 : (b : ℕ) ≠ (a₂ : ℕ) := Fin.val_ne_of_ne hb2
  by_cases hc1 : c = a₁
  · subst hc1; rw [Equiv.swap_apply_left, Fin.lt_def, Fin.lt_def]; omega
  · by_cases hc2 : c = a₂
    · subst hc2; rw [Equiv.swap_apply_right, Fin.lt_def, Fin.lt_def]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hc1 hc2]

private lemma priorityMatched_map_swap {n : ℕ} {a₁ a₂ : Fin n} (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1)
    {U A : Finset (Fin n)} {bid bid' : Fin n → Fin n}
    (hbid : ∀ b : Fin n, bid' (Equiv.swap a₁ a₂ b) = bid b)
    (ha₁_U : a₁ ∈ U) (ha₁_not : a₁ ∉ priorityMatched U A bid) :
    priorityMatched (U.map (Equiv.swap a₁ a₂).toEmbedding) A bid' =
      (priorityMatched U A bid).map (Equiv.swap a₁ a₂).toEmbedding := by
  have ha_lt : a₁ < a₂ := Fin.lt_def.mpr (by omega)
  suffices h_iff : ∀ b : Fin n,
      Equiv.swap a₁ a₂ b ∈ priorityMatched (U.map (Equiv.swap a₁ a₂).toEmbedding) A bid' ↔
        b ∈ priorityMatched U A bid by
    ext x; rw [mem_map_swap_iff, ← h_iff (Equiv.swap a₁ a₂ x), Equiv.swap_apply_self]
  intro b; dsimp [priorityMatched]
  rw [Finset.mem_filter, Finset.mem_filter, mem_map_swap_iff, Equiv.swap_apply_self, hbid b,
    Finset.forall_mem_map]
  change (b ∈ U ∧ bid b ∈ A ∧ ∀ c ∈ U, Equiv.swap a₁ a₂ c < Equiv.swap a₁ a₂ b →
      bid' (Equiv.swap a₁ a₂ c) ≠ bid b) ↔ b ∈ U ∧ bid b ∈ A ∧ ∀ c ∈ U, c < b → bid c ≠ bid b
  simp_rw [hbid]
  by_cases hb1 : b = a₁
  · rcases hb1.symm with rfl
    refine iff_of_false ?_ (by simpa [priorityMatched] using ha₁_not)
    rintro ⟨_, hbidA, hfirst⟩
    have h_not : ¬ (∀ c ∈ U, c < a₁ → bid c ≠ bid a₁) := fun hall ↦
      ha₁_not (Finset.mem_filter.mpr ⟨ha₁_U, hbidA, hall⟩)
    push Not at h_not; rcases h_not with ⟨c, hcU, hca₁, h_eq⟩
    have hc_swap : Equiv.swap a₁ a₂ c = c :=
      Equiv.swap_apply_of_ne_of_ne hca₁.ne (hca₁.trans ha_lt).ne
    exact hfirst c hcU (by rw [hc_swap, Equiv.swap_apply_left]; exact hca₁.trans ha_lt) h_eq
  · by_cases hb2 : b = a₂
    · rcases hb2 with rfl; simp_rw [Equiv.swap_apply_right, swap_lt_iff_of_ne_second ha ha_lt.ne]
      refine and_congr_right fun _ ↦ and_congr_right fun hbidA ↦ ⟨fun hL c hcU hca₂ ↦ ?_,
        fun hR c hcU hca₁ ↦ hR c hcU (hca₁.trans ha_lt)⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (ha ▸ Fin.lt_def.mp hca₂)) with hlt | heq
      · exact hL c hcU (Fin.lt_def.mpr hlt)
      · rcases Fin.ext heq with rfl; intro h_eq
        exact ha₁_not (Finset.mem_filter.mpr ⟨ha₁_U, h_eq ▸ hbidA,
          fun d hdU hda₁ ↦ h_eq ▸ hL d hdU hda₁⟩)
    · simp_rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2, swap_lt_iff_of_ne_second ha hb2]

private lemma nbState_swapAgents_of_le (n : ℕ) (π : Profile n) {a₁ a₂ : Fin n}
    (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1) {r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ nbExitRound n π a₁) :
    nbUnmatched n (swapAgents a₁ a₂ π) r =
        (nbUnmatched n π r).map (Equiv.swap a₁ a₂).toEmbedding ∧
      nbAvail n (swapAgents a₁ a₂ π) r = nbAvail n π r := by
  induction r, hr1 using Nat.le_induction with
  | base => exact ⟨by simp, by simp⟩
  | succ k hk1 ih =>
    rcases ih (by omega) with ⟨ihU, ihA⟩
    have hk_le_n : k ≤ n := (by omega : k ≤ nbExitRound n π a₁).trans (nbExitRound_bounds n π a₁).2
    have ha₁_U : a₁ ∈ nbUnmatched n π k :=
      (mem_nbUnmatched_iff_le_nbExitRound n π a₁ hk1).mpr (by omega)
    have ha₁_not_M : a₁ ∉ nbMatchedAt n π k := by rw [mem_nbMatchedAt_iff_nbExitRound_eq]; omega
    have hM_eq : ∀ ρ : Profile n, nbMatchedAt n ρ k =
        priorityMatched (nbUnmatched n ρ k) (nbAvail n ρ k) (nbBid n ρ k hk_le_n) := fun ρ ↦ by
      ext b; rw [mem_nbMatchedAt_iff_of_le n ρ hk1 hk_le_n, priorityMatched, Finset.mem_filter]
    have hbid : ∀ b : Fin n,
        nbBid n (swapAgents a₁ a₂ π) k hk_le_n (Equiv.swap a₁ a₂ b) = nbBid n π k hk_le_n b :=
      fun b ↦ by rw [nbBid_def, nbBid_def, swapAgents_apply, Equiv.swap_apply_self]
    have hM_swap : nbMatchedAt n (swapAgents a₁ a₂ π) k =
        (nbMatchedAt n π k).map (Equiv.swap a₁ a₂).toEmbedding := by
      rw [hM_eq (swapAgents a₁ a₂ π), hM_eq π, ihU, ihA]
      exact priorityMatched_map_swap ha hbid ha₁_U (hM_eq π ▸ ha₁_not_M)
    exact ⟨by rw [nbUnmatched_succ, nbUnmatched_succ, ihU, hM_swap, Finset.map_sdiff],
      by rw [nbAvail_succ_of_le n (swapAgents a₁ a₂ π) hk1 hk_le_n,
           nbAvail_succ_of_le n π hk1 hk_le_n, ihA, hM_swap, image_map_swap a₁ a₂ _ hbid]⟩

/-- Deterministic consecutive-agent coupling for Naive Boston: if `(a₂ : ℕ) = (a₁ : ℕ) + 1`, then
`nbPrefRank n π a₁ ≤ nbPrefRank n (swapAgents a₁ a₂ π) a₂`. -/
theorem nbPrefRank_le_swapAgents (n : ℕ) (π : Profile n) {a₁ a₂ : Fin n}
    (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1) :
    nbPrefRank n π a₁ ≤ nbPrefRank n (swapAgents a₁ a₂ π) a₂ := by
  have hR1 : 1 ≤ nbExitRound n π a₁ := (nbExitRound_bounds n π a₁).1
  have ha₂_U' : a₂ ∈ nbUnmatched n (swapAgents a₁ a₂ π) (nbExitRound n π a₁) := by
    rw [(nbState_swapAgents_of_le n π ha hR1 le_rfl).1, mem_map_swap_iff, Equiv.swap_apply_right]
    exact (mem_nbUnmatched_iff_le_nbExitRound n π a₁ hR1).mpr le_rfl
  rw [nbPrefRank_def, nbPrefRank_def]
  exact (mem_nbUnmatched_iff_le_nbExitRound n (swapAgents a₁ a₂ π) a₂ hR1).mp ha₂_U'

private lemma bestItem_congr_set {n : ℕ} (σ : Equiv.Perm (Fin n)) {S₁ S₂ : Finset (Fin n)}
    (h : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    bestItem σ S₁ h₁ = bestItem σ S₂ h₂ := by subst h; rfl

private lemma abState_swapAgents_of_le (n : ℕ) (π : Profile n) {a₁ a₂ : Fin n}
    (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1) {r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ abExitRound n π a₁) :
    abUnmatched n (swapAgents a₁ a₂ π) r =
        (abUnmatched n π r).map (Equiv.swap a₁ a₂).toEmbedding ∧
      abAvail n (swapAgents a₁ a₂ π) r = abAvail n π r := by
  induction r, hr1 using Nat.le_induction with
  | base => exact ⟨by simp, by simp⟩
  | succ k hk1 ih =>
    rcases ih (by omega) with ⟨ihU, ihA⟩
    have ha₁_U : a₁ ∈ abUnmatched n π k :=
      (mem_abUnmatched_iff_le_abExitRound n π a₁ hk1).mpr (by omega)
    have hA : (abAvail n π k).Nonempty := abAvail_nonempty_of_mem_abUnmatched n π ha₁_U
    have hA' : (abAvail n (swapAgents a₁ a₂ π) k).Nonempty := ihA ▸ hA
    have ha₁_not_M : a₁ ∉ abMatchedAt n π k := by rw [mem_abMatchedAt_iff_abExitRound_eq]; omega
    have hM_π : abMatchedAt n π k = priorityMatched (abUnmatched n π k) (abAvail n π k)
        (fun b ↦ bestItem (π b) (abAvail n π k) hA) := by
      ext b; rw [mem_abMatchedAt_iff_of_nonempty n π hk1 hA, priorityMatched, Finset.mem_filter,
        and_iff_right (bestItem_mem (π b) (abAvail n π k) hA)]
    have hM_π' : abMatchedAt n (swapAgents a₁ a₂ π) k =
        priorityMatched (abUnmatched n (swapAgents a₁ a₂ π) k) (abAvail n π k)
          (fun b ↦ bestItem (swapAgents a₁ a₂ π b) (abAvail n π k) hA) := by
      ext b; rw [mem_abMatchedAt_iff_of_nonempty n (swapAgents a₁ a₂ π) hk1 hA', priorityMatched,
        Finset.mem_filter, and_iff_right (bestItem_mem (swapAgents a₁ a₂ π b) (abAvail n π k) hA)]
      simp_rw [bestItem_congr_set _ ihA hA' hA]
    have hbid : ∀ b : Fin n,
        bestItem (swapAgents a₁ a₂ π (Equiv.swap a₁ a₂ b)) (abAvail n π k) hA =
          bestItem (π b) (abAvail n π k) hA :=
      fun _ ↦ by rw [swapAgents_apply, Equiv.swap_apply_self]
    have hM_swap : abMatchedAt n (swapAgents a₁ a₂ π) k =
        (abMatchedAt n π k).map (Equiv.swap a₁ a₂).toEmbedding := by
      rw [hM_π', hM_π, ihU]; exact priorityMatched_map_swap ha hbid ha₁_U (hM_π ▸ ha₁_not_M)
    refine ⟨by rw [abUnmatched_succ, abUnmatched_succ, ihU, hM_swap, Finset.map_sdiff], ?_⟩
    rw [abAvail_succ_of_nonempty n (swapAgents a₁ a₂ π) hk1 hA',
      abAvail_succ_of_nonempty n π hk1 hA, Finset.image_congr fun b _ ↦
        bestItem_congr_set (swapAgents a₁ a₂ π b) ihA hA' hA,
      ihA, hM_swap, image_map_swap a₁ a₂ _ hbid]

/-- Deterministic consecutive-agent coupling for Adaptive Boston: if `(a₂ : ℕ) = (a₁ : ℕ) + 1`,
then `abPrefRank n π a₁ ≤ abPrefRank n (swapAgents a₁ a₂ π) a₂`. -/
theorem abPrefRank_le_swapAgents (n : ℕ) (π : Profile n) {a₁ a₂ : Fin n}
    (ha : (a₂ : ℕ) = (a₁ : ℕ) + 1) :
    abPrefRank n π a₁ ≤ abPrefRank n (swapAgents a₁ a₂ π) a₂ := by
  let R := abExitRound n π a₁
  let R' := abExitRound n (swapAgents a₁ a₂ π) a₂
  have hR1 : 1 ≤ R := (abExitRound_bounds n π a₁).1
  have hR'1 : 1 ≤ R' := (abExitRound_bounds n (swapAgents a₁ a₂ π) a₂).1
  rcases abState_swapAgents_of_le n π ha hR1 le_rfl with ⟨hU, hA_eq⟩
  have ha₁_U : a₁ ∈ abUnmatched n π R := (mem_abUnmatched_iff_le_abExitRound n π a₁ hR1).mpr le_rfl
  have ha₂_U_R : a₂ ∈ abUnmatched n (swapAgents a₁ a₂ π) R := by
    rw [hU, mem_map_swap_iff, Equiv.swap_apply_right]; exact ha₁_U
  have hR_le_R' : R ≤ R' := (mem_abUnmatched_iff_le_abExitRound n _ a₂ hR1).mp ha₂_U_R
  have ha₂_U_R' : a₂ ∈ abUnmatched n (swapAgents a₁ a₂ π) R' :=
    (mem_abUnmatched_iff_le_abExitRound n (swapAgents a₁ a₂ π) a₂ hR'1).mpr le_rfl
  have hAR : (abAvail n π R).Nonempty := abAvail_nonempty_of_mem_abUnmatched n π ha₁_U
  have hAR' : (abAvail n (swapAgents a₁ a₂ π) R').Nonempty :=
    abAvail_nonempty_of_mem_abUnmatched n (swapAgents a₁ a₂ π) ha₂_U_R'
  have h_sub : abAvail n (swapAgents a₁ a₂ π) R' ⊆ abAvail n π R :=
    hA_eq ▸ abAvail_subset_of_le n (swapAgents a₁ a₂ π) hR_le_R'
  rw [abPrefRank_def, abPrefRank_def, abAgentBidRank_def, abAgentBidRank_def,
    dite_eq_left ⟨ha₁_U, hAR⟩, dite_eq_left ⟨ha₂_U_R', hAR'⟩]
  exact Nat.add_le_add_right (bestRankIdx_le_of_subset (by simp) hAR hAR' h_sub) 1

private lemma prob_prefRank_gt_mono_of_swap (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (hswap : ∀ (π : Profile n) {b₁ b₂ : Fin n},
      (b₂ : ℕ) = (b₁ : ℕ) + 1 → prefRank π b₁ ≤ prefRank (swapAgents b₁ b₂ π) b₂)
    {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < prefRank π a₁} ≤
      (icMeasure n).real {π : Profile n | s < prefRank π a₂} := by
  suffices h_ind : ∀ (k : ℕ), (a₁ : ℕ) ≤ k → ∀ (hkn : k < n),
      (icMeasure n).real {π : Profile n | s < prefRank π a₁} ≤
        (icMeasure n).real {π : Profile n | s < prefRank π ⟨k, hkn⟩} from
    h_ind (a₂ : ℕ) (Fin.le_iff_val_le_val.mp ha) a₂.isLt
  intro k hk; induction k, hk using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ m _ ih =>
    intro hmn; refine (ih (Nat.lt_of_succ_lt hmn)).trans ?_
    rw [← icMeasure_real_swapAgents ⟨m, Nat.lt_of_succ_lt hmn⟩ ⟨m + 1, hmn⟩
      (fun π ↦ s < prefRank π ⟨m + 1, hmn⟩)]
    exact measureReal_mono fun π (hπ : s < _) ↦ lt_of_lt_of_le hπ (hswap π rfl)

/-- Under Impartial Culture preferences, $\mathbb{P}(\text{sdPrefRank} > s)$ in Serial Dictatorship
is monotone nondecreasing in the agent order `ρ`. -/
theorem prob_sdPrefRank_gt_mono (n : ℕ) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < sdPrefRank n π a₁} ≤
      (icMeasure n).real {π : Profile n | s < sdPrefRank n π a₂} :=
  prob_prefRank_gt_mono_of_swap n (sdPrefRank n) (sdPrefRank_le_swapAgents n) ha s
/-- Under Impartial Culture preferences, $\mathbb{P}(\text{nbPrefRank} > s)$ in Naive Boston is
monotone nondecreasing in the agent order `ρ`. -/
theorem prob_nbPrefRank_gt_mono (n : ℕ) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < nbPrefRank n π a₁} ≤
      (icMeasure n).real {π : Profile n | s < nbPrefRank n π a₂} :=
  prob_prefRank_gt_mono_of_swap n (nbPrefRank n) (nbPrefRank_le_swapAgents n) ha s
/-- Under Impartial Culture preferences, $\mathbb{P}(\text{abPrefRank} > s)$ in Adaptive Boston is
monotone nondecreasing in the agent order `ρ`. -/
theorem prob_abPrefRank_gt_mono (n : ℕ) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < abPrefRank n π a₁} ≤
      (icMeasure n).real {π : Profile n | s < abPrefRank n π a₂} :=
  prob_prefRank_gt_mono_of_swap n (abPrefRank n) (abPrefRank_le_swapAgents n) ha s

/-! ### Summation by parts and monotonicity of expected utility -/

private lemma sum_Icc_sub_one (u : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ s ∈ Finset.Icc 1 (j - 1), (u (s + 1) - u s) = u j - u 1 := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have h_ins : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Nat.add_sub_cancel, h_ins, Finset.sum_insert (by simp; omega), ih]; ring

/-- Summation-by-parts identity for expected agent utility: for any mechanism whose preference ranks
lie in `[1, n]`, $U(a) = u(1) + \sum_{s=1}^{n-1} (u(s+1) - u(s))\,\mathbb{P}(S > s)$. -/
theorem expectedAgentUtility_eq_add_sum_prob_gt (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (u : ℕ → ℝ) (a : Fin n) (hb : ∀ π : Profile n, 1 ≤ prefRank π a ∧ prefRank π a ≤ n) :
    expectedAgentUtility n prefRank u a =
      u 1 + ∑ s ∈ Finset.Icc 1 (n - 1),
        (u (s + 1) - u s) * (icMeasure n).real {π : Profile n | s < prefRank π a} := by
  simp_rw [prob_prefRank_gt_eq_sum_expectedRankDist n prefRank a hb, Finset.mul_sum]
  have h_swap : ∑ s ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc (s + 1) n,
        (u (s + 1) - u s) * expectedRankDist n prefRank a j =
      ∑ j ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 (j - 1),
        (u (s + 1) - u s) * expectedRankDist n prefRank a j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨s, j⟩ hp ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ ?_) (fun ⟨j, s⟩ hq ↦ ⟨⟨s, j⟩, ?_, rfl⟩) (fun ⟨_, _⟩ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢; dsimp only at hp ⊢; omega
    · rw [Sigma.mk.inj_iff] at h; rcases h with ⟨rfl, h2⟩; rw [heq_eq_eq] at h2; subst h2; rfl
    · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq ⊢; dsimp only at hq ⊢; omega
  rw [h_swap, show ∑ j ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 (j - 1),
        (u (s + 1) - u s) * expectedRankDist n prefRank a j =
      ∑ j ∈ Finset.Icc 1 n, expectedRankDist n prefRank a j * (u j - u 1) from
    Finset.sum_congr rfl fun j hj ↦ by
      rw [← Finset.sum_mul, sum_Icc_sub_one u (Finset.mem_Icc.mp hj).1, mul_comm]]
  nth_rw 1 [show u 1 = ∑ j ∈ Finset.Icc 1 n, expectedRankDist n prefRank a j * u 1 by
    rw [← Finset.sum_mul, sum_expectedRankDist_eq_one n prefRank a hb, one_mul]]
  rw [← Finset.sum_add_distrib, expectedAgentUtility_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma expectedAgentUtility_anti_of_prob_gt_mono (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (hb : ∀ (π : Profile n) (a : Fin n), 1 ≤ prefRank π a ∧ prefRank π a ≤ n)
    (hprob : ∀ {a₁ a₂ : Fin n}, a₁ ≤ a₂ → ∀ s : ℕ,
      (icMeasure n).real {π : Profile n | s < prefRank π a₁} ≤
        (icMeasure n).real {π : Profile n | s < prefRank π a₂})
    {u : ℕ → ℝ} (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) :
    expectedAgentUtility n prefRank u a₂ ≤ expectedAgentUtility n prefRank u a₁ := by
  rw [expectedAgentUtility_eq_add_sum_prob_gt n prefRank u a₂ (fun π ↦ hb π a₂),
    expectedAgentUtility_eq_add_sum_prob_gt n prefRank u a₁ (fun π ↦ hb π a₁)]
  have h_sum := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc 1 (n - 1)) ↦ by
    rw [Finset.mem_Icc] at hs
    exact mul_le_mul_of_nonpos_left (hprob ha s)
      (sub_nonpos.mpr (hu s hs.1 (by have := a₁.isLt; omega)))
  linarith

/-- In Serial Dictatorship, expected agent utility is nonincreasing in `ρ` for nonincreasing `u`. -/
theorem expectedAgentUtility_sd_anti (n : ℕ) {u : ℕ → ℝ}
    (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) :
    expectedAgentUtility n (sdPrefRank n) u a₂ ≤ expectedAgentUtility n (sdPrefRank n) u a₁ :=
  expectedAgentUtility_anti_of_prob_gt_mono n (sdPrefRank n)
    (fun π a ↦ ⟨(sdPrefRank_bounds n π a).1,
      (sdPrefRank_bounds n π a).2.trans (by have := a.isLt; omega)⟩)
    (fun ha' s ↦ prob_sdPrefRank_gt_mono n ha' s) hu ha
/-- In Naive Boston, expected agent utility is nonincreasing in `ρ` for nonincreasing `u`. -/
theorem expectedAgentUtility_nb_anti (n : ℕ) {u : ℕ → ℝ}
    (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) :
    expectedAgentUtility n (nbPrefRank n) u a₂ ≤ expectedAgentUtility n (nbPrefRank n) u a₁ :=
  expectedAgentUtility_anti_of_prob_gt_mono n (nbPrefRank n) (nbPrefRank_bounds n)
    (fun ha' s ↦ prob_nbPrefRank_gt_mono n ha' s) hu ha
/-- In Adaptive Boston, expected agent utility is nonincreasing in `ρ` for nonincreasing `u`. -/
theorem expectedAgentUtility_ab_anti (n : ℕ) {u : ℕ → ℝ}
    (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n} (ha : a₁ ≤ a₂) :
    expectedAgentUtility n (abPrefRank n) u a₂ ≤ expectedAgentUtility n (abPrefRank n) u a₁ :=
  expectedAgentUtility_anti_of_prob_gt_mono n (abPrefRank n) (abPrefRank_bounds n)
    (fun ha' s ↦ prob_abPrefRank_gt_mono n ha' s) hu ha

end Papers.arxiv_2205_15418
