module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01022.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lemma 2 Conditions, Formal Counterexamples, and Sharp Repair

This module analyzes Lemma 2 (`lemma-conditions`, `asymptoticGSE.tex`) of Zhang & Shi
(`arXiv:2205.01022v1`) under standard Lean axioms:
- Part (a) (`lemma_conditions_sq_log_summable`): the second-moment condition
  `∑' k, p_{m,k} |ln p_{m,k}|² < ∞` holds unconditionally for every `p : PMF α` and `m ≥ 2`.
- Part (b), Counterexample 1 (`lemma_conditions_tail_false`): the tail truncation condition
  `∃ K(n), K(n) → ∞ ∧ K(n)/√n → 0 ∧ √n ∑_{k ≥ K(n)} p_{m,k} ln p_{m,k} → 0` fails for every
  `m ≥ 2` on a fully supported distribution `p : PMF ℕ` with sparse heavy spikes.
- Part (b), Counterexample 2 (`lemma_conditions_tail_false_strictAnti_order2`): even when
  `prob p` is strictly decreasing and strictly positive, the tail truncation condition still
  fails at order `m = 2`, constructed via doubly-exponential constant-mass blocks.
- Part (b), Sharp Repair (`lemma_conditions_tail_of_antitone`): for every antitone
  distribution `p : PMF ℕ` and every order `m ≥ 3`, the tail truncation condition holds with
  `K(n) = ⌊n^(2/5)⌋`.
-/

namespace Papers.arxiv_2205_01022

open Filter Topology
open scoped ENNReal NNReal BigOperators

/-! ### Shared private helpers -/

private noncomputable def pmfOfReal {α : Type*} (w : α → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : HasSum w 1) : PMF α :=
  ⟨fun k ↦ ENNReal.ofReal (w k), by
    rw [HasSum]
    have hcont : Tendsto (fun s : Finset α ↦ ENNReal.ofReal (∑ k ∈ s, w k))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hw_sum
    rw [ENNReal.ofReal_one] at hcont
    exact hcont.congr fun s ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw_nonneg k⟩

private lemma prob_pmfOfReal {α : Type*} (w : α → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : HasSum w 1) (k : α) :
    prob (pmfOfReal w hw_nonneg hw_sum) k = w k := by
  rw [prob_def]
  exact ENNReal.toReal_ofReal (hw_nonneg k)

private lemma hasSum_inv_two_pow_add_two :
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 2)) (1 / 2) := by
  have hgeom : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
    have hval : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
    rwa [hval] at h
  have hmul := hgeom.mul_left ((2 : ℝ)⁻¹ ^ 2)
  have hval : (2 : ℝ)⁻¹ ^ 2 * 2 = 1 / 2 := by norm_num
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [pow_add, mul_comm]

private lemma neg_tail_tsum_eq_negMulLog (p : PMF ℕ) (m K : ℕ) :
    -(∑' k : {k : ℕ // K ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k)) =
      ∑' k : {k : ℕ // K ≤ k}, Real.negMulLog (cdotcProb p m k) := by
  rw [← tsum_neg]
  congr 1
  ext k
  rw [Real.negMulLog, neg_mul]

private lemma summable_tail_negMulLog (p : PMF ℕ) {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    Summable (fun k : {k : ℕ // K ≤ k} ↦ Real.negMulLog (cdotcProb p m k)) :=
  (summable_cdotc_negMulLog p hm).subtype (fun k : ℕ ↦ K ≤ k)

/-! ### Private construction for Counterexample 1 (general `p`, all `m ≥ 2`) -/

private def spikePos (m r : ℕ) : ℕ :=
  2 ^ (4 * m * (r + 1))

private lemma spikePos_strictMono {m : ℕ} (hm : 2 ≤ m) : StrictMono (spikePos m) := by
  intro r₁ r₂ hr
  dsimp [spikePos]
  exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

private lemma spikePos_pos (m r : ℕ) : 0 < spikePos m r :=
  Nat.pow_pos (by norm_num : 0 < 2)

private lemma spikePos_ne_zero (m r : ℕ) : spikePos m r ≠ 0 :=
  (spikePos_pos m r).ne'

private lemma tendsto_spikePos {m : ℕ} (hm : 2 ≤ m) : Tendsto (spikePos m) atTop atTop :=
  (spikePos_strictMono hm).tendsto_atTop

private noncomputable def spikeWeight (m k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 2) + Function.extend (spikePos m) (fun r ↦ (2 : ℝ)⁻¹ ^ (r + 2)) 0 k

private lemma spikeWeight_pos {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : 0 < spikeWeight m k := by
  dsimp [spikeWeight]
  have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
  have h2 : 0 ≤ Function.extend (spikePos m) (fun r ↦ (2 : ℝ)⁻¹ ^ (r + 2)) 0 k := by
    by_cases h : k ∈ Set.range (spikePos m)
    · obtain ⟨r, rfl⟩ := h
      rw [(spikePos_strictMono hm).injective.extend_apply]
      positivity
    · rw [Function.extend_apply' _ _ _ h]
      exact le_rfl
  linarith

private lemma hasSum_spikeWeight {m : ℕ} (hm : 2 ≤ m) : HasSum (spikeWeight m) 1 := by
  have hinj : Function.Injective (spikePos m) := (spikePos_strictMono hm).injective
  have h2 : HasSum (Function.extend (spikePos m) (fun r ↦ (2 : ℝ)⁻¹ ^ (r + 2)) 0) (1 / 2) := by
    rw [← hinj.hasSum_iff]
    · have hcomp : (Function.extend (spikePos m) (fun r ↦ (2 : ℝ)⁻¹ ^ (r + 2)) 0) ∘ spikePos m =
          fun r ↦ (2 : ℝ)⁻¹ ^ (r + 2) := by
        ext r
        exact hinj.extend_apply _ _ r
      rw [hcomp]
      exact hasSum_inv_two_pow_add_two
    · intro k hk
      exact Function.extend_apply' _ _ _ hk
  have hsum := hasSum_inv_two_pow_add_two.add h2
  rw [add_halves] at hsum
  exact hsum

private noncomputable def spikePMF {m : ℕ} (hm : 2 ≤ m) : PMF ℕ :=
  pmfOfReal (spikeWeight m) (fun k ↦ (spikeWeight_pos hm k).le) (hasSum_spikeWeight hm)

private lemma prob_spikePMF {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    prob (spikePMF hm) k = spikeWeight m k :=
  prob_pmfOfReal _ _ _ k

private lemma prob_spikePMF_ge_at_spike {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    (2 : ℝ)⁻¹ ^ (r + 2) ≤ prob (spikePMF hm) (spikePos m r) := by
  rw [prob_spikePMF]
  dsimp [spikeWeight]
  rw [(spikePos_strictMono hm).injective.extend_apply]
  linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (spikePos m r + 2) by positivity]

/-! ### Private construction for Counterexample 2 (`StrictAnti`, `m = 2`) -/

private def blockEnd : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ (2 ^ (4 * (j + 1)))

private lemma two_mul_blockEnd_le (j : ℕ) : 2 * blockEnd j ≤ blockEnd (j + 1) := by
  cases j with
  | zero => simp [blockEnd]
  | succ i =>
    dsimp [blockEnd]
    have hpow : 2 * 2 ^ (2 ^ (4 * (i + 1))) = 2 ^ (2 ^ (4 * (i + 1)) + 1) := by
      rw [pow_succ']
    rw [hpow]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : 1 ≤ 2 ^ (4 * (i + 1)) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (4 * (i + 1 + 1)) = 16 * 2 ^ (4 * (i + 1)) := by
      have : 4 * (i + 1 + 1) = 4 * (i + 1) + 4 := by ring
      rw [this, pow_add]
      ring
    omega

private lemma blockEnd_lt_succ (j : ℕ) : blockEnd j < blockEnd (j + 1) := by
  cases j with
  | zero =>
    dsimp [blockEnd]
    norm_num
  | succ i =>
    have hpos : 0 < blockEnd (i + 1) := by
      dsimp [blockEnd]
      exact Nat.pow_pos (by norm_num : 0 < 2)
    have h2 := two_mul_blockEnd_le (i + 1)
    omega

private lemma blockEnd_strictMono : StrictMono blockEnd :=
  strictMono_nat_of_lt_succ blockEnd_lt_succ

private lemma blockEnd_succ_even (j : ℕ) : Even (blockEnd (j + 1)) := by
  dsimp [blockEnd]
  have hpos : 0 < 2 ^ (4 * (j + 1)) := Nat.pow_pos (by norm_num : 0 < 2)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [he, pow_succ]
  exact ⟨2 ^ e, by ring⟩

private def blockLen (j : ℕ) : ℕ :=
  blockEnd (j + 1) - blockEnd j

private lemma blockLen_pos (j : ℕ) : 0 < blockLen j := by
  dsimp [blockLen]
  have h := blockEnd_lt_succ j
  omega

private lemma blockEnd_succ_div_two_le_blockLen (j : ℕ) :
    blockEnd (j + 1) / 2 ≤ blockLen j := by
  dsimp [blockLen]
  have h := two_mul_blockEnd_le j
  omega

private lemma blockLen_le_blockEnd_succ (j : ℕ) : blockLen j ≤ blockEnd (j + 1) :=
  Nat.sub_le _ _

private lemma blockLen_mono : Monotone blockLen := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have h1 : blockLen j ≤ blockEnd (j + 1) := blockLen_le_blockEnd_succ j
  have h2 : 2 * blockEnd (j + 1) ≤ blockEnd (j + 1 + 1) := two_mul_blockEnd_le (j + 1)
  have h3 : blockEnd (j + 1) ≤ blockLen (j + 1) := by
    dsimp [blockLen]
    omega
  omega

private lemma exists_lt_blockEnd (k : ℕ) : ∃ j, k < blockEnd j :=
  ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (blockEnd_strictMono.id_le (k + 1))⟩

private noncomputable def blockIdx (k : ℕ) : ℕ :=
  Nat.find (exists_lt_blockEnd k) - 1

private lemma blockEnd_le_of_blockIdx (k : ℕ) : blockEnd (blockIdx k) ≤ k := by
  classical
  set t := Nat.find (exists_lt_blockEnd k)
  have ht_ne : t ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec (exists_lt_blockEnd k)
    change k < blockEnd t at hspec
    rw [h0, blockEnd] at hspec
    omega
  have hlt : t - 1 < t := by omega
  have hnot : ¬ (k < blockEnd (t - 1)) := Nat.find_min (exists_lt_blockEnd k) hlt
  exact not_lt.mp hnot

private lemma lt_blockEnd_succ_blockIdx (k : ℕ) : k < blockEnd (blockIdx k + 1) := by
  classical
  set t := Nat.find (exists_lt_blockEnd k)
  have ht_ne : t ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec (exists_lt_blockEnd k)
    change k < blockEnd t at hspec
    rw [h0, blockEnd] at hspec
    omega
  have hspec : k < blockEnd t := Nat.find_spec (exists_lt_blockEnd k)
  have heq : blockIdx k + 1 = t := by
    dsimp [blockIdx, t]
    omega
  rwa [heq]

private lemma blockIdx_eq_of_mem {k j : ℕ} (hlo : blockEnd j ≤ k) (hhi : k < blockEnd (j + 1)) :
    blockIdx k = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : blockIdx k + 1 ≤ j := hlt
    have h2 : blockEnd (blockIdx k + 1) ≤ blockEnd j := blockEnd_strictMono.monotone h1
    have h3 : k < blockEnd (blockIdx k + 1) := lt_blockEnd_succ_blockIdx k
    omega
  · have h1 : j + 1 ≤ blockIdx k := hgt
    have h2 : blockEnd (j + 1) ≤ blockEnd (blockIdx k) := blockEnd_strictMono.monotone h1
    have h3 : blockEnd (blockIdx k) ≤ k := blockEnd_le_of_blockIdx k
    omega

private lemma blockIdx_mono : Monotone blockIdx := by
  intro k₁ k₂ hk
  by_contra hnot
  push Not at hnot
  have h1 : blockIdx k₂ + 1 ≤ blockIdx k₁ := hnot
  have h2 : blockEnd (blockIdx k₂ + 1) ≤ blockEnd (blockIdx k₁) := blockEnd_strictMono.monotone h1
  have h3 : k₂ < blockEnd (blockIdx k₂ + 1) := lt_blockEnd_succ_blockIdx k₂
  have h4 : blockEnd (blockIdx k₁) ≤ k₁ := blockEnd_le_of_blockIdx k₁
  omega

private noncomputable def blockMass (j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (j + 2) / (blockLen j : ℝ)

private lemma blockMass_nonneg (j : ℕ) : 0 ≤ blockMass j := by
  dsimp [blockMass]
  positivity

private lemma blockMass_antitone : Antitone blockMass := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  dsimp [blockMass]
  have hnum : (2 : ℝ)⁻¹ ^ (j + 3) ≤ (2 : ℝ)⁻¹ ^ (j + 2) := by
    rw [pow_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 2) := by positivity
    linarith
  have hden_pos : (0 : ℝ) < (blockLen j : ℝ) := by exact_mod_cast blockLen_pos j
  have hden : (blockLen j : ℝ) ≤ (blockLen (j + 1) : ℝ) := by
    exact_mod_cast blockLen_mono (Nat.le_succ j)
  exact div_le_div₀ (by positivity) hnum hden_pos hden

private lemma sum_blockMass_range (J : ℕ) :
    ∑ k ∈ Finset.range (blockEnd J), blockMass (blockIdx k) =
      ∑ j ∈ Finset.range J, (2 : ℝ)⁻¹ ^ (j + 2) := by
  induction J with
  | zero => simp [blockEnd]
  | succ J ih =>
    have hle : blockEnd J ≤ blockEnd (J + 1) := (blockEnd_lt_succ J).le
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih, Finset.sum_range_succ]
    congr 1
    have hconst : ∀ k ∈ Finset.Ico (blockEnd J) (blockEnd (J + 1)),
        blockMass (blockIdx k) = blockMass J := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [blockIdx_eq_of_mem hk.1 hk.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hL : blockEnd (J + 1) - blockEnd J = blockLen J := rfl
    have hLpos : (blockLen J : ℝ) ≠ 0 := by exact_mod_cast (blockLen_pos J).ne'
    rw [hL]
    dsimp [blockMass]
    field_simp [hLpos]

private lemma hasSum_blockMass :
    HasSum (fun k : ℕ ↦ blockMass (blockIdx k)) (1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ blockMass_nonneg (blockIdx k))]
  have hsub : Tendsto (fun J ↦ ∑ k ∈ Finset.range (blockEnd J), blockMass (blockIdx k))
      atTop (𝓝 (1 / 2)) := by
    simp_rw [sum_blockMass_range]
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun j : ℕ ↦ by positivity) (1 / 2)).mp
      hasSum_inv_two_pow_add_two
  have hmono : Monotone (fun M ↦ ∑ k ∈ Finset.range M, blockMass (blockIdx k)) :=
    fun M₁ M₂ hM ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
      fun k _ _ ↦ blockMass_nonneg (blockIdx k)
  have hle_half : ∀ M, ∑ k ∈ Finset.range M, blockMass (blockIdx k) ≤ 1 / 2 := by
    intro M
    have hM : M ≤ blockEnd (blockIdx M + 1) := (lt_blockEnd_succ_blockIdx M).le
    have h1 := hmono hM
    dsimp only at h1
    rw [sum_blockMass_range] at h1
    have h2 : ∑ j ∈ Finset.range (blockIdx M + 1), (2 : ℝ)⁻¹ ^ (j + 2) ≤ 1 / 2 := by
      have hs := hasSum_inv_two_pow_add_two
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ fun j _ ↦ by positivity
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsub) ε hε
  refine ⟨blockEnd J, fun M hM ↦ ?_⟩
  have hJval := hJ J le_rfl
  rw [Real.dist_eq, abs_lt] at hJval ⊢
  have hlo : ∑ k ∈ Finset.range (blockEnd J), blockMass (blockIdx k) ≤
      ∑ k ∈ Finset.range M, blockMass (blockIdx k) := hmono hM
  have hhi : ∑ k ∈ Finset.range M, blockMass (blockIdx k) ≤ 1 / 2 := hle_half M
  constructor <;> linarith

private noncomputable def blockWeight (k : ℕ) : ℝ :=
  blockMass (blockIdx k) + (2 : ℝ)⁻¹ ^ (k + 2)

private lemma blockWeight_pos (k : ℕ) : 0 < blockWeight k := by
  dsimp [blockWeight]
  linarith [blockMass_nonneg (blockIdx k), show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]

private lemma blockWeight_strictAnti : StrictAnti blockWeight := by
  intro k₁ k₂ hk
  dsimp [blockWeight]
  have h1 : blockMass (blockIdx k₂) ≤ blockMass (blockIdx k₁) :=
    blockMass_antitone (blockIdx_mono hk.le)
  have h2 : (2 : ℝ)⁻¹ ^ (k₂ + 2) < (2 : ℝ)⁻¹ ^ (k₁ + 2) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

private lemma hasSum_blockWeight : HasSum blockWeight 1 := by
  have h := hasSum_blockMass.add hasSum_inv_two_pow_add_two
  rw [add_halves] at h
  exact h

private noncomputable def blockPMF : PMF ℕ :=
  pmfOfReal blockWeight (fun k ↦ (blockWeight_pos k).le) hasSum_blockWeight

private lemma prob_blockPMF (k : ℕ) : prob blockPMF k = blockWeight k :=
  prob_pmfOfReal _ _ _ k

/-! ### Private helpers for the Sharp Repair (`Antitone`, `m ≥ 3`) -/

private lemma negMulLog_le_six_mul_rpow {x : ℝ} (hx0 : 0 ≤ x) :
    Real.negMulLog x ≤ 6 * x ^ ((5 : ℝ) / 6) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · rw [Real.negMulLog, neg_mul]
    set t : ℝ := x ^ ((1 : ℝ) / 6)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hxpos _
    have hlog_inv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    have ht_mul_log : t * Real.log t⁻¹ ≤ 1 := by
      have h1 : t * Real.log t⁻¹ ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv ht_pos.le
      have h2 : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht_pos.ne']
      linarith
    have hlog_eq : -Real.log x = 6 * Real.log t⁻¹ := by
      dsimp [t]
      rw [Real.log_inv, Real.log_rpow hxpos]
      ring
    have hx_split : x = x ^ ((5 : ℝ) / 6) * t := by
      dsimp [t]
      rw [← Real.rpow_add hxpos]
      norm_num
    calc -(x * Real.log x) = x * (-Real.log x) := by ring
      _ = x ^ ((5 : ℝ) / 6) * t * (6 * Real.log t⁻¹) := by
          rw [hlog_eq]
          exact congrArg (· * (6 * Real.log t⁻¹)) hx_split
      _ = 6 * x ^ ((5 : ℝ) / 6) * (t * Real.log t⁻¹) := by ring
      _ ≤ 6 * x ^ ((5 : ℝ) / 6) * 1 := by gcongr
      _ = 6 * x ^ ((5 : ℝ) / 6) := mul_one _

private lemma inv_sqrt_pow_five_le_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / (√((k + 1 : ℕ) : ℝ)) ^ 5 ≤
      1 / (√(k : ℝ)) ^ 3 - 1 / (√((k + 1 : ℕ) : ℝ)) ^ 3 := by
  set a : ℝ := √(k : ℝ)
  set b : ℝ := √((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hk_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  have hb_sq : b ^ 2 = (k : ℝ) + 1 := by
    dsimp [b]
    rw [Real.sq_sqrt (Nat.cast_nonneg (k + 1)), Nat.cast_succ]
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by linarith
  have hdiff_cube : b ≤ b ^ 3 - a ^ 3 := by
    have hfac : b ^ 3 - a ^ 3 = b * (b ^ 2 - a ^ 2) + a ^ 2 * (b - a) := by ring
    rw [hfac, hdiff_sq, mul_one]
    nlinarith [sq_nonneg a]
  have ha3_le_b3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha_pos.le hab 3
  have hden : a ^ 3 * b ^ 3 ≤ b ^ 6 := by
    calc a ^ 3 * b ^ 3 ≤ b ^ 3 * b ^ 3 := mul_le_mul_of_nonneg_right ha3_le_b3 (by positivity)
      _ = b ^ 6 := by ring
  have hsub_eq : 1 / a ^ 3 - 1 / b ^ 3 = (b ^ 3 - a ^ 3) / (a ^ 3 * b ^ 3) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  rw [hsub_eq]
  have h1 : 1 / b ^ 5 = b / b ^ 6 := by field_simp [hb_pos.ne']
  rw [h1]
  exact div_le_div₀ (by linarith) hdiff_cube (by positivity) hden

private lemma tsum_tail_rpow_neg_five_halves_le {K : ℕ} (hK : 1 ≤ K) :
    ∑' k : {k : ℕ // K ≤ k}, ((k.1 + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) ≤
      1 / (√(K : ℝ)) ^ 3 := by
  have hsumm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2)) := by
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((5 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr h).congr fun k ↦ ?_
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg (k + 1))]
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) = 1 / (√((k + 1 : ℕ) : ℝ)) ^ 5 := by
    intro k
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, one_div,
      ← Real.rpow_neg hpos.le]
    congr 1
    norm_num
  have hsub_eq : ∑' k : {k : ℕ // K ≤ k}, ((k.1 + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) =
      ∑' j : ℕ, ((j + K + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) := by
    let e : ℕ ≃ {k : ℕ // K ≤ k} :=
      { toFun := fun j ↦ ⟨j + K, Nat.le_add_left K j⟩
        invFun := fun k ↦ k.1 - K
        left_inv := fun j ↦ by dsimp; omega
        right_inv := fun k ↦ Subtype.ext (by dsimp; omega) }
    simpa [e] using (e.tsum_eq fun k : {k : ℕ // K ≤ k} ↦
      ((k.1 + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2)).symm
  rw [hsub_eq]
  have hshift_summ : Summable (fun j : ℕ ↦ ((j + K + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2)) :=
    (summable_nat_add_iff K).mpr hsumm
  have hlim : Tendsto (fun M ↦ ∑ j ∈ Finset.range M, ((j + K + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2))
      atTop (𝓝 (∑' j : ℕ, ((j + K + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2))) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun j ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (∑' j : ℕ, ((j + K + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2))).mp hshift_summ.hasSum
  refine le_of_tendsto hlim (Eventually.of_forall fun M ↦ ?_)
  have htele : ∑ j ∈ Finset.range M, ((j + K + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) ≤
      ∑ j ∈ Finset.range M,
        (1 / (√((j + K : ℕ) : ℝ)) ^ 3 - 1 / (√((j + 1 + K : ℕ) : ℝ)) ^ 3) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hterm]
    have heq : j + 1 + K = j + K + 1 := by omega
    rw [heq]
    exact inv_sqrt_pow_five_le_sub (k := j + K) (by omega)
  have hsum_tele : ∑ j ∈ Finset.range M,
      (1 / (√((j + K : ℕ) : ℝ)) ^ 3 - 1 / (√((j + 1 + K : ℕ) : ℝ)) ^ 3) =
      1 / (√(K : ℝ)) ^ 3 - 1 / (√((M + K : ℕ) : ℝ)) ^ 3 := by
    have h := Finset.sum_range_sub' (fun j ↦ 1 / (√((j + K : ℕ) : ℝ)) ^ 3) M
    simpa using h
  rw [hsum_tele] at htele
  have hnonneg : 0 ≤ 1 / (√((M + K : ℕ) : ℝ)) ^ 3 := by positivity
  linarith

public section

/-- Lemma 2, Part (a) (`lemma-conditions`): for every discrete probability distribution `p` and
every order `m ≥ 2`, `∑' k, p_{m,k} |ln p_{m,k}|² < ∞`. -/
theorem lemma_conditions_sq_log_summable {α : Type*} (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k ↦ cdotcProb p m k * |Real.log (cdotcProb p m k)| ^ 2) := by
  have hm1 : 1 ≤ m := by omega
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (cdotcProb_nonneg p hm1 k) (sq_nonneg _))
    (fun k ↦ (mul_sq_abs_log_le_sixteen_mul_sqrt (cdotcProb_nonneg p hm1 k)
      (cdotcProb_le_one p hm1 k)).trans
      (mul_le_mul_of_nonneg_left (sqrt_cdotcProb_le p hm k) (by norm_num)))
    (((summable_prob p).div_const (√(collisionSum p m))).mul_left 16)

/-- Lemma 2, Part (b) — Formal Counterexample 1: for every order `m ≥ 2`, there exists a fully
supported probability distribution `p : PMF ℕ` for which NO deterministic truncation sequence
`K : ℕ → ℕ` satisfies `K n → ∞`, `K n / √n → 0`, and `√n ∑_{k ≥ K n} p_{m,k} ln p_{m,k} → 0`. -/
theorem lemma_conditions_tail_false {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : PMF ℕ, (∀ k, 0 < prob p k) ∧
      ¬ ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
        Tendsto (fun n : ℕ ↦ (K n : ℝ) / √(n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) *
          ∑' k : {k : ℕ // K n ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k))
          atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨spikePMF hm, fun k ↦ by rw [prob_spikePMF]; exact spikeWeight_pos hm k, ?_⟩
  rintro ⟨K, _, hKdiv, htail⟩
  set p := spikePMF hm
  set c₀ := cdotcProb p m 0
  have hc0_pos : 0 < c₀ :=
    (cdotcProb_pos_iff p hm1 0).mpr (by rw [prob_spikePMF]; exact spikeWeight_pos hm 0)
  have hc_lt1 : ∀ r : ℕ, cdotcProb p m (spikePos m r) ≤ 1 - c₀ := by
    intro r
    have hne : spikePos m r ≠ 0 := spikePos_ne_zero m r
    have hpair := (summable_cdotcProb p hm1).sum_le_tsum ({0, spikePos m r} : Finset ℕ)
      (fun k _ ↦ cdotcProb_nonneg p hm1 k)
    rw [tsum_cdotcProb p hm1, Finset.sum_pair hne.symm] at hpair
    linarith
  have h1sub_pos : 0 < 1 - c₀ := by
    have hpos := (cdotcProb_pos_iff p hm1 (spikePos m 0)).mpr
      (by rw [prob_spikePMF]; exact spikeWeight_pos hm _)
    linarith [hc_lt1 0]
  have hlog_pos : 0 < -Real.log (1 - c₀) := by
    have hlt : 1 - c₀ < 1 := by linarith
    have hlog_neg : Real.log (1 - c₀) < 0 := Real.log_neg h1sub_pos hlt
    linarith
  have hdiv_ev : ∀ᶠ r in atTop, (K (spikePos m r) : ℝ) / √((spikePos m r : ℕ) : ℝ) < 1 :=
    (hKdiv.comp (tendsto_spikePos hm)).eventually (gt_mem_nhds zero_lt_one)
  have htail_ev : ∀ᶠ r in atTop,
      |√((spikePos m r : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (spikePos m r) ≤ k},
          cdotcProb p m k * Real.log (cdotcProb p m k)| < 1 := by
    have h := (htail.comp (tendsto_spikePos hm)).eventually
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    refine h.mono fun r hr ↦ ?_
    simpa [Metric.mem_ball, Real.dist_eq] using hr
  have hgrow : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (m * r) * (-Real.log (1 - c₀))) atTop atTop := by
    have h2 : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (m * r)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by nlinarith⟩)
    exact h2.atTop_mul_const hlog_pos
  have hgrow_ev : ∀ᶠ r in atTop, (1 : ℝ) ≤ (2 : ℝ) ^ (m * r) * (-Real.log (1 - c₀)) :=
    hgrow.eventually_ge_atTop 1
  obtain ⟨r, hdiv_r, htail_r, hgrow_r⟩ := (hdiv_ev.and (htail_ev.and hgrow_ev)).exists
  have ha_pos : (0 : ℝ) < ((spikePos m r : ℕ) : ℝ) := by exact_mod_cast spikePos_pos m r
  have hsqrt_pos : 0 < √((spikePos m r : ℕ) : ℝ) := Real.sqrt_pos.mpr ha_pos
  have hsqrt_le : √((spikePos m r : ℕ) : ℝ) ≤ ((spikePos m r : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((spikePos m r : ℕ) : ℝ) := by exact_mod_cast spikePos_pos m r
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hKr_le : K (spikePos m r) ≤ spikePos m r := by
    have h1 : (K (spikePos m r) : ℝ) < √((spikePos m r : ℕ) : ℝ) :=
      (div_lt_one hsqrt_pos).mp hdiv_r
    have h2 : (K (spikePos m r) : ℝ) < ((spikePos m r : ℕ) : ℝ) := lt_of_lt_of_le h1 hsqrt_le
    exact_mod_cast h2.le
  have hsqrt_eq : √((spikePos m r : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m * (r + 1)) := by
    dsimp [spikePos]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hexp : 4 * m * (r + 1) = (2 * m * (r + 1)) * 2 := by ring
    rw [hexp, pow_mul, Real.sqrt_sq (by positivity)]
  have hS_le : collisionSum p m ≤ 1 := collisionSum_le_one p hm1
  have hS_pos : 0 < collisionSum p m := collisionSum_pos p hm1
  have hc_ge : (2 : ℝ)⁻¹ ^ (m * (r + 2)) ≤ cdotcProb p m (spikePos m r) := by
    rw [cdotcProb_def]
    have hp := prob_spikePMF_ge_at_spike hm r
    have hpow : (2 : ℝ)⁻¹ ^ (m * (r + 2)) ≤ (prob p (spikePos m r)) ^ m := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hp m
    calc (2 : ℝ)⁻¹ ^ (m * (r + 2)) ≤ (prob p (spikePos m r)) ^ m := hpow
      _ = (prob p (spikePos m r)) ^ m / 1 := (div_one _).symm
      _ ≤ (prob p (spikePos m r)) ^ m / collisionSum p m :=
          div_le_div_of_nonneg_left (pow_nonneg (prob_nonneg p _) m) hS_pos hS_le
  have hc_pos : 0 < cdotcProb p m (spikePos m r) :=
    (cdotcProb_pos_iff p hm1 _).mpr (by rw [prob_spikePMF]; exact spikeWeight_pos hm _)
  have hneglog_ge : -Real.log (1 - c₀) ≤ -Real.log (cdotcProb p m (spikePos m r)) := by
    have hlog := Real.log_le_log hc_pos (hc_lt1 r)
    linarith
  have hsingle_ge : (2 : ℝ) ^ (m * r) * (-Real.log (1 - c₀)) ≤
      √((spikePos m r : ℕ) : ℝ) * Real.negMulLog (cdotcProb p m (spikePos m r)) := by
    rw [Real.negMulLog, neg_mul, hsqrt_eq]
    have hmul_pow : (2 : ℝ) ^ (2 * m * (r + 1)) * (2 : ℝ)⁻¹ ^ (m * (r + 2)) =
        (2 : ℝ) ^ (m * r) := by
      have hexp : 2 * m * (r + 1) = m * r + m * (r + 2) := by ring
      rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    calc (2 : ℝ) ^ (m * r) * (-Real.log (1 - c₀))
        = (2 : ℝ) ^ (2 * m * (r + 1)) *
            ((2 : ℝ)⁻¹ ^ (m * (r + 2)) * (-Real.log (1 - c₀))) := by
          rw [← mul_assoc, hmul_pow]
      _ ≤ (2 : ℝ) ^ (2 * m * (r + 1)) *
          (cdotcProb p m (spikePos m r) * (-Real.log (cdotcProb p m (spikePos m r)))) := by
          gcongr
      _ = (2 : ℝ) ^ (2 * m * (r + 1)) * -(cdotcProb p m (spikePos m r) *
          Real.log (cdotcProb p m (spikePos m r))) := by ring
  have hsum_ge : Real.negMulLog (cdotcProb p m (spikePos m r)) ≤
      ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, Real.negMulLog (cdotcProb p m k) :=
    (summable_tail_negMulLog p hm (K (spikePos m r))).le_tsum ⟨spikePos m r, hKr_le⟩
      fun k _ ↦ Real.negMulLog_nonneg (cdotcProb_nonneg p hm1 k.1) (cdotcProb_le_one p hm1 k.1)
  have habs_ge : (2 : ℝ) ^ (m * r) * (-Real.log (1 - c₀)) ≤
      |√((spikePos m r : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k)| := by
    have hneg_eq : -(√((spikePos m r : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k)) =
        √((spikePos m r : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, Real.negMulLog (cdotcProb p m k) := by
      rw [← mul_neg, neg_tail_tsum_eq_negMulLog]
    calc (2 : ℝ) ^ (m * r) * (-Real.log (1 - c₀))
        ≤ √((spikePos m r : ℕ) : ℝ) * Real.negMulLog (cdotcProb p m (spikePos m r)) := hsingle_ge
      _ ≤ √((spikePos m r : ℕ) : ℝ) *
          ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, Real.negMulLog (cdotcProb p m k) :=
          mul_le_mul_of_nonneg_left hsum_ge (Real.sqrt_nonneg _)
      _ = -(√((spikePos m r : ℕ) : ℝ) *
          ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k)) :=
          hneg_eq.symm
      _ ≤ |√((spikePos m r : ℕ) : ℝ) *
          ∑' k : {k : ℕ // K (spikePos m r) ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k)| :=
          neg_le_abs _
  linarith

/-- Lemma 2, Part (b) — Formal Counterexample 2: even for a strictly decreasing, everywhere
positive probability distribution `p : PMF ℕ`, the tail truncation condition fails at order
`m = 2`. -/
theorem lemma_conditions_tail_false_strictAnti_order2 :
    ∃ p : PMF ℕ, StrictAnti (prob p) ∧ (∀ k, 0 < prob p k) ∧
      ¬ ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
        Tendsto (fun n : ℕ ↦ (K n : ℝ) / √(n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) *
          ∑' k : {k : ℕ // K n ≤ k}, cdotcProb p 2 k * Real.log (cdotcProb p 2 k))
          atTop (𝓝 0) := by
  have hm1 : 1 ≤ (2 : ℕ) := by norm_num
  have hm2 : 2 ≤ (2 : ℕ) := le_rfl
  refine ⟨blockPMF, fun a b hab ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [prob_blockPMF, prob_blockPMF]
    exact blockWeight_strictAnti hab
  · rw [prob_blockPMF]
    exact blockWeight_pos k
  rintro ⟨K, _, hKdiv, htail⟩
  set p := blockPMF
  set S := collisionSum p 2
  have hS_pos : 0 < S := collisionSum_pos p hm1
  have hS_le : S ≤ 1 := collisionSum_le_one p hm1
  let nSeq : ℕ → ℕ := fun j ↦ (blockEnd (j + 1)) ^ 2
  have hnSeq_tendsto : Tendsto nSeq atTop atTop := by
    have h1 : Tendsto (fun j ↦ blockEnd (j + 1)) atTop atTop :=
      blockEnd_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun x hx ↦ le_trans hx (Nat.le_self_pow (by norm_num) x)⟩).comp h1
  have hdiv_ev : ∀ᶠ j in atTop, (K (nSeq j) : ℝ) / √((nSeq j : ℕ) : ℝ) < 1 / 2 :=
    (hKdiv.comp hnSeq_tendsto).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have htail_ev : ∀ᶠ j in atTop,
      |√((nSeq j : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (nSeq j) ≤ k}, cdotcProb p 2 k * Real.log (cdotcProb p 2 k)| < 1 := by
    have h := (htail.comp hnSeq_tendsto).eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    refine h.mono fun j hj ↦ ?_
    simpa [Metric.mem_ball, Real.dist_eq] using hj
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ev : ∀ᶠ j in atTop,
      Real.log (16 / S) ≤ ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2 := by
    have hpow : Tendsto (fun j : ℕ ↦ ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2) atTop atTop := by
      have h1 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (4 * (j + 1))) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by omega⟩)
      have h2 : ∀ j : ℕ, ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * (j + 1)) := fun j ↦ by
        simp
      simp_rw [h2]
      exact h1.atTop_mul_const hlog2_pos
    exact hpow.eventually_ge_atTop (Real.log (16 / S))
  have hgrow_ev : ∀ᶠ j in atTop, (1 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2 := by
    have h1 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (2 * j)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by omega⟩)
    have h2 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2) atTop atTop :=
      (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_mul_const hlog2_pos
    exact h2.eventually_ge_atTop 1
  obtain ⟨j, hdiv_j, htail_j, hlog_j, hgrow_j⟩ :=
    (hdiv_ev.and (htail_ev.and (hlog_ev.and hgrow_ev))).exists
  set N := blockEnd (j + 1)
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (blockEnd_lt_succ j)
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_even : Even N := blockEnd_succ_even j
  have hhalf_cast : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    obtain ⟨t, ht⟩ := hN_even
    have hdiv : N / 2 = t := by omega
    rw [hdiv, ht]
    push_cast
    ring
  have hsqrt_n : √((nSeq j : ℕ) : ℝ) = (N : ℝ) := by
    dsimp [nSeq, N]
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hK_le_half : K (nSeq j) ≤ N / 2 := by
    rw [hsqrt_n] at hdiv_j
    have h1 : (K (nSeq j) : ℝ) < (N : ℝ) / 2 := by
      have h2 := (div_lt_iff₀ hN_pos_r).mp hdiv_j
      linarith
    rw [← hhalf_cast] at h1
    exact_mod_cast h1.le
  have hNj_le_half : blockEnd j ≤ N / 2 := by
    have h2 := two_mul_blockEnd_le j
    change 2 * blockEnd j ≤ N at h2
    omega
  let emb : {k : ℕ // k ∈ Finset.Ico (N / 2) N} ↪ {k : ℕ // K (nSeq j) ≤ k} :=
    ⟨fun x ↦ ⟨x.1, le_trans hK_le_half (Finset.mem_Ico.mp x.2).1⟩,
      fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : {k : ℕ // K (nSeq j) ≤ k} → ℕ) hxy)⟩
  let finIco : Finset {k : ℕ // K (nSeq j) ≤ k} :=
    (Finset.Ico (N / 2) N).attach.map emb
  have hcard : finIco.card = N / 2 := by
    dsimp [finIco]
    rw [Finset.card_map, Finset.card_attach, Nat.card_Ico]
    obtain ⟨t, ht⟩ := hN_even
    omega
  have hterm_ge : ∀ x ∈ finIco,
      ((2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2) *
        (((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2) ≤
        Real.negMulLog (cdotcProb p 2 x.1) := by
    intro x hx
    dsimp [finIco] at hx
    rw [Finset.mem_map] at hx
    obtain ⟨⟨k, hk_mem⟩, _, hkx⟩ := hx
    have hval : x.1 = k := congrArg Subtype.val hkx.symm
    rw [hval]
    rw [Finset.mem_Ico] at hk_mem
    have hblk : blockIdx k = j := blockIdx_eq_of_mem (le_trans hNj_le_half hk_mem.1) hk_mem.2
    have hL_le : (blockLen j : ℝ) ≤ (N : ℝ) := by exact_mod_cast blockLen_le_blockEnd_succ j
    have hL_pos : (0 : ℝ) < (blockLen j : ℝ) := by exact_mod_cast blockLen_pos j
    have hp_lo : (2 : ℝ)⁻¹ ^ (j + 2) / (N : ℝ) ≤ prob p k := by
      rw [prob_blockPMF]
      dsimp [blockWeight]
      rw [hblk]
      have h1 : (2 : ℝ)⁻¹ ^ (j + 2) / (N : ℝ) ≤ blockMass j := by
        dsimp [blockMass]
        exact div_le_div_of_nonneg_left (by positivity) hL_pos hL_le
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
    have hc_lo : (2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2 ≤ cdotcProb p 2 k := by
      rw [cdotcProb_def]
      have hsq : ((2 : ℝ)⁻¹ ^ (j + 2) / (N : ℝ)) ^ 2 ≤ (prob p k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp_lo 2
      have hpow_eq : ((2 : ℝ)⁻¹ ^ (j + 2) / (N : ℝ)) ^ 2 =
          (2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2 := by
        rw [div_pow, ← pow_mul]
        congr 2
        ring
      rw [hpow_eq] at hsq
      calc (2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2 ≤ (prob p k) ^ 2 := hsq
        _ = (prob p k) ^ 2 / 1 := (div_one _).symm
        _ ≤ (prob p k) ^ 2 / S := div_le_div_of_nonneg_left (sq_nonneg _) hS_pos hS_le
    have hp_hi : prob p k ≤ 4 / (N : ℝ) := by
      rw [prob_blockPMF]
      dsimp [blockWeight]
      rw [hblk]
      have hL_ge : (N : ℝ) / 2 ≤ (blockLen j : ℝ) := by
        rw [← hhalf_cast]
        exact_mod_cast blockEnd_succ_div_two_le_blockLen j
      have hbm_le : blockMass j ≤ 2 / (N : ℝ) := by
        dsimp [blockMass]
        have hnum : (2 : ℝ)⁻¹ ^ (j + 2) ≤ 1 :=
          pow_le_one₀ (by positivity) (by norm_num)
        calc (2 : ℝ)⁻¹ ^ (j + 2) / (blockLen j : ℝ)
            ≤ 1 / ((N : ℝ) / 2) := div_le_div₀ zero_le_one hnum (by positivity) hL_ge
          _ = 2 / (N : ℝ) := by field_simp [hN_pos_r.ne']
      have hpow_le : (2 : ℝ)⁻¹ ^ (k + 2) ≤ 2 / (N : ℝ) := by
        have hlt : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
        have hge : (N : ℝ) / 2 ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by
          rw [← hhalf_cast]
          have : N / 2 ≤ 2 ^ (k + 2) := by omega
          exact_mod_cast this
        calc (2 : ℝ)⁻¹ ^ (k + 2) = 1 / ((2 ^ (k + 2) : ℕ) : ℝ) := by
              rw [inv_pow, one_div, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ 1 / ((N : ℝ) / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hge
          _ = 2 / (N : ℝ) := by field_simp [hN_pos_r.ne']
      have hadd : (2 : ℝ) / (N : ℝ) + 2 / (N : ℝ) = 4 / (N : ℝ) := by ring
      linarith
    have hc_hi : cdotcProb p 2 k ≤ (16 / S) / (N : ℝ) ^ 2 := by
      rw [cdotcProb_def]
      have hsq : (prob p k) ^ 2 ≤ (4 / (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (prob_nonneg p k) hp_hi 2
      have h1 : (prob p k) ^ 2 / S ≤ (4 / (N : ℝ)) ^ 2 / S :=
        div_le_div_of_nonneg_right hsq hS_pos.le
      have h2 : (4 / (N : ℝ)) ^ 2 / S = (16 / S) / (N : ℝ) ^ 2 := by
        field_simp [hN_pos_r.ne', hS_pos.ne']
        ring
      linarith
    have hc_pos : 0 < cdotcProb p 2 k :=
      (cdotcProb_pos_iff p hm1 k).mpr (by rw [prob_blockPMF]; exact blockWeight_pos k)
    have hlog_N : Real.log (N : ℝ) = ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2 := by
      dsimp [N, blockEnd]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hneglog_ge :
        ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2 ≤ -Real.log (cdotcProb p 2 k) := by
      have hlog1 : Real.log (cdotcProb p 2 k) ≤ Real.log ((16 / S) / (N : ℝ) ^ 2) :=
        Real.log_le_log hc_pos hc_hi
      have hlog2 : Real.log ((16 / S) / (N : ℝ) ^ 2) =
          Real.log (16 / S) - 2 * Real.log (N : ℝ) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
        norm_num
      rw [hlog2, hlog_N] at hlog1
      linarith
    rw [Real.negMulLog, neg_mul]
    have hpos_r : 0 ≤ ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2 := by positivity
    calc ((2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2) *
          (((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2)
        ≤ cdotcProb p 2 k * (-Real.log (cdotcProb p 2 k)) := by gcongr
      _ = -(cdotcProb p 2 k * Real.log (cdotcProb p 2 k)) := by ring
  have hsum_fin : ((N : ℝ) / 2) *
      (((2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2) *
        (((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2)) ≤
      ∑ x ∈ finIco, Real.negMulLog (cdotcProb p 2 x.1) := by
    have hle := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, hcard, nsmul_eq_mul, hhalf_cast] at hle
    exact hle
  have hsum_tsum : ∑ x ∈ finIco, Real.negMulLog (cdotcProb p 2 x.1) ≤
      ∑' x : {k : ℕ // K (nSeq j) ≤ k}, Real.negMulLog (cdotcProb p 2 x.1) :=
    (summable_tail_negMulLog p hm2 (K (nSeq j))).sum_le_tsum finIco
      fun x _ ↦ Real.negMulLog_nonneg (cdotcProb_nonneg p hm1 x.1) (cdotcProb_le_one p hm1 x.1)
  have hprod_eq : (N : ℝ) * (((N : ℝ) / 2) *
      (((2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2) *
        (((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2))) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2 := by
    have hpow_cast : ((2 ^ (4 * (j + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * j + 4) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      congr 1
    rw [hpow_cast]
    have hpow_cancel : (2 : ℝ)⁻¹ ^ (2 * j + 4) * (2 : ℝ) ^ (4 * j + 4) = (2 : ℝ) ^ (2 * j) := by
      have hexp : 4 * j + 4 = (2 * j + 4) + 2 * j := by ring
      calc (2 : ℝ)⁻¹ ^ (2 * j + 4) * (2 : ℝ) ^ (4 * j + 4)
          = (2 : ℝ)⁻¹ ^ (2 * j + 4) * ((2 : ℝ) ^ (2 * j + 4) * (2 : ℝ) ^ (2 * j)) := by
            rw [← pow_add, ← hexp]
        _ = (2 : ℝ) ^ (2 * j) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    calc (N : ℝ) * (((N : ℝ) / 2) *
          (((2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2) * ((2 : ℝ) ^ (4 * j + 4) * Real.log 2)))
        = ((N : ℝ) ^ 2 / (N : ℝ) ^ 2) * (1 / 2 : ℝ) *
          ((2 : ℝ)⁻¹ ^ (2 * j + 4) * (2 : ℝ) ^ (4 * j + 4)) * Real.log 2 := by ring
      _ = 1 * (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2 := by
          rw [div_self (pow_ne_zero 2 hN_pos_r.ne'), hpow_cancel]
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2 := by ring
  have habs_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2 ≤
      |√((nSeq j : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (nSeq j) ≤ k}, cdotcProb p 2 k * Real.log (cdotcProb p 2 k)| := by
    have hneg_eq : -(√((nSeq j : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (nSeq j) ≤ k}, cdotcProb p 2 k * Real.log (cdotcProb p 2 k)) =
        √((nSeq j : ℕ) : ℝ) *
        ∑' k : {k : ℕ // K (nSeq j) ≤ k}, Real.negMulLog (cdotcProb p 2 k) := by
      rw [← mul_neg, neg_tail_tsum_eq_negMulLog]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * j) * Real.log 2
        = (N : ℝ) * (((N : ℝ) / 2) *
            (((2 : ℝ)⁻¹ ^ (2 * j + 4) / (N : ℝ) ^ 2) *
              (((2 ^ (4 * (j + 1)) : ℕ) : ℝ) * Real.log 2))) := hprod_eq.symm
      _ ≤ (N : ℝ) * ∑' x : {k : ℕ // K (nSeq j) ≤ k}, Real.negMulLog (cdotcProb p 2 x.1) :=
          mul_le_mul_of_nonneg_left (hsum_fin.trans hsum_tsum) hN_pos_r.le
      _ = √((nSeq j : ℕ) : ℝ) *
          ∑' x : {k : ℕ // K (nSeq j) ≤ k}, Real.negMulLog (cdotcProb p 2 x.1) := by rw [hsqrt_n]
      _ = -(√((nSeq j : ℕ) : ℝ) *
          ∑' k : {k : ℕ // K (nSeq j) ≤ k}, cdotcProb p 2 k * Real.log (cdotcProb p 2 k)) :=
          hneg_eq.symm
      _ ≤ |√((nSeq j : ℕ) : ℝ) *
          ∑' k : {k : ℕ // K (nSeq j) ≤ k}, cdotcProb p 2 k * Real.log (cdotcProb p 2 k)| :=
          neg_le_abs _
  linarith

/-- Lemma 2, Part (b) — Sharp Repair: for every antitone probability distribution `p : PMF ℕ`
and every order `m ≥ 3`, the tail truncation condition holds with `K(n) = ⌊n^(2/5)⌋`. -/
theorem lemma_conditions_tail_of_antitone (p : PMF ℕ) (hanti : Antitone (prob p))
    {m : ℕ} (hm : 3 ≤ m) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (K n : ℝ) / √(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) *
        ∑' k : {k : ℕ // K n ≤ k}, cdotcProb p m k * Real.log (cdotcProb p m k))
        atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let K : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 5))
  have hpow25 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
  have hK_tendsto : Tendsto K atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hpow25) (b : ℝ)
    refine ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩
  have hpow_neg10 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp [neg_div]
  have hK_div : Tendsto (fun n : ℕ ↦ (K n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hpow_neg10
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hK_le : (K n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := Nat.floor_le (by positivity)
    calc (K n : ℝ) / √(n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) / (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]
          exact div_le_div_of_nonneg_right hK_le (by positivity)
      _ = (n : ℝ) ^ ((2 : ℝ) / 5 - (1 : ℝ) / 2) := (Real.rpow_sub hn_pos _ _).symm
      _ = (n : ℝ) ^ (-(1 : ℝ) / 10) := by congr 1; norm_num
  have hprob_le : ∀ k : ℕ, prob p k ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hk_pos]
    have hsum_const : ∑ i ∈ Finset.range (k + 1), prob p k = ((k + 1 : ℕ) : ℝ) * prob p k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_le : ∑ i ∈ Finset.range (k + 1), prob p k ≤ ∑ i ∈ Finset.range (k + 1), prob p i :=
      Finset.sum_le_sum fun i hi ↦ hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hle_one : ∑ i ∈ Finset.range (k + 1), prob p i ≤ 1 := by
      have h := (summable_prob p).sum_le_tsum (Finset.range (k + 1)) fun i _ ↦ prob_nonneg p i
      rwa [tsum_prob p] at h
    linarith
  set S := collisionSum p m
  have hS_pos : 0 < S := collisionSum_pos p hm1
  set C : ℝ := 6 / S ^ ((5 : ℝ) / 6)
  have hC_pos : 0 < C := by positivity
  have hterm_le : ∀ k : ℕ,
      Real.negMulLog (cdotcProb p m k) ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) := by
    intro k
    have h1 := negMulLog_le_six_mul_rpow (cdotcProb_nonneg p hm1 k)
    have hpow_m : (prob p k) ^ m ≤ (prob p k) ^ 3 :=
      pow_le_pow_of_le_one (prob_nonneg p k) (prob_le_one p k) hm
    have h2 : (cdotcProb p m k) ^ ((5 : ℝ) / 6) =
        ((prob p k) ^ m) ^ ((5 : ℝ) / 6) / S ^ ((5 : ℝ) / 6) := by
      rw [cdotcProb_def, Real.div_rpow (pow_nonneg (prob_nonneg p k) m) hS_pos.le]
    have h3 : ((prob p k) ^ m) ^ ((5 : ℝ) / 6) ≤ (prob p k) ^ ((5 : ℝ) / 2) := by
      calc ((prob p k) ^ m) ^ ((5 : ℝ) / 6)
          ≤ ((prob p k) ^ 3) ^ ((5 : ℝ) / 6) :=
            Real.rpow_le_rpow (pow_nonneg (prob_nonneg p k) m) hpow_m (by norm_num)
        _ = (prob p k) ^ ((3 : ℝ) * ((5 : ℝ) / 6)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (prob_nonneg p k)]
            norm_num
        _ = (prob p k) ^ ((5 : ℝ) / 2) := by congr 1; norm_num
    have h4 : (prob p k) ^ ((5 : ℝ) / 2) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) := by
      calc (prob p k) ^ ((5 : ℝ) / 2)
          ≤ (1 / ((k + 1 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (prob_nonneg p k) (hprob_le k) (by norm_num)
        _ = ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) := by
            rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
            congr 1
            ring
    calc Real.negMulLog (cdotcProb p m k)
        ≤ 6 * (cdotcProb p m k) ^ ((5 : ℝ) / 6) := h1
      _ = C * ((prob p k) ^ m) ^ ((5 : ℝ) / 6) := by rw [h2]; dsimp [C]; ring
      _ ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hC_pos.le
  have hsumm_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2)) := by
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((5 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr h).congr fun k ↦ ?_
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg (k + 1))]
  have htail_pos_tendsto : Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, Real.negMulLog (cdotcProb p m k))
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦ (C * 2 ^ ((3 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 10))
        atTop (𝓝 0) := by
      simpa using hpow_neg10.const_mul (C * 2 ^ ((3 : ℝ) / 2))
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _)
        (tsum_nonneg fun k ↦ Real.negMulLog_nonneg (cdotcProb_nonneg p hm1 k.1)
          (cdotcProb_le_one p hm1 k.1)))
      ?_ hmaj
    have hge2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) :=
      hpow25.eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop 1, hge2] with n hn h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hKn_ge1 : 1 ≤ K n := Nat.le_floor (by linarith)
    have hKn_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (K n : ℝ) := by
      have hlt : (n : ℝ) ^ ((2 : ℝ) / 5) - 1 < (K n : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have htsum_le : ∑' k : {k : ℕ // K n ≤ k}, Real.negMulLog (cdotcProb p m k) ≤
        C * (1 / (√(K n : ℝ)) ^ 3) := by
      have h1 : ∑' k : {k : ℕ // K n ≤ k}, Real.negMulLog (cdotcProb p m k) ≤
          ∑' k : {k : ℕ // K n ≤ k}, C * ((k.1 + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 2) :=
        (summable_tail_negMulLog p hm2 (K n)).tsum_le_tsum (fun k ↦ hterm_le k.1)
          ((hsumm_rpow.subtype (fun k : ℕ ↦ K n ≤ k)).mul_left C)
      rw [tsum_mul_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (tsum_tail_rpow_neg_five_halves_le hKn_ge1)
        hC_pos.le)
    have hsqrt_K3 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ ((3 : ℝ) / 2) ≤
        (√(K n : ℝ)) ^ 3 := by
      have h1 : (√(K n : ℝ)) ^ 3 = (K n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hKn_ge_half (by norm_num)
    have hpow_eval : ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ ((3 : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [Real.mul_rpow (by positivity) (by positivity), one_div,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul hn_pos.le]
      congr 2 <;> norm_num
    have hdiv_le : 1 / (√(K n : ℝ)) ^ 3 ≤
        2 ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 5) := by
      have hpos_lhs : 0 < ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ ((3 : ℝ) / 2) := by
        positivity
      calc 1 / (√(K n : ℝ)) ^ 3
          ≤ 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_left zero_le_one hpos_lhs hsqrt_K3
        _ = 1 / ((2 : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 5)) := by rw [hpow_eval]
        _ = 2 ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 5) := by
            rw [one_div, mul_inv,
              show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
              Real.rpow_neg (by norm_num), inv_inv,
              show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring,
              Real.rpow_neg hn_pos.le]
    calc √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, Real.negMulLog (cdotcProb p m k)
        ≤ √(n : ℝ) * (C * (1 / (√(K n : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left htsum_le (Real.sqrt_nonneg _)
      _ ≤ √(n : ℝ) * (C * (2 ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 5))) := by gcongr
      _ = (C * 2 ^ ((3 : ℝ) / 2)) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 5)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = (C * 2 ^ ((3 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; norm_num
  refine ⟨K, hK_tendsto, hK_div, ?_⟩
  have hneg := htail_pos_tendsto.neg
  rw [neg_zero] at hneg
  refine hneg.congr fun n ↦ ?_
  rw [← mul_neg, ← neg_tail_tsum_eq_negMulLog, neg_neg]

end

end Papers.arxiv_2205_01022
