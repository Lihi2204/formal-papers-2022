module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Alonistiotis, Antonis Antonopoulos,
   Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis, "Approximating
   Subset Sum Ratio via Partition Computations", arXiv:2201.04165,
   https://arxiv.org/abs/2201.04165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2201_04165.Approximation
public import Papers.arxiv_2201_04165.Bins
public import Papers.arxiv_2201_04165.Defs
public import Papers.arxiv_2201_04165.PartitionSolvers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis of the SSR Approximation Scheme

Formalizes Section 5 (`main.tex:556–653`) and the headline `c < 5` exponent bound
(`main.tex:114–115, 145–146, 663`) of `arXiv:2201.04165`:

- Exact operation-count model (`constrainedSSRCost` and `ssrTotalCost`) combining the `Θ(n)`
  prefix-sum table (`buildPrefixSumTableM`), `O(n / ε²)` early-terminating bin-filling scan
  (`findBinCollisionM`), Partition solver calls over all large subsets containing `a_i`, and
  `O((n / ε²) · log n)` small-element binary searches (`smallPrefixIdxQ`).
- Section 5.1 (Exact Partition via Meet-in-the-Middle, `main.tex:573–599`):
  `log₂(1 + √2) < 1.3`, the Binomial Theorem sum bound
  `∑_{k=0}^{|L|} C(|L|, k) · 2^(k/2) · k ≤ |L| · (1 + √2)^|L| ≤ (n^1.3 / ε^2.6) · log₂(n/ε²)`,
  and the unconditional total complexity `O((n^2.3 / ε^2.6) · log₂(n / ε²))` of `ssrExact`.
- Section 5.1 (Approximate Partition transfer, `main.tex:601–640`):
  general parametric reduction bound and explicit algebraic transfers for Kellerer et al. [2003]
  (`O((n² / ε³) · log₂(n / ε²))`) and Bringmann–Nakos [SODA 2021, Theorem 5.1]
  (`O((n² / ε²) · (log₂(n / ε²) + ε^(-3/2) · log₂²(log₂(n / ε²) / ε)))`).
- Section 5.2 (Total Complexity, `main.tex:642–652`) and Abstract/§1/§6 (`main.tex:114–115, 663`):
  dominance over non-Partition overhead, best-of-three minimum bound, and explicit `c < 5`
  exponent bound `O((n + 1 / ε)^4.95)` proved unconditionally for `ssrExact`.
-/

public section

namespace Papers.arxiv_2201_04165

open Cslib.Algorithms.Lean Cslib.Query

/-! ### Exact Operation-Count Model (`main.tex:544, 559–569`) -/

/-- Operation count of one iteration of Algorithm 1 (`ConstrainedSSR`, `main.tex:560–569`) on a
nonempty prefix `pref` of sorted elements, parameterized by a per-subset Partition cost `partCost`
and a binary-search probe oracle. -/
noncomputable def constrainedSSRCost (pref : List ℕ) (hA : pref.toFinset.Nonempty) (ε : ℝ)
    (partCost : Finset ℕ → ℕ) (probeOracle : {ι : Type} → ProbeQuery ι → ι) : ℕ :=
  let A := pref.toFinset
  let a_n := A.max' hA
  let L := largeElems A hA ε
  let m := (smallElems A hA ε).card
  let binRun := findBinCollisionM (fun S ↦ binIndex a_n ε (setSum S)) L.powerset.toList
  match binRun.ret with
  | some _ => binRun.time
  | none =>
    let largeSubsets := L.powerset.filter fun S ↦ a_n ∈ S
    binRun.time +
      (∑ L' ∈ largeSubsets, partCost L') +
      (∑ _L' ∈ largeSubsets, (smallPrefixIdxQ m).countQueries probeOracle)

/-- Total operation count of Algorithm 2 (`SSR`, `main.tex:544–547, 559–569`):
prefix-sum construction (`buildPrefixSumTableM`) plus the sum of `constrainedSSRCost` over all
prefixes `A_i` (`2 ≤ i ≤ n`). -/
noncomputable def ssrTotalCost (as : List ℕ) (ε : ℝ) (partCost : Finset ℕ → ℕ)
    (probeOracle : {ι : Type} → ProbeQuery ι → ι) : ℕ :=
  (buildPrefixSumTableM as).time +
    ∑ i ∈ Finset.Icc 2 as.length,
      if h : (as.take i).toFinset.Nonempty then
        constrainedSSRCost (as.take i) h ε partCost probeOracle
      else
        0

/-! ### Auxiliary Real-Analysis Inequalities -/

/-- `log₂(1 + √2) < 1.3` (`main.tex:584–585`). -/
theorem logb_two_one_add_sqrt_two_lt :
    Real.logb 2 (1 + Real.sqrt 2) < (13 : ℝ) / 10 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < (3 : ℝ) / 2 := by
    nlinarith
  have hc_pos : 0 < 1 + Real.sqrt 2 := by positivity
  have hpow10 : (1 + Real.sqrt 2) ^ 10 < (2 : ℝ) ^ 13 := by
    have h2 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith
    have h4 : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
      calc (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [h2]
        _ = 9 + 12 * Real.sqrt 2 + 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 17 + 12 * Real.sqrt 2 := by rw [hsq]; ring
    have h5 : (1 + Real.sqrt 2) ^ 5 = 41 + 29 * Real.sqrt 2 := by
      calc (1 + Real.sqrt 2) ^ 5 = (1 + Real.sqrt 2) ^ 4 * (1 + Real.sqrt 2) := by ring
        _ = (17 + 12 * Real.sqrt 2) * (1 + Real.sqrt 2) := by rw [h4]
        _ = 17 + 29 * Real.sqrt 2 + 12 * Real.sqrt 2 ^ 2 := by ring
        _ = 41 + 29 * Real.sqrt 2 := by rw [hsq]; ring
    have h10 : (1 + Real.sqrt 2) ^ 10 = 3363 + 2378 * Real.sqrt 2 := by
      calc (1 + Real.sqrt 2) ^ 10 = ((1 + Real.sqrt 2) ^ 5) ^ 2 := by ring
        _ = (41 + 29 * Real.sqrt 2) ^ 2 := by rw [h5]
        _ = 1681 + 2378 * Real.sqrt 2 + 841 * Real.sqrt 2 ^ 2 := by ring
        _ = 3363 + 2378 * Real.sqrt 2 := by rw [hsq]; ring
    rw [h10]
    norm_num
    linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow10
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  norm_num at hlog
  linarith

/-- Change-of-base identity `a ^ (log₂ b) = b ^ (log₂ a)` for `a, b > 0` (`main.tex:593`). -/
theorem rpow_logb_two_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ Real.logb 2 b = b ^ Real.logb 2 a := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
  congr 1
  simp only [Real.logb]
  field_simp [hlog2]

/-- Basic lower bound `1 / 2 ≤ Real.log 2`. -/
private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at this

/-- For `n ≥ 2` and `ε ∈ (0, 1)`, `1 < log₂(n / ε²)`. -/
theorem one_lt_logb_two_div_sq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < Real.logb 2 ((n : ℝ) / ε ^ 2) := by
  have h2lt : (2 : ℝ) < (n : ℝ) / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h2lt
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-- For `n ≥ 1`, `(Nat.log 2 n : ℝ) ≤ Real.logb 2 n`. -/
private theorem nat_log_two_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h

/-- For any `x ≥ 1` and `δ > 0`, `Real.logb 2 x ≤ (2 / δ) * x ^ δ`. -/
theorem logb_two_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.logb 2 x ≤ (2 / δ) * x ^ δ := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_le : Real.log (x ^ δ) ≤ x ^ δ := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)]
  rw [Real.log_rpow hxpos] at hlog_le
  have hlogx : Real.log x ≤ x ^ δ / δ := by
    rwa [le_div_iff₀ hδ, mul_comm]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb]
  have hdiv : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have h2 : 2 * Real.log x ≤ (2 / δ) * x ^ δ := by
    have : (2 / δ) * x ^ δ = 2 * (x ^ δ / δ) := by ring
    rw [this]
    linarith
  linarith

/-! ### Section 5.1(a): Exact Partition via Meet-in-the-Middle (`main.tex:573–599`) -/

/-- **Binomial Sum Bound** (`main.tex:588–591`):
`∑_{k=0}^m C(m, k) · 2^(k/2) · k ≤ m · (1 + √2)^m`. -/
theorem mitm_binomial_sum_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ≤
      (m : ℝ) * (1 + Real.sqrt 2) ^ m := by
  have hstep1 :
      ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1),
          (m : ℝ) * ((m.choose k : ℝ) * (Real.sqrt 2) ^ k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk_le : (k : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2eq : (2 : ℝ) ^ ((k : ℝ) / 2) = (Real.sqrt 2) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [h2eq]
    have hnonneg : 0 ≤ (m.choose k : ℝ) * (Real.sqrt 2) ^ k := by positivity
    nlinarith
  have hbinom :
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (Real.sqrt 2) ^ k =
        (1 + Real.sqrt 2) ^ m := by
    rw [add_comm (1 : ℝ) (Real.sqrt 2), add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_comm]
  rw [← Finset.mul_sum, hbinom] at hstep1
  exact hstep1

/-- **Per-Iteration Exact Partition Bound** (`main.tex:592–599`):
for `m ≤ log₂(n / ε²)` (`n ≥ 2`, `ε ∈ (0, 1)`),
`m · (1 + √2)^m ≤ (n^1.3 / ε^2.6) · log₂(n / ε²)`. -/
theorem mitm_pow_logb_le {n m : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : (m : ℝ) ≤ Real.logb 2 ((n : ℝ) / ε ^ 2)) :
    (m : ℝ) * (1 + Real.sqrt 2) ^ m ≤
      ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((n : ℝ) / ε ^ 2) := by
  set B : ℝ := (n : ℝ) / ε ^ 2
  have hB_gt1 : 1 < B := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε2 : ε ^ 2 < 1 := by nlinarith
    rw [one_lt_div (by positivity)]
    linarith
  have hB_pos : 0 < B := lt_trans zero_lt_one hB_gt1
  have hc_gt1 : 1 < 1 + Real.sqrt 2 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hc_pos : 0 < 1 + Real.sqrt 2 := lt_trans zero_lt_one hc_gt1
  have hpow_le : (1 + Real.sqrt 2) ^ m ≤ B ^ ((13 : ℝ) / 10) := by
    calc (1 + Real.sqrt 2) ^ m
        = (1 + Real.sqrt 2) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
      _ ≤ (1 + Real.sqrt 2) ^ Real.logb 2 B :=
          Real.rpow_le_rpow_of_exponent_le hc_gt1.le hm
      _ = B ^ Real.logb 2 (1 + Real.sqrt 2) := rpow_logb_two_comm hc_pos hB_pos
      _ ≤ B ^ ((13 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le hB_gt1.le logb_two_one_add_sqrt_two_lt.le
  have hB_split :
      B ^ ((13 : ℝ) / 10) = (n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) := by
    dsimp only [B]
    rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε0.le]
    norm_num
  have hlog_nonneg : 0 ≤ Real.logb 2 B :=
    (lt_trans zero_lt_one (one_lt_logb_two_div_sq hn hε0 hε1)).le
  rw [← hB_split]
  calc (m : ℝ) * (1 + Real.sqrt 2) ^ m
      ≤ Real.logb 2 B * B ^ ((13 : ℝ) / 10) :=
        mul_le_mul hm hpow_le (by positivity) hlog_nonneg
    _ = B ^ ((13 : ℝ) / 10) * Real.logb 2 B := mul_comm _ _

/-- **Sum of actual `meetInTheMiddleCost` over all subsets of `L` containing `max(A)`**
(`main.tex:586–599`): bounded by `9 · (n^1.3 / ε^2.6) · log₂(n / ε²)`. -/
theorem mitm_all_large_subsets_cost_le {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hinj : Set.InjOn (fun S ↦ binIndex (A.max' hA) ε (setSum S))
      ((largeElems A hA ε).powerset : Set (Finset ℕ))) :
    (∑ L' ∈ (largeElems A hA ε).powerset.filter (fun S ↦ A.max' hA ∈ S),
        (meetInTheMiddleCost L' : ℝ)) ≤
      9 * ((A.card : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
  set L := largeElems A hA ε
  set a_n := A.max' hA
  set largeSubsets := L.powerset.filter fun S ↦ a_n ∈ S
  -- Step 1: Bound each subset's Meet-in-the-Middle cost by `9 · 2^(|L'|/2) · |L'|`.
  have hstep1 :
      ∑ L' ∈ largeSubsets, (meetInTheMiddleCost L' : ℝ) ≤
        ∑ L' ∈ L.powerset,
          9 * (2 : ℝ) ^ ((L'.card : ℝ) / 2) * (L'.card : ℝ) := by
    calc ∑ L' ∈ largeSubsets, (meetInTheMiddleCost L' : ℝ)
        ≤ ∑ L' ∈ largeSubsets, 9 * (2 : ℝ) ^ ((L'.card : ℝ) / 2) * (L'.card : ℝ) := by
          apply Finset.sum_le_sum
          intro L' hL'
          have ha_mem : a_n ∈ L' := (Finset.mem_filter.mp hL').2
          exact meetInTheMiddleCost_le (Finset.card_pos.mpr ⟨a_n, ha_mem⟩)
      _ ≤ ∑ L' ∈ L.powerset, 9 * (2 : ℝ) ^ ((L'.card : ℝ) / 2) * (L'.card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _
          positivity
  -- Step 2: Group L.powerset by cardinality k ∈ {0, ..., |L|}.
  have hgroup :
      ∑ L' ∈ L.powerset, 9 * (2 : ℝ) ^ ((L'.card : ℝ) / 2) * (L'.card : ℝ) =
        9 * ∑ k ∈ Finset.range (L.card + 1),
          (L.card.choose k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (L.card + 1))
      (fun S hS ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hfilt : (L.powerset.filter fun S ↦ S.card = k) = L.powersetCard k := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst :
        ∑ S ∈ L.powersetCard k, 9 * (2 : ℝ) ^ ((S.card : ℝ) / 2) * (S.card : ℝ) =
          ∑ _S ∈ L.powersetCard k, 9 * (2 : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  have hlogL := card_largeElems_le_logb hA hcard hpos hε0 hε1 hinj
  have hbinom := mitm_binomial_sum_le L.card
  have hpow := mitm_pow_logb_le hcard hε0 hε1 hlogL
  calc ∑ L' ∈ largeSubsets, (meetInTheMiddleCost L' : ℝ)
      ≤ 9 * ∑ k ∈ Finset.range (L.card + 1),
          (L.card.choose k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) := hgroup ▸ hstep1
    _ ≤ 9 * ((L.card : ℝ) * (1 + Real.sqrt 2) ^ L.card) :=
        mul_le_mul_of_nonneg_left hbinom (by norm_num)
    _ ≤ 9 * (((A.card : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
          Real.logb 2 ((A.card : ℝ) / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 9 * ((A.card : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
          Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by ring

/-! ### Non-Partition Overhead Bounds (`main.tex:544, 560–569`) -/

/-- Per-iteration non-Partition overhead (bin filling + small-element binary searches) is bounded
by `4 · (n / ε²) · log₂(n / ε²)` (`main.tex:561–569`). -/
theorem constrainedSSR_overhead_le {pref : List ℕ} (hA : pref.toFinset.Nonempty)
    (hcard : 2 ≤ pref.toFinset.card) (hpos : ∀ a ∈ pref.toFinset, 0 < a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (probeOracle : {ι : Type} → ProbeQuery ι → ι) :
    let A := pref.toFinset
    let a_n := A.max' hA
    let L := largeElems A hA ε
    let m := (smallElems A hA ε).card
    let binRun := findBinCollisionM (fun S ↦ binIndex a_n ε (setSum S)) L.powerset.toList
    (binRun.time : ℝ) +
      (if binRun.ret.isNone then
        (∑ _L' ∈ L.powerset.filter (fun S ↦ a_n ∈ S),
          ((smallPrefixIdxQ m).countQueries probeOracle : ℝ))
      else 0) ≤
      4 * ((A.card : ℝ) / ε ^ 2) * Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
  intro A a_n L m binRun
  have hlog_gt1 : 1 < Real.logb 2 ((A.card : ℝ) / ε ^ 2) :=
    one_lt_logb_two_div_sq hcard hε0 hε1
  have hB_gt2 : (2 : ℝ) < (A.card : ℝ) / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hnR : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hbin_le : (binRun.time : ℝ) ≤ (A.card : ℝ) / ε ^ 2 + 2 :=
    findBinCollisionM_largeElems_time_le hA hcard hpos hε0
      (fun S hS ↦ Finset.mem_powerset.mp (Finset.mem_toList.mp hS))
  have hbin_le2 : (binRun.time : ℝ) ≤ 2 * ((A.card : ℝ) / ε ^ 2) *
      Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
    nlinarith
  split_ifs with hnone
  · have hret_none : binRun.ret = none := Option.isNone_iff_eq_none.mp hnone
    have hspec := findBinCollisionM_spec (bin := fun S ↦ binIndex a_n ε (setSum S))
      L.powerset.nodup_toList
    rw [hret_none] at hspec
    have hinj : Set.InjOn (fun S ↦ binIndex a_n ε (setSum S))
        (L.powerset : Set (Finset ℕ)) := by
      intro S₁ h₁ S₂ h₂ hEq
      exact hspec S₁ (Finset.mem_toList.mpr h₁) S₂ (Finset.mem_toList.mpr h₂) hEq
    have hpow_le : (2 : ℝ) ^ L.card ≤ (A.card : ℝ) / ε ^ 2 :=
      card_powerset_largeElems_le hA hcard hpos hε0 hε1 hinj
    have hcard_filt : ((L.powerset.filter fun S ↦ a_n ∈ S).card : ℝ) ≤ (A.card : ℝ) / ε ^ 2 := by
      have h1 : (L.powerset.filter fun S ↦ a_n ∈ S).card ≤ 2 ^ L.card := by
        calc (L.powerset.filter fun S ↦ a_n ∈ S).card
            ≤ L.powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ L.card := Finset.card_powerset L
      exact (by exact_mod_cast h1 : _ ≤ (2 : ℝ) ^ L.card).trans hpow_le
    -- Since `a_n ∈ L` and `Disjoint L M`, `m = |M| < |A|`, so `m + 1 ≤ |A|`.
    have hm_lt : m < A.card := by
      have hsub : smallElems A hA ε ⊂ A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨smallElems_subset A hA ε, fun heq ↦ ?_⟩
        have hmaxM : a_n ∈ smallElems A hA ε := by
          have : a_n ∈ A := A.max'_mem hA
          rwa [← heq] at this
        have hmaxL : a_n ∈ largeElems A hA ε := max'_mem_largeElems hA hε1.le
        exact Finset.disjoint_left.mp (disjoint_largeElems_smallElems A hA ε) hmaxL hmaxM
      exact Finset.card_lt_card hsub
    have hq_le : ((smallPrefixIdxQ m).countQueries probeOracle : ℝ) ≤
        2 * Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
      have h1 : (smallPrefixIdxQ m).countQueries probeOracle ≤ Nat.log 2 A.card + 1 :=
        (countQueries_smallPrefixIdxQ_le probeOracle m).trans
          (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
      have h1R : ((smallPrefixIdxQ m).countQueries probeOracle : ℝ) ≤
          (Nat.log 2 A.card : ℝ) + 1 := by exact_mod_cast h1
      have hlogA : (Nat.log 2 A.card : ℝ) ≤ Real.logb 2 (A.card : ℝ) :=
        nat_log_two_le_logb (by omega)
      have hlog_mono : Real.logb 2 (A.card : ℝ) ≤ Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        rw [le_div_iff₀ (by positivity)]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    have hsum_le :
        (∑ _L' ∈ L.powerset.filter (fun S ↦ a_n ∈ S),
            ((smallPrefixIdxQ m).countQueries probeOracle : ℝ)) ≤
          2 * ((A.card : ℝ) / ε ^ 2) * Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hlog_pos : 0 < Real.logb 2 ((A.card : ℝ) / ε ^ 2) := lt_trans zero_lt_one hlog_gt1
      have hq_nonneg : (0 : ℝ) ≤ ((smallPrefixIdxQ m).countQueries probeOracle : ℝ) :=
        Nat.cast_nonneg _
      have hmul := mul_le_mul hcard_filt hq_le hq_nonneg (by positivity)
      linarith
    linarith
  · linarith

/-- **Unconditional Total Complexity of `ssrExact` (Meet-in-the-Middle)** (`main.tex:598, 648`):
for any strictly sorted positive list `as` of length `n ≥ 2` and any `ε ∈ (0, 1)`, the total
operation count of Algorithm 2 using Meet-in-the-Middle Partition is at most
`14 · (n^2.3 / ε^2.6) · log₂(n / ε²)`. -/
theorem ssrExact_totalCost_le {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hcard : 2 ≤ as.length) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (probeOracle : {ι : Type} → ProbeQuery ι → ι) :
    (ssrTotalCost as ε meetInTheMiddleCost probeOracle : ℝ) ≤
      14 * ((as.length : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((as.length : ℝ) / ε ^ 2) := by
  set n := as.length
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hlog_gt1 : 1 < Real.logb 2 ((n : ℝ) / ε ^ 2) := one_lt_logb_two_div_sq hcard hε0 hε1
  have hn13 : (n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 10) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ((13 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hε26 : ε ^ ((26 : ℝ) / 10) ≤ ε ^ 2 := by
    rw [← Real.rpow_natCast ε 2]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by norm_num)
  have hdom_iter :
      (n : ℝ) / ε ^ 2 ≤ (n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) := by
    exact div_le_div₀ (by positivity) hn13 (by positivity) hε26
  -- Bound each iteration i ∈ [2, n] by 13 · (n^1.3 / ε^2.6) · log₂(n / ε²).
  have hiter_le : ∀ i ∈ Finset.Icc 2 n,
      ((if h : (as.take i).toFinset.Nonempty then
          constrainedSSRCost (as.take i) h ε meetInTheMiddleCost probeOracle
        else 0 : ℕ) : ℝ) ≤
        13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
          Real.logb 2 ((n : ℝ) / ε ^ 2) := by
    intro i hi
    obtain ⟨hi2, hin⟩ := Finset.mem_Icc.mp hi
    set pref := as.take i
    have hpref_nd : pref.Nodup := hsorted.nodup.take
    have hpref_card : pref.toFinset.card = i := by
      rw [List.toFinset_card_of_nodup hpref_nd, List.length_take, Nat.min_eq_left hin]
    have hpref_ne : pref.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    rw [dite_eq_left hpref_ne]
    have hpref_pos : ∀ a ∈ pref.toFinset, 0 < a := fun a ha ↦
      hpos a (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha)))
    have hpref_card2 : 2 ≤ pref.toFinset.card := by omega
    have hover := constrainedSSR_overhead_le hpref_ne hpref_card2 hpref_pos hε0 hε1 probeOracle
    dsimp only at hover
    have hi_le_n : (pref.toFinset.card : ℝ) ≤ (n : ℝ) := by rw [hpref_card]; exact_mod_cast hin
    have hlog_mono :
        Real.logb 2 ((pref.toFinset.card : ℝ) / ε ^ 2) ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact div_le_div_of_nonneg_right hi_le_n (by positivity)
    have hover_n :
        4 * ((pref.toFinset.card : ℝ) / ε ^ 2) * Real.logb 2 ((pref.toFinset.card : ℝ) / ε ^ 2) ≤
          4 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
            Real.logb 2 ((n : ℝ) / ε ^ 2) := by
      have h1 : (pref.toFinset.card : ℝ) / ε ^ 2 ≤ (n : ℝ) / ε ^ 2 :=
        div_le_div_of_nonneg_right hi_le_n (by positivity)
      have h2 := h1.trans hdom_iter
      have hlog_p_nonneg : 0 ≤ Real.logb 2 ((pref.toFinset.card : ℝ) / ε ^ 2) :=
        (lt_trans zero_lt_one (one_lt_logb_two_div_sq hpref_card2 hε0 hε1)).le
      have hmul := mul_le_mul h2 hlog_mono hlog_p_nonneg (by positivity)
      linarith
    unfold constrainedSSRCost
    dsimp only
    set A := pref.toFinset
    set a_n := A.max' hpref_ne
    set L := largeElems A hpref_ne ε
    set binRun := findBinCollisionM (fun S ↦ binIndex a_n ε (setSum S)) L.powerset.toList
    cases hret : binRun.ret with
    | some p =>
      rw [hret] at hover
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero] at hover
      have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) := (lt_trans zero_lt_one hlog_gt1).le
      have : (0 : ℝ) ≤ ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
          Real.logb 2 ((n : ℝ) / ε ^ 2) := by positivity
      linarith
    | none =>
      rw [hret] at hover
      simp only [Option.isNone_none, ↓reduceIte] at hover
      have hspec := findBinCollisionM_spec (bin := fun S ↦ binIndex a_n ε (setSum S))
        L.powerset.nodup_toList
      rw [hret] at hspec
      have hinj : Set.InjOn (fun S ↦ binIndex a_n ε (setSum S))
          (L.powerset : Set (Finset ℕ)) := fun S₁ h₁ S₂ h₂ hEq ↦
        hspec S₁ (Finset.mem_toList.mpr h₁) S₂ (Finset.mem_toList.mpr h₂) hEq
      have hmitm := mitm_all_large_subsets_cost_le hpref_ne hpref_card2 hpref_pos hε0 hε1 hinj
      have hmitm_n :
          9 * ((A.card : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
              Real.logb 2 ((A.card : ℝ) / ε ^ 2) ≤
            9 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
              Real.logb 2 ((n : ℝ) / ε ^ 2) := by
        have hpow_mono : (A.card : ℝ) ^ ((13 : ℝ) / 10) ≤ (n : ℝ) ^ ((13 : ℝ) / 10) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hi_le_n (by norm_num)
        have hdiv_mono :
            (A.card : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) ≤
              (n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) :=
          div_le_div_of_nonneg_right hpow_mono (by positivity)
        have hlog_p_nonneg : 0 ≤ Real.logb 2 ((A.card : ℝ) / ε ^ 2) :=
          (lt_trans zero_lt_one (one_lt_logb_two_div_sq hpref_card2 hε0 hε1)).le
        have hmul := mul_le_mul hdiv_mono hlog_mono hlog_p_nonneg (by positivity)
        linarith
      push_cast
      linarith
  -- Sum over the n - 1 iterations plus n for `buildPrefixSumTableM`.
  unfold ssrTotalCost
  rw [buildPrefixSumTableM_time, Nat.cast_add, Nat.cast_sum]
  have hsum_iters :
      (∑ i ∈ Finset.Icc 2 n,
        ((if h : (as.take i).toFinset.Nonempty then
            constrainedSSRCost (as.take i) h ε meetInTheMiddleCost probeOracle
          else 0 : ℕ) : ℝ)) ≤
      (n : ℝ) * (13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((n : ℝ) / ε ^ 2)) := by
    calc _ ≤ ∑ _i ∈ Finset.Icc 2 n,
            13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
              Real.logb 2 ((n : ℝ) / ε ^ 2) := Finset.sum_le_sum hiter_le
      _ = ((Finset.Icc 2 n).card : ℝ) *
            (13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
              Real.logb 2 ((n : ℝ) / ε ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
            Real.logb 2 ((n : ℝ) / ε ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : n + 1 - 2 ≤ n)
  have hpow23 : (n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 10) = (n : ℝ) ^ ((23 : ℝ) / 10) := by
    calc (n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 10)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 10) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (13 : ℝ) / 10) :=
          (Real.rpow_add (by linarith : (0 : ℝ) < n) 1 ((13 : ℝ) / 10)).symm
      _ = (n : ℝ) ^ ((23 : ℝ) / 10) := by norm_num
  have hmul_eq :
      (n : ℝ) * (13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((n : ℝ) / ε ^ 2)) =
      13 * ((n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((n : ℝ) / ε ^ 2) := by
    calc (n : ℝ) * (13 * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
            Real.logb 2 ((n : ℝ) / ε ^ 2))
        = 13 * (((n : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 10)) / ε ^ ((26 : ℝ) / 10)) *
            Real.logb 2 ((n : ℝ) / ε ^ 2) := by ring
      _ = 13 * ((n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
            Real.logb 2 ((n : ℝ) / ε ^ 2) := by rw [hpow23]
  have hinit_le :
      (n : ℝ) ≤ ((n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) *
        Real.logb 2 ((n : ℝ) / ε ^ 2) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) := by
      have : (1 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
        rw [one_le_div (by positivity)]
        have hε2 : ε ^ 2 < 1 := by nlinarith
        nlinarith
      exact this.trans hdom_iter
    have h2 : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) := by
      nlinarith
    have h3 : (n : ℝ) * ((n : ℝ) ^ ((13 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) =
        (n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) := by
      rw [← mul_div_assoc, hpow23]
    nlinarith
  linarith

/-! ### Section 5.1(b): Parametric Approximate Partition Complexity Transfer (`main.tex:601–640`) -/

/-- **General Complexity Reduction Theorem** (`main.tex:182, 559–569, 617–618`):
If a Partition solver has per-subset cost `partCost L' ≤ T_part |L'|` (for a monotone nonnegative
bound `T_part : ℕ → ℝ`), then the total operation count of Algorithm 2 (`SSR`) over all `n`
iterations is bounded by
`5 · (n² / ε²) · log₂(n / ε²) + (n² / ε²) · T_part ⌊log₂(n / ε²)⌋₊`. -/
theorem ssrTotalCost_of_partition_bound {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hcard : 2 ≤ as.length) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {partCost : Finset ℕ → ℕ} {T_part : ℕ → ℝ}
    (hT_nonneg : ∀ m, 0 ≤ T_part m)
    (hT_mono : Monotone T_part)
    (hpart_le : ∀ L', (partCost L' : ℝ) ≤ T_part L'.card)
    (probeOracle : {ι : Type} → ProbeQuery ι → ι) :
    (ssrTotalCost as ε partCost probeOracle : ℝ) ≤
      5 * ((as.length : ℝ) ^ 2 / ε ^ 2) * Real.logb 2 ((as.length : ℝ) / ε ^ 2) +
        ((as.length : ℝ) ^ 2 / ε ^ 2) *
          T_part ⌊Real.logb 2 ((as.length : ℝ) / ε ^ 2)⌋₊ := by
  set n := as.length
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hlog_gt1 : 1 < Real.logb 2 ((n : ℝ) / ε ^ 2) := one_lt_logb_two_div_sq hcard hε0 hε1
  have hiter_le : ∀ i ∈ Finset.Icc 2 n,
      ((if h : (as.take i).toFinset.Nonempty then
          constrainedSSRCost (as.take i) h ε partCost probeOracle
        else 0 : ℕ) : ℝ) ≤
        4 * ((n : ℝ) / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) +
          ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := by
    intro i hi
    obtain ⟨hi2, hin⟩ := Finset.mem_Icc.mp hi
    set pref := as.take i
    have hpref_nd : pref.Nodup := hsorted.nodup.take
    have hpref_card : pref.toFinset.card = i := by
      rw [List.toFinset_card_of_nodup hpref_nd, List.length_take, Nat.min_eq_left hin]
    have hpref_ne : pref.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    rw [dite_eq_left hpref_ne]
    have hpref_pos : ∀ a ∈ pref.toFinset, 0 < a := fun a ha ↦
      hpos a (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha)))
    have hpref_card2 : 2 ≤ pref.toFinset.card := by omega
    have hover := constrainedSSR_overhead_le hpref_ne hpref_card2 hpref_pos hε0 hε1 probeOracle
    dsimp only at hover
    have hi_le_n : (pref.toFinset.card : ℝ) ≤ (n : ℝ) := by rw [hpref_card]; exact_mod_cast hin
    have hlog_mono :
        Real.logb 2 ((pref.toFinset.card : ℝ) / ε ^ 2) ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact div_le_div_of_nonneg_right hi_le_n (by positivity)
    have hover_n :
        4 * ((pref.toFinset.card : ℝ) / ε ^ 2) * Real.logb 2 ((pref.toFinset.card : ℝ) / ε ^ 2) ≤
          4 * ((n : ℝ) / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) := by
      have h1 : (pref.toFinset.card : ℝ) / ε ^ 2 ≤ (n : ℝ) / ε ^ 2 :=
        div_le_div_of_nonneg_right hi_le_n (by positivity)
      have hlog_p_nonneg : 0 ≤ Real.logb 2 ((pref.toFinset.card : ℝ) / ε ^ 2) :=
        (lt_trans zero_lt_one (one_lt_logb_two_div_sq hpref_card2 hε0 hε1)).le
      have hmul := mul_le_mul h1 hlog_mono hlog_p_nonneg (by positivity)
      linarith
    unfold constrainedSSRCost
    dsimp only
    set A := pref.toFinset
    set a_n := A.max' hpref_ne
    set L := largeElems A hpref_ne ε
    set binRun := findBinCollisionM (fun S ↦ binIndex a_n ε (setSum S)) L.powerset.toList
    cases hret : binRun.ret with
    | some p =>
      rw [hret] at hover
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero] at hover
      have hTpos : 0 ≤ ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ :=
        mul_nonneg (by positivity) (hT_nonneg _)
      linarith
    | none =>
      rw [hret] at hover
      simp only [Option.isNone_none, ↓reduceIte] at hover
      have hspec := findBinCollisionM_spec (bin := fun S ↦ binIndex a_n ε (setSum S))
        L.powerset.nodup_toList
      rw [hret] at hspec
      have hinj : Set.InjOn (fun S ↦ binIndex a_n ε (setSum S))
          (L.powerset : Set (Finset ℕ)) := fun S₁ h₁ S₂ h₂ hEq ↦
        hspec S₁ (Finset.mem_toList.mpr h₁) S₂ (Finset.mem_toList.mpr h₂) hEq
      have hpow_le : (2 : ℝ) ^ L.card ≤ (A.card : ℝ) / ε ^ 2 :=
        card_powerset_largeElems_le hpref_ne hpref_card2 hpref_pos hε0 hε1 hinj
      have hL_log : (L.card : ℝ) ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) :=
        (card_largeElems_le_logb hpref_ne hpref_card2 hpref_pos hε0 hε1 hinj).trans hlog_mono
      have hL_fl : L.card ≤ ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := Nat.le_floor hL_log
      have hcard_filt : ((L.powerset.filter fun S ↦ a_n ∈ S).card : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
        have h1 : (L.powerset.filter fun S ↦ a_n ∈ S).card ≤ 2 ^ L.card :=
          (Finset.card_filter_le _ _).trans (Finset.card_powerset L).le
        exact ((by exact_mod_cast h1 : _ ≤ (2 : ℝ) ^ L.card).trans hpow_le).trans
          (div_le_div_of_nonneg_right hi_le_n (by positivity))
      have hpart_sum :
          (∑ L' ∈ L.powerset.filter (fun S ↦ a_n ∈ S), (partCost L' : ℝ)) ≤
            ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := by
        calc _ ≤ ∑ _L' ∈ L.powerset.filter (fun S ↦ a_n ∈ S),
                T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := by
              apply Finset.sum_le_sum
              intro L' hL'
              have hL'_sub : L' ⊆ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hL').1
              exact (hpart_le L').trans (hT_mono ((Finset.card_le_card hL'_sub).trans hL_fl))
          _ = ((L.powerset.filter fun S ↦ a_n ∈ S).card : ℝ) *
                T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ :=
              mul_le_mul_of_nonneg_right hcard_filt (hT_nonneg _)
      push_cast
      linarith
  unfold ssrTotalCost
  rw [buildPrefixSumTableM_time, Nat.cast_add, Nat.cast_sum]
  have hsum_iters :
      (∑ i ∈ Finset.Icc 2 n,
        ((if h : (as.take i).toFinset.Nonempty then
            constrainedSSRCost (as.take i) h ε partCost probeOracle
          else 0 : ℕ) : ℝ)) ≤
      (n : ℝ) * (4 * ((n : ℝ) / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) +
        ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊) := by
    calc _ ≤ ∑ _i ∈ Finset.Icc 2 n,
            (4 * ((n : ℝ) / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) +
              ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊) :=
          Finset.sum_le_sum hiter_le
      _ = ((Finset.Icc 2 n).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * _ := by
          apply mul_le_mul_of_nonneg_right
          · rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
          · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (hT_nonneg _))
  have hinit_le : (n : ℝ) ≤ ((n : ℝ) ^ 2 / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) := by
    have hε2 : ε ^ 2 < 1 := by nlinarith
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hring :
      (n : ℝ) * (4 * ((n : ℝ) / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) +
          ((n : ℝ) / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊) =
        4 * ((n : ℝ) ^ 2 / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) +
          ((n : ℝ) ^ 2 / ε ^ 2) * T_part ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := by
    ring
  linarith

/-! ### Explicit Algebraic Transfers for Kellerer et al. [2003] & Bringmann–Nakos [2021] -/

/-- The Kellerer–Mansini–Pferschy–Speranza [2003] approximate Subset Sum / Partition complexity
function `min(m / δ, m + (1 / δ²) · log₂(1 / δ))` (`main.tex:621`). -/
noncomputable def kellererCostExpr (m δ : ℝ) : ℝ :=
  min (m / δ) (m + (1 / δ ^ 2) * Real.logb 2 (1 / δ))

/-- The Bringmann–Nakos [SODA 2021, Theorem 5.1] deterministic approximate Partition complexity
function `m + (1 / δ)^(3/2) · log₂²(m / δ)` (`main.tex:631`). -/
noncomputable def bringmannNakosCostExpr (m δ : ℝ) : ℝ :=
  m + (1 / δ) ^ ((3 : ℝ) / 2) * (Real.logb 2 (m / δ)) ^ 2

/-- **Kellerer et al. [2003] Complexity Transfer** (`main.tex:622–626`):
substituting `m ≤ log₂(n / ε²)` and `ε' = ε / (2 + ε)` into `kellererCostExpr` yields a uniform
constant-factor bound in terms of `ε` for all `n ≥ 2` and `ε ∈ (0, 1)`. -/
theorem kellerer_transfer_le {n : ℕ} (hn : 2 ≤ n) {ε m : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : m ≤ Real.logb 2 ((n : ℝ) / ε ^ 2)) :
    kellererCostExpr m (epsPrime ε) ≤
      100 * min (Real.logb 2 ((n : ℝ) / ε ^ 2) / ε)
        (Real.logb 2 ((n : ℝ) / ε ^ 2) + (1 / ε ^ 2) * Real.logb 2 (1 / ε)) := by
  set L := Real.logb 2 ((n : ℝ) / ε ^ 2)
  have hL_gt1 : 1 < L := one_lt_logb_two_div_sq hn hε0 hε1
  have hε'_pos : 0 < epsPrime ε := epsPrime_pos hε0
  have hinv_le : 1 / epsPrime ε ≤ 3 / ε := one_div_epsPrime_le hε0 hε1.le
  have hbranch1 : m / epsPrime ε ≤ 3 * (L / ε) := by
    have h1 : m / epsPrime ε = m * (1 / epsPrime ε) := by ring
    rw [h1]
    calc m * (1 / epsPrime ε) ≤ L * (3 / ε) :=
          mul_le_mul hm hinv_le (by positivity) (lt_trans zero_lt_one hL_gt1).le
      _ = 3 * (L / ε) := by ring
  have hbranch2 :
      m + (1 / epsPrime ε ^ 2) * Real.logb 2 (1 / epsPrime ε) ≤
        100 * (L + (1 / ε ^ 2) * Real.logb 2 (1 / ε)) := by
    have hinv_sq : 1 / epsPrime ε ^ 2 ≤ 9 / ε ^ 2 := by
      have h1 : 1 / epsPrime ε ^ 2 = (1 / epsPrime ε) ^ 2 := by ring
      have h2 : 9 / ε ^ 2 = (3 / ε) ^ 2 := by ring
      rw [h1, h2]
      exact pow_le_pow_left₀ (by positivity) hinv_le 2
    by_cases hε_half : ε ≤ 1 / 2
    · -- For ε ≤ 1/2, 1/ε ≥ 2 so log₂(1/ε) ≥ 1 and log₂(3/ε) ≤ 3 · log₂(1/ε).
      have h1_le_log : 1 ≤ Real.logb 2 (1 / ε) := by
        have h2le : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2le
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have hlog3 : Real.logb 2 3 < 2 := by
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
          (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      have hlog_inv : Real.logb 2 (1 / epsPrime ε) ≤ 3 * Real.logb 2 (1 / ε) := by
        have hpos : 0 < 1 / epsPrime ε := by positivity
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hinv_le
        have hsplit : Real.logb 2 (3 / ε) = Real.logb 2 3 + Real.logb 2 (1 / ε) := by
          rw [show (3 : ℝ) / ε = 3 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity)]
        linarith
      have hlog_nonneg : 0 ≤ Real.logb 2 (1 / epsPrime ε) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_div_epsPrime hε0]
        have : 0 < 2 / ε := by positivity
        linarith
      have hprod :
          (1 / epsPrime ε ^ 2) * Real.logb 2 (1 / epsPrime ε) ≤
            27 * ((1 / ε ^ 2) * Real.logb 2 (1 / ε)) := by
        calc (1 / epsPrime ε ^ 2) * Real.logb 2 (1 / epsPrime ε)
            ≤ (9 / ε ^ 2) * (3 * Real.logb 2 (1 / ε)) :=
              mul_le_mul hinv_sq hlog_inv hlog_nonneg (by positivity)
          _ = 27 * ((1 / ε ^ 2) * Real.logb 2 (1 / ε)) := by ring
      have hterm_nonneg : 0 ≤ (1 / ε ^ 2) * Real.logb 2 (1 / ε) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    · -- For 1/2 < ε < 1, 1/ε' ≤ 5 so (1/ε')² · log₂(1/ε') ≤ 25 · 3 = 75 ≤ 100 · L.
      push Not at hε_half
      have hinv5 : 1 / epsPrime ε ≤ 5 := by
        rw [one_div_epsPrime hε0]
        have : 2 / ε ≤ 4 := by rw [div_le_iff₀ hε0]; linarith
        linarith
      have hlog6 : Real.logb 2 (1 / epsPrime ε) ≤ 3 := by
        have hpos : 0 < 1 / epsPrime ε := by positivity
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos
          (hinv5.trans (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℕ)))
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
      have hlog_nonneg : 0 ≤ Real.logb 2 (1 / epsPrime ε) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_div_epsPrime hε0]
        have : 0 < 2 / ε := by positivity
        linarith
      have hlog1_nonneg : 0 ≤ Real.logb 2 (1 / ε) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_le_div hε0]; exact hε1.le
      have hsq25 : 1 / epsPrime ε ^ 2 ≤ 25 := by
        rw [show 1 / epsPrime ε ^ 2 = (1 / epsPrime ε) ^ 2 by ring]
        have hpos : 0 < 1 / epsPrime ε := by positivity
        nlinarith
      have hprod : (1 / epsPrime ε ^ 2) * Real.logb 2 (1 / epsPrime ε) ≤ 75 := by
        nlinarith
      have hterm_nonneg : 0 ≤ (1 / ε ^ 2) * Real.logb 2 (1 / ε) := by positivity
      linarith
  unfold kellererCostExpr
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100)]
  have h1 : m / epsPrime ε ≤ 100 * (L / ε) := by
    have : 0 ≤ L / ε := by positivity
    linarith
  exact min_le_min h1 hbranch2

/-- **Bringmann–Nakos [SODA 2021, Theorem 5.1] Complexity Transfer** (`main.tex:628–640`):
substituting `m ≤ log₂(n / ε²)` (`m ≥ 1`) and `ε' = ε / (2 + ε)` into `bringmannNakosCostExpr`
yields a uniform constant-factor bound in terms of `ε` for all `n ≥ 2` and `ε ∈ (0, 1)`. -/
theorem bringmannNakos_transfer_le {n : ℕ} (hn : 2 ≤ n) {ε m : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm1 : 1 ≤ m) (hm : m ≤ Real.logb 2 ((n : ℝ) / ε ^ 2)) :
    bringmannNakosCostExpr m (epsPrime ε) ≤
      150 * (Real.logb 2 ((n : ℝ) / ε ^ 2) +
        (1 / ε) ^ ((3 : ℝ) / 2) *
          (Real.logb 2 (Real.logb 2 ((n : ℝ) / ε ^ 2) / ε)) ^ 2) := by
  set L := Real.logb 2 ((n : ℝ) / ε ^ 2)
  have hL_gt1 : 1 < L := one_lt_logb_two_div_sq hn hε0 hε1
  have hinv_le : 1 / epsPrime ε ≤ 3 / ε := one_div_epsPrime_le hε0 hε1.le
  have hε'_pos : 0 < epsPrime ε := epsPrime_pos hε0
  have hε'_lt1 : epsPrime ε < 1 := epsPrime_lt_one hε0
  have hm_div_ge1 : 1 ≤ m / epsPrime ε := by
    rw [one_le_div hε'_pos]
    linarith
  have hm_div_le : m / epsPrime ε ≤ 3 * (L / ε) := by
    calc m / epsPrime ε = m * (1 / epsPrime ε) := by ring
      _ ≤ L * (3 / ε) := mul_le_mul hm hinv_le (by positivity) (lt_trans zero_lt_one hL_gt1).le
      _ = 3 * (L / ε) := by ring
  have hpow32 : (1 / epsPrime ε) ^ ((3 : ℝ) / 2) ≤ 6 * (1 / ε) ^ ((3 : ℝ) / 2) := by
    have h3le : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 := by
      have hsq : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 27 := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hpos : 0 < (3 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      nlinarith
    calc (1 / epsPrime ε) ^ ((3 : ℝ) / 2)
        ≤ (3 / ε) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hinv_le (by norm_num)
      _ = (3 : ℝ) ^ ((3 : ℝ) / 2) * (1 / ε) ^ ((3 : ℝ) / 2) := by
          rw [show (3 : ℝ) / ε = 3 * (1 / ε) by ring, Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ 6 * (1 / ε) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h3le (by positivity)
  have hlog_m_nonneg : 0 ≤ Real.logb 2 (m / epsPrime ε) :=
    Real.logb_nonneg (by norm_num) hm_div_ge1
  unfold bringmannNakosCostExpr
  by_cases hbig : 2 ≤ L / ε
  · -- When L / ε ≥ 2: log₂(L / ε) ≥ 1, so log₂(3 · L / ε) ≤ 3 · log₂(L / ε).
    have h1_le_log : 1 ≤ Real.logb 2 (L / ε) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hbig
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have hlog3 : Real.logb 2 3 < 2 := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hlog_le : Real.logb 2 (m / epsPrime ε) ≤ 3 * Real.logb 2 (L / ε) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm_div_le
      rw [Real.logb_mul (by norm_num) (by positivity)] at h1
      linarith
    have hlog_sq : (Real.logb 2 (m / epsPrime ε)) ^ 2 ≤ 9 * (Real.logb 2 (L / ε)) ^ 2 := by
      nlinarith
    have hprod :
        (1 / epsPrime ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (m / epsPrime ε)) ^ 2 ≤
          54 * ((1 / ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (L / ε)) ^ 2) := by
      calc (1 / epsPrime ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (m / epsPrime ε)) ^ 2
          ≤ (6 * (1 / ε) ^ ((3 : ℝ) / 2)) * (9 * (Real.logb 2 (L / ε)) ^ 2) :=
            mul_le_mul hpow32 hlog_sq (by positivity) (by positivity)
        _ = 54 * ((1 / ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (L / ε)) ^ 2) := by ring
    have hterm_nonneg : 0 ≤ (1 / ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (L / ε)) ^ 2 := by positivity
    linarith
  · -- When L / ε < 2: since L > 1, we have 1 / ε < 2, so 1 / ε' < 5 and m / ε' < 6 < 2^3.
    push Not at hbig
    have h1eps_lt2 : 1 / ε < 2 := by
      have : 1 / ε < L / ε := div_lt_div_of_pos_right hL_gt1 hε0
      linarith
    have hinv_lt5 : 1 / epsPrime ε < 5 := by
      rw [one_div_epsPrime hε0]
      have : 2 / ε = 2 * (1 / ε) := by ring
      linarith
    have hpow5 : (1 / epsPrime ε) ^ ((3 : ℝ) / 2) ≤ 12 := by
      have h1 : (1 / epsPrime ε) ^ ((3 : ℝ) / 2) ≤ (5 : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hinv_lt5.le (by norm_num)
      have hsq : ((5 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 125 := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ ((3 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      have hpos : 0 < (5 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      nlinarith
    have hlog_lt3 : Real.logb 2 (m / epsPrime ε) ≤ 3 := by
      have hle : m / epsPrime ε ≤ 2 ^ (3 : ℕ) := by linarith
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hlog_sq : (Real.logb 2 (m / epsPrime ε)) ^ 2 ≤ 9 := by nlinarith
    have hprod : (1 / epsPrime ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (m / epsPrime ε)) ^ 2 ≤ 108 := by
      nlinarith
    have hterm_nonneg : 0 ≤ (1 / ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (L / ε)) ^ 2 := by positivity
    linarith

/-! ### Section 5.2: Total Complexity, Dominance, and `c < 5` Exponent Bound (`main.tex:642–664`) -/

/-- Exact Meet-in-the-Middle total complexity term `(n^2.3 / ε^2.6) · log₂(n / ε²)`
(`main.tex:648`). -/
noncomputable def totalBoundExact (n : ℕ) (ε : ℝ) : ℝ :=
  ((n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) * Real.logb 2 ((n : ℝ) / ε ^ 2)

/-- Kellerer et al. total complexity term `(n² / ε³) · log₂(n / ε²)` (`main.tex:649`). -/
noncomputable def totalBoundKellerer (n : ℕ) (ε : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 / ε ^ 3) * Real.logb 2 ((n : ℝ) / ε ^ 2)

/-- Bringmann–Nakos total complexity term
`(n² / ε²) · (log₂(n / ε²) + ε^(-3/2) · log₂²(log₂(n / ε²) / ε))` (`main.tex:650`). -/
noncomputable def totalBoundBringmannNakos (n : ℕ) (ε : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 / ε ^ 2) *
    (Real.logb 2 ((n : ℝ) / ε ^ 2) +
      (1 / ε) ^ ((3 : ℝ) / 2) * (Real.logb 2 (Real.logb 2 ((n : ℝ) / ε ^ 2) / ε)) ^ 2)

/-- Combined best-of-three total complexity bound (`main.tex:646–652`). -/
noncomputable def totalBoundMin (n : ℕ) (ε : ℝ) : ℝ :=
  min (totalBoundExact n ε) (min (totalBoundKellerer n ε) (totalBoundBringmannNakos n ε))

/-- **Dominance over non-Partition overhead** (`main.tex:644`):
all three Partition-based total complexity bounds dominate the `(n² / ε²) · log₂(n / ε²)`
(and hence `(n² / ε²) · log₂ n`) overhead with constant `1`. -/
theorem totalBounds_dominate_overhead {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((n : ℝ) ^ 2 / ε ^ 2) * Real.logb 2 ((n : ℝ) / ε ^ 2) ≤ totalBoundMin n ε := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / ε ^ 2) :=
    lt_trans zero_lt_one (one_lt_logb_two_div_sq hn hε0 hε1)
  unfold totalBoundMin totalBoundExact totalBoundKellerer totalBoundBringmannNakos
  refine le_min ?_ (le_min ?_ ?_)
  · apply mul_le_mul_of_nonneg_right _ hlog_pos.le
    have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((23 : ℝ) / 10) := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hε26 : ε ^ ((26 : ℝ) / 10) ≤ ε ^ 2 := by
      rw [← Real.rpow_natCast ε 2]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by norm_num)
    exact div_le_div₀ (by positivity) hn23 (by positivity) hε26
  · apply mul_le_mul_of_nonneg_right _ hlog_pos.le
    have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε3
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 0 ≤ (1 / ε) ^ ((3 : ℝ) / 2) *
        (Real.logb 2 (Real.logb 2 ((n : ℝ) / ε ^ 2) / ε)) ^ 2 := by positivity
    linarith

/-- **Headline Exponent `c < 5` Bound** (`main.tex:114–115, 145–146, 663`):
for all `n ≥ 2` and `ε ∈ (0, 1)`, `totalBoundExact n ε ≤ 120 · (n + 1 / ε) ^ (495 / 100)`
with `495 / 100 = 4.95 < 5`. -/
theorem totalBoundExact_le_rpow_lt_five {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    totalBoundExact n ε ≤ 120 * ((n : ℝ) + 1 / ε) ^ ((495 : ℝ) / 100) := by
  set S : ℝ := (n : ℝ) + 1 / ε
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1eps : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
  have hS_gt3 : 3 < S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := by linarith
  have hn_le_S : (n : ℝ) ≤ S := by dsimp only [S]; linarith
  have hinv_le_S : 1 / ε ≤ S := by dsimp only [S]; linarith
  -- Bound n^2.3 / ε^2.6 = n^2.3 · (1/ε)^2.6 ≤ S^2.3 · S^2.6 = S^4.9.
  have hpow49 :
      (n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) ≤ S ^ ((49 : ℝ) / 10) := by
    have heq : (n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10) =
        (n : ℝ) ^ ((23 : ℝ) / 10) * (1 / ε) ^ ((26 : ℝ) / 10) := by
      rw [Real.div_rpow zero_le_one hε0.le, Real.one_rpow]
      ring
    rw [heq]
    calc (n : ℝ) ^ ((23 : ℝ) / 10) * (1 / ε) ^ ((26 : ℝ) / 10)
        ≤ S ^ ((23 : ℝ) / 10) * S ^ ((26 : ℝ) / 10) :=
          mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_S (by norm_num))
            (Real.rpow_le_rpow (by positivity) hinv_le_S (by norm_num))
            (by positivity) (by positivity)
      _ = S ^ ((49 : ℝ) / 10) := by
          rw [← Real.rpow_add hS_pos]
          norm_num
  -- Bound log₂(n / ε²) ≤ log₂(S^3) = 3 · log₂(S) ≤ 120 · S^(1/20).
  have hlog_le : Real.logb 2 ((n : ℝ) / ε ^ 2) ≤ 120 * S ^ ((1 : ℝ) / 20) := by
    have hdiv_le_S3 : (n : ℝ) / ε ^ 2 ≤ S ^ 3 := by
      have heq : (n : ℝ) / ε ^ 2 = (n : ℝ) * (1 / ε) ^ 2 := by ring
      rw [heq]
      calc (n : ℝ) * (1 / ε) ^ 2 ≤ S * S ^ 2 :=
            mul_le_mul hn_le_S (pow_le_pow_left₀ (by positivity) hinv_le_S 2)
              (by positivity) hS_pos.le
        _ = S ^ 3 := by ring
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv_le_S3
    rw [Real.logb_pow] at h1
    have h2 := logb_two_le_rpow (x := S) (δ := (1 : ℝ) / 20) (by linarith) (by norm_num)
    norm_num at h2
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) :=
    (lt_trans zero_lt_one (one_lt_logb_two_div_sq hn hε0 hε1)).le
  unfold totalBoundExact
  calc ((n : ℝ) ^ ((23 : ℝ) / 10) / ε ^ ((26 : ℝ) / 10)) * Real.logb 2 ((n : ℝ) / ε ^ 2)
      ≤ S ^ ((49 : ℝ) / 10) * (120 * S ^ ((1 : ℝ) / 20)) :=
        mul_le_mul hpow49 hlog_le hlog_nonneg (by positivity)
    _ = 120 * (S ^ ((49 : ℝ) / 10) * S ^ ((1 : ℝ) / 20)) := by ring
    _ = 120 * S ^ ((495 : ℝ) / 100) := by
        rw [← Real.rpow_add hS_pos]
        norm_num

/-- **Unconditional `O((n + 1 / ε)^c)` with `c < 5` for `ssrExact`**
(`main.tex:114–115, 145–146, 663`):
there exist `c < 5` (explicitly `c = 4.95`) and `K > 0` (explicitly `K = 1680`) such that for
every sorted positive input `as` (`|as| ≥ 2`) and every `ε ∈ (0, 1)`, the total operation count
of `ssrExact` is at most `K · (n + 1 / ε)^c`. -/
theorem ssrExact_complexity_exponent_lt_five :
    ∃ c : ℝ, c < 5 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (as : List ℕ) (ε : ℝ) (probeOracle : {ι : Type} → ProbeQuery ι → ι),
        as.Pairwise (· < ·) → 2 ≤ as.length → (∀ a ∈ as.toFinset, 0 < a) →
        0 < ε → ε < 1 →
        (ssrTotalCost as ε meetInTheMiddleCost probeOracle : ℝ) ≤
          K * ((as.length : ℝ) + 1 / ε) ^ c := by
  refine ⟨(495 : ℝ) / 100, by norm_num, 1680, by norm_num, ?_⟩
  intro as ε probeOracle hsorted hcard hpos hε0 hε1
  have h1 := ssrExact_totalCost_le hsorted hcard hpos hε0 hε1 probeOracle
  have h2 := totalBoundExact_le_rpow_lt_five hcard hε0 hε1
  unfold totalBoundExact at h2
  linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint non-vacuity witness demonstrating that all standing hypotheses of the main SSR
approximation and complexity theorems (`ssrExact_correct`, `ssrApprox_correct`,
`ssrExact_totalCost_le`, `totalBounds_dominate_overhead`, `kellerer_transfer_le`,
`bringmannNakos_transfer_le`) are jointly satisfied on a concrete non-degenerate instance
`A = {4, 5, 6, 18, 21}`, `ε = 1 / 5`. -/
theorem witness_intended_domain_ssr :
    let as : List ℕ := [4, 5, 6, 18, 21]
    let ε : ℝ := 1 / 5
    as.Pairwise (· < ·) ∧ 2 ≤ as.length ∧ (∀ a ∈ as.toFinset, 0 < a) ∧
    0 < ε ∧ ε < 1 ∧
    (∃ P₁ P₂, ssrExact as ε = some (P₁, P₂) ∧ IsValidSSRPair as.toFinset P₁ P₂ ∧
      ∀ S₁ S₂, IsValidSSRPair as.toFinset S₁ S₂ →
        subsetSumRatio P₁ P₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂) ∧
    (∃ Q₁ Q₂, ssrApprox as ε = some (Q₁, Q₂) ∧ IsValidSSRPair as.toFinset Q₁ Q₂ ∧
      ∀ S₁ S₂, IsValidSSRPair as.toFinset S₁ S₂ →
        subsetSumRatio Q₁ Q₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂) := by
  intro as ε
  have hsorted : as.Pairwise (· < ·) := by decide
  have hcard : 2 ≤ as.length := by decide
  have hpos : ∀ a ∈ as.toFinset, 0 < a := by decide
  have hε0 : (0 : ℝ) < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  exact ⟨hsorted, hcard, hpos, hε0, hε1,
    ssrExact_correct hsorted hcard hpos hε0 hε1,
    ssrApprox_correct hsorted hcard hpos hε0 hε1⟩

end Papers.arxiv_2201_04165
