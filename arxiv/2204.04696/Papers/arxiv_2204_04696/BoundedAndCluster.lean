module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal, Sukila Khatun, "Rough
   convergence of sequences in a S-metric space", arXiv:2204.04696v2,
   https://arxiv.org/abs/2204.04696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SMetricSpace.Topology
public import Papers.arxiv_2204_04696.Defs

/-!
# Boundedness, Stability, and Cluster Points in Rough Convergence

This module continues the formalization of Section 3 of Rahul Mondal and Sukila Khatun,
*Rough convergence of sequences in a $S$-metric space* (`arXiv:2204.04696v2`,
`main.tex`, lines 180–236), covering:

1. **Boundedness and rough convergence**: every $r$-convergent sequence in an $S$-metric space is
   $S$-bounded, and conversely every $S$-bounded sequence $r$-converges to each of its terms for
   some degree of roughness `r > 0`.
2. **Stability under eventual bounded perturbation**: if `S (aseq i) (aseq i) (bseq i) ≤ r / 2`
   eventually and `aseq` converges to `ξ`, then `bseq` $r$-converges to `ξ`.
3. **Convergence inside the $r$-limit set**: any sequence in `roughLimitSet S r xseq` converging
   to `ξ` satisfies `RoughConvergesTo S r xseq ξ` (and hence `RoughConvergesTo S (2 * r) xseq ξ`),
   together with a counterexample witnessing the cutoff discrepancy in the paper's proof.
4. **Cluster points**: topological (`MapClusterPt`) and subsequential characterizations of
   `Papers.«arxiv-2204.04696».IsClusterPoint`, inclusion of `roughLimitSet S r xseq` in closed
   $S$-balls centered at cluster points, and an oscillating real-line witness.

## Main declarations

- `Papers.«arxiv-2204.04696».isBoundedSeq_of_isRoughConvergent`
- `Papers.«arxiv-2204.04696».exists_roughConvergesTo_of_isBoundedSeq`
- `Papers.«arxiv-2204.04696».exists_isRoughConvergent_of_isBoundedSeq`
- `Papers.«arxiv-2204.04696».roughConvergesTo_of_eventually_le_half`
- `Papers.«arxiv-2204.04696».perturbation_stability_witness`
- `Papers.«arxiv-2204.04696».roughConvergesTo_of_mem_roughLimitSet_convergesTo`
- `Papers.«arxiv-2204.04696».roughConvergesTo_two_mul_of_mem_roughLimitSet_convergesTo`
- `Papers.«arxiv-2204.04696».proof_threshold_counterexample`
- `Papers.«arxiv-2204.04696».isClusterPoint_iff_mapClusterPt`
- `Papers.«arxiv-2204.04696».isClusterPoint_iff_exists_subseq`
- `Papers.«arxiv-2204.04696».roughLimitSet_subset_sClosedBall_of_isClusterPoint`
- `Papers.«arxiv-2204.04696».neg_one_pow_realS_witness`

## Source correspondence

- `main.tex`, Section 3 (lines 180–236):
  - Bounded sequence definition (line 180) and Theorem 3.4 (lines 183–191):
    `Papers.«arxiv-2204.04696».isBoundedSeq_of_isRoughConvergent`.
  - Theorem 3.5 (lines 197–202):
    `Papers.«arxiv-2204.04696».exists_roughConvergesTo_of_isBoundedSeq`,
    `Papers.«arxiv-2204.04696».exists_isRoughConvergent_of_isBoundedSeq`.
  - Theorem 3.6 (lines 205–211):
    `Papers.«arxiv-2204.04696».roughConvergesTo_of_eventually_le_half`,
    `Papers.«arxiv-2204.04696».perturbation_stability_witness`.
  - Theorem 3.7 (lines 217–223):
    `Papers.«arxiv-2204.04696».roughConvergesTo_of_mem_roughLimitSet_convergesTo`,
    `Papers.«arxiv-2204.04696».roughConvergesTo_two_mul_of_mem_roughLimitSet_convergesTo`, and
    `Papers.«arxiv-2204.04696».proof_threshold_counterexample`.
  - Cluster point definition and Theorem 3.8 (lines 227, 230–236):
    `Papers.«arxiv-2204.04696».isClusterPoint_iff_mapClusterPt`,
    `Papers.«arxiv-2204.04696».isClusterPoint_iff_exists_subseq`,
    `Papers.«arxiv-2204.04696».roughLimitSet_subset_sClosedBall_of_isClusterPoint`, and
    `Papers.«arxiv-2204.04696».neg_one_pow_realS_witness`.

## Source notes

- In `main.tex` (Theorem 3.7, lines 221–222), after choosing `k₁`
  so that `S (ξ_n, ξ_n, ξ) < ε / 3` for `n ≥ k₁` and `k₂` so that `S (x_n, x_n, x) < r + ε / 3`
  for `n ≥ k₂`, the proof sets `k = max k₁ k₂`, picks `m > k`, and writes
  `S (x_n, x_n, ξ_m) < r + ε / 3` for all `n ≥ k`. That uniform cutoff does not follow from
  `k₂` (which depends on `x` rather than `ξ_m`);
  `Papers.«arxiv-2204.04696».proof_threshold_counterexample` constructs an explicit counterexample
  to that intermediate claim on `(ℝ, realS)` with `x_n = 1 / (n + 1)`, `ξ_n = -1 / 2`, `r = 1`,
  `x = 0`, `ξ = -1 / 2`, and `ε = 1 / 2`, where `k₁ = 0` and `k₂ = 1` are valid cutoffs yet
  `realS (x_1) (x_1) (ξ_2) = 2 ≮ 1 + (1 / 2) / 3`. The theorem conclusion itself holds—and even
  sharpens to `r`-convergence
  (`Papers.«arxiv-2204.04696».roughConvergesTo_of_mem_roughLimitSet_convergesTo`, from which
  `2r`-convergence follows in
  `Papers.«arxiv-2204.04696».roughConvergesTo_two_mul_of_mem_roughLimitSet_convergesTo`)—by fixing
  `m ≥ k₁` first and choosing the tail cutoff specifically for `ξ_m ∈ roughLimitSet S r xseq`,
  without assuming any prior `r`-limit `x`.
- In addition, `Papers.«arxiv-2204.04696».exists_roughConvergesTo_of_isBoundedSeq` and
  `Papers.«arxiv-2204.04696».exists_isRoughConvergent_of_isBoundedSeq` hold without
  `SMetric.IsSMetric S`, `Papers.«arxiv-2204.04696».roughConvergesTo_of_eventually_le_half` does
  not require `0 < r`, and
  `Papers.«arxiv-2204.04696».roughLimitSet_subset_sClosedBall_of_isClusterPoint` does not require
  `IsRoughConvergent S r xseq`.
-/

public section

namespace Papers.arxiv_2204_04696

open Filter PaperLib
open scoped Topology

/-! ### Boundedness and Rough Convergence -/

section Boundedness

variable {X : Type*}

/-- Every $r$-convergent sequence in an $S$-metric space is $S$-bounded. -/
theorem isBoundedSeq_of_isRoughConvergent {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {r : ℝ} {xseq : ℕ → X} (hrc : IsRoughConvergent S r xseq) :
    SMetric.IsBoundedSeq S xseq := by
  rcases isRoughConvergent_iff.mp hrc with ⟨x, hx⟩
  have hr : 0 ≤ r := hx.nonneg hS
  rcases roughConvergesTo_iff.mp hx 1 zero_lt_one with ⟨k, hk⟩
  let M : ℝ := (r + 1) + ∑ i ∈ Finset.range k, S (xseq i) (xseq i) x
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, S (xseq i) (xseq i) x :=
    Finset.sum_nonneg fun i _ ↦ hS.nonneg _ _ _
  have hM_pos : 0 < M := by linarith
  have hM_ge (n : ℕ) : S (xseq n) (xseq n) x ≤ M := by
    by_cases hn : n < k
    · have hle := Finset.single_le_sum (fun i _ ↦ hS.nonneg (xseq i) (xseq i) x)
        (Finset.mem_range.mpr hn)
      linarith
    · linarith [hk n (Nat.le_of_not_lt hn)]
  refine SMetric.isBoundedSeq_iff.mpr ⟨3 * M + 1, by linarith [hM_pos], fun m n ↦ ?_⟩
  linarith [hS.pair_triangle_le' (xseq m) x (xseq n), hS.symm_self x (xseq n), hM_ge m, hM_ge n]

/-- Any sequence `xseq` that is $S$-bounded with respect to an arbitrary ternary function
`S : X → X → X → ℝ` admits some `r > 0` such that `xseq` $r$-converges to `xseq p` for every
`p : ℕ`. -/
theorem exists_roughConvergesTo_of_isBoundedSeq {S : X → X → X → ℝ} {xseq : ℕ → X}
    (hbdd : SMetric.IsBoundedSeq S xseq) :
    ∃ r > 0, ∀ p : ℕ, RoughConvergesTo S r xseq (xseq p) := by
  rcases SMetric.isBoundedSeq_iff.mp hbdd with ⟨B, hBpos, hB⟩
  exact ⟨B, hBpos, fun p ↦ roughConvergesTo_iff.mpr fun ε hε ↦
    ⟨0, fun n _ ↦ (hB n p).trans (lt_add_of_pos_right B hε)⟩⟩

/-- Any sequence `xseq` that is $S$-bounded with respect to an arbitrary ternary function
`S : X → X → X → ℝ` is $r$-convergent for some `r > 0`. -/
theorem exists_isRoughConvergent_of_isBoundedSeq {S : X → X → X → ℝ} {xseq : ℕ → X}
    (hbdd : SMetric.IsBoundedSeq S xseq) :
    ∃ r > 0, IsRoughConvergent S r xseq := by
  rcases exists_roughConvergesTo_of_isBoundedSeq hbdd with ⟨r, hr, hp⟩
  exact ⟨r, hr, isRoughConvergent_iff.mpr ⟨xseq 0, hp 0⟩⟩

end Boundedness

/-! ### Stability and Convergence Inside the Rough Limit Set -/

section StabilityAndLimitSet

variable {X : Type*}

/-- If `S (aseq i) (aseq i) (bseq i) ≤ r / 2` for all `i ≥ k₁` in an $S$-metric space and `aseq`
converges to `ξ`, then `bseq` $r$-converges to `ξ`. -/
theorem roughConvergesTo_of_eventually_le_half {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {r : ℝ} {aseq bseq : ℕ → X} {ξ : X} (k₁ : ℕ)
    (hdist : ∀ i ≥ k₁, S (aseq i) (aseq i) (bseq i) ≤ r / 2)
    (ha : SMetric.ConvergesTo S aseq ξ) :
    RoughConvergesTo S r bseq ξ := by
  refine roughConvergesTo_iff.mpr fun ε hε ↦ ?_
  rcases SMetric.convergesTo_iff.mp ha ε hε with ⟨k₂, hk₂⟩
  refine ⟨max k₁ k₂, fun n hn ↦ ?_⟩
  have hba : S (bseq n) (bseq n) (aseq n) ≤ r / 2 := by
    rw [hS.symm_self (bseq n) (aseq n)]
    exact hdist n ((le_max_left _ _).trans hn)
  have haξ : S (aseq n) (aseq n) ξ < ε := hk₂ n ((le_max_right _ _).trans hn)
  linarith [hS.pair_triangle_le (bseq n) (aseq n) ξ]

/-- Non-degenerate perturbation stability witness on `(ℝ, realS)`: the sequence `n ↦ 1 / (n + 1)`
converges to `0`, the oscillating sequence `n ↦ (-1 : ℝ) ^ n` does not converge to any point of
`ℝ`, `realS (aseq i) (aseq i) (bseq i) ≤ 6 / 2` for all `i ≥ 1`, and `bseq` $6$-converges to
`0`. -/
theorem perturbation_stability_witness :
    let aseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let bseq : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    SMetric.IsSMetric realS ∧ SMetric.ConvergesTo realS aseq 0 ∧
      ¬ (∃ x : ℝ, SMetric.ConvergesTo realS bseq x) ∧
      (∀ i ≥ 1, realS (aseq i) (aseq i) (bseq i) ≤ (6 : ℝ) / 2) ∧
      RoughConvergesTo realS 6 bseq 0 := by
  intro aseq bseq
  have ha : SMetric.ConvergesTo realS aseq 0 := by
    refine SMetric.convergesTo_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 2)
    refine ⟨k, fun n hn ↦ ?_⟩
    rw [realS_self_eq, sub_zero]
    have ha_nonneg : (0 : ℝ) ≤ aseq n := by
      dsimp only [aseq]
      positivity
    rw [abs_of_nonneg ha_nonneg]
    have ha_lt : aseq n < ε / 2 := by
      dsimp only [aseq]
      have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hkn) hk
    linarith
  have hdist : ∀ i ≥ 1, realS (aseq i) (aseq i) (bseq i) ≤ (6 : ℝ) / 2 := by
    intro i hi
    rw [realS_self_eq]
    have ha_nonneg : (0 : ℝ) ≤ aseq i := by
      dsimp only [aseq]
      positivity
    have ha_le : aseq i ≤ 1 / 2 := by
      dsimp only [aseq]
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb_abs : |bseq i| = 1 := by
      dsimp only [bseq]
      simp
    have htri : |aseq i - bseq i| ≤ |aseq i| + |bseq i| := abs_sub _ _
    rw [abs_of_nonneg ha_nonneg] at htri
    linarith
  refine ⟨isSMetric_realS, ha, ?_, hdist,
    roughConvergesTo_of_eventually_le_half isSMetric_realS 1 hdist ha⟩
  rintro ⟨x, hx⟩
  rcases SMetric.convergesTo_iff.mp hx 1 zero_lt_one with ⟨k, hk⟩
  have heven := hk (2 * k) (by omega)
  have hodd := hk (2 * k + 1) (by omega)
  rw [realS_self_eq] at heven hodd
  have hb_even : bseq (2 * k) = 1 := by
    dsimp only [bseq]
    rw [pow_mul, neg_one_sq, one_pow]
  have hb_odd : bseq (2 * k + 1) = -1 := by
    dsimp only [bseq]
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hb_even] at heven
  rw [hb_odd] at hodd
  have h2 : |(1 : ℝ) - (-1)| ≤ |1 - x| + |x - (-1)| := abs_sub_le 1 x (-1)
  have hcomm : |x - (-1 : ℝ)| = |-1 - x| := abs_sub_comm x (-1)
  have hnorm : |(1 : ℝ) - (-1)| = 2 := by norm_num
  linarith

/-- In an $S$-metric space, if every term of a sequence `ξseq` lies in `roughLimitSet S r xseq`
and `ξseq` converges to `ξ`, then `xseq` $r$-converges to `ξ`. -/
theorem roughConvergesTo_of_mem_roughLimitSet_convergesTo {S : X → X → X → ℝ}
    (hS : SMetric.IsSMetric S) {r : ℝ} {xseq ξseq : ℕ → X} {ξ : X}
    (hmem : ∀ n, ξseq n ∈ roughLimitSet S r xseq)
    (hconv : SMetric.ConvergesTo S ξseq ξ) :
    RoughConvergesTo S r xseq ξ := by
  refine roughConvergesTo_iff.mpr fun ε hε ↦ ?_
  rcases SMetric.convergesTo_iff.mp hconv (ε / 3) (by positivity) with ⟨k₁, hk₁⟩
  have hlim : RoughConvergesTo S r xseq (ξseq k₁) := mem_roughLimitSet_iff.mp (hmem k₁)
  rcases roughConvergesTo_iff.mp hlim (ε / 3) (by positivity) with ⟨k₂, hk₂⟩
  refine ⟨k₂, fun n hn ↦ ?_⟩
  have h1 : S (ξseq k₁) (ξseq k₁) ξ < ε / 3 := hk₁ k₁ le_rfl
  have h2 : S (xseq n) (xseq n) (ξseq k₁) < r + ε / 3 := hk₂ n hn
  linarith [hS.pair_triangle_le' (xseq n) (ξseq k₁) ξ]

/-- In an $S$-metric space, if every term of a sequence `ξseq` lies in `roughLimitSet S r xseq`
and `ξseq` converges to `ξ`, then `xseq` `(2 * r)`-converges to `ξ`. -/
theorem roughConvergesTo_two_mul_of_mem_roughLimitSet_convergesTo {S : X → X → X → ℝ}
    (hS : SMetric.IsSMetric S) {r : ℝ} {xseq ξseq : ℕ → X} {ξ : X}
    (hmem : ∀ n, ξseq n ∈ roughLimitSet S r xseq)
    (hconv : SMetric.ConvergesTo S ξseq ξ) :
    RoughConvergesTo S (2 * r) xseq ξ := by
  have hr_conv := roughConvergesTo_of_mem_roughLimitSet_convergesTo hS hmem hconv
  have hr : 0 ≤ r := hr_conv.nonneg hS
  exact hr_conv.mono (by linarith)

/-- Concrete counterexample on `(ℝ, realS)` demonstrating that choosing `k = max k₁ k₂`
without a `ξ_m`-dependent cutoff fails for `n = 1 ≥ k` and `m = 2 > k`, even though `xseq`
$1$-converges to `0` and `ξseq` lies in `roughLimitSet realS 1 xseq` and converges to `-1 / 2`. -/
theorem proof_threshold_counterexample :
    let xseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let ξseq : ℕ → ℝ := fun _ ↦ (-1 / 2 : ℝ)
    SMetric.IsSMetric realS ∧ RoughConvergesTo realS 1 xseq 0 ∧
      (∀ n, ξseq n ∈ roughLimitSet realS 1 xseq) ∧
      SMetric.ConvergesTo realS ξseq (-1 / 2) ∧
      (∀ n ≥ 0, realS (ξseq n) (ξseq n) (-1 / 2) < (1 / 2) / 3) ∧
      (∀ n ≥ 1, realS (xseq n) (xseq n) 0 < 1 + (1 / 2) / 3) ∧
      ¬ realS (xseq 1) (xseq 1) (ξseq 2) < 1 + (1 / 2) / 3 := by
  intro xseq ξseq
  refine ⟨isSMetric_realS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine roughConvergesTo_iff.mpr fun ε hε ↦ ⟨1, fun n hn ↦ ?_⟩
    rw [realS_self_eq, sub_zero]
    have hx_nonneg : (0 : ℝ) ≤ xseq n := by
      dsimp only [xseq]
      positivity
    rw [abs_of_nonneg hx_nonneg]
    have hge2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hle : xseq n ≤ 1 / 2 := by
      dsimp only [xseq]
      exact one_div_le_one_div_of_le (by norm_num) hge2
    linarith
  · intro _
    refine mem_roughLimitSet_iff.mpr (roughConvergesTo_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 2)
    refine ⟨k, fun m hm ↦ ?_⟩
    rw [realS_self_eq]
    have hx_nonneg : (0 : ℝ) ≤ xseq m := by
      dsimp only [xseq]
      positivity
    have hnonneg : (0 : ℝ) ≤ xseq m - (-1 / 2 : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    have hdiv : xseq m < ε / 2 := by
      dsimp only [xseq]
      have hkm : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        have hm' : (k : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hkm) hk
    linarith
  · exact isSMetric_realS.convergesTo_const (-1 / 2)
  · intro n _
    rw [realS_self_eq]
    dsimp only [ξseq]
    norm_num
  · intro n hn
    rw [realS_self_eq, sub_zero]
    have hx_nonneg : (0 : ℝ) ≤ xseq n := by
      dsimp only [xseq]
      positivity
    rw [abs_of_nonneg hx_nonneg]
    have hge2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hle : xseq n ≤ 1 / 2 := by
      dsimp only [xseq]
      exact one_div_le_one_div_of_le (by norm_num) hge2
    linarith
  · rw [realS_self_eq]
    dsimp only [xseq, ξseq]
    norm_num

end StabilityAndLimitSet

/-! ### Cluster Points and Closed-Ball Containment -/

section ClusterPoints

variable {X : Type*}

/-- In an $S$-metric space, `IsClusterPoint S xseq ξ` coincides with topological
cluster-point membership `MapClusterPt ξ atTop xseq` in `SMetric.inducedTopology S`. -/
theorem isClusterPoint_iff_mapClusterPt {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {xseq : ℕ → X} {ξ : X} :
    IsClusterPoint S xseq ξ ↔
      @MapClusterPt X (SMetric.inducedTopology S) ℕ ξ atTop xseq := by
  let inst : TopologicalSpace X := SMetric.inducedTopology S
  rw [isClusterPoint_iff, mapClusterPt_iff_frequently]
  constructor
  · intro hc U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hξV⟩
    rcases SMetric.isOpen_inducedTopology_iff.mp hVopen ξ hξV with ⟨r, hr, hball⟩
    rw [frequently_atTop]
    intro p
    rcases hc r hr p with ⟨k, hpk, hk⟩
    exact ⟨k, hpk.le, hVU (hball (hS.mem_sBall_iff_left.mpr hk))⟩
  · intro hm ε hε p
    have hball_nhds : SMetric.sBall S ξ ε ∈ 𝓝 ξ :=
      (hS.isOpen_sBall ξ ε).mem_nhds (hS.mem_sBall_self ξ hε)
    rcases frequently_atTop.mp (hm (SMetric.sBall S ξ ε) hball_nhds) (p + 1) with ⟨k, hpk, hk⟩
    exact ⟨k, Nat.lt_of_succ_le hpk, hS.mem_sBall_iff_left.mp hk⟩

/-- In an $S$-metric space, `ξ` is a cluster point of `xseq` if and only if some strictly monotone
subsequence of `xseq` converges to `ξ`. -/
theorem isClusterPoint_iff_exists_subseq {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {xseq : ℕ → X} {ξ : X} :
    IsClusterPoint S xseq ξ ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ SMetric.ConvergesTo S (xseq ∘ φ) ξ := by
  let inst : TopologicalSpace X := SMetric.inducedTopology S
  have hfc : FirstCountableTopology X := hS.firstCountableTopology_inducedTopology
  rw [isClusterPoint_iff_mapClusterPt hS]
  constructor
  · intro hm
    rcases MapClusterPt.tendsto_subseq hm with ⟨φ, hφ, hconv⟩
    exact ⟨φ, hφ, hS.convergesTo_iff_tendsto.mpr hconv⟩
  · rintro ⟨φ, hφ, hconv⟩
    exact ((hS.convergesTo_iff_tendsto.mp hconv).mapClusterPt).of_comp hφ.tendsto_atTop

/-- In an $S$-metric space, for any sequence `xseq`, any `r : ℝ`, and any cluster point `c` of
`xseq`, the $r$-limit set `roughLimitSet S r xseq` is contained in `SMetric.sClosedBall S c r`. -/
theorem roughLimitSet_subset_sClosedBall_of_isClusterPoint {S : X → X → X → ℝ}
    (hS : SMetric.IsSMetric S) (r : ℝ) {xseq : ℕ → X} {c : X}
    (hc : IsClusterPoint S xseq c) :
    roughLimitSet S r xseq ⊆ SMetric.sClosedBall S c r := by
  intro x hx
  have hxrc : RoughConvergesTo S r xseq x := mem_roughLimitSet_iff.mp hx
  refine SMetric.mem_sClosedBall_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rcases roughConvergesTo_iff.mp hxrc (ε / 3) (by positivity) with ⟨k, hk⟩
  rcases isClusterPoint_iff.mp hc (ε / 3) (by positivity) k with ⟨m, hkm, hmc⟩
  have hmx : S (xseq m) (xseq m) x < r + ε / 3 := hk m hkm.le
  have htri : S c c x ≤ 2 * S (xseq m) (xseq m) c + S (xseq m) (xseq m) x := by
    have h := hS.pair_triangle_le c (xseq m) x
    rwa [hS.symm_self c (xseq m)] at h
  linarith

/-- Non-degenerate oscillating witness on `(ℝ, realS)`: the sequence
`n ↦ (-1 : ℝ) ^ n` is $S$-bounded, $2$-convergent to `0`, has `1` and `-1` as distinct cluster
points, and satisfies `roughLimitSet realS 2 (fun n ↦ (-1 : ℝ) ^ n) ⊆`
`SMetric.sClosedBall realS 1 2 ∩ SMetric.sClosedBall realS (-1) 2`. -/
theorem neg_one_pow_realS_witness :
    SMetric.IsBoundedSeq realS (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∧
      RoughConvergesTo realS 2 (fun n : ℕ ↦ (-1 : ℝ) ^ n) 0 ∧
      IsClusterPoint realS (fun n : ℕ ↦ (-1 : ℝ) ^ n) 1 ∧
      IsClusterPoint realS (fun n : ℕ ↦ (-1 : ℝ) ^ n) (-1) ∧
      (1 : ℝ) ≠ -1 ∧
      roughLimitSet realS 2 (fun n : ℕ ↦ (-1 : ℝ) ^ n) ⊆
        SMetric.sClosedBall realS 1 2 ∩ SMetric.sClosedBall realS (-1) 2 := by
  have hc1 : IsClusterPoint realS (fun n : ℕ ↦ (-1 : ℝ) ^ n) 1 := by
    refine isClusterPoint_iff.mpr fun ε hε p ↦ ⟨2 * (p + 1), by omega, ?_⟩
    rw [realS_self_eq, pow_mul, neg_one_sq, one_pow, sub_self, abs_zero, mul_zero]
    exact hε
  have hcneg1 : IsClusterPoint realS (fun n : ℕ ↦ (-1 : ℝ) ^ n) (-1) := by
    refine isClusterPoint_iff.mpr fun ε hε p ↦ ⟨2 * p + 1, by omega, ?_⟩
    rw [realS_self_eq, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, sub_self, abs_zero,
      mul_zero]
    exact hε
  refine ⟨?_, ?_, hc1, hcneg1, by norm_num, ?_⟩
  · refine SMetric.isBoundedSeq_iff.mpr ⟨5, by norm_num, fun m n ↦ ?_⟩
    rw [realS_self_eq]
    have hm : |(-1 : ℝ) ^ m| = 1 := by simp
    have hn : |(-1 : ℝ) ^ n| = 1 := by simp
    have hsub : |(-1 : ℝ) ^ m - (-1 : ℝ) ^ n| ≤ |(-1 : ℝ) ^ m| + |(-1 : ℝ) ^ n| := abs_sub _ _
    linarith
  · refine roughConvergesTo_iff.mpr fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩
    rw [realS_self_eq, sub_zero, abs_pow, abs_neg, abs_one, one_pow]
    linarith
  · exact Set.subset_inter
      (roughLimitSet_subset_sClosedBall_of_isClusterPoint isSMetric_realS 2 hc1)
      (roughLimitSet_subset_sClosedBall_of_isClusterPoint isSMetric_realS 2 hcneg1)

end ClusterPoints

end Papers.arxiv_2204_04696
