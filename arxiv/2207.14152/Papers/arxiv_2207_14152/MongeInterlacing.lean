module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.Basic
public import Papers.arxiv_2207_14152.MongeVariance
public import Papers.arxiv_2207_14152.SmallN

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right-Fixed Partitions, Strict Interlacing, and Lemmas 4.4–4.5

This module develops right-fixed endpoint partitions (the odd-$n$ counterpart with fixed site
$3/4$), proves strict interlacing and strict discrete convexity for right-fixed partitions,
derives discrete two-segment allocation convexity and $(N, k)$-submodularity, and establishes the
symmetric codebook $[0, 3/4]$ distortion bridge proving Lemma 4.4 and
Lemma 4.5 of `arXiv:2207.14152v2`.

## Main declarations

- `rightFixedCost`, `IsRightFixedCuts`, `rightFixedPartitionCost`, `minRightFixedPartitionCost`,
  `IsOptimalRightFixedPartition`, `strictMono_and_last_lt_of_isOptimalRightFixed`: odd-$n$
  right-fixed endpoint partitions on $[a, b] \subseteq [0, 3/4]$.
- `strict_interlacing_optimalRightFixed`, `minRightFixedPartitionCost_strictConvex`: strict cut
  and centroid interlacing and strict discrete convexity in $k$ for right-fixed partitions.
- `evenSplitPartitionCost`, `oddSplitPartitionCost`,
  `evenSplitPartitionCost_strictConvex_submodular`,
  `oddSplitPartitionCost_strictConvex_submodular`: concrete $[0, 1/2] \cup [1/2, 3/4]$ allocation
  convexity and submodularity.
- `lemma24_interlacing`, `lemma25_interlacing`: formal proofs of Lemma 4.4
  and Lemma 4.5 for optimal symmetric $n$-means.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Lemma 4.4 (lines 848–850): `strict_interlacing_optimalPartition`, `lemma24_interlacing`.
  - Lemma 4.5 (lines 864–866): `strict_interlacing_optimalRightFixed`, `lemma25_interlacing`.

## Formalization Notes

- As established in Section 3 (Remark 3.1 / Proposition 3.7), global optimal $n$-means for
  $p = 1/2$ need not be symmetric about $3/4$; Lemmas 4.4 and 4.5 hold unconditionally for optimal
  symmetric $n$-means via strict Monge interlacing on $[0, 3/4]$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Odd-$n$ Right-Fixed Endpoint Partitions -/

/-- Distortion cost of assigning $[u, b]$ to the fixed right endpoint $b$. -/
@[expose] noncomputable def rightFixedCost (b u : ℝ) : ℝ :=
  if u < b then ∫ x in u..b, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x else 0

/-- Definitional equation for `rightFixedCost`. -/
theorem rightFixedCost_def (b u : ℝ) :
    rightFixedCost b u =
      if u < b then ∫ x in u..b, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x else 0 :=
  rfl

/-- For $u \le b$, `rightFixedCost b u` equals $\int_u^b (x - b)^2 f(x)\,dx$. -/
theorem rightFixedCost_eq_integral {b u : ℝ} (hub : u ≤ b) :
    rightFixedCost b u = ∫ x in u..b, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x := by
  rw [rightFixedCost_def]
  rcases eq_or_lt_of_le hub with rfl | hlt
  · simp [intervalIntegral.integral_same]
  · simp only [hlt, ↓reduceIte]

private lemma rightFixedCost_nonneg (b u : ℝ) : 0 ≤ rightFixedCost b u := by
  rw [rightFixedCost_def]
  split_ifs with h
  · exact intervalIntegral.integral_nonneg h.le fun x _ ↦
      mul_nonneg (sq_nonneg _) (halfDensity_nonneg_le_one x).1
  · exact le_rfl

/-- Admissible monotone cuts $a = y_0 \le y_1 \le \cdots \le y_k \le b$ with fixed site $b$. -/
@[expose] def IsRightFixedCuts (a b : ℝ) (k : ℕ) (y : Fin (k + 1) → ℝ) : Prop :=
  y 0 = a ∧ y (Fin.last k) ≤ b ∧ Monotone y

/-- Total cost of $k$ free cells on $[a, y_k]$ plus the fixed right cell $[y_k, b]$. -/
@[expose] noncomputable def rightFixedPartitionCost (b : ℝ) (k : ℕ) (y : Fin (k + 1) → ℝ) : ℝ :=
  partitionCost k y + rightFixedCost b (y (Fin.last k))

/-- Definitional equation for `rightFixedPartitionCost`. -/
theorem rightFixedPartitionCost_def (b : ℝ) (k : ℕ) (y : Fin (k + 1) → ℝ) :
    rightFixedPartitionCost b k y = partitionCost k y + rightFixedCost b (y (Fin.last k)) :=
  rfl

/-- Minimum cost of $k$ free cells plus the fixed right-endpoint cell on $[a, b]$. -/
@[expose] noncomputable def minRightFixedPartitionCost (a b : ℝ) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ y : Fin (k + 1) → ℝ, IsRightFixedCuts a b k y ∧
    rightFixedPartitionCost b k y = v}

/-- Definitional equation for `minRightFixedPartitionCost`. -/
theorem minRightFixedPartitionCost_def (a b : ℝ) (k : ℕ) :
    minRightFixedPartitionCost a b k =
      sInf {v : ℝ | ∃ y : Fin (k + 1) → ℝ, IsRightFixedCuts a b k y ∧
        rightFixedPartitionCost b k y = v} :=
  rfl

/-- Predicate asserting that `y` is an optimal right-fixed $k$-partition of $[a, b]$. -/
@[expose] def IsOptimalRightFixedPartition (a b : ℝ) (k : ℕ) (y : Fin (k + 1) → ℝ) : Prop :=
  IsRightFixedCuts a b k y ∧ rightFixedPartitionCost b k y = minRightFixedPartitionCost a b k

/-- Every admissible right-fixed $k$-partition bounds `minRightFixedPartitionCost a b k`. -/
theorem minRightFixedPartitionCost_le {a b : ℝ} {k : ℕ} {y : Fin (k + 1) → ℝ}
    (hy : IsRightFixedCuts a b k y) :
    minRightFixedPartitionCost a b k ≤ rightFixedPartitionCost b k y := by
  rw [minRightFixedPartitionCost_def]
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro v ⟨z, -, rfl⟩
  rw [rightFixedPartitionCost_def]
  exact add_nonneg (partitionCost_nonneg k z) (rightFixedCost_nonneg b _)

/-- Existence of an optimal right-fixed $k$-partition on $[a, b] \subseteq [0, 3/4]$. -/
theorem exists_isOptimalRightFixedPartition {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4)
    (k : ℕ) :
    ∃ y : Fin (k + 1) → ℝ, IsOptimalRightFixedPartition a b k y := by
  let S := {y : Fin (k + 1) → ℝ | IsRightFixedCuts a b k y}
  have hsub : S ⊆ {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Icc a b} := fun y hy i ↦
    ⟨hy.1 ▸ hy.2.2 (Fin.zero_le i), (hy.2.2 (Fin.le_last i)).trans hy.2.1⟩
  have hcomp : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin (k + 1) ↦
      isCompact_Icc (a := a) (b := b)).of_isClosed_subset
      ?_ fun y hy i _ ↦ hsub hy i
    have hcl : S = {y | y 0 = a} ∩ {y | y (Fin.last k) ≤ b} ∩
        ⋂ (i : Fin (k + 1)) (j : Fin (k + 1)) (_ : i ≤ j), {y | y i ≤ y j} := by
      ext y; simp [S, IsRightFixedCuts, Monotone, and_assoc]
    rw [hcl]
    exact ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_le (continuous_apply (Fin.last k)) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j))
  have hne : S.Nonempty := ⟨fun _ ↦ a, rfl, hab, fun _ _ _ ↦ le_rfl⟩
  have hcont_r : ContinuousOn (fun y : Fin (k + 1) → ℝ ↦ rightFixedCost b (y (Fin.last k))) S := by
    have hc : Continuous fun y : Fin (k + 1) → ℝ ↦
        ∫ x in (y (Fin.last k))..b, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x :=
      show Continuous ((fun p : ℝ × ℝ ↦
        ∫ x in p.1..p.2, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x) ∘
        fun y : Fin (k + 1) → ℝ ↦ (y (Fin.last k), b)) from
      (continuous_intervalIntegral_mul_halfDensity (g := fun x ↦ (x - b) ^ 2) (by fun_prop)).comp
        ((continuous_apply (Fin.last k)).prodMk continuous_const)
    exact hc.continuousOn.congr fun y hy ↦ rightFixedCost_eq_integral hy.2.1
  have hcont : ContinuousOn (rightFixedPartitionCost b k) S := by
    have hrf : rightFixedPartitionCost b k = fun y ↦ partitionCost k y +
        rightFixedCost b (y (Fin.last k)) := funext (rightFixedPartitionCost_def b k)
    rw [hrf]
    exact ((continuousOn_partitionCost ha hb k).mono hsub).add hcont_r
  obtain ⟨y, hyS, hyMin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨y, hyS, le_antisymm ?_ (minRightFixedPartitionCost_le hyS)⟩
  rw [minRightFixedPartitionCost_def]
  exact le_csInf ⟨_, y, hyS, rfl⟩ (by rintro v ⟨z, hz, rfl⟩; exact hyMin hz)

/-- Free cells of an optimal right-fixed `k`-partition form an optimal `k`-partition
of `[a, y_k]`. -/
theorem isOptimalPartition_of_isOptimalRightFixed {a b : ℝ} {k : ℕ} {y : Fin (k + 1) → ℝ}
    (hy : IsOptimalRightFixedPartition a b k y) :
    IsOptimalPartition a (y (Fin.last k)) k y := by
  have hcuts : IsPartitionCuts a (y (Fin.last k)) k y := ⟨hy.1.1, rfl, hy.1.2.2⟩
  refine ⟨hcuts, le_antisymm ?_ (minPartitionCost_le hcuts)⟩
  rw [minPartitionCost_def]
  refine le_csInf ⟨_, y, hcuts, rfl⟩ ?_
  rintro v ⟨u, hu, rfl⟩
  have hu_rf : IsRightFixedCuts a b k u := ⟨hu.1, hu.2.1.trans_le hy.1.2.1, hu.2.2⟩
  have hle : rightFixedPartitionCost b k y ≤ rightFixedPartitionCost b k u := by
    rw [hy.2]; exact minRightFixedPartitionCost_le hu_rf
  rw [rightFixedPartitionCost_def, rightFixedPartitionCost_def, hu.2.1] at hle; linarith

/-- Dynamic programming upper bound $R(a, b, k) \le D(a, t, k) + \mathrm{rightFixedCost}(b, t)$. -/
theorem minRightFixedPartitionCost_le_add {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htb : t ≤ b) (hb : b ≤ 3 / 4) {k : ℕ} (hk : 1 ≤ k) :
    minRightFixedPartitionCost a b k ≤ minPartitionCost a t k + rightFixedCost b t := by
  obtain ⟨u, hu⟩ := exists_isOptimalPartition ha hat (htb.trans hb) hk
  calc minRightFixedPartitionCost a b k
      ≤ rightFixedPartitionCost b k u :=
        minRightFixedPartitionCost_le ⟨hu.1.1, hu.1.2.1.trans_le htb, hu.1.2.2⟩
    _ = minPartitionCost a t k + rightFixedCost b t := by
        rw [rightFixedPartitionCost_def, hu.2, hu.1.2.1]

/-- Every optimal right-fixed $k$-partition ($k \ge 1$) of a nondegenerate interval
$[a, b] \subseteq [0, 3/4]$ is strictly increasing, satisfies $y_k < b$, and obeys the Voronoi
midpoint condition $y_k = (\mu(y_{k-1}, y_k) + b) / 2$ at the right boundary cut. -/
theorem strictMono_and_last_lt_of_isOptimalRightFixed {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 3 / 4) {k : ℕ} (hk : 1 ≤ k) {y : Fin (k + 1) → ℝ}
    (hy : IsOptimalRightFixedPartition a b k y) :
    StrictMono y ∧ y (Fin.last k) < b ∧
      y (Fin.last k) = (halfIntervalCentroid (y ⟨k - 1, by omega⟩) (y (Fin.last k)) + b) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let t := y (Fin.last (m + 1))
  have hat : a ≤ t := hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _)
  have htb : t ≤ b := hy.1.2.1
  have hy_opt := isOptimalPartition_of_isOptimalRightFixed hy
  have hat_lt : a < t := lt_of_le_of_ne hat fun h ↦ by
    have hcost_y : minRightFixedPartitionCost a b (m + 1) = rightFixedCost b a := by
      rw [← hy.2, rightFixedPartitionCost_def, hy_opt.2]
      change minPartitionCost a t (m + 1) + rightFixedCost b t = rightFixedCost b a
      rw [← h, minPartitionCost_same a (m + 1), zero_add]
    have hle1 := minRightFixedPartitionCost_le_add ha hab.le le_rfl hb hk
    have hrfb : rightFixedCost b b = 0 := by rw [rightFixedCost_def]; simp
    have hanti : minPartitionCost a b (m + 1) ≤ halfIntervalVariance a b := by
      rw [← minPartitionCost_one hab.le]; exact minPartitionCost_antitone ha hab.le hb le_rfl hk
    have hlt_rf : halfIntervalVariance a b < rightFixedCost b a := by
      rw [rightFixedCost_eq_integral hab.le]
      refine lt_of_le_of_ne (halfIntervalVariance_le_integral ha hab hb b) fun heq ↦ ?_
      linarith [(halfIntervalVariance_eq_integral_iff ha hab hb b).mp heq,
        (halfIntervalCentroid_mem_Ioo ha hab hb).2]
    linarith
  have hsm : StrictMono y := strictMono_of_isOptimalPartition ha hat_lt (htb.trans hb) hk hy_opt
  let u := y (Fin.last m).castSucc
  have hu0 : 0 ≤ u := ha.trans (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
  have hut : u < t := hsm (Fin.castSucc_lt_last _)
  have hmin_s : ∀ s ∈ Icc u b,
      halfIntervalVariance u t + rightFixedCost b t ≤
        halfIntervalVariance u s + rightFixedCost b s := by
    intro s hs
    have hinit_cuts : IsPartitionCuts a u m (cutInit y) :=
      ⟨hy.1.1, rfl, fun i j hij ↦ hy.1.2.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
    have hsnoc_cuts := cutSnoc_isPartitionCuts hinit_cuts hs.1
    have hsnoc_rf : IsRightFixedCuts a b (m + 1) (cutSnoc (cutInit y) s) :=
      ⟨hsnoc_cuts.1, hsnoc_cuts.2.1.trans_le hs.2, hsnoc_cuts.2.2⟩
    have hle : rightFixedPartitionCost b (m + 1) y ≤
        rightFixedPartitionCost b (m + 1) (cutSnoc (cutInit y) s) := by
      rw [hy.2]; exact minRightFixedPartitionCost_le hsnoc_rf
    rw [rightFixedPartitionCost_def, rightFixedPartitionCost_def, partitionCost_eq_init_add y,
      partitionCost_cutSnoc] at hle
    have hlast_snoc : cutSnoc (cutInit y) s (Fin.last (m + 1)) = s := by simp [cutSnoc_apply]
    have h1 : halfIntervalVariance (cutInit y (Fin.last m)) s = halfIntervalVariance u s := rfl
    have h2 : halfIntervalVariance (y (Fin.last m).castSucc) (y (Fin.last (m + 1))) =
        halfIntervalVariance u t := rfl
    have h3 : rightFixedCost b (y (Fin.last (m + 1))) = rightFixedCost b t := rfl
    rw [hlast_snoc, h1, h2, h3] at hle; linarith
  have htb_lt : t < b := lt_of_le_of_ne htb fun h ↦ by
    let c₁ := halfIntervalCentroid u b
    have hc₁ : c₁ ∈ Ioo u b := halfIntervalCentroid_mem_Ioo hu0 (h ▸ hut) hb
    let s := (c₁ + b) / 2
    have hus : u < s := by dsimp only [s]; linarith [hc₁.1, hc₁.2]
    have hsb : s < b := by dsimp only [s]; linarith [hc₁.2]
    have hle_s := hmin_s s ⟨hus.le, hsb.le⟩
    have h1 : halfIntervalVariance u t = halfIntervalVariance u b := by rw [h]
    have h2 : rightFixedCost b t = 0 := by
      rw [show rightFixedCost b t = rightFixedCost b b by rw [h], rightFixedCost_eq_integral le_rfl,
        intervalIntegral.integral_same]
    rw [h1, h2, add_zero, rightFixedCost_eq_integral hsb.le] at hle_s
    have hWus := halfIntervalVariance_le_integral hu0 hus (hsb.le.trans hb) c₁
    have hWub : halfIntervalVariance u b =
        (∫ x in u..s, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x) +
        (∫ x in s..b, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sq_mul_halfDensity u s c₁)
        (intervalIntegrable_sq_mul_halfDensity s b c₁), halfIntervalVariance_def]
      simp only [hus.trans hsb, ↓reduceIte, c₁]
    let mid := (s + b) / 2
    have hsm' : s < mid := by dsimp only [mid]; linarith
    have hmb' : mid < b := by dsimp only [mid]; linarith
    have hpos := intervalIntegral_mul_halfDensity_pos (hu0.trans (hus.le.trans hsm'.le)) hmb' hb
      (mul_pos (sub_pos.mpr hc₁.2)
        (by dsimp only [mid, s]; linarith [hc₁.2] : 0 < 2 * mid - c₁ - b))
      (g := fun x ↦ (x - c₁) ^ 2 - (x - b) ^ 2) (by fun_prop) fun x hx ↦ by
        have hid : (x - c₁) ^ 2 - (x - b) ^ 2 = (b - c₁) * (2 * x - c₁ - b) := by ring
        rw [hid]; nlinarith [hx.1, hc₁.2]
    have hnn : 0 ≤ ∫ x in s..mid, ((x - c₁) ^ 2 - (x - b) ^ 2) * overlapUniformDensity (1 / 2) x :=
      intervalIntegral.integral_nonneg hsm'.le fun x hx ↦ by
        have hid : (x - c₁) ^ 2 - (x - b) ^ 2 = (b - c₁) * (2 * x - c₁ - b) := by ring
        rw [hid]
        exact mul_nonneg (by dsimp only [s] at hx; nlinarith [hc₁.2, hx.1])
          (halfDensity_nonneg_le_one x).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_halfDensity
        (g := fun x ↦ (x - c₁) ^ 2 - (x - b) ^ 2) (by fun_prop) s mid)
      (intervalIntegrable_mul_halfDensity
        (g := fun x ↦ (x - c₁) ^ 2 - (x - b) ^ 2) (by fun_prop) mid b)
    have hdiff := intervalIntegral_sq_sub_sq_mul_halfDensity s b c₁ b
    linarith
  refine ⟨hsm, htb_lt, ?_⟩
  let c₁ := halfIntervalCentroid u t
  have hc₁ := (halfIntervalCentroid_mem_Ioo hu0 hut (htb.trans hb)).2
  change t = (c₁ + b) / 2
  refine midpoint_of_integral_diff_nonneg hu0 hut htb_lt hb (hc₁.trans htb_lt) fun s hs ↦ ?_
  have h1 : halfIntervalVariance u s ≤
      ∫ x in u..s, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x := by
    rcases eq_or_lt_of_le hs.1 with rfl | hus
    · rw [halfIntervalVariance_of_le le_rfl, intervalIntegral.integral_same]
    · exact halfIntervalVariance_le_integral hu0 hus (hs.2.trans hb) c₁
  have hW1 : halfIntervalVariance u t =
      ∫ x in u..t, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x := by
    rw [halfIntervalVariance_def]; simp only [hut, ↓reduceIte, c₁]
  have hI := intervalIntegrable_sq_mul_halfDensity
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hI u t c₁) (hI t s c₁)
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hI t s b) (hI s b b)
  rw [intervalIntegral_sq_sub_sq_mul_halfDensity]
  have hle_s := hmin_s s hs
  rw [rightFixedCost_eq_integral htb, rightFixedCost_eq_integral hs.2] at hle_s; linarith

/-- Adding the fixed right site $b$ strictly reduces minimum partition cost on $[a, b]$. -/
theorem minRightFixedPartitionCost_lt_minPartitionCost {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 3 / 4) {k : ℕ} (hk : 1 ≤ k) :
    minRightFixedPartitionCost a b k < minPartitionCost a b k := by
  have hle := minRightFixedPartitionCost_le_add ha hab.le le_rfl hb hk
  have hrfb : rightFixedCost b b = 0 := by rw [rightFixedCost_def]; simp
  rw [hrfb, add_zero] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨y, hy⟩ := exists_isOptimalPartition ha hab.le hb hk
  have hy_rf : IsOptimalRightFixedPartition a b k y :=
    ⟨⟨hy.1.1, hy.1.2.1.le, hy.1.2.2⟩, by
      rw [rightFixedPartitionCost_def, hy.1.2.1, hrfb, add_zero, hy.2, heq]⟩
  exact (strictMono_and_last_lt_of_isOptimalRightFixed ha hab hb hk hy_rf).2.1.ne hy.1.2.1



/-- **Strict Interlacing of Optimal Right-Fixed $N$- and $(N+1)$-Partitions (Odd-$n$ Core)**:
for any $N \ge 1$ and any optimal right-fixed $N$-partition $y$ and $(N+1)$-partition $z$ of
$[a, b] \subseteq [0, 3/4]$, their cuts and conditional centroids strictly interlace. -/
theorem strict_interlacing_optimalRightFixed {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    {N : ℕ} (hN : 1 ≤ N) {y : Fin (N + 1) → ℝ} {z : Fin (N + 2) → ℝ}
    (hy : IsOptimalRightFixedPartition a b N y)
    (hz : IsOptimalRightFixedPartition a b (N + 1) z) :
    (∀ j : Fin (N + 1), 0 < j.1 → z j.castSucc < y j) ∧
      (∀ j : Fin (N + 1), y j < z j.succ) ∧
      (∀ j : Fin N,
        halfIntervalCentroid (z j.castSucc.castSucc) (z j.castSucc.succ) <
          halfIntervalCentroid (y j.castSucc) (y j.succ) ∧
        halfIntervalCentroid (y j.castSucc) (y j.succ) <
          halfIntervalCentroid (z j.succ.castSucc) (z j.succ.succ)) := by
  obtain ⟨hsm_y, hy_lt_b, hy_mid⟩ := strictMono_and_last_lt_of_isOptimalRightFixed ha hab hb hN hy
  obtain ⟨hsm_z, hz_lt_b, hz_mid⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed ha hab hb (by omega) hz
  have hy_opt := isOptimalPartition_of_isOptimalRightFixed hy
  have hz_opt := isOptimalPartition_of_isOptimalRightFixed hz
  let yN := y (Fin.last N)
  let zN1 := z (Fin.last (N + 1))
  let zN := z (Fin.last N).castSucc
  have hayN : a < yN := by rw [← hy.1.1]; exact hsm_y (Fin.mk_lt_mk.mpr (by simp; omega))
  have hazN : a < zN := by rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp; omega))
  have hzN_lt : zN < zN1 := hsm_z (Fin.castSucc_lt_last _)
  have hlast_le : yN ≤ zN1 := by
    by_contra hlt_neg; push Not at hlt_neg
    have h1 := minRightFixedPartitionCost_le_add ha (hazN.le.trans hzN_lt.le) hz_lt_b.le hb hN
    have h2 := minRightFixedPartitionCost_le_add ha hayN.le hy_lt_b.le hb (by omega : 1 ≤ N + 1)
    have hsub := minPartitionCost_submodular ha (hazN.le.trans hzN_lt.le) hlt_neg
      (hy_lt_b.le.trans hb) hN
    have hcy : minRightFixedPartitionCost a b N =
        minPartitionCost a yN N + rightFixedCost b yN := by
      rw [← hy.2, rightFixedPartitionCost_def, hy_opt.2]
    have hcz : minRightFixedPartitionCost a b (N + 1) =
        minPartitionCost a zN1 (N + 1) + rightFixedCost b zN1 := by
      rw [← hz.2, rightFixedPartitionCost_def, hz_opt.2]
    linarith
  have hweak := cut_le_succ_of_submodular ha (hy_lt_b.le.trans hb) (hz_lt_b.le.trans hb)
    hy_opt hz_opt hsm_y hsm_z hlast_le
  have hlt_r_init := cut_lt_succ_of_le_succ ha (hy_lt_b.le.trans hb) (hz_lt_b.le.trans hb)
    hy_opt hz_opt hsm_y hsm_z hweak
  have hlast_lt_r : yN < zN1 := lt_of_le_of_ne hlast_le fun heq ↦ by
    have hprev0 := hlt_r_init ⟨N - 1, by omega⟩ (by dsimp; omega)
    have hprev : y ⟨N - 1, by omega⟩ < zN := by
      convert hprev0 using 2; exact Fin.ext (by simp; omega)
    have hcent : halfIntervalCentroid (y ⟨N - 1, by omega⟩) yN <
        halfIntervalCentroid zN zN1 := by
      rw [← heq]
      exact halfIntervalCentroid_strictMono_left (ha.trans (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _)))
        hprev (by rw [heq]; exact hzN_lt) (hy_lt_b.le.trans hb)
    have hz_eq : z ⟨N + 1 - 1, by omega⟩ = zN := congrArg z (Fin.ext (by simp))
    rw [hz_eq] at hz_mid
    change yN = (halfIntervalCentroid (y ⟨N - 1, by omega⟩) yN + b) / 2 at hy_mid
    change zN1 = (halfIntervalCentroid zN zN1 + b) / 2 at hz_mid
    linarith
  have hlt_r_all : ∀ j : Fin (N + 1), y j < z j.succ := fun j ↦ by
    by_cases hj : j.1 < N
    · exact hlt_r_init j hj
    · have hjeq : j = Fin.last N := Fin.ext (by simp; omega)
      subst hjeq; exact hlast_lt_r
  have hzN_le_yN : zN ≤ yN := by
    by_contra hlt_neg; push Not at hlt_neg
    have hcy : minRightFixedPartitionCost a b N =
        minPartitionCost a yN N + rightFixedCost b yN := by
      rw [← hy.2, rightFixedPartitionCost_def, hy_opt.2]
    have hle_y := minRightFixedPartitionCost_le_add ha hazN.le (hzN_lt.le.trans hz_lt_b.le) hb hN
    have hz_init := isOptimalPartition_init hz_opt
    have hcz : minPartitionCost a zN1 (N + 1) =
        minPartitionCost a zN N + halfIntervalVariance zN zN1 := by
      rw [← hz_opt.2, partitionCost_eq_init_add, hz_init.2]
    have hle_z := minPartitionCost_succ_le ha hayN.le hlast_lt_r.le (hz_lt_b.le.trans hb) hN
    let c := halfIntervalCentroid zN zN1
    have hc_mem : c ∈ Ioo zN zN1 := halfIntervalCentroid_mem_Ioo (ha.trans hazN.le) hzN_lt
      (hz_lt_b.le.trans hb)
    have hW_up : halfIntervalVariance yN zN1 ≤
        (∫ x in yN..zN, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x) +
          halfIntervalVariance zN zN1 := by
      have h1 := halfIntervalVariance_le_integral (ha.trans hayN.le) hlast_lt_r
        (hz_lt_b.le.trans hb) c
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sq_mul_halfDensity yN zN c)
        (intervalIntegrable_sq_mul_halfDensity zN zN1 c)
      have h3 : halfIntervalVariance zN zN1 =
          ∫ x in zN..zN1, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x := by
        rw [halfIntervalVariance_def]; simp only [hzN_lt, ↓reduceIte, c]
      linarith
    have hR_diff : rightFixedCost b yN - rightFixedCost b zN =
        ∫ x in yN..zN, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x := by
      rw [rightFixedCost_eq_integral hy_lt_b.le,
        rightFixedCost_eq_integral (hzN_lt.trans hz_lt_b).le]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sq_mul_halfDensity yN zN b)
        (intervalIntegrable_sq_mul_halfDensity zN b b)]
    have hpos := intervalIntegral_mul_halfDensity_pos (ha.trans hayN.le) hlt_neg
      ((hzN_lt.trans hz_lt_b).le.trans hb)
      (mul_pos (sub_pos.mpr (hc_mem.2.trans hz_lt_b))
        (by linarith [hc_mem.1, hc_mem.2, hz_lt_b] : 0 < c + b - 2 * zN))
      (g := fun x ↦ (x - b) ^ 2 - (x - c) ^ 2) (by fun_prop) fun x hx ↦ by
        have hid : (x - b) ^ 2 - (x - c) ^ 2 = (b - c) * (c + b - 2 * x) := by ring
        rw [hid]; nlinarith [hx.2, hc_mem.2, hz_lt_b]
    rw [intervalIntegral_sq_sub_sq_mul_halfDensity] at hpos; linarith
  have hzN_lt_yN : zN < yN := lt_of_le_of_ne hzN_le_yN fun heq ↦ by
    have hz_init := isOptimalPartition_init hz_opt
    have hcz : minPartitionCost a zN1 (N + 1) =
        minPartitionCost a zN N + halfIntervalVariance zN zN1 := by
      rw [← hz_opt.2, partitionCost_eq_init_add, hz_init.2]
    let z' := cutSnoc y zN1
    have hz'_opt : IsOptimalPartition a zN1 (N + 1) z' :=
      ⟨cutSnoc_isPartitionCuts hy_opt.1 hlast_lt_r.le, by
        rw [partitionCost_cutSnoc, hy_opt.2, hy_opt.1.2.1]
        change minPartitionCost a yN N + halfIntervalVariance yN zN1 = _
        rw [← heq, hcz]⟩
    have hmid_z' := optimal_partition_midpoint ha (hayN.trans hlast_lt_r) (hz_lt_b.le.trans hb)
      (by omega : 1 ≤ N + 1) hz'_opt (j := ⟨N, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    have hz'N : z' ⟨N, by omega⟩ = yN := by simp [z', cutSnoc_apply, yN, Fin.last]
    have hz'prev : z' ⟨N - 1, by omega⟩ = y ⟨N - 1, by omega⟩ := by simp [z', cutSnoc_apply]
    have hz'next : z' ⟨N + 1, by omega⟩ = zN1 := by simp [z', cutSnoc_apply]
    rw [hz'N, hz'prev, hz'next] at hmid_z'
    change yN = (halfIntervalCentroid (y ⟨N - 1, by omega⟩) yN + b) / 2 at hy_mid
    have hc_lt_b : halfIntervalCentroid yN zN1 < b :=
      (halfIntervalCentroid_mem_Ioo (ha.trans hayN.le) hlast_lt_r
        (hz_lt_b.le.trans hb)).2.trans hz_lt_b
    linarith
  have hlt_l := succ_lt_cut_of_monge ha (hy_lt_b.le.trans hb) (hz_lt_b.le.trans hb)
    hy_opt hz_opt hsm_y hsm_z hzN_lt_yN
  have hle_l : ∀ j : Fin (N + 1), z j.castSucc ≤ y j := fun j ↦ by
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0; rw [hy.1.1]; exact hz.1.1.le
    · exact (hlt_l j (Nat.pos_of_ne_zero hj)).le
  exact ⟨hlt_l, hlt_r_all, centroids_interlace_of_cuts (hy.1.1.symm ▸ ha) (hz.1.1.symm ▸ ha)
    (hy_lt_b.le.trans hb) (hz_lt_b.le.trans hb) hsm_y hsm_z hle_l hlt_l
    (fun j ↦ hlt_r_all j.castSucc) hweak⟩


/-- **Strict Discrete Convexity of `minRightFixedPartitionCost`**: for any $0 \le a < b \le 3/4$
and $k \ge 1$, $2 R(a, b, k + 1) < R(a, b, k) + R(a, b, k + 2)$. -/
theorem minRightFixedPartitionCost_strictConvex {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 3 / 4) {k : ℕ} (hk : 1 ≤ k) :
    2 * minRightFixedPartitionCost a b (k + 1) <
      minRightFixedPartitionCost a b k + minRightFixedPartitionCost a b (k + 2) := by
  obtain ⟨y, hy⟩ := exists_isOptimalRightFixedPartition ha hab.le hb k
  obtain ⟨z, hz⟩ := exists_isOptimalRightFixedPartition ha hab.le hb (k + 2)
  obtain ⟨u, hu⟩ := exists_isOptimalRightFixedPartition ha hab.le hb (k + 1)
  obtain ⟨hsm_y, hy_lt_b, -⟩ := strictMono_and_last_lt_of_isOptimalRightFixed ha hab hb hk hy
  obtain ⟨hsm_z, hz_lt_b, -⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed ha hab hb (by omega) hz
  have hy_opt := isOptimalPartition_of_isOptimalRightFixed hy
  have hz_opt := isOptimalPartition_of_isOptimalRightFixed hz
  let yk := y (Fin.last k)
  let zk2 := z (Fin.last (k + 2))
  let zk1 := z (Fin.last (k + 1)).castSucc
  have hyk_lt_zk2 : yk < zk2 := by
    have h1 := (strict_interlacing_optimalRightFixed ha hab hb hk hy hu).2.1 (Fin.last k)
    have h2 := (strict_interlacing_optimalRightFixed ha hab hb (by omega) hu hz).2.1
      (Fin.last (k + 1))
    have e1 : u (Fin.last k).succ = u (Fin.last (k + 1)) := congrArg u (Fin.succ_last k)
    have e2 : z (Fin.last (k + 1)).succ = zk2 := congrArg z (Fin.succ_last (k + 1))
    linarith
  have hayk : a < yk := by rw [← hy.1.1]; exact hsm_y (Fin.mk_lt_mk.mpr (by simp; omega))
  have hazk1 : a < zk1 := by rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp))
  have hzk1_lt_zk2 : zk1 < zk2 := hsm_z (Fin.castSucc_lt_last _)
  have hcy : minRightFixedPartitionCost a b k =
      minPartitionCost a yk k + rightFixedCost b yk := by
    rw [← hy.2, rightFixedPartitionCost_def, hy_opt.2]
  have hz_init := isOptimalPartition_init hz_opt
  have hcz : minRightFixedPartitionCost a b (k + 2) =
      minPartitionCost a zk1 (k + 1) + halfIntervalVariance zk1 zk2 + rightFixedCost b zk2 := by
    rw [← hz.2, rightFixedPartitionCost_def, partitionCost_eq_init_add, hz_init.2]
  have hle_zk2 := minRightFixedPartitionCost_le_add ha (hayk.le.trans hyk_lt_zk2.le) hz_lt_b.le
    hb (by omega : 1 ≤ k + 1)
  have hle_yk := minRightFixedPartitionCost_le_add ha hayk.le hy_lt_b.le hb (by omega : 1 ≤ k + 1)
  by_cases hzk1_ge : yk ≤ zk1
  · have hle1 := minRightFixedPartitionCost_le_add ha hazk1.le (hzk1_lt_zk2.trans hz_lt_b).le
      hb (by omega : 1 ≤ k + 1)
    have hp_zk2 := minPartitionCost_succ_le ha hayk.le hyk_lt_zk2.le (hz_lt_b.le.trans hb) hk
    rcases eq_or_lt_of_le hzk1_ge with hcmp | hcmp
    · have hlt_strict : minRightFixedPartitionCost a b (k + 1) <
          minPartitionCost a zk1 (k + 1) + rightFixedCost b zk1 :=
        lt_of_le_of_ne hle1 fun heq ↦ by
          obtain ⟨w, hw⟩ := exists_isOptimalPartition ha hazk1.le
            ((hzk1_lt_zk2.trans hz_lt_b).le.trans hb) (by omega : 1 ≤ k + 1)
          have hw_rf : IsOptimalRightFixedPartition a b (k + 1) w :=
            ⟨⟨hw.1.1, hw.1.2.1.trans_le (hzk1_lt_zk2.trans hz_lt_b).le, hw.1.2.2⟩, by
              rw [rightFixedPartitionCost_def, hw.2, hw.1.2.1, heq]⟩
          have hlt_r :=
            (strict_interlacing_optimalRightFixed ha hab hb hk hy hw_rf).2.1 (Fin.last k)
          rw [show w (Fin.last k).succ = zk1 from hw.1.2.1] at hlt_r; linarith
      have h1 : minPartitionCost a yk k = minPartitionCost a zk1 k := by rw [hcmp]
      have h2 : rightFixedCost b yk = rightFixedCost b zk1 := by rw [hcmp]
      have h3 : halfIntervalVariance yk zk2 = halfIntervalVariance zk1 zk2 := by rw [hcmp]
      linarith
    · let c₂ := halfIntervalCentroid zk1 zk2
      have hc₂_mem := halfIntervalCentroid_mem_Ioo (ha.trans hazk1.le) hzk1_lt_zk2
        (hz_lt_b.le.trans hb)
      have hW_yk : halfIntervalVariance yk zk2 ≤
          (∫ x in yk..zk1, (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x) +
            halfIntervalVariance zk1 zk2 := by
        have h1 := halfIntervalVariance_le_integral (ha.trans hayk.le) hyk_lt_zk2
          (hz_lt_b.le.trans hb) c₂
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sq_mul_halfDensity yk zk1 c₂)
          (intervalIntegrable_sq_mul_halfDensity zk1 zk2 c₂)
        have h3 : halfIntervalVariance zk1 zk2 =
            ∫ x in zk1..zk2, (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x := by
          rw [halfIntervalVariance_def]; simp only [hzk1_lt_zk2, ↓reduceIte, c₂]
        linarith
      have hR_diff : rightFixedCost b yk - rightFixedCost b zk1 =
          ∫ x in yk..zk1, (x - b) ^ 2 * overlapUniformDensity (1 / 2) x := by
        rw [rightFixedCost_eq_integral hy_lt_b.le,
          rightFixedCost_eq_integral (hzk1_lt_zk2.trans hz_lt_b).le]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sq_mul_halfDensity yk zk1 b)
          (intervalIntegrable_sq_mul_halfDensity zk1 b b)]
      have hpos := intervalIntegral_mul_halfDensity_pos (ha.trans hayk.le) hcmp
        ((hzk1_lt_zk2.trans hz_lt_b).le.trans hb)
        (mul_pos (sub_pos.mpr (hc₂_mem.2.trans hz_lt_b))
          (by linarith [hc₂_mem.1, hc₂_mem.2, hz_lt_b] : 0 < b + c₂ - 2 * zk1))
        (g := fun x ↦ (x - b) ^ 2 - (x - c₂) ^ 2) (by fun_prop) fun x hx ↦ by
          have hid : (x - b) ^ 2 - (x - c₂) ^ 2 = (b - c₂) * (b + c₂ - 2 * x) := by ring
          rw [hid]; nlinarith [hx.2, hc₂_mem.2, hz_lt_b]
      rw [intervalIntegral_sq_sub_sq_mul_halfDensity] at hpos
      linarith
  · have hzk1_lt_yk : zk1 < yk := not_le.mp hzk1_ge
    have hsub := minPartitionCost_submodular ha hazk1.le hzk1_lt_yk (hy_lt_b.le.trans hb) hk
    have hp := minPartitionCost_succ_le ha hazk1.le hzk1_lt_zk2.le (hz_lt_b.le.trans hb) hk
    linarith

/-! ### Concrete Two-Segment $[0, 1/2] \cup [1/2, 3/4]$ Allocation Submodularity -/

/-- Additive partition cost on $[0, 1/2]$ ($k$ cells) plus $[1/2, 3/4]$ ($N - k$ free cells). -/
@[expose] noncomputable def evenSplitPartitionCost (N k : ℕ) : ℝ :=
  minPartitionCost 0 (1 / 2) k + minPartitionCost (1 / 2) (3 / 4) (N - k)

/-- Definitional equation for `evenSplitPartitionCost`. -/
theorem evenSplitPartitionCost_def (N k : ℕ) :
    evenSplitPartitionCost N k =
      minPartitionCost 0 (1 / 2) k + minPartitionCost (1 / 2) (3 / 4) (N - k) :=
  rfl

/-- Additive partition cost on $[0, 1/2]$ ($k$ cells) plus $[1/2, 3/4]$ ($N - k$ free cells and
fixed right endpoint $3/4$). -/
@[expose] noncomputable def oddSplitPartitionCost (N k : ℕ) : ℝ :=
  minPartitionCost 0 (1 / 2) k + minRightFixedPartitionCost (1 / 2) (3 / 4) (N - k)

/-- Definitional equation for `oddSplitPartitionCost`. -/
theorem oddSplitPartitionCost_def (N k : ℕ) :
    oddSplitPartitionCost N k =
      minPartitionCost 0 (1 / 2) k + minRightFixedPartitionCost (1 / 2) (3 / 4) (N - k) :=
  rfl

/-- Strict convexity in $k$ and strict $(N, k)$-submodularity of `evenSplitPartitionCost`. -/
theorem evenSplitPartitionCost_strictConvex_submodular :
    (∀ N k, 2 ≤ k → k + 2 ≤ N →
      2 * evenSplitPartitionCost N k <
        evenSplitPartitionCost N (k - 1) + evenSplitPartitionCost N (k + 1)) ∧
    (∀ N k k', 1 ≤ k → k < k' → k' < N →
      evenSplitPartitionCost N k + evenSplitPartitionCost (N + 1) k' <
        evenSplitPartitionCost N k' + evenSplitPartitionCost (N + 1) k) ∧
    (∀ N k₁ k₂, 1 ≤ k₁ → k₁ < N → 1 ≤ k₂ → k₂ < N + 1 →
      (∀ k, 1 ≤ k → k < N → evenSplitPartitionCost N k₁ ≤ evenSplitPartitionCost N k) →
      (∀ k, 1 ≤ k → k < N + 1 →
        evenSplitPartitionCost (N + 1) k₂ ≤ evenSplitPartitionCost (N + 1) k) →
      k₁ ≤ k₂ ∧ k₂ ≤ k₁ + 1) := by
  simpa only [evenSplitPartitionCost_def] using
    discrete_sum_strictConvex_and_submodular
      (fun _ hn ↦ minPartitionCost_strictConvex le_rfl (by norm_num) (by norm_num) hn)
      (fun _ hn ↦ minPartitionCost_strictConvex (by norm_num) (by norm_num) le_rfl hn)

/-- Strict convexity in $k$ and strict $(N, k)$-submodularity of `oddSplitPartitionCost`. -/
theorem oddSplitPartitionCost_strictConvex_submodular :
    (∀ N k, 2 ≤ k → k + 2 ≤ N →
      2 * oddSplitPartitionCost N k <
        oddSplitPartitionCost N (k - 1) + oddSplitPartitionCost N (k + 1)) ∧
    (∀ N k k', 1 ≤ k → k < k' → k' < N →
      oddSplitPartitionCost N k + oddSplitPartitionCost (N + 1) k' <
        oddSplitPartitionCost N k' + oddSplitPartitionCost (N + 1) k) ∧
    (∀ N k₁ k₂, 1 ≤ k₁ → k₁ < N → 1 ≤ k₂ → k₂ < N + 1 →
      (∀ k, 1 ≤ k → k < N → oddSplitPartitionCost N k₁ ≤ oddSplitPartitionCost N k) →
      (∀ k, 1 ≤ k → k < N + 1 →
        oddSplitPartitionCost (N + 1) k₂ ≤ oddSplitPartitionCost (N + 1) k) →
      k₁ ≤ k₂ ∧ k₂ ≤ k₁ + 1) := by
  simpa only [oddSplitPartitionCost_def] using
    discrete_sum_strictConvex_and_submodular
      (fun _ hn ↦ minPartitionCost_strictConvex le_rfl (by norm_num) (by norm_num) hn)
      (fun _ hn ↦ minRightFixedPartitionCost_strictConvex (by norm_num) (by norm_num) le_rfl hn)

/-! ### Symmetric Codebook $[0, 3/4]$ Distortion Bridge and Lemmas 4.4–4.5 -/

private lemma halfIntegral_eq_half_left {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (0 : ℝ)..(3 / 4), g x * overlapUniformDensity (1 / 2) x =
      (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), g x) + ∫ x in (1 / 2 : ℝ)..(3 / 4), g x := by
  have hadd := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_halfDensity hg 0 (1 / 2))
    (intervalIntegrable_mul_halfDensity hg (1 / 2) (3 / 4))).symm
  rw [hadd]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), g x * overlapUniformDensity (1 / 2) x =
      (1 / 2) * ∫ x in (0 : ℝ)..(1 / 2), g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [overlapUniformDensity_def]; simp only [hx, ↓reduceIte]; ring
  have h2 : ∫ x in (1 / 2 : ℝ)..(3 / 4), g x * overlapUniformDensity (1 / 2) x =
      ∫ x in (1 / 2 : ℝ)..(3 / 4), g x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hnot : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 hx.1
    have hmem : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    rw [overlapUniformDensity_def]; simp only [hnot, hmem, ↓reduceIte, mul_one]
  rw [h1, h2]

/-- For any symmetric codebook $\alpha$, its distortion error under `overlapUniformMeasure (1 / 2)`
equals twice the $[0, 3/4]$ half-integral against `overlapUniformDensity (1 / 2)`. -/
theorem distortionError_symmetric_eq_two_mul_halfIntegral {α : Finset ℝ}
    (hsymm : IsSymmetricCodebook α) :
    distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * ∫ x in (0 : ℝ)..(3 / 4), minSqDist α x * overlapUniformDensity (1 / 2) x := by
  rw [distortionError_overlapUniformHalf_eq_half_left α hsymm,
    halfIntegral_eq_half_left (continuous_minSqDist α)]

private lemma isSymmetricCodebook_mem_iff' {α : Finset ℝ} (hsymm : IsSymmetricCodebook α)
    (a : ℝ) : 3 / 2 - a ∈ α ↔ a ∈ α := by
  have hmem : ∀ x ∈ α, 3 / 2 - x ∈ α := fun x hx ↦ by
    rw [← (isSymmetricCodebook_iff α).mp hsymm]; exact Finset.mem_image_of_mem _ hx
  exact ⟨fun h ↦ by have h' := hmem _ h; rwa [show (3 / 2 : ℝ) - (3 / 2 - a) = a by ring] at h',
    hmem a⟩

private lemma minSqDist_symmetric_eq_left {α : Finset ℝ} (hsymm : IsSymmetricCodebook α)
    {x : ℝ} (hx : x ≤ 3 / 4) :
    minSqDist α x = minSqDist (α.filter (· ≤ (3 / 4 : ℝ))) x := by
  by_cases hα : α.Nonempty
  · obtain ⟨a, ha⟩ := hα
    have hL_ne : (α.filter (· ≤ (3 / 4 : ℝ))).Nonempty := by
      by_cases ha34 : a ≤ 3 / 4
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha34⟩⟩
      · exact ⟨3 / 2 - a, Finset.mem_filter.mpr
          ⟨(isSymmetricCodebook_mem_iff' hsymm a).mpr ha, by linarith⟩⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨b, hb, hmin⟩ := exists_mem_minSqDist_eq hL_ne x
      rw [hmin]
      exact minSqDist_le (Finset.mem_filter.mp hb).1 x
    · obtain ⟨a, haα, hmin⟩ := exists_mem_minSqDist_eq ⟨a, ha⟩ x
      rw [hmin]
      by_cases ha34 : a ≤ 3 / 4
      · exact minSqDist_le (Finset.mem_filter.mpr ⟨haα, ha34⟩) x
      · have href_mem : 3 / 2 - a ∈ α.filter (· ≤ (3 / 4 : ℝ)) :=
          Finset.mem_filter.mpr ⟨(isSymmetricCodebook_mem_iff' hsymm a).mpr haα, by linarith⟩
        have hle := minSqDist_le href_mem x
        rw [Real.norm_eq_abs, sq_abs] at hle ⊢
        have hsq : (x - (3 / 2 - a)) ^ 2 ≤ (x - a) ^ 2 := by nlinarith
        exact hle.trans hsq
  · have hαe : α = ∅ := Finset.not_nonempty_iff_eq_empty.mp hα
    subst hαe; simp

private noncomputable def clampedCutFin (b : ℝ) {k : ℕ} (c : Fin k ↪o ℝ) (j : Fin (k + 1)) : ℝ :=
  if hj0 : j.1 = 0 then 0
  else if hj : j.1 < k then
    max 0 (min b ((c ⟨j.1 - 1, by omega⟩ + c ⟨j.1, hj⟩) / 2))
  else b

private lemma clampedCutFin_isPartitionCuts {b : ℝ} (hb : 0 ≤ b) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin k ↪o ℝ) :
    IsPartitionCuts 0 b k (clampedCutFin b c) := by
  refine ⟨by simp [clampedCutFin], ?_, ?_⟩
  · have hk0 : k ≠ 0 := by omega
    simp [clampedCutFin, hk0]
  · refine monotone_iff_forall_lt.mpr fun i j hij ↦ ?_
    have hij_val : i.1 < j.1 := hij
    dsimp only [clampedCutFin]
    split_ifs with hi0 hj0 hj0 hi hj hj
    · exact le_rfl
    · exact le_max_left _ _
    · exact hb
    · omega
    · exact max_le_max le_rfl (min_le_min le_rfl (by
        have h1 : c ⟨i.1 - 1, by omega⟩ ≤ c ⟨j.1 - 1, by omega⟩ :=
          c.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 : c ⟨i.1, hi⟩ ≤ c ⟨j.1, hj⟩ := c.monotone (Fin.mk_le_mk.mpr hij_val.le)
        linarith))
    · exact max_le hb (min_le_left _ _)
    · omega
    · omega
    · exact le_rfl

private lemma minSqDist_eq_on_clampedCutFin_Ioo {b : ℝ} (hb : 0 ≤ b) {S : Finset ℝ} {k : ℕ}
    (hcard : S.card = k) (j : Fin k) {x : ℝ}
    (hx : x ∈ Ioo (clampedCutFin b (S.orderEmbOfFin hcard) j.castSucc)
      (clampedCutFin b (S.orderEmbOfFin hcard) j.succ)) :
    minSqDist S x = (x - S.orderEmbOfFin hcard j) ^ 2 := by
  let c := S.orderEmbOfFin hcard
  have hc_mem : c j ∈ S := Finset.orderEmbOfFin_mem S hcard j
  have hmem : ∀ i : Fin (k + 1), clampedCutFin b c i ∈ Icc 0 b := fun i ↦ by
    dsimp only [clampedCutFin]; split_ifs
    · exact ⟨le_rfl, hb⟩
    · exact ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
    · exact ⟨hb, le_rfl⟩
  refine le_antisymm ?_ ?_
  · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le hc_mem x
  · rw [minSqDist_of_nonempty ⟨_, hc_mem⟩, Finset.le_min'_iff]
    intro v hv
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hv
    have hy_range : y ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hyS
    obtain ⟨i, rfl⟩ := hy_range
    rw [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · have hj0 : j.1 ≠ 0 := by omega
      have hyj_lt_b : clampedCutFin b c j.castSucc < b :=
        lt_trans hx.1 (lt_of_lt_of_le hx.2 (hmem j.succ).2)
      have hcut_eq : clampedCutFin b c j.castSucc =
          max 0 (min b ((c ⟨j.1 - 1, by omega⟩ + c j) / 2)) := by
        simp [clampedCutFin, hj0, j.2]
      have hm_lt_b : (c ⟨j.1 - 1, by omega⟩ + c j) / 2 < b := by
        by_contra hge; push Not at hge
        rw [hcut_eq, min_eq_left hge, max_eq_right hb] at hyj_lt_b
        exact lt_irrefl b hyj_lt_b
      have hm_le_cut : (c ⟨j.1 - 1, by omega⟩ + c j) / 2 ≤ clampedCutFin b c j.castSucc := by
        rw [hcut_eq, min_eq_right hm_lt_b.le]; exact le_max_right _ _
      have hci_le : c i ≤ c ⟨j.1 - 1, by omega⟩ := c.monotone (Fin.mk_le_mk.mpr (by omega))
      have hci_lt : c i < c j := c.strictMono (Fin.mk_lt_mk.mpr hij)
      nlinarith [hx.1]
    · rw [show i = j from Fin.ext hij]
    · have hj1 : j.1 + 1 < k := by omega
      have h0_lt : 0 < clampedCutFin b c j.succ :=
        lt_trans (lt_of_le_of_lt (hmem j.castSucc).1 hx.1) hx.2
      have hcut_eq : clampedCutFin b c j.succ =
          max 0 (min b ((c j + c ⟨j.1 + 1, hj1⟩) / 2)) := by
        simp [clampedCutFin, hj1]
      have h0_lt_min : 0 < min b ((c j + c ⟨j.1 + 1, hj1⟩) / 2) := by
        by_contra hle; push Not at hle
        rw [hcut_eq, max_eq_left hle] at h0_lt; exact lt_irrefl 0 h0_lt
      have hcut_le_m : clampedCutFin b c j.succ ≤ (c j + c ⟨j.1 + 1, hj1⟩) / 2 := by
        rw [hcut_eq, max_eq_right h0_lt_min.le]; exact min_le_right _ _
      have hc_le : c ⟨j.1 + 1, hj1⟩ ≤ c i := c.monotone (Fin.mk_le_mk.mpr (by omega))
      have hcj_lt : c j < c i := c.strictMono (Fin.mk_lt_mk.mpr hji)
      nlinarith [hx.2]

private lemma sum_adjacent_fin {k : ℕ} {y : Fin (k + 1) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ∑ j : Fin k, ∫ x in (y j.castSucc)..(y j.succ), f x =
      ∫ x in (y 0)..(y (Fin.last k)), f x := by
  let yNat : ℕ → ℝ := fun n ↦ if h : n ≤ k then y ⟨n, by omega⟩ else y (Fin.last k)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := yNat) (n := k)
    (f := f) (μ := volume) fun j _ ↦ hf _ _
  have hy0 : yNat 0 = y 0 := by simp [yNat]
  have hyk : yNat k = y (Fin.last k) := by simp [yNat]; rfl
  rw [hy0, hyk] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hya : yNat j.1 = y j.castSucc := by simp [yNat, Nat.le_of_lt j.2]; rfl
  have hyb : yNat (j.1 + 1) = y j.succ := by simp [yNat, Nat.succ_le_of_lt j.2]; rfl
  rw [hya, hyb]

private lemma halfIntegral_minSqDist_eq_sum_clamped {S : Finset ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hcard : S.card = k) :
    ∫ x in (0 : ℝ)..(3 / 4), minSqDist S x * overlapUniformDensity (1 / 2) x =
      ∑ j : Fin k, ∫ x in (clampedCutFin (3 / 4) (S.orderEmbOfFin hcard) j.castSucc)..
          (clampedCutFin (3 / 4) (S.orderEmbOfFin hcard) j.succ),
        (x - S.orderEmbOfFin hcard j) ^ 2 * overlapUniformDensity (1 / 2) x := by
  let c := S.orderEmbOfFin hcard
  let y := clampedCutFin (3 / 4) c
  have hy_cuts := clampedCutFin_isPartitionCuts (b := 3 / 4) (by norm_num) hk c
  have hsum := sum_adjacent_fin (y := y) fun u v ↦
    intervalIntegrable_mul_halfDensity (continuous_minSqDist S) u v
  have hy0 : y 0 = 0 := hy_cuts.1
  have hyk : y (Fin.last k) = 3 / 4 := hy_cuts.2.1
  rw [hy0, hyk] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : y j.castSucc ≤ y j.succ := hy_cuts.2.2 (Fin.castSucc_le_succ j)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [minSqDist_eq_on_clampedCutFin_Ioo (by norm_num) hcard j hx]

private lemma variance_le_cell_integral {k : ℕ} {y : Fin (k + 1) → ℝ} (hy0 : 0 ≤ y 0)
    (hyk : y (Fin.last k) ≤ 3 / 4) (hmono : Monotone y) (j : Fin k) (c : ℝ) :
    halfIntervalVariance (y j.castSucc) (y j.succ) ≤
      ∫ x in (y j.castSucc)..(y j.succ), (x - c) ^ 2 * overlapUniformDensity (1 / 2) x := by
  have h0 : 0 ≤ y j.castSucc := hy0.trans (hmono (Fin.zero_le _))
  have h34 : y j.succ ≤ 3 / 4 := (hmono (Fin.le_last _)).trans hyk
  rcases eq_or_lt_of_le (hmono (Fin.castSucc_le_succ j)) with heq | hlt
  · rw [heq, halfIntervalVariance_of_le le_rfl, intervalIntegral.integral_same]
  · exact halfIntervalVariance_le_integral h0 hlt h34 c

private lemma halfIntegral_minSqDist_ge_minPartitionCost {S : Finset ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hcard : S.card = k) :
    minPartitionCost 0 (3 / 4) k ≤
      ∫ x in (0 : ℝ)..(3 / 4), minSqDist S x * overlapUniformDensity (1 / 2) x := by
  set c := S.orderEmbOfFin hcard
  set y := clampedCutFin (3 / 4) c
  have hy_cuts := clampedCutFin_isPartitionCuts (b := 3 / 4) (by norm_num) hk c
  rw [halfIntegral_minSqDist_eq_sum_clamped hk hcard]
  refine (minPartitionCost_le hy_cuts).trans ?_
  rw [partitionCost_def]
  exact Finset.sum_le_sum fun j _ ↦
    variance_le_cell_integral hy_cuts.1.ge hy_cuts.2.1.le hy_cuts.2.2 j (c j)

private lemma halfIntegral_minSqDist_ge_minRightFixed {S : Finset ℝ} {k : ℕ}
    (hcard : S.card = k + 1) (hlast : S.orderEmbOfFin hcard (Fin.last k) = 3 / 4) :
    minRightFixedPartitionCost 0 (3 / 4) k ≤
      ∫ x in (0 : ℝ)..(3 / 4), minSqDist S x * overlapUniformDensity (1 / 2) x := by
  let c := S.orderEmbOfFin hcard
  let y := clampedCutFin (3 / 4) c
  have hy_cuts := clampedCutFin_isPartitionCuts (b := 3 / 4) (by norm_num) (by omega) c
  let u : Fin (k + 1) → ℝ := cutInit y
  have hu_rf : IsRightFixedCuts 0 (3 / 4) k u :=
    ⟨hy_cuts.1, (hy_cuts.2.2 (Fin.le_last _)).trans_eq hy_cuts.2.1,
      fun i j hij ↦ hy_cuts.2.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
  rw [halfIntegral_minSqDist_eq_sum_clamped (by omega) hcard, Fin.sum_univ_castSucc]
  refine (minRightFixedPartitionCost_le hu_rf).trans ?_
  rw [rightFixedPartitionCost_def, partitionCost_def]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
  · have h := variance_le_cell_integral hu_rf.1.ge hu_rf.2.1 hu_rf.2.2 j (c j.castSucc)
    have hs : u j.succ = y j.castSucc.succ := congrArg y (Fin.ext rfl)
    have hc : u j.castSucc = y j.castSucc.castSucc := rfl
    rw [hc, hs] at h; exact h
  · have hl : clampedCutFin (3 / 4) (S.orderEmbOfFin hcard) (Fin.last k).succ = 3 / 4 := by
      rw [show (Fin.last k).succ = Fin.last (k + 1) from Fin.ext rfl]; exact hy_cuts.2.1
    rw [hlast, hl, rightFixedCost_eq_integral hu_rf.2.1]; exact le_rfl

private lemma minRightFixedPartitionCost_antitone {m n : ℕ} (hmn : m ≤ n) :
    minRightFixedPartitionCost 0 (3 / 4) n ≤ minRightFixedPartitionCost 0 (3 / 4) m := by
  obtain ⟨u, hu⟩ := exists_isOptimalRightFixedPartition (a := 0) (b := 3 / 4)
    le_rfl (by norm_num) le_rfl m
  let u' : Fin (n + 1) → ℝ := fun j ↦
    if h : j.1 ≤ m then u ⟨j.1, by omega⟩ else u (Fin.last m)
  have hu'_rf : IsRightFixedCuts 0 (3 / 4) n u' := by
    refine ⟨by simp [u', hu.1.1], ?_, fun i j hij ↦ ?_⟩
    · dsimp only [u']; split_ifs with h
      · exact (hu.1.2.2 (Fin.le_last _)).trans hu.1.2.1
      · exact hu.1.2.1
    · dsimp only [u']; split_ifs with hi hj hj
      · exact hu.1.2.2 (Fin.mk_le_mk.mpr hij)
      · exact hu.1.2.2 (Fin.le_last _)
      · omega
      · exact le_rfl
  have hcost_eq : rightFixedPartitionCost (3 / 4) n u' = rightFixedPartitionCost (3 / 4) m u := by
    rw [rightFixedPartitionCost_def, rightFixedPartitionCost_def, partitionCost_def,
      partitionCost_def]
    have hlast_eq : u' (Fin.last n) = u (Fin.last m) := by
      dsimp only [u']; split_ifs with h
      · have hnm : n ≤ m := by simpa using h
        exact congrArg u (Fin.ext (by simp; omega))
      · rfl
    rw [hlast_eq]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin n ↦ j.1 < m)]
    have hzero : (∑ j : Fin n with ¬ j.1 < m,
        halfIntervalVariance (u' j.castSucc) (u' j.succ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hge : m ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      have hu1 : u' j.castSucc = u (Fin.last m) := by
        dsimp only [u']; split_ifs with h
        · have hj_le : j.1 ≤ m := by simpa using h
          exact congrArg u (Fin.ext (by simp; omega))
        · rfl
      have hu2 : u' j.succ = u (Fin.last m) := by
        dsimp only [u']; split_ifs with h
        · have hj1_le : j.1 + 1 ≤ m := by simpa using h
          omega
        · rfl
      rw [hu1, hu2, halfIntervalVariance_of_le le_rfl]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩) fun j hj ↦ ?_
    have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
    have h1 : j.1 ≤ m := hlt.le
    have h2 : j.1 + 1 ≤ m := hlt
    simp only [u', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
    exact congrArg₂ halfIntervalVariance (congrArg u (Fin.ext rfl)) (congrArg u (Fin.ext rfl))
  calc minRightFixedPartitionCost 0 (3 / 4) n
      ≤ rightFixedPartitionCost (3 / 4) n u' := minRightFixedPartitionCost_le hu'_rf
    _ = minRightFixedPartitionCost 0 (3 / 4) m := hcost_eq.trans hu.2

private lemma minPartitionCost_lt_minRightFixed_pred {N : ℕ} (hN : 2 ≤ N) :
    minPartitionCost 0 (3 / 4) N < minRightFixedPartitionCost 0 (3 / 4) (N - 1) := by
  obtain ⟨u, hu⟩ := exists_isOptimalRightFixedPartition (a := 0) (b := 3 / 4)
    le_rfl (by norm_num) le_rfl (N - 1)
  obtain ⟨-, hu_lt, -⟩ := strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num)
    le_rfl (by omega : 1 ≤ N - 1) hu
  have hu_opt := isOptimalPartition_of_isOptimalRightFixed hu
  let t := u (Fin.last (N - 1))
  have ht0 : 0 ≤ t := hu.1.1 ▸ hu.1.2.2 (Fin.zero_le _)
  have hle := minPartitionCost_succ_le (a := 0) (t := t) (b := 3 / 4) le_rfl ht0 hu_lt.le
    le_rfl (by omega : 1 ≤ N - 1)
  rw [show N - 1 + 1 = N by omega] at hle
  have hW_lt : halfIntervalVariance t (3 / 4) < rightFixedCost (3 / 4) t := by
    rw [rightFixedCost_eq_integral hu_lt.le]
    refine lt_of_le_of_ne (halfIntervalVariance_le_integral ht0 hu_lt le_rfl (3 / 4)) fun heq ↦ ?_
    linarith [(halfIntervalVariance_eq_integral_iff ht0 hu_lt le_rfl (3 / 4)).mp heq,
      (halfIntervalCentroid_mem_Ioo ht0 hu_lt le_rfl).2]
  have hcu : minRightFixedPartitionCost 0 (3 / 4) (N - 1) =
      minPartitionCost 0 t (N - 1) + rightFixedCost (3 / 4) t := by
    rw [← hu.2, rightFixedPartitionCost_def, hu_opt.2]
  linarith

/-- Reflecting a set $L$ across $3/4$ and taking the union yields a symmetric codebook. -/
theorem isSymmetricCodebook_mirror (L : Finset ℝ) :
    IsSymmetricCodebook (L ∪ L.image (fun x ↦ 3 / 2 - x)) := by
  rw [isSymmetricCodebook_iff]
  ext z
  simp only [Finset.mem_image, Finset.mem_union]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hw.elim (fun hL ↦ Or.inr ⟨w, hL, hwz⟩)
      (fun ⟨u, huL, huw⟩ ↦ Or.inl (by convert huL using 1; linarith)),
    fun hz ↦ hz.elim (fun hL ↦ ⟨3 / 2 - z, Or.inr ⟨z, hL, rfl⟩, by ring⟩)
      (fun ⟨u, huL, huz⟩ ↦ ⟨u, Or.inl huL, huz⟩)⟩

/-- For every $N \ge 1$, there exists a symmetric codebook of size at most $2N$ achieving
distortion at most `2 * minPartitionCost 0 (3 / 4) N`. -/
theorem exists_symmetric_codebook_even {N : ℕ} (hN : 1 ≤ N) :
    ∃ β : Finset ℝ, IsSymmetricCodebook β ∧ 1 ≤ β.card ∧ β.card ≤ 2 * N ∧
      distortionError (overlapUniformMeasure (1 / 2)) β ≤ 2 * minPartitionCost 0 (3 / 4) N := by
  obtain ⟨y, hy⟩ := exists_isOptimalPartition (a := 0) (b := 3 / 4)
    le_rfl (by norm_num) le_rfl hN
  have hsm := strictMono_of_isOptimalPartition le_rfl (by norm_num) le_rfl hN hy
  let c : Fin N → ℝ := fun j ↦ halfIntervalCentroid (y j.castSucc) (y j.succ)
  let L : Finset ℝ := Finset.univ.image c
  let β : Finset ℝ := L ∪ L.image (fun x ↦ 3 / 2 - x)
  have hsymm : IsSymmetricCodebook β := isSymmetricCodebook_mirror L
  have hcard1 : 1 ≤ β.card := Finset.one_le_card.mpr
    ⟨c ⟨0, hN⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ _))⟩
  have hcardN : β.card ≤ 2 * N := by
    calc β.card ≤ L.card + (L.image (fun x ↦ 3 / 2 - x)).card := Finset.card_union_le _ _
      _ ≤ L.card + L.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ N + N := Nat.add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
      _ = 2 * N := by omega
  refine ⟨β, hsymm, hcard1, hcardN, ?_⟩
  rw [distortionError_symmetric_eq_two_mul_halfIntegral hsymm, ← hy.2, partitionCost_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsum := sum_adjacent_fin (y := y) fun u v ↦
    intervalIntegrable_mul_halfDensity (continuous_minSqDist β) u v
  rw [hy.1.1, hy.1.2.1] at hsum; rw [← hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlt : y j.castSucc < y j.succ := hsm (Fin.castSucc_lt_succ (i := j))
  rw [halfIntervalVariance_def]; simp only [hlt, ↓reduceIte]
  refine intervalIntegral.integral_mono_on hlt.le
    (intervalIntegrable_mul_halfDensity (continuous_minSqDist β) _ _)
    (intervalIntegrable_sq_mul_halfDensity _ _ _) fun x _ ↦ ?_
  have hmem : c j ∈ β := Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ j))
  have hle := minSqDist_le hmem x
  rw [Real.norm_eq_abs, sq_abs] at hle
  exact mul_le_mul_of_nonneg_right hle (overlapUniformDensity_nonneg (by norm_num) (by norm_num) x)

/-- For every $N \ge 1$, there exists a symmetric codebook of size at most $2N + 1$ achieving
distortion at most `2 * minRightFixedPartitionCost 0 (3 / 4) N`. -/
theorem exists_symmetric_codebook_odd {N : ℕ} (hN : 1 ≤ N) :
    ∃ β : Finset ℝ, IsSymmetricCodebook β ∧ 1 ≤ β.card ∧ β.card ≤ 2 * N + 1 ∧
      distortionError (overlapUniformMeasure (1 / 2)) β ≤
        2 * minRightFixedPartitionCost 0 (3 / 4) N := by
  obtain ⟨y, hy⟩ := exists_isOptimalRightFixedPartition (a := 0) (b := 3 / 4)
    le_rfl (by norm_num) le_rfl N
  obtain ⟨hsm, hlast_lt, -⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl hN hy
  let c : Fin N → ℝ := fun j ↦ halfIntervalCentroid (y j.castSucc) (y j.succ)
  let L0 : Finset ℝ := insert (3 / 4) (Finset.univ.image c)
  let β : Finset ℝ := L0 ∪ L0.image (fun x ↦ 3 / 2 - x)
  have hsymm : IsSymmetricCodebook β := isSymmetricCodebook_mirror L0
  have h34_β : (3 / 4 : ℝ) ∈ β := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hcard1 : 1 ≤ β.card := Finset.one_le_card.mpr ⟨3 / 4, h34_β⟩
  have hsub : β ⊆ insert (3 / 4) ((Finset.univ.image c) ∪
      (Finset.univ.image c).image (fun x ↦ 3 / 2 - x)) := by
    intro z hz
    simp only [β, L0, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hz ⊢
    rcases hz with (rfl | hc) | ⟨w, rfl | hc, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hc)
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inr ⟨w, hc, rfl⟩)
  have hcardN : β.card ≤ 2 * N + 1 := by
    calc β.card ≤ (insert (3 / 4) ((Finset.univ.image c) ∪
          (Finset.univ.image c).image (fun x ↦ 3 / 2 - x))).card := Finset.card_le_card hsub
      _ ≤ ((Finset.univ.image c) ∪ (Finset.univ.image c).image (fun x ↦ 3 / 2 - x)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((Finset.univ.image c).card +
            ((Finset.univ.image c).image (fun x ↦ 3 / 2 - x)).card) + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (N + N) + 1 := Nat.add_le_add_right (Nat.add_le_add
          (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (Finset.card_image_le.trans (by simp)))) 1
      _ = 2 * N + 1 := by omega
  refine ⟨β, hsymm, hcard1, hcardN, ?_⟩
  rw [distortionError_symmetric_eq_two_mul_halfIntegral hsymm, ← hy.2, rightFixedPartitionCost_def,
    partitionCost_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_halfDensity (continuous_minSqDist β) 0 (y (Fin.last N)))
    (intervalIntegrable_mul_halfDensity (continuous_minSqDist β) (y (Fin.last N)) (3 / 4))).symm]
  refine add_le_add ?_ ?_
  · have hsum := sum_adjacent_fin (y := y) fun u v ↦
      intervalIntegrable_mul_halfDensity (continuous_minSqDist β) u v
    rw [hy.1.1] at hsum; rw [← hsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlt : y j.castSucc < y j.succ := hsm (Fin.castSucc_lt_succ (i := j))
    rw [halfIntervalVariance_def]; simp only [hlt, ↓reduceIte]
    refine intervalIntegral.integral_mono_on hlt.le
      (intervalIntegrable_mul_halfDensity (continuous_minSqDist β) _ _)
      (intervalIntegrable_sq_mul_halfDensity _ _ _) fun x _ ↦ ?_
    have hmem : c j ∈ β := Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ j)))
    have hle := minSqDist_le hmem x
    rw [Real.norm_eq_abs, sq_abs] at hle
    exact mul_le_mul_of_nonneg_right hle
      (overlapUniformDensity_nonneg (by norm_num) (by norm_num) x)
  · rw [rightFixedCost_eq_integral hlast_lt.le]
    refine intervalIntegral.integral_mono_on hlast_lt.le
      (intervalIntegrable_mul_halfDensity (continuous_minSqDist β) _ _)
      (intervalIntegrable_sq_mul_halfDensity _ _ _) fun x _ ↦ ?_
    have hle := minSqDist_le h34_β x
    rw [Real.norm_eq_abs, sq_abs] at hle
    exact mul_le_mul_of_nonneg_right hle
      (overlapUniformDensity_nonneg (by norm_num) (by norm_num) x)

private lemma card_filter_le_three_fourths {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) :
    α.card = (if (3 / 4 : ℝ) ∈ α then 1 else 0) + 2 * (α.filter (· < (3 / 4 : ℝ))).card ∧
      (α.filter (· ≤ (3 / 4 : ℝ))).card =
        (α.filter (· < (3 / 4 : ℝ))).card + (if (3 / 4 : ℝ) ∈ α then 1 else 0) := by
  have hdisj_lt_eq : Disjoint (α.filter (· < (3 / 4 : ℝ))) (α.filter (· = (3 / 4 : ℝ))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
  have hunion_le : α.filter (· ≤ (3 / 4 : ℝ)) =
      α.filter (· < (3 / 4 : ℝ)) ∪ α.filter (· = (3 / 4 : ℝ)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]; constructor
    · rintro ⟨hx, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl ⟨hx, hlt⟩
    · rintro (⟨hx, hlt⟩ | ⟨hx, rfl⟩)
      · exact ⟨hx, hlt.le⟩
      · exact ⟨hx, le_rfl⟩
  have hcard_eq : (α.filter (· = (3 / 4 : ℝ))).card = if (3 / 4 : ℝ) ∈ α then 1 else 0 := by
    by_cases h34 : (3 / 4 : ℝ) ∈ α
    · have hf : α.filter (· = (3 / 4 : ℝ)) = {3 / 4} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h34, h⟩⟩
      simp [hf, h34]
    · have hf : α.filter (· = (3 / 4 : ℝ)) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hx hxeq ↦ h34 (hxeq ▸ hx)
      simp [hf, h34]
  have hunion_all : α = α.filter (· ≤ (3 / 4 : ℝ)) ∪ α.filter ((3 / 4 : ℝ) < ·) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (le_or_gt x (3 / 4)).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj_all : Disjoint (α.filter (· ≤ (3 / 4 : ℝ))) (α.filter ((3 / 4 : ℝ) < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
  have hle_card : (α.filter (· ≤ (3 / 4 : ℝ))).card =
      (α.filter (· < (3 / 4 : ℝ))).card + (if (3 / 4 : ℝ) ∈ α then 1 else 0) := by
    rw [hunion_le, Finset.card_union_of_disjoint hdisj_lt_eq, hcard_eq]
  have hall_card : α.card = (α.filter (· ≤ (3 / 4 : ℝ))).card +
      (α.filter ((3 / 4 : ℝ) < ·)).card := by
    conv_lhs => rw [hunion_all]
    exact Finset.card_union_of_disjoint hdisj_all
  rw [← isSymmetricCodebook_left_right_card hsymm, hle_card] at hall_card
  exact ⟨by omega, hle_card⟩

private lemma halfIntegral_minSqDist_symmetric {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) :
    ∫ x in (0 : ℝ)..(3 / 4), minSqDist α x * overlapUniformDensity (1 / 2) x =
      ∫ x in (0 : ℝ)..(3 / 4),
        minSqDist (α.filter (· ≤ (3 / 4 : ℝ))) x * overlapUniformDensity (1 / 2) x := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hx
  rw [minSqDist_symmetric_eq_left hsymm hx.2]

private lemma singleton_three_fourths_gt_minPartitionCost {N : ℕ} (hN : 1 ≤ N) :
    minPartitionCost 0 (3 / 4) N <
      ∫ x in (0 : ℝ)..(3 / 4),
        minSqDist ({3 / 4} : Finset ℝ) x * overlapUniformDensity (1 / 2) x := by
  have hrf : ∫ x in (0 : ℝ)..(3 / 4),
        minSqDist ({3 / 4} : Finset ℝ) x * overlapUniformDensity (1 / 2) x =
      rightFixedCost (3 / 4) 0 := by
    rw [rightFixedCost_eq_integral (by norm_num)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [minSqDist_singleton, Real.norm_eq_abs, sq_abs]
  have hlt_w : halfIntervalVariance 0 (3 / 4) < rightFixedCost (3 / 4) 0 := by
    rw [rightFixedCost_eq_integral (by norm_num)]
    refine lt_of_le_of_ne (halfIntervalVariance_le_integral le_rfl (by norm_num) le_rfl (3 / 4))
      fun heq ↦ ?_
    linarith [(halfIntervalVariance_eq_integral_iff le_rfl (by norm_num) le_rfl (3 / 4)).mp heq,
      (halfIntervalCentroid_mem_Ioo le_rfl (by norm_num) le_rfl).2]
  have hanti : minPartitionCost 0 (3 / 4) N ≤ halfIntervalVariance 0 (3 / 4) := by
    rw [← minPartitionCost_one (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact minPartitionCost_antitone le_rfl (by norm_num) le_rfl le_rfl hN
  linarith

/-- Every optimal symmetric $2N$-means ($N \ge 2$) for `overlapUniformMeasure (1 / 2)` avoids
$3/4$, has $N$ points strictly below $3/4$, and equals the conditional centroids of an optimal
$N$-interval partition of $[0, 3/4]$. -/
theorem optimalSymmetric_even_partition {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N) α) :
    (3 / 4 : ℝ) ∉ α ∧
    ∃ (hcard : (α.filter (· < (3 / 4 : ℝ))).card = N) (y : Fin (N + 1) → ℝ),
      IsOptimalPartition 0 (3 / 4) N y ∧
      ∀ j : Fin N, (α.filter (· < (3 / 4 : ℝ))).orderEmbOfFin hcard j =
        halfIntervalCentroid (y j.castSucc) (y j.succ) := by
  rcases hopt with ⟨hsymm, hcard1, hcardN, hmin⟩
  obtain ⟨β, hβsym, hβ1, hβN, hβdist⟩ := exists_symmetric_codebook_even (by omega : 1 ≤ N)
  have hdist_le : distortionError (overlapUniformMeasure (1 / 2)) α ≤
      2 * minPartitionCost 0 (3 / 4) N := (hmin β hβsym hβ1 hβN).trans hβdist
  rw [distortionError_symmetric_eq_two_mul_halfIntegral hsymm,
    halfIntegral_minSqDist_symmetric hsymm] at hdist_le
  set S := α.filter (· ≤ (3 / 4 : ℝ))
  set L := α.filter (· < (3 / 4 : ℝ))
  have hhalf_le : ∫ x in (0 : ℝ)..(3 / 4), minSqDist S x * overlapUniformDensity (1 / 2) x ≤
      minPartitionCost 0 (3 / 4) N := by linarith
  obtain ⟨hcard_eq, hle_card⟩ := card_filter_le_three_fourths hsymm
  change α.card = (if (3 / 4 : ℝ) ∈ α then 1 else 0) + 2 * L.card at hcard_eq
  change S.card = L.card + (if (3 / 4 : ℝ) ∈ α then 1 else 0) at hle_card
  have h34_not : (3 / 4 : ℝ) ∉ α := by
    intro h34
    simp only [h34, ↓reduceIte] at hcard_eq hle_card
    have hL_le : L.card ≤ N - 1 := by omega
    have h34_last : S.orderEmbOfFin hle_card (Fin.last L.card) = 3 / 4 := by
      have hle_last := (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem S hle_card (Fin.last L.card))).2
      have h34_S : (3 / 4 : ℝ) ∈ S := Finset.mem_filter.mpr ⟨h34, le_rfl⟩
      obtain ⟨i, hi⟩ : (3 / 4 : ℝ) ∈ Set.range (S.orderEmbOfFin hle_card) := by
        rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
      have hge := hi ▸ (S.orderEmbOfFin hle_card).monotone (Fin.le_last i)
      linarith
    linarith [halfIntegral_minSqDist_ge_minRightFixed hle_card h34_last,
      minRightFixedPartitionCost_antitone hL_le, minPartitionCost_lt_minRightFixed_pred hN]
  have hSL : S = L := by
    ext x; simp only [S, L, Finset.mem_filter]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_le_of_ne hle fun h ↦ h34_not (h ▸ hx)⟩,
      fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩
  simp only [h34_not, ↓reduceIte, zero_add] at hcard_eq
  have hL_pos : 1 ≤ L.card := by omega
  have hL_le : L.card ≤ N := by omega
  have hL_eq : L.card = N := by
    by_contra hne
    have hlt : L.card < N := lt_of_le_of_ne hL_le hne
    rw [hSL] at hhalf_le
    linarith [halfIntegral_minSqDist_ge_minPartitionCost hL_pos (rfl : L.card = L.card),
      minPartitionCost_succ_lt (a := 0) (b := 3 / 4) le_rfl (by norm_num) le_rfl hL_pos,
      minPartitionCost_antitone (a := 0) (b := 3 / 4) le_rfl (by norm_num) le_rfl
        (by omega : 1 ≤ L.card + 1) hlt]
  set y := clampedCutFin (3 / 4) (L.orderEmbOfFin hL_eq)
  have hy_cuts := clampedCutFin_isPartitionCuts (b := 3 / 4) (by norm_num) (by omega)
    (L.orderEmbOfFin hL_eq)
  have hsum_eq := halfIntegral_minSqDist_eq_sum_clamped (by omega : 1 ≤ N) hL_eq
  rw [hSL] at hhalf_le
  have hge_term : ∀ j : Fin N, halfIntervalVariance (y j.castSucc) (y j.succ) ≤
      ∫ x in (y j.castSucc)..(y j.succ),
        (x - L.orderEmbOfFin hL_eq j) ^ 2 * overlapUniformDensity (1 / 2) x := fun j ↦
    variance_le_cell_integral hy_cuts.1.ge hy_cuts.2.1.le hy_cuts.2.2 j _
  have hopt_y : IsOptimalPartition 0 (3 / 4) N y :=
    ⟨hy_cuts, le_antisymm (by rw [partitionCost_def]; exact
      (Finset.sum_le_sum fun i _ ↦ hge_term i).trans (hsum_eq ▸ hhalf_le))
      (minPartitionCost_le hy_cuts)⟩
  refine ⟨h34_not, hL_eq, y, hopt_y, fun j ↦ ?_⟩
  have hsm_y := strictMono_of_isOptimalPartition le_rfl (by norm_num) le_rfl (by omega) hopt_y
  have hsum_eq' : ∑ i : Fin N, halfIntervalVariance (y i.castSucc) (y i.succ) =
      ∑ i : Fin N, ∫ x in (y i.castSucc)..(y i.succ),
        (x - L.orderEmbOfFin hL_eq i) ^ 2 * overlapUniformDensity (1 / 2) x := by
    have h1 := hopt_y.2; rw [partitionCost_def] at h1
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge_term i]
  have hdiff0 : ∑ i : Fin N, ((∫ x in (y i.castSucc)..(y i.succ),
        (x - L.orderEmbOfFin hL_eq i) ^ 2 * overlapUniformDensity (1 / 2) x) -
      halfIntervalVariance (y i.castSucc) (y i.succ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq', sub_self]
  have hj_eq : halfIntervalVariance (y j.castSucc) (y j.succ) =
      ∫ x in (y j.castSucc)..(y j.succ),
        (x - L.orderEmbOfFin hL_eq j) ^ 2 * overlapUniformDensity (1 / 2) x := by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hge_term i)).mp
      hdiff0 j (Finset.mem_univ j)]
  exact (halfIntervalVariance_eq_integral_iff (hy_cuts.1 ▸ hy_cuts.2.2 (Fin.zero_le _))
    (hsm_y (Fin.castSucc_lt_succ (i := j)))
    ((hy_cuts.2.2 (Fin.le_last _)).trans_eq hy_cuts.2.1) _).mp hj_eq

/-- Every optimal symmetric $(2N + 1)$-means ($N \ge 2$) for `overlapUniformMeasure (1 / 2)`
contains $3/4$, has $N$ points strictly below $3/4$, and equals the conditional centroids of an
optimal right-fixed $N$-interval partition of $[0, 3/4]$. -/
theorem optimalSymmetric_odd_partition {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N + 1) α) :
    (3 / 4 : ℝ) ∈ α ∧
    ∃ (hcard : (α.filter (· < (3 / 4 : ℝ))).card = N) (y : Fin (N + 1) → ℝ),
      IsOptimalRightFixedPartition 0 (3 / 4) N y ∧
      ∀ j : Fin N, (α.filter (· < (3 / 4 : ℝ))).orderEmbOfFin hcard j =
        halfIntervalCentroid (y j.castSucc) (y j.succ) := by
  rcases hopt with ⟨hsymm, hcard1, hcardN, hmin⟩
  obtain ⟨β, hβsym, hβ1, hβN, hβdist⟩ := exists_symmetric_codebook_odd (by omega : 1 ≤ N)
  have hdist_le : distortionError (overlapUniformMeasure (1 / 2)) α ≤
      2 * minRightFixedPartitionCost 0 (3 / 4) N := (hmin β hβsym hβ1 hβN).trans hβdist
  rw [distortionError_symmetric_eq_two_mul_halfIntegral hsymm,
    halfIntegral_minSqDist_symmetric hsymm] at hdist_le
  set S := α.filter (· ≤ (3 / 4 : ℝ))
  set L := α.filter (· < (3 / 4 : ℝ))
  have hhalf_le : ∫ x in (0 : ℝ)..(3 / 4), minSqDist S x * overlapUniformDensity (1 / 2) x ≤
      minRightFixedPartitionCost 0 (3 / 4) N := by linarith
  obtain ⟨hcard_eq, hle_card⟩ := card_filter_le_three_fourths hsymm
  change α.card = (if (3 / 4 : ℝ) ∈ α then 1 else 0) + 2 * L.card at hcard_eq
  change S.card = L.card + (if (3 / 4 : ℝ) ∈ α then 1 else 0) at hle_card
  have h34_mem : (3 / 4 : ℝ) ∈ α := by
    by_contra h34_not
    simp only [h34_not, ↓reduceIte, zero_add] at hcard_eq hle_card
    have hL_pos : 1 ≤ L.card := by omega
    have hL_le : L.card ≤ N := by omega
    have hSL : S = L := by
      ext x; simp only [S, L, Finset.mem_filter]
      exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_le_of_ne hle fun h ↦ h34_not (h ▸ hx)⟩,
        fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩
    rw [hSL] at hhalf_le
    linarith [halfIntegral_minSqDist_ge_minPartitionCost hL_pos (rfl : L.card = L.card),
      minPartitionCost_antitone (a := 0) (b := 3 / 4) le_rfl (by norm_num) le_rfl hL_pos hL_le,
      minRightFixedPartitionCost_lt_minPartitionCost (a := 0) (b := 3 / 4)
        le_rfl (by norm_num) le_rfl (by omega : 1 ≤ N)]
  simp only [h34_mem, ↓reduceIte] at hcard_eq hle_card
  have hL_le : L.card ≤ N := by omega
  have hL_pos : 1 ≤ L.card := by
    by_contra hL0
    have hS_eq : S = {3 / 4} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨h34_mem, le_rfl⟩, fun x hx ↦ by
        have hx' := Finset.mem_filter.mp hx
        rcases eq_or_lt_of_le hx'.2 with rfl | hlt
        · rfl
        · have : 0 < L.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx'.1, hlt⟩⟩
          omega⟩
    rw [hS_eq] at hhalf_le
    linarith [singleton_three_fourths_gt_minPartitionCost (by omega : 1 ≤ N),
      minRightFixedPartitionCost_lt_minPartitionCost (a := 0) (b := 3 / 4)
        le_rfl (by norm_num) le_rfl (by omega : 1 ≤ N)]
  have h34_last : S.orderEmbOfFin hle_card (Fin.last L.card) = 3 / 4 := by
    have hle_last := (Finset.mem_filter.mp
      (Finset.orderEmbOfFin_mem S hle_card (Fin.last L.card))).2
    have h34_S : (3 / 4 : ℝ) ∈ S := Finset.mem_filter.mpr ⟨h34_mem, le_rfl⟩
    obtain ⟨i, hi⟩ : (3 / 4 : ℝ) ∈ Set.range (S.orderEmbOfFin hle_card) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    have hge := hi ▸ (S.orderEmbOfFin hle_card).monotone (Fin.le_last i)
    linarith
  have hL_eq : L.card = N := by
    by_contra hne
    have hlt : L.card < N := lt_of_le_of_ne hL_le hne
    obtain ⟨u, hu⟩ := exists_isOptimalRightFixedPartition (a := 0) (b := 3 / 4)
      le_rfl (by norm_num) le_rfl L.card
    obtain ⟨hsm_u, hu_lt, -⟩ :=
      strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl hL_pos hu
    have hu_opt := isOptimalPartition_of_isOptimalRightFixed hu
    have h0_lt : 0 < u (Fin.last L.card) := by
      rw [← hu.1.1]; exact hsm_u (Fin.mk_lt_mk.mpr hL_pos)
    have hcu : minRightFixedPartitionCost 0 (3 / 4) L.card =
        minPartitionCost 0 (u (Fin.last L.card)) L.card +
          rightFixedCost (3 / 4) (u (Fin.last L.card)) := by
      rw [← hu.2, rightFixedPartitionCost_def, hu_opt.2]
    linarith [halfIntegral_minSqDist_ge_minRightFixed hle_card h34_last,
      minPartitionCost_succ_lt (a := 0) (b := u (Fin.last L.card)) le_rfl h0_lt hu_lt.le hL_pos,
      minRightFixedPartitionCost_le_add (a := 0) (t := u (Fin.last L.card)) (b := 3 / 4)
        le_rfl h0_lt.le hu_lt.le le_rfl (by omega : 1 ≤ L.card + 1),
      minRightFixedPartitionCost_antitone (by omega : L.card + 1 ≤ N)]
  have hS_N1 : S.card = N + 1 := by omega
  have h34_lastN : S.orderEmbOfFin hS_N1 (Fin.last N) = 3 / 4 := by
    convert h34_last using 1; subst hL_eq; rfl
  set cS := S.orderEmbOfFin hS_N1
  set cL := L.orderEmbOfFin hL_eq
  have hcS_eq_cL : ∀ j : Fin N, cS j.castSucc = cL j := by
    have hL_mem : ∀ j : Fin N, cS j.castSucc ∈ L := fun j ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS_N1 j.castSucc)).1,
        h34_lastN ▸ cS.strictMono (Fin.castSucc_lt_last j)⟩
    have hfun := Finset.orderEmbOfFin_unique hL_eq hL_mem
      (cS.strictMono.comp fun _ _ h ↦ h)
    exact fun j ↦ congrFun hfun j
  set y := clampedCutFin (3 / 4) cS
  have hy_cuts := clampedCutFin_isPartitionCuts (b := 3 / 4) (by norm_num) (by omega) cS
  set u : Fin (N + 1) → ℝ := cutInit y
  have hu_rf : IsRightFixedCuts 0 (3 / 4) N u :=
    ⟨hy_cuts.1, (hy_cuts.2.2 (Fin.le_last _)).trans_eq hy_cuts.2.1,
      fun i j hij ↦ hy_cuts.2.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
  have hsum_eq := halfIntegral_minSqDist_eq_sum_clamped (by omega : 1 ≤ N + 1) hS_N1
  rw [Fin.sum_univ_castSucc] at hsum_eq
  have hge_term : ∀ j : Fin N, halfIntervalVariance (u j.castSucc) (u j.succ) ≤
      ∫ x in (y j.castSucc.castSucc)..(y j.castSucc.succ),
        (x - cS j.castSucc) ^ 2 * overlapUniformDensity (1 / 2) x := fun j ↦ by
    have h := variance_le_cell_integral hu_rf.1.ge hu_rf.2.1 hu_rf.2.2 j (cS j.castSucc)
    have hs : u j.succ = y j.castSucc.succ := congrArg y (Fin.ext rfl)
    rwa [hs] at h
  have hlast_eq : rightFixedCost (3 / 4) (u (Fin.last N)) =
      ∫ x in (y (Fin.last N).castSucc)..(y (Fin.last N).succ),
        (x - cS (Fin.last N)) ^ 2 * overlapUniformDensity (1 / 2) x := by
    have hl : y (Fin.last N).succ = 3 / 4 := by
      rw [show (Fin.last N).succ = Fin.last (N + 1) from Fin.ext rfl]; exact hy_cuts.2.1
    rw [hl, h34_lastN, rightFixedCost_eq_integral hu_rf.2.1]; rfl
  have hopt_u : IsOptimalRightFixedPartition 0 (3 / 4) N u := by
    refine ⟨hu_rf, le_antisymm ?_ (minRightFixedPartitionCost_le hu_rf)⟩
    rw [rightFixedPartitionCost_def, partitionCost_def]
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hge_term j]
  refine ⟨h34_mem, hL_eq, u, hopt_u, fun j ↦ ?_⟩
  obtain ⟨hsm_u, -, -⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl (by omega) hopt_u
  have hsum_eq' : ∑ i : Fin N, halfIntervalVariance (u i.castSucc) (u i.succ) =
      ∑ i : Fin N, ∫ x in (y i.castSucc.castSucc)..(y i.castSucc.succ),
        (x - cS i.castSucc) ^ 2 * overlapUniformDensity (1 / 2) x := by
    have h1 := hopt_u.2; rw [rightFixedPartitionCost_def, partitionCost_def] at h1
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge_term i]
  have hdiff0 : ∑ i : Fin N, ((∫ x in (y i.castSucc.castSucc)..(y i.castSucc.succ),
        (x - cS i.castSucc) ^ 2 * overlapUniformDensity (1 / 2) x) -
      halfIntervalVariance (u i.castSucc) (u i.succ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq', sub_self]
  have hj_eq : halfIntervalVariance (u j.castSucc) (u j.succ) =
      ∫ x in (u j.castSucc)..(u j.succ),
        (x - cL j) ^ 2 * overlapUniformDensity (1 / 2) x := by
    have h0 := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ sub_nonneg.mpr (hge_term i)).mp hdiff0 j (Finset.mem_univ j))
    have hs : u j.succ = y j.castSucc.succ := congrArg y (Fin.ext rfl)
    have hc : u j.castSucc = y j.castSucc.castSucc := rfl
    rw [← hcS_eq_cL j, hc, hs]; exact h0.symm
  exact (halfIntervalVariance_eq_integral_iff (hu_rf.1 ▸ hu_rf.2.2 (Fin.zero_le _))
    (hsm_u (Fin.castSucc_lt_succ (i := j)))
    ((hu_rf.2.2 (Fin.le_last _)).trans hu_rf.2.1) (cL j)).mp hj_eq

private lemma card_filter_Icc_Ioo_of_centroids {α : Finset ℝ} {N : ℕ} {y : Fin (N + 1) → ℝ}
    (hcard : (α.filter (· < (3 / 4 : ℝ))).card = N)
    (hy0 : 0 ≤ y 0) (hy34 : y (Fin.last N) ≤ 3 / 4) (hsm : StrictMono y)
    (hc : ∀ j : Fin N, (α.filter (· < (3 / 4 : ℝ))).orderEmbOfFin hcard j =
      halfIntervalCentroid (y j.castSucc) (y j.succ)) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card =
      (Finset.univ.filter fun j : Fin N ↦
        halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2).card ∧
    (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card =
      (Finset.univ.filter fun j : Fin N ↦
        (1 / 2 : ℝ) < halfIntervalCentroid (y j.castSucc) (y j.succ)).card := by
  let L := α.filter (· < (3 / 4 : ℝ))
  let c := L.orderEmbOfFin hcard
  have hL_pos : ∀ x ∈ L, 0 ≤ x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ : x ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hx
    rw [hc j]
    have h0 : 0 ≤ y j.castSucc := hy0.trans (hsm.monotone (Fin.zero_le _))
    exact h0.trans (halfIntervalCentroid_mem_Ioo h0 (hsm (Fin.castSucc_lt_succ (i := j)))
      ((hsm.monotone (Fin.le_last _)).trans hy34)).1.le
  have hf : ∀ (p : ℝ → Prop) [DecidablePred p], (∀ x, p x → x < 3 / 4) →
      α.filter p = L.filter p := fun p _ hp ↦ by
    ext x; simp only [L, Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨hx, hp x h⟩, h⟩, fun ⟨⟨hx, _⟩, h⟩ ↦ ⟨hx, h⟩⟩
  constructor
  · rw [hf _ (fun _ h ↦ by linarith [h.2])]
    refine (Finset.card_bij (fun (j : Fin N) _ ↦ c j) ?_
      (fun _ _ _ _ h ↦ c.injective h) ?_).symm
    · intro j hj
      have hmem := Finset.orderEmbOfFin_mem L hcard j
      exact Finset.mem_filter.mpr ⟨hmem, hL_pos _ hmem,
        (hc j).symm ▸ (Finset.mem_filter.mp hj).2⟩
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨j, hj⟩ : x ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hx'.1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hc j) ▸ hj.symm ▸ hx'.2.2⟩, hj⟩
  · rw [hf _ (fun _ h ↦ h.2)]
    refine (Finset.card_bij (fun (j : Fin N) _ ↦ c j) ?_
      (fun _ _ _ _ h ↦ c.injective h) ?_).symm
    · intro j hj
      have hmem := Finset.orderEmbOfFin_mem L hcard j
      exact Finset.mem_filter.mpr ⟨hmem, (hc j).symm ▸ (Finset.mem_filter.mp hj).2,
        (Finset.mem_filter.mp hmem).2⟩
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨j, hj⟩ : x ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hx'.1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hc j) ▸ hj.symm ▸ hx'.2.1⟩, hj⟩

/-- **Lemma 4.4**: For any even $n = 2N \ge 4$, if $\alpha_n$ and
$\alpha_{n+2}$ are optimal symmetric $n$-means and $(n + 2)$-means for
`overlapUniformMeasure (1 / 2)`, with $k = \mathrm{card}(\alpha_n \cap [0, 1/2])$ and
$m = \mathrm{card}(\alpha_n \cap (1/2, 3/4))$, then either
$(\mathrm{card}(\alpha_{n+2} \cap [0, 1/2]), \mathrm{card}(\alpha_{n+2} \cap (1/2, 3/4))) =
(k + 1, m)$ or $(k, m + 1)$. -/
theorem lemma24_interlacing {N : ℕ} (hN : 2 ≤ N) {α₁ α₂ : Finset ℝ}
    (hopt₁ : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N) α₁)
    (hopt₂ : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * (N + 1)) α₂) :
    let k₁ := (α₁.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m₁ := (α₁.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    let k₂ := (α₂.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m₂ := (α₂.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    (k₂ = k₁ + 1 ∧ m₂ = m₁) ∨ (k₂ = k₁ ∧ m₂ = m₁ + 1) := by
  intro k₁ m₁ k₂ m₂
  obtain ⟨-, hcard₁, y, hy, hc₁⟩ := optimalSymmetric_even_partition hN hopt₁
  obtain ⟨-, hcard₂, z, hz, hc₂⟩ := optimalSymmetric_even_partition (by omega : 2 ≤ N + 1) hopt₂
  obtain ⟨hk₁, hm₁⟩ := card_filter_Icc_Ioo_of_centroids hcard₁ hy.1.1.ge hy.1.2.1.le
    (strictMono_of_isOptimalPartition le_rfl (by norm_num) le_rfl (by omega) hy) hc₁
  obtain ⟨hk₂, hm₂⟩ := card_filter_Icc_Ioo_of_centroids hcard₂ hz.1.1.ge hz.1.2.1.le
    (strictMono_of_isOptimalPartition le_rfl (by norm_num) le_rfl (by omega) hz) hc₂
  dsimp only [k₁, m₁, k₂, m₂]
  rw [hk₁, hm₁, hk₂, hm₂]
  exact interlacing_count_step (1 / 2)
    (strict_interlacing_optimalPartition le_rfl (by norm_num) le_rfl (by omega) hy hz).2.2

/-- **Lemma 4.5**: For any odd $n = 2N + 1 \ge 5$, if $\alpha_n$ and
$\alpha_{n+2}$ are optimal symmetric $n$-means and $(n + 2)$-means for
`overlapUniformMeasure (1 / 2)`, with $k = \mathrm{card}(\alpha_n \cap [0, 1/2])$ and
$m = \mathrm{card}(\alpha_n \cap (1/2, 3/4))$, then either
$(\mathrm{card}(\alpha_{n+2} \cap [0, 1/2]), \mathrm{card}(\alpha_{n+2} \cap (1/2, 3/4))) =
(k + 1, m)$ or $(k, m + 1)$. -/
theorem lemma25_interlacing {N : ℕ} (hN : 2 ≤ N) {α₁ α₂ : Finset ℝ}
    (hopt₁ : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N + 1) α₁)
    (hopt₂ : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * (N + 1) + 1) α₂) :
    let k₁ := (α₁.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m₁ := (α₁.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    let k₂ := (α₂.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m₂ := (α₂.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    (k₂ = k₁ + 1 ∧ m₂ = m₁) ∨ (k₂ = k₁ ∧ m₂ = m₁ + 1) := by
  intro k₁ m₁ k₂ m₂
  obtain ⟨-, hcard₁, y, hy, hc₁⟩ := optimalSymmetric_odd_partition hN hopt₁
  obtain ⟨-, hcard₂, z, hz, hc₂⟩ := optimalSymmetric_odd_partition (by omega : 2 ≤ N + 1) hopt₂
  obtain ⟨hsm_y, -, -⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl (by omega) hy
  obtain ⟨hsm_z, -, -⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl (by omega) hz
  obtain ⟨hk₁, hm₁⟩ := card_filter_Icc_Ioo_of_centroids hcard₁ hy.1.1.ge hy.1.2.1 hsm_y hc₁
  obtain ⟨hk₂, hm₂⟩ := card_filter_Icc_Ioo_of_centroids hcard₂ hz.1.1.ge hz.1.2.1 hsm_z hc₂
  dsimp only [k₁, m₁, k₂, m₂]
  rw [hk₁, hm₁, hk₂, hm₂]
  exact interlacing_count_step (1 / 2)
    (strict_interlacing_optimalRightFixed le_rfl (by norm_num) le_rfl (by omega) hy hz).2.2

/-- Exact distortion equality for an optimal symmetric $(2N)$-means ($N \ge 2$):
$V(P; \alpha) = 2 \cdot \mathrm{minPartitionCost}\ 0\ (3/4)\ N$. -/
theorem distortionError_optimalSymmetric_even_eq {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N) α) :
    distortionError (overlapUniformMeasure (1 / 2)) α = 2 * minPartitionCost 0 (3 / 4) N := by
  obtain ⟨h34, hcard, -, -, -⟩ := optimalSymmetric_even_partition hN hopt
  obtain ⟨β, hβsym, hβ1, hβN, hβdist⟩ := exists_symmetric_codebook_even (by omega : 1 ≤ N)
  have hle : distortionError (overlapUniformMeasure (1 / 2)) α ≤
      2 * minPartitionCost 0 (3 / 4) N := (hopt.2.2.2 β hβsym hβ1 hβN).trans hβdist
  have hS : α.filter (· ≤ (3 / 4 : ℝ)) = α.filter (· < (3 / 4 : ℝ)) := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hxle⟩ ↦ ⟨hx, lt_of_le_of_ne hxle fun h ↦ h34 (h ▸ hx)⟩,
      fun ⟨hx, hxlt⟩ ↦ ⟨hx, hxlt.le⟩⟩
  have hge : minPartitionCost 0 (3 / 4) N ≤
      ∫ x in (0 : ℝ)..(3 / 4), minSqDist α x * overlapUniformDensity (1 / 2) x := by
    rw [halfIntegral_minSqDist_symmetric hopt.1, hS]
    exact halfIntegral_minSqDist_ge_minPartitionCost (by omega : 1 ≤ N) hcard
  rw [distortionError_symmetric_eq_two_mul_halfIntegral hopt.1] at hle ⊢
  linarith

/-- Exact distortion equality for an optimal symmetric $(2N + 1)$-means ($N \ge 2$):
$V(P; \alpha) = 2 \cdot \mathrm{minRightFixedPartitionCost}\ 0\ (3/4)\ N$. -/
theorem distortionError_optimalSymmetric_odd_eq {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N + 1) α) :
    distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * minRightFixedPartitionCost 0 (3 / 4) N := by
  obtain ⟨h34, hcard, -, -, -⟩ := optimalSymmetric_odd_partition hN hopt
  obtain ⟨β, hβsym, hβ1, hβN, hβdist⟩ := exists_symmetric_codebook_odd (by omega : 1 ≤ N)
  have hle : distortionError (overlapUniformMeasure (1 / 2)) α ≤
      2 * minRightFixedPartitionCost 0 (3 / 4) N := (hopt.2.2.2 β hβsym hβ1 hβN).trans hβdist
  have hle_card : (α.filter (· ≤ (3 / 4 : ℝ))).card = N + 1 := by
    have h := (card_filter_le_three_fourths hopt.1).2
    simp only [h34, ↓reduceIte] at h; rw [hcard] at h; exact h
  have hlast : (α.filter (· ≤ (3 / 4 : ℝ))).orderEmbOfFin hle_card (Fin.last N) = 3 / 4 := by
    set S := α.filter (· ≤ (3 / 4 : ℝ))
    have hle_last := (Finset.mem_filter.mp
      (Finset.orderEmbOfFin_mem S hle_card (Fin.last N))).2
    have h34_S : (3 / 4 : ℝ) ∈ S := Finset.mem_filter.mpr ⟨h34, le_rfl⟩
    obtain ⟨i, hi⟩ : (3 / 4 : ℝ) ∈ Set.range (S.orderEmbOfFin hle_card) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    have hge := hi ▸ (S.orderEmbOfFin hle_card).monotone (Fin.le_last i)
    linarith
  have hge : minRightFixedPartitionCost 0 (3 / 4) N ≤
      ∫ x in (0 : ℝ)..(3 / 4), minSqDist α x * overlapUniformDensity (1 / 2) x := by
    rw [halfIntegral_minSqDist_symmetric hopt.1]
    exact halfIntegral_minSqDist_ge_minRightFixed hle_card hlast
  rw [distortionError_symmetric_eq_two_mul_halfIntegral hopt.1] at hle ⊢
  linarith

end Papers.arxiv_2207_14152
