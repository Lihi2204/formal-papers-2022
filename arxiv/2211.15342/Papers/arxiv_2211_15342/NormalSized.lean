module

/- Source paper attribution (adapted work):
Title: Normal-sized hypercuboids in a given hypercube
Authors: Takashi Hirotsu
Source: arXiv:2211.15342 (v4), https://arxiv.org/abs/2211.15342
Copyright: Copyright (c) 2022 Takashi Hirotsu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2211_15342.Grid

import Papers.arxiv_2211_15342.Identities

/-!
# Normal-Sized Hypercuboids and Hypercubes in a Given Hypercube

This module proves the main theorems of Takashi Hirotsu, *Normal-sized hypercuboids in a given
hypercube* (`arXiv:2211.15342v4`), establishing the exact asymptotic volume ratios and edge-length
ratios of grid sub-hypercuboids and sub-hypercubes inside an arbitrary $n$-dimensional Euclidean
hypercube $H \subset \mathbb{R}^n$:

* **Normal-sized hypercuboids ($q_n = 1 / 3^n$)**: closed forms for $q_n(m)$, convergence
  $q_n(m) \to 1 / 3^n$ as $m \to \infty$, volume evaluation and ratio for any normal-sized
  hypercuboid, and existence of normal-sized hypercuboids inside $H$.
* **Normal-sized hypercubes ($r_n = 1 / \binom{2n + 1}{n}$) and the planar $1 / 10$ evaluation**:
  binomial-expanded finite-$m$ formula for $r_n(m)$, convergence
  $r_n(m) \to 1 / \binom{2n + 1}{n}$ as $m \to \infty$, specialization $r_2 = 1 / 10$ for squares
  in $\mathbb{R}^2$, volume evaluation and ratio, and existence of normal-sized hypercubes inside
  $H$.
* **High-dimensional edge-length ratio ($\sqrt[n]{r_n} \to 1 / 4$)**: reciprocal $n$-th root
  formula $1 / r_n^{1/n} = \binom{2n + 1}{n}^{1/n}$, geometric edge-length ratio identity
  $\mathrm{edgeLength}(K) / \mathrm{edgeLength}(H) = r_n^{1/n}$, and convergence to $1 / 4$ as
  $n \to \infty$.
* **Non-axis-aligned Euclidean witnesses**: an explicit rotated, scaled, and translated square of
  edge length $5$ in $\mathbb{R}^2$ via the $3$-$4$-$5$ Pythagorean isometry (together with
  explicit non-axis-aligned normal-sized sub-hypercuboid and sub-square witnesses), plus a
  sequence of non-axis-aligned hypercubes and normal-sized sub-hypercubes across all positive
  dimensions.

## Main declarations

* Normal-sized hypercuboids:
  `Papers.arxiv_2211_15342.hypercuboidMeanVolumeRatio_eq`,
  `Papers.arxiv_2211_15342.hypercuboidMeanVolumeRatio_eq_one_add_two_div`,
  `Papers.arxiv_2211_15342.tendsto_hypercuboidMeanVolumeRatio`,
  `Papers.arxiv_2211_15342.normalHypercuboidRatio_eq`,
  `Papers.arxiv_2211_15342.normalHypercuboidRatio_unitCube`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercuboid.volume_real_eq`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercuboid.volume_real_div_eq`,
  `Papers.arxiv_2211_15342.exists_isNormalSizedHypercuboidIn`.
* Normal-sized hypercubes and the planar square limit:
  `Papers.arxiv_2211_15342.hypercubeMeanVolumeRatio_eq_alternating_sum`,
  `Papers.arxiv_2211_15342.tendsto_hypercubeMeanVolumeRatio`,
  `Papers.arxiv_2211_15342.normalHypercubeRatio_eq`,
  `Papers.arxiv_2211_15342.normalHypercubeRatio_unitCube`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercubeIn.volume_real_eq`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercubeIn.volume_real_div_eq`,
  `Papers.arxiv_2211_15342.exists_isNormalSizedHypercubeIn`,
  `Papers.arxiv_2211_15342.tendsto_hypercubeMeanVolumeRatio_two`,
  `Papers.arxiv_2211_15342.normalHypercubeRatio_two`.
* Asymptotic edge-length ratio as $n \to \infty$:
  `Papers.arxiv_2211_15342.inv_normalHypercubeRatio_rpow_inv`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercubeIn.edgeLength_div_eq`,
  `Papers.arxiv_2211_15342.tendsto_normalHypercubeRatio_rpow_inv`,
  `Papers.arxiv_2211_15342.tendsto_normalHypercubeRatio_unitCube_rpow_inv`,
  `Papers.arxiv_2211_15342.tendsto_edgeLength_div_of_isNormalSizedHypercubeIn`.
* Non-axis-aligned Euclidean witnesses:
  `Papers.arxiv_2211_15342.rotatedSquareIsometry`,
  `Papers.arxiv_2211_15342.rotatedTranslatedSquare`,
  `Papers.arxiv_2211_15342.rotatedTranslatedSquare_normalSubcuboid`,
  `Papers.arxiv_2211_15342.isNormalSizedHypercuboidIn_rotatedTranslatedSquare_normalSubcuboid`,
  `Papers.arxiv_2211_15342.not_isHypercube_rotatedTranslatedSquare_normalSubcuboid`,
  `Papers.arxiv_2211_15342.rotatedTranslatedSquare_normalSubsquare`,
  `Papers.arxiv_2211_15342.isNormalSizedHypercubeIn_rotatedTranslatedSquare_normalSubsquare`,
  `Papers.arxiv_2211_15342.rotatedSquareWitness`,
  `Papers.arxiv_2211_15342.skewHypercubeSeq`,
  `Papers.arxiv_2211_15342.skewNormalSubcubeSeq`,
  `Papers.arxiv_2211_15342.isHypercube_and_isNormalSizedHypercubeIn_skewSeq`,
  `Papers.arxiv_2211_15342.tendsto_edgeLength_div_skewSeq`.

## Source correspondence

* `main.tex` (`arXiv:2211.15342v4`):
  - Motivating planar square problem (lines 39--41):
    `tendsto_hypercubeMeanVolumeRatio_two`, `normalHypercubeRatio_two`.
  -  and its proof (lines 51--64):
    `hypercuboidMeanVolumeRatio_eq`, `hypercuboidMeanVolumeRatio_eq_one_add_two_div`,
    `tendsto_hypercuboidMeanVolumeRatio`, `normalHypercuboidRatio_eq`,
    `normalHypercuboidRatio_unitCube`, `IsNormalSizedHypercuboid.volume_real_eq`,
    `IsNormalSizedHypercuboid.volume_real_div_eq`, `exists_isNormalSizedHypercuboidIn`.
  -  and its proof (lines 65--77):
    `hypercubeMeanVolumeRatio_eq_alternating_sum`, `tendsto_hypercubeMeanVolumeRatio`,
    `normalHypercubeRatio_eq`, `normalHypercubeRatio_unitCube`,
    `IsNormalSizedHypercubeIn.volume_real_eq`,
    `IsNormalSizedHypercubeIn.volume_real_div_eq`, `exists_isNormalSizedHypercubeIn`.
  -  and its proof (lines 97--104):
    `inv_normalHypercubeRatio_rpow_inv`, `IsNormalSizedHypercubeIn.edgeLength_div_eq`,
    `tendsto_normalHypercubeRatio_rpow_inv`, `tendsto_normalHypercubeRatio_unitCube_rpow_inv`,
    `tendsto_edgeLength_div_of_isNormalSizedHypercubeIn`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_15342

open Filter MeasureTheory Set WithLp
open scoped Topology

/-! ### Normal-sized hypercuboids ($q_n = 1 / 3^n$) -/

/-- For $m \ge 1$ and any $n$-dimensional hypercube `H`, the $m$-grid hypercuboid mean volume
ratio $q_n(m)$ equals $(m + 2)^n / (3^n m^n)$. -/
theorem hypercuboidMeanVolumeRatio_eq {n m : ℕ} (hm : 1 ≤ m)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    hypercuboidMeanVolumeRatio H m = ((m : ℝ) + 2) ^ n / ((3 : ℝ) ^ n * (m : ℝ) ^ n) := by
  rw [hypercuboidMeanVolumeRatio_eq_unitCube hH m, hypercuboidMeanVolumeRatio_unitCube_eq hm,
    sum_Icc_sub_mul_nat_eq, sum_Icc_one_nat_eq]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hs_ne : (((m : ℝ) * ((m : ℝ) + 1) / 2) ^ n) ≠ 0 := pow_ne_zero n (by positivity)
  have hnum :
      ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6) ^ n =
        ((m : ℝ) * ((m : ℝ) + 1) / 2) ^ n * (((m : ℝ) + 2) ^ n / (3 : ℝ) ^ n) := by
    rw [← div_pow, ← mul_pow]
    congr 1
    ring
  rw [hnum, mul_comm ((m : ℝ) ^ n), mul_div_mul_left _ _ hs_ne, div_div]

/-- For $m \ge 1$ and any $n$-dimensional hypercube `H`, the $m$-grid hypercuboid mean volume
ratio $q_n(m)$ equals $(1 / 3^n)(1 + 2 / m)^n$. -/
theorem hypercuboidMeanVolumeRatio_eq_one_add_two_div {n m : ℕ} (hm : 1 ≤ m)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    hypercuboidMeanVolumeRatio H m = 1 / (3 : ℝ) ^ n * (1 + 2 / (m : ℝ)) ^ n := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hypercuboidMeanVolumeRatio_eq hm hH,
    show (1 : ℝ) + 2 / (m : ℝ) = ((m : ℝ) + 2) / (m : ℝ) by field_simp [hm_ne],
    div_pow, div_mul_div_comm, one_mul]

/-- For any $n$-dimensional hypercube `H`, the $m$-grid hypercuboid mean volume ratio $q_n(m)$
converges to $1 / 3^n$ as $m \to \infty$. -/
theorem tendsto_hypercuboidMeanVolumeRatio {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    Tendsto (hypercuboidMeanVolumeRatio H) atTop (𝓝 (1 / (3 : ℝ) ^ n)) := by
  have hdiv : Tendsto (fun m : ℕ ↦ 2 / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have hpow : Tendsto (fun m : ℕ ↦ (1 + 2 / (m : ℝ)) ^ n) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow n
  have hlim :
      Tendsto (fun m : ℕ ↦ 1 / (3 : ℝ) ^ n * (1 + 2 / (m : ℝ)) ^ n) atTop
        (𝓝 (1 / (3 : ℝ) ^ n)) := by
    simpa only [mul_one] using hpow.const_mul (1 / (3 : ℝ) ^ n)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (hypercuboidMeanVolumeRatio_eq_one_add_two_div hm hH).symm

/-- For any $n$-dimensional hypercube `H`, the asymptotic hypercuboid volume ratio $q_n$ equals
$1 / 3^n$. -/
theorem normalHypercuboidRatio_eq {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    normalHypercuboidRatio H = 1 / (3 : ℝ) ^ n := by
  rw [normalHypercuboidRatio_def, (tendsto_hypercuboidMeanVolumeRatio hH).limUnder_eq]

/-- For the standard unit hypercube $[0, 1]^n$, the asymptotic hypercuboid volume ratio $q_n$
equals $1 / 3^n$. -/
@[simp]
theorem normalHypercuboidRatio_unitCube (n : ℕ) :
    normalHypercuboidRatio (unitCube n) = 1 / (3 : ℝ) ^ n :=
  normalHypercuboidRatio_eq (isHypercube_unitCube n)

/-- For $n \ge 1$, a hypercube `H` of edge length $a$, and any normal-sized hypercuboid `B`
relative to `H`, the volume of `B` equals $(1 / 3^n) a^n$. -/
theorem IsNormalSizedHypercuboid.volume_real_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {H B : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercubeOfEdge a H)
    (hB : IsNormalSizedHypercuboid H B) :
    volume.real B = (1 / (3 : ℝ) ^ n) * a ^ n := by
  rw [hB.volume_real_eq_of_isHypercubeOfEdge hn hH, normalHypercuboidRatio_eq hH.isHypercube]

/-- For $n \ge 1$, any $n$-dimensional hypercube `H`, and any normal-sized hypercuboid `B`
relative to `H`, the ratio of the volume of `B` to the volume of `H` is $1 / 3^n$. -/
theorem IsNormalSizedHypercuboid.volume_real_div_eq {n : ℕ} (hn : 1 ≤ n)
    {H B : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H)
    (hB : IsNormalSizedHypercuboid H B) :
    volume.real B / volume.real H = 1 / (3 : ℝ) ^ n := by
  rw [(isNormalSizedHypercuboid_iff.1 hB).2, hH.volume_real_eq_edgeLength_pow hn,
    normalHypercuboidRatio_eq hH,
    mul_div_cancel_right₀ _ (pow_ne_zero n (hH.edgeLength_pos hn).ne')]

/-- For $n \ge 1$, every $n$-dimensional hypercube `H` contains a normal-sized hypercuboid. -/
theorem exists_isNormalSizedHypercuboidIn {n : ℕ} (hn : 1 ≤ n)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    ∃ B, IsNormalSizedHypercuboidIn H B := by
  obtain ⟨a, ha_edge⟩ := isHypercube_iff.1 hH
  obtain ⟨ha, φ, hH_eq⟩ := isHypercubeOfEdge_iff.1 ha_edge
  have ha3 : 0 < a / 3 := by positivity
  have hB_edge : IsHypercubeOfEdge (a / 3) (φ '' scaledCube n (a / 3)) :=
    (isHypercubeOfEdge_scaledCube ha3).image_isometryEquiv φ
  refine ⟨φ '' scaledCube n (a / 3), isNormalSizedHypercuboidIn_iff.2 ⟨?_, ?_⟩⟩
  · rw [hH_eq]
    refine Set.image_mono fun x hx ↦ mem_scaledCube.2 fun i ↦ ?_
    have hxi := mem_scaledCube.1 hx i
    exact ⟨hxi.1, hxi.2.trans (by linarith)⟩
  · refine isNormalSizedHypercuboid_iff.2 ⟨hB_edge.isHypercuboid, ?_⟩
    rw [hB_edge.volume_real_eq, normalHypercuboidRatio_eq hH, ha_edge.edgeLength_eq hn, div_pow]
    ring

/-! ### Normal-sized hypercubes ($r_n = 1 / \binom{2n + 1}{n}$) and the planar $1 / 10$ limit -/

/-- For $m \ge 1$ and any $n$-dimensional hypercube `H`, the $m$-grid hypercube mean volume ratio
$r_n(m)$ admits the binomial-expanded alternating-sum formula:
`(∑_{i=0}^n (-1)^i * n.choose i * (m + 1)^(n - i) * ∑_{j=1}^m j^(n + i)) / (m^n * ∑_{i=1}^m i^n)`.
-/
theorem hypercubeMeanVolumeRatio_eq_alternating_sum {n m : ℕ} (hm : 1 ≤ m)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    hypercubeMeanVolumeRatio H m =
      (∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((m : ℝ) + 1) ^ (n - i) *
          ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (n + i)) /
        ((m : ℝ) ^ n * ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ n) := by
  rw [hypercubeMeanVolumeRatio_eq_unitCube hH m,
    hypercubeMeanVolumeRatio_unitCube_eq_div_sum_pow hm,
    sum_Icc_sub_pow_mul_pow_eq m n]

/-- For any $n$-dimensional hypercube `H`, the $m$-grid hypercube mean volume ratio $r_n(m)$
converges to $1 / \binom{2n + 1}{n}$ as $m \to \infty$. -/
theorem tendsto_hypercubeMeanVolumeRatio {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    Tendsto (hypercubeMeanVolumeRatio H) atTop (𝓝 (1 / ((2 * n + 1).choose n : ℝ))) := by
  have hnum :
      Tendsto
        (fun m : ℕ ↦
          ∑ i ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ i * (n.choose i : ℝ) *
              ((((m : ℝ) + 1) ^ (n - i) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (n + i)) /
                (m : ℝ) ^ (2 * n + 1)))
        atTop (𝓝 (1 / (((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ)))) := by
    have hsum :=
      tendsto_finsetSum (Finset.range (n + 1)) fun i hi ↦
        (tendsto_add_one_pow_mul_sum_Icc_pow_div n i
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul
          ((-1 : ℝ) ^ i * (n.choose i : ℝ))
    have hval :
        (∑ i ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ i * (n.choose i : ℝ) * (1 / ((n : ℝ) + 1 + (i : ℝ)))) =
          1 / (((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ)) := by
      rw [← sum_alt_div_add_mul_choose n]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [hval] at hsum
  have hden := tendsto_pow_mul_sum_Icc_pow_div n
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden_ne : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := one_div_ne_zero hn1_ne
  have hcb_ne : ((2 * n + 1).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hquot := hnum.div hden hden_ne
  have hlim_eq :
      (1 / (((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ))) / (1 / ((n : ℝ) + 1)) =
        1 / ((2 * n + 1).choose n : ℝ) := by
    field_simp [hn1_ne, hcb_ne]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pow_ne : (m : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  rw [hypercubeMeanVolumeRatio_eq_alternating_sum hm hH]
  have hnum_div :
      (∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * (n.choose i : ℝ) *
          ((((m : ℝ) + 1) ^ (n - i) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (n + i)) /
            (m : ℝ) ^ (2 * n + 1))) =
        (∑ i ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((m : ℝ) + 1) ^ (n - i) *
            ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (n + i)) /
          (m : ℝ) ^ (2 * n + 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only [Pi.div_apply]
  rw [hnum_div, div_div_div_cancel_right₀ hm_pow_ne]

/-- For any $n$-dimensional hypercube `H`, the asymptotic hypercube volume ratio $r_n$ equals
$1 / \binom{2n + 1}{n}$. -/
theorem normalHypercubeRatio_eq {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    normalHypercubeRatio H = 1 / ((2 * n + 1).choose n : ℝ) := by
  rw [normalHypercubeRatio_def, (tendsto_hypercubeMeanVolumeRatio hH).limUnder_eq]

/-- For the standard unit hypercube $[0, 1]^n$, the asymptotic hypercube volume ratio $r_n$
equals $1 / \binom{2n + 1}{n}$. -/
@[simp]
theorem normalHypercubeRatio_unitCube (n : ℕ) :
    normalHypercubeRatio (unitCube n) = 1 / ((2 * n + 1).choose n : ℝ) :=
  normalHypercubeRatio_eq (isHypercube_unitCube n)

/-- For $n \ge 1$, a hypercube `H` of edge length $a$, and any normal-sized sub-hypercube `K`
in `H`, the volume of `K` equals $(1 / \binom{2n + 1}{n}) a^n$. -/
theorem IsNormalSizedHypercubeIn.volume_real_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercubeOfEdge a H)
    (hK : IsNormalSizedHypercubeIn H K) :
    volume.real K = (1 / ((2 * n + 1).choose n : ℝ)) * a ^ n := by
  rw [hK.volume_real_eq_of_isHypercubeOfEdge hn hH, normalHypercubeRatio_eq hH.isHypercube]

/-- For $n \ge 1$, any $n$-dimensional hypercube `H`, and any normal-sized sub-hypercube `K`
in `H`, the ratio of the volume of `K` to the volume of `H` is $1 / \binom{2n + 1}{n}$. -/
theorem IsNormalSizedHypercubeIn.volume_real_div_eq {n : ℕ} (hn : 1 ≤ n)
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H)
    (hK : IsNormalSizedHypercubeIn H K) :
    volume.real K / volume.real H = 1 / ((2 * n + 1).choose n : ℝ) := by
  rw [(isNormalSizedHypercubeIn_iff.1 hK).2.2, hH.volume_real_eq_edgeLength_pow hn,
    normalHypercubeRatio_eq hH,
    mul_div_cancel_right₀ _ (pow_ne_zero n (hH.edgeLength_pos hn).ne')]

/-- For $n \ge 1$, every $n$-dimensional hypercube `H` contains a normal-sized hypercube. -/
theorem exists_isNormalSizedHypercubeIn {n : ℕ} (hn : 1 ≤ n)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    ∃ K, IsNormalSizedHypercubeIn H K := by
  obtain ⟨a, ha_edge⟩ := isHypercube_iff.1 hH
  obtain ⟨ha, φ, hH_eq⟩ := isHypercubeOfEdge_iff.1 ha_edge
  let r : ℝ := 1 / ((2 * n + 1).choose n : ℝ)
  have hcb_pos : (0 : ℝ) < ((2 * n + 1).choose n : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hr_pos : 0 < r := one_div_pos.2 hcb_pos
  have hr_le : r ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.choose_pos (by omega)) hcb_pos.le
  let c : ℝ := r ^ (1 / (n : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hr_pos _
  have hc_le : c ≤ 1 := Real.rpow_le_one hr_pos.le hr_le (by positivity)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc_pow : c ^ n = r := by
    rw [← Real.rpow_natCast c n, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hn_ne,
      Real.rpow_one]
  have hK_edge : IsHypercubeOfEdge (a * c) (φ '' scaledCube n (a * c)) :=
    (isHypercubeOfEdge_scaledCube (mul_pos ha hc_pos)).image_isometryEquiv φ
  refine ⟨φ '' scaledCube n (a * c),
    isNormalSizedHypercubeIn_iff.2 ⟨hK_edge.isHypercube, ?_, ?_⟩⟩
  · rw [hH_eq]
    refine Set.image_mono fun x hx ↦ mem_scaledCube.2 fun i ↦ ?_
    have hxi := mem_scaledCube.1 hx i
    exact ⟨hxi.1, hxi.2.trans (mul_le_of_le_one_right ha.le hc_le)⟩
  · rw [hK_edge.volume_real_eq, mul_pow, hc_pow, normalHypercubeRatio_eq hH,
      ha_edge.edgeLength_eq hn, mul_comm]

/-- For any square `H` in $\mathbb{R}^2$, the $m$-grid sub-square mean area ratio $r_2(m)$
converges to $1 / 10$ as $m \to \infty$. -/
theorem tendsto_hypercubeMeanVolumeRatio_two {H : Set (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHypercube H) :
    Tendsto (hypercubeMeanVolumeRatio H) atTop (𝓝 (1 / 10 : ℝ)) := by
  have hc : (2 * 2 + 1).choose 2 = 10 := by decide
  have heval : (1 / ((2 * 2 + 1).choose 2 : ℝ)) = (1 / 10 : ℝ) := by rw [hc]; norm_num
  exact heval ▸ tendsto_hypercubeMeanVolumeRatio hH

/-- For any square `H` in $\mathbb{R}^2$, the asymptotic sub-square area ratio $r_2$ equals
$1 / 10$. -/
theorem normalHypercubeRatio_two {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsHypercube H) :
    normalHypercubeRatio H = 1 / 10 := by
  have hc : (2 * 2 + 1).choose 2 = 10 := by decide
  rw [normalHypercubeRatio_eq hH, hc]
  norm_num

/-! ### High-dimensional edge-length ratio ($\sqrt[n]{r_n} \to 1 / 4$) -/

/-- For any $n$-dimensional hypercube `H`, the reciprocal of $(r_n)^{1/n}$ equals
$\binom{2n + 1}{n}^{1/n}$. -/
theorem inv_normalHypercubeRatio_rpow_inv {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    1 / (normalHypercubeRatio H) ^ (1 / (n : ℝ)) =
      ((2 * n + 1).choose n : ℝ) ^ (1 / (n : ℝ)) := by
  rw [normalHypercubeRatio_eq hH, Real.div_rpow zero_le_one (Nat.cast_nonneg _), Real.one_rpow,
    one_div_one_div]

/-- For $n \ge 1$, any $n$-dimensional hypercube `H`, and any normal-sized sub-hypercube `K` in
`H`, the ratio of `edgeLength K` to `edgeLength H` equals $(r_n)^{1/n}$. -/
theorem IsNormalSizedHypercubeIn.edgeLength_div_eq {n : ℕ} (hn : 1 ≤ n)
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H)
    (hK : IsNormalSizedHypercubeIn H K) :
    edgeLength K / edgeLength H = (normalHypercubeRatio H) ^ (1 / (n : ℝ)) := by
  obtain ⟨hK_cube, _, hvolK⟩ := isNormalSizedHypercubeIn_iff.1 hK
  rw [edgeLength_def, edgeLength_def,
    ← Real.div_rpow hK_cube.volume_real_pos.le hH.volume_real_pos.le, hvolK,
    hH.volume_real_eq_edgeLength_pow hn,
    mul_div_cancel_right₀ _ (pow_ne_zero n (hH.edgeLength_pos hn).ne')]

/-- For any sequence `H` of $n$-dimensional hypercubes ($n \ge 1$), the $n$-th root $(r_n)^{1/n}$
of the asymptotic hypercube volume ratio converges to $1 / 4$ as $n \to \infty$. -/
theorem tendsto_normalHypercubeRatio_rpow_inv
    {H : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n))}
    (hH : ∀ n, 1 ≤ n → IsHypercube (H n)) :
    Tendsto (fun n : ℕ ↦ (normalHypercubeRatio (H n)) ^ (1 / (n : ℝ)))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hinv :=
    (tendsto_const_nhds (x := (1 : ℝ))).div tendsto_oddCentralBinom_rpow_inv
      (by norm_num : (4 : ℝ) ≠ 0)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  rw [← inv_normalHypercubeRatio_rpow_inv (hH n hn), one_div_one_div]

/-- For the unit hypercubes $[0, 1]^n$, the $n$-th root $(r_n)^{1/n}$ of the asymptotic hypercube
volume ratio converges to $1 / 4$ as $n \to \infty$. -/
theorem tendsto_normalHypercubeRatio_unitCube_rpow_inv :
    Tendsto (fun n : ℕ ↦ (normalHypercubeRatio (unitCube n)) ^ (1 / (n : ℝ)))
      atTop (𝓝 (1 / 4 : ℝ)) :=
  tendsto_normalHypercubeRatio_rpow_inv fun n _ ↦ isHypercube_unitCube n

/-- For any sequence `H` of $n$-dimensional hypercubes ($n \ge 1$) and normal-sized sub-hypercubes
`K n` in `H n`, the edge-length ratio `edgeLength (K n) / edgeLength (H n)` converges to $1 / 4$
as $n \to \infty$. -/
theorem tendsto_edgeLength_div_of_isNormalSizedHypercubeIn
    {H K : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n))}
    (hH : ∀ n, 1 ≤ n → IsHypercube (H n))
    (hK : ∀ n, 1 ≤ n → IsNormalSizedHypercubeIn (H n) (K n)) :
    Tendsto (fun n : ℕ ↦ edgeLength (K n) / edgeLength (H n)) atTop (𝓝 (1 / 4 : ℝ)) := by
  refine (tendsto_normalHypercubeRatio_rpow_inv hH).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ((hK n hn).edgeLength_div_eq hn (hH n hn)).symm

/-! ### Non-axis-aligned Euclidean witnesses -/

/-- The planar rigid motion of `EuclideanSpace ℝ (Fin 2)` given by the $3$-$4$-$5$ Pythagorean
rotation followed by translation by $(2, -1)$:
$x \mapsto \bigl(\tfrac{3}{5} x_0 - \tfrac{4}{5} x_1 + 2,\,
\tfrac{4}{5} x_0 + \tfrac{3}{5} x_1 - 1\bigr)$. -/
@[expose] noncomputable def rotatedSquareIsometry :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[(3 / 5 : ℝ) * x 0 - (4 / 5 : ℝ) * x 1 + 2,
    (4 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 1 - 1]
  invFun y := !₂[(3 / 5 : ℝ) * (y 0 - 2) + (4 / 5 : ℝ) * (y 1 + 1),
    -(4 / 5 : ℝ) * (y 0 - 2) + (3 / 5 : ℝ) * (y 1 + 1)]
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv y := by
    ext i
    fin_cases i <;> simp <;> ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

@[simp]
theorem rotatedSquareIsometry_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotatedSquareIsometry x =
      !₂[(3 / 5 : ℝ) * x 0 - (4 / 5 : ℝ) * x 1 + 2,
        (4 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 1 - 1] := rfl

@[simp]
theorem rotatedSquareIsometry_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    rotatedSquareIsometry.symm y =
      !₂[(3 / 5 : ℝ) * (y 0 - 2) + (4 / 5 : ℝ) * (y 1 + 1),
        -(4 / 5 : ℝ) * (y 0 - 2) + (3 / 5 : ℝ) * (y 1 + 1)] := rfl

/-- An explicit rotated, scaled, and translated square of edge length $5$ in $\mathbb{R}^2$,
obtained as the image of $[0, 5]^2$ under `rotatedSquareIsometry`. -/
@[expose] noncomputable def rotatedTranslatedSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  rotatedSquareIsometry '' scaledCube 2 5

/-- Definitional unfolding of `rotatedTranslatedSquare`. -/
theorem rotatedTranslatedSquare_def :
    rotatedTranslatedSquare = rotatedSquareIsometry '' scaledCube 2 5 := rfl

/-- The translated vertex $(2, -1)$ belongs to `rotatedTranslatedSquare`. -/
theorem mem_rotatedTranslatedSquare_two_neg_one :
    !₂[(2 : ℝ), -1] ∈ rotatedTranslatedSquare := by
  refine ⟨0, mem_scaledCube.2 fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
  ext i
  fin_cases i <;> simp

/-- The origin $(0, 0)$ does not belong to `rotatedTranslatedSquare`. -/
theorem zero_notMem_rotatedTranslatedSquare :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ rotatedTranslatedSquare := by
  rintro ⟨x, hx, h0⟩
  have hsymm := congrArg rotatedSquareIsometry.symm h0
  rw [rotatedSquareIsometry.symm_apply_apply] at hsymm
  have hx0 := (mem_scaledCube.1 hx 0).1
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hsymm
  rw [rotatedSquareIsometry_symm_apply] at hc
  change x 0 = (3 / 5 : ℝ) * (0 - 2) + (4 / 5 : ℝ) * (0 + 1) at hc
  linarith

/-- The rotated and translated square `rotatedTranslatedSquare` is distinct from the standard
axis-aligned square `scaledCube 2 5`. -/
theorem rotatedTranslatedSquare_ne_scaledCube :
    rotatedTranslatedSquare ≠ scaledCube 2 5 := by
  intro heq
  apply zero_notMem_rotatedTranslatedSquare
  rw [heq]
  exact mem_scaledCube.2 fun _ ↦ ⟨le_rfl, by norm_num⟩

/-- The rotated and translated square `rotatedTranslatedSquare` is not equal to any axis-aligned
box `axisBox u v` in $\mathbb{R}^2$. -/
theorem rotatedTranslatedSquare_ne_axisBox (u v : Fin 2 → ℝ) :
    rotatedTranslatedSquare ≠ axisBox u v := by
  intro heq
  have hy₀ : !₂[(2 : ℝ), -1] ∈ axisBox u v := heq ▸ mem_rotatedTranslatedSquare_two_neg_one
  have hy₂ : !₂[(-2 : ℝ), 2] ∈ rotatedTranslatedSquare := by
    refine ⟨!₂[(0 : ℝ), 5], ?_, ?_⟩
    · rw [mem_scaledCube]
      intro i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp <;> norm_num
  have hy₂_box : !₂[(-2 : ℝ), 2] ∈ axisBox u v := heq ▸ hy₂
  have hz_box : !₂[(-2 : ℝ), -1] ∈ axisBox u v := by
    rw [mem_axisBox]
    intro i
    fin_cases i
    · exact mem_axisBox.1 hy₂_box 0
    · exact mem_axisBox.1 hy₀ 1
  rw [← heq, rotatedTranslatedSquare_def] at hz_box
  obtain ⟨x, hx, hxz⟩ := hz_box
  have hsymm := congrArg rotatedSquareIsometry.symm hxz
  rw [rotatedSquareIsometry.symm_apply_apply] at hsymm
  have hx0 := (mem_scaledCube.1 hx 0).1
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hsymm
  rw [rotatedSquareIsometry_symm_apply] at hc
  change x 0 = (3 / 5 : ℝ) * ((-2 : ℝ) - 2) + (4 / 5 : ℝ) * ((-1 : ℝ) + 1) at hc
  linarith

/-- `rotatedTranslatedSquare` is a hypercube of edge length $5$ in $\mathbb{R}^2$. -/
theorem isHypercubeOfEdge_rotatedTranslatedSquare :
    IsHypercubeOfEdge 5 rotatedTranslatedSquare :=
  (isHypercubeOfEdge_scaledCube (by norm_num : (0 : ℝ) < 5)).image_isometryEquiv
    rotatedSquareIsometry

/-- `rotatedTranslatedSquare` is a hypercube in $\mathbb{R}^2$. -/
theorem isHypercube_rotatedTranslatedSquare : IsHypercube rotatedTranslatedSquare :=
  isHypercubeOfEdge_rotatedTranslatedSquare.isHypercube

/-- The Lebesgue area of `rotatedTranslatedSquare` is $25$. -/
theorem volume_real_rotatedTranslatedSquare :
    volume.real rotatedTranslatedSquare = 25 := by
  rw [isHypercubeOfEdge_rotatedTranslatedSquare.volume_real_eq]
  norm_num

/-- The intrinsic `edgeLength` of `rotatedTranslatedSquare` is $5$. -/
theorem edgeLength_rotatedTranslatedSquare :
    edgeLength rotatedTranslatedSquare = 5 :=
  isHypercubeOfEdge_rotatedTranslatedSquare.edgeLength_eq (by omega)

/-- The asymptotic hypercuboid area ratio $q_2$ of `rotatedTranslatedSquare` is $1 / 9$. -/
theorem normalHypercuboidRatio_rotatedTranslatedSquare :
    normalHypercuboidRatio rotatedTranslatedSquare = 1 / 9 := by
  rw [normalHypercuboidRatio_eq isHypercube_rotatedTranslatedSquare]
  norm_num

/-- The asymptotic hypercube area ratio $r_2$ of `rotatedTranslatedSquare` is $1 / 10$. -/
theorem normalHypercubeRatio_rotatedTranslatedSquare :
    normalHypercubeRatio rotatedTranslatedSquare = 1 / 10 :=
  normalHypercubeRatio_two isHypercube_rotatedTranslatedSquare

/-- An explicit non-axis-aligned normal-sized sub-hypercuboid inside `rotatedTranslatedSquare`,
obtained as the image of $[0, 5 / 9] \times [0, 5]$ under `rotatedSquareIsometry`. -/
@[expose] noncomputable def rotatedTranslatedSquare_normalSubcuboid :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  rotatedSquareIsometry '' axisBox ![0, 0] ![5 / 9, 5]

/-- Definitional unfolding of `rotatedTranslatedSquare_normalSubcuboid`. -/
theorem rotatedTranslatedSquare_normalSubcuboid_def :
    rotatedTranslatedSquare_normalSubcuboid =
      rotatedSquareIsometry '' axisBox ![0, 0] ![5 / 9, 5] := rfl

private lemma volume_real_rotatedTranslatedSquare_normalSubcuboid :
    volume.real rotatedTranslatedSquare_normalSubcuboid = 25 / 9 := by
  rw [rotatedTranslatedSquare_normalSubcuboid_def, volume_real_image_isometryEquiv,
    volume_real_axisBox (fun i ↦ by fin_cases i <;> norm_num), Fin.prod_univ_two]
  simp
  norm_num

/-- `rotatedTranslatedSquare_normalSubcuboid` is a normal-sized sub-hypercuboid inside
`rotatedTranslatedSquare`. -/
theorem isNormalSizedHypercuboidIn_rotatedTranslatedSquare_normalSubcuboid :
    IsNormalSizedHypercuboidIn rotatedTranslatedSquare rotatedTranslatedSquare_normalSubcuboid := by
  refine isNormalSizedHypercuboidIn_iff.2 ⟨?_, isNormalSizedHypercuboid_iff.2 ⟨?_, ?_⟩⟩
  · rw [rotatedTranslatedSquare_normalSubcuboid_def, rotatedTranslatedSquare_def]
    refine Set.image_mono fun x hx ↦ mem_scaledCube.2 fun i ↦ ?_
    have hxi := mem_axisBox.1 hx i
    fin_cases i <;> simp at hxi ⊢ <;> constructor <;> linarith
  · exact (isHypercuboid_axisBox fun i ↦ by fin_cases i <;> norm_num).image_isometryEquiv
      rotatedSquareIsometry
  · rw [volume_real_rotatedTranslatedSquare_normalSubcuboid,
      normalHypercuboidRatio_rotatedTranslatedSquare, edgeLength_rotatedTranslatedSquare]
    norm_num

/-- `rotatedTranslatedSquare_normalSubcuboid` is not a hypercube, since its area is $25 / 9$
(forcing side length $5 / 3$) whereas it contains two points at distance $5 > 5 \sqrt{2} / 3$. -/
theorem not_isHypercube_rotatedTranslatedSquare_normalSubcuboid :
    ¬ IsHypercube rotatedTranslatedSquare_normalSubcuboid := by
  rintro ⟨c, hc_pos, φ, hφ⟩
  have hvol : c ^ 2 = 25 / 9 := by
    have hc_edge : IsHypercubeOfEdge c rotatedTranslatedSquare_normalSubcuboid := ⟨hc_pos, φ, hφ⟩
    rw [← hc_edge.volume_real_eq, volume_real_rotatedTranslatedSquare_normalSubcuboid]
  let p₁ : EuclideanSpace ℝ (Fin 2) := rotatedSquareIsometry !₂[(0 : ℝ), 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := rotatedSquareIsometry !₂[(0 : ℝ), 5]
  have hp₁ : p₁ ∈ rotatedTranslatedSquare_normalSubcuboid :=
    ⟨!₂[0, 0], mem_axisBox.2 fun i ↦ by fin_cases i <;> norm_num, rfl⟩
  have hp₂ : p₂ ∈ rotatedTranslatedSquare_normalSubcuboid :=
    ⟨!₂[0, 5], mem_axisBox.2 fun i ↦ by fin_cases i <;> norm_num, rfl⟩
  rw [hφ] at hp₁ hp₂
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hp₁
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := hp₂
  have hdist_eq : (dist p₁ p₂) ^ 2 = 25 := by
    dsimp only [p₁, p₂]
    rw [rotatedSquareIsometry.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp
    norm_num
  have hdist_le : (dist p₁ p₂) ^ 2 ≤ 2 * c ^ 2 := by
    rw [← hx₁_eq, ← hx₂_eq, φ.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hx₁0 := mem_scaledCube.1 hx₁ 0
    have hx₁1 := mem_scaledCube.1 hx₁ 1
    have hx₂0 := mem_scaledCube.1 hx₂ 0
    have hx₂1 := mem_scaledCube.1 hx₂ 1
    simp only [PiLp.sub_apply]
    nlinarith
  linarith

/-- An explicit non-axis-aligned normal-sized sub-square inside `rotatedTranslatedSquare`,
obtained as the image of $[0, 5 / \sqrt{10}]^2$ under `rotatedSquareIsometry`. -/
@[expose] noncomputable def rotatedTranslatedSquare_normalSubsquare :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  rotatedSquareIsometry '' scaledCube 2 (5 / Real.sqrt 10)

/-- Definitional unfolding of `rotatedTranslatedSquare_normalSubsquare`. -/
theorem rotatedTranslatedSquare_normalSubsquare_def :
    rotatedTranslatedSquare_normalSubsquare =
      rotatedSquareIsometry '' scaledCube 2 (5 / Real.sqrt 10) := rfl

/-- `rotatedTranslatedSquare_normalSubsquare` is a normal-sized sub-hypercube inside
`rotatedTranslatedSquare`. -/
theorem isNormalSizedHypercubeIn_rotatedTranslatedSquare_normalSubsquare :
    IsNormalSizedHypercubeIn rotatedTranslatedSquare rotatedTranslatedSquare_normalSubsquare := by
  let s : ℝ := 5 / Real.sqrt 10
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 5 := div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))
  have hK_edge : IsHypercubeOfEdge s rotatedTranslatedSquare_normalSubsquare :=
    (isHypercubeOfEdge_scaledCube hs_pos).image_isometryEquiv rotatedSquareIsometry
  refine isNormalSizedHypercubeIn_iff.2 ⟨hK_edge.isHypercube, ?_, ?_⟩
  · rw [rotatedTranslatedSquare_normalSubsquare_def, rotatedTranslatedSquare_def]
    refine Set.image_mono fun x hx ↦ mem_scaledCube.2 fun i ↦ ?_
    have hxi := mem_scaledCube.1 hx i
    exact ⟨hxi.1, hxi.2.trans hs_le⟩
  · rw [hK_edge.volume_real_eq, normalHypercubeRatio_rotatedTranslatedSquare,
      edgeLength_rotatedTranslatedSquare]
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Joint witness properties of the non-axis-aligned rotated and translated square
`rotatedTranslatedSquare` in $\mathbb{R}^2$. -/
theorem rotatedSquareWitness :
    rotatedTranslatedSquare ≠ scaledCube 2 5 ∧
      (∀ u v : Fin 2 → ℝ, rotatedTranslatedSquare ≠ axisBox u v) ∧
      IsHypercubeOfEdge 5 rotatedTranslatedSquare ∧
      IsHypercube rotatedTranslatedSquare ∧
      volume.real rotatedTranslatedSquare = 25 ∧
      edgeLength rotatedTranslatedSquare = 5 ∧
      normalHypercuboidRatio rotatedTranslatedSquare = 1 / 9 ∧
      normalHypercubeRatio rotatedTranslatedSquare = 1 / 10 ∧
      IsNormalSizedHypercuboidIn rotatedTranslatedSquare
        rotatedTranslatedSquare_normalSubcuboid ∧
      ¬ IsHypercube rotatedTranslatedSquare_normalSubcuboid ∧
      IsNormalSizedHypercubeIn rotatedTranslatedSquare
        rotatedTranslatedSquare_normalSubsquare :=
  ⟨rotatedTranslatedSquare_ne_scaledCube, rotatedTranslatedSquare_ne_axisBox,
    isHypercubeOfEdge_rotatedTranslatedSquare, isHypercube_rotatedTranslatedSquare,
    volume_real_rotatedTranslatedSquare, edgeLength_rotatedTranslatedSquare,
    normalHypercuboidRatio_rotatedTranslatedSquare, normalHypercubeRatio_rotatedTranslatedSquare,
    isNormalSizedHypercuboidIn_rotatedTranslatedSquare_normalSubcuboid,
    not_isHypercube_rotatedTranslatedSquare_normalSubcuboid,
    isNormalSizedHypercubeIn_rotatedTranslatedSquare_normalSubsquare⟩

private noncomputable def givensFwd {n : ℕ} (i₀ i₁ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i ↦
    if i = i₀ then (3 / 5 : ℝ) * x i₀ - (4 / 5 : ℝ) * x i₁ + 2
    else if i = i₁ then (4 / 5 : ℝ) * x i₀ + (3 / 5 : ℝ) * x i₁ - 1
    else x i + 2

private noncomputable def givensInv {n : ℕ} (i₀ i₁ : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i ↦
    if i = i₀ then (3 / 5 : ℝ) * (y i₀ - 2) + (4 / 5 : ℝ) * (y i₁ + 1)
    else if i = i₁ then -(4 / 5 : ℝ) * (y i₀ - 2) + (3 / 5 : ℝ) * (y i₁ + 1)
    else y i - 2

private lemma givensFwd_apply {n : ℕ} (i₀ i₁ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    givensFwd i₀ i₁ x i =
      if i = i₀ then (3 / 5 : ℝ) * x i₀ - (4 / 5 : ℝ) * x i₁ + 2
      else if i = i₁ then (4 / 5 : ℝ) * x i₀ + (3 / 5 : ℝ) * x i₁ - 1
      else x i + 2 := rfl

private lemma givensInv_apply {n : ℕ} (i₀ i₁ : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    givensInv i₀ i₁ y i =
      if i = i₀ then (3 / 5 : ℝ) * (y i₀ - 2) + (4 / 5 : ℝ) * (y i₁ + 1)
      else if i = i₁ then -(4 / 5 : ℝ) * (y i₀ - 2) + (3 / 5 : ℝ) * (y i₁ + 1)
      else y i - 2 := rfl

private noncomputable def givensRotTransIsometry {n : ℕ} (i₀ i₁ : Fin n) (hi₀₁ : i₀ ≠ i₁) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun := givensFwd i₀ i₁
  invFun := givensInv i₀ i₁
  left_inv x := by
    ext i
    by_cases h0 : i = i₀
    · subst h0
      simp only [givensInv_apply, givensFwd_apply, hi₀₁.symm, ↓reduceIte]
      ring
    · by_cases h1 : i = i₁
      · subst h1
        simp only [givensInv_apply, givensFwd_apply, h0, ↓reduceIte]
        ring
      · simp only [givensInv_apply, givensFwd_apply, h0, h1, ↓reduceIte]
        ring
  right_inv y := by
    ext i
    by_cases h0 : i = i₀
    · subst h0
      simp only [givensFwd_apply, givensInv_apply, hi₀₁.symm, ↓reduceIte]
      ring
    · by_cases h1 : i = i₁
      · subst h1
        simp only [givensFwd_apply, givensInv_apply, h0, ↓reduceIte]
        ring
      · simp only [givensFwd_apply, givensInv_apply, h0, h1, ↓reduceIte]
        ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hmem₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hmem₁]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hmem₁]
    have htail :
        (∑ i ∈ (Finset.univ.erase i₀).erase i₁,
          ((givensFwd i₀ i₁ x - givensFwd i₀ i₁ y) i) ^ 2) =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, (x i - y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi₁ : i ≠ i₁ := (Finset.mem_erase.1 hi).1
      have hi₀ : i ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      simp only [PiLp.sub_apply, givensFwd_apply, hi₀, hi₁, ↓reduceIte]
      ring
    rw [htail]
    simp only [PiLp.sub_apply, givensFwd_apply, hi₀₁.symm, ↓reduceIte]
    ring

/-- Rigid motion of `EuclideanSpace ℝ (Fin n)` applying the $3$-$4$-$5$ Pythagorean rotation and
translation in the first two coordinates when $n \ge 2$, and translation by $(2, \dots, 2)$ when
$n < 2$. -/
noncomputable def skewCubeIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
  if hn : 2 ≤ n then
    givensRotTransIsometry ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by norm_num))
  else IsometryEquiv.addLeft (toLp 2 fun _ ↦ (2 : ℝ))

/-- Sequence of translated and (for $n \ge 2$) non-axis-aligned rotated hypercubes of edge length
$n + 3$ in $\mathbb{R}^n$. -/
@[expose] noncomputable def skewHypercubeSeq (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  skewCubeIsometry n '' scaledCube n ((n : ℝ) + 3)

/-- Definitional unfolding of `skewHypercubeSeq`. -/
theorem skewHypercubeSeq_def (n : ℕ) :
    skewHypercubeSeq n = skewCubeIsometry n '' scaledCube n ((n : ℝ) + 3) := rfl

/-- Sequence of normal-sized sub-hypercubes inside `skewHypercubeSeq n` obtained by scaling the
preimage cube by $(1 / \binom{2n + 1}{n})^{1/n}$. -/
@[expose] noncomputable def skewNormalSubcubeSeq (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  skewCubeIsometry n ''
    scaledCube n (((n : ℝ) + 3) * (1 / ((2 * n + 1).choose n : ℝ)) ^ (1 / (n : ℝ)))

/-- Definitional unfolding of `skewNormalSubcubeSeq`. -/
theorem skewNormalSubcubeSeq_def (n : ℕ) :
    skewNormalSubcubeSeq n =
      skewCubeIsometry n ''
        scaledCube n (((n : ℝ) + 3) * (1 / ((2 * n + 1).choose n : ℝ)) ^ (1 / (n : ℝ))) := rfl

/-- For every $n \ge 1$, the origin $0 \in \mathbb{R}^n$ does not belong to `skewHypercubeSeq n`. -/
theorem zero_notMem_skewHypercubeSeq (n : ℕ) (hn : 1 ≤ n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ skewHypercubeSeq n := by
  rintro ⟨x, hx, h0⟩
  have hsymm := congrArg (skewCubeIsometry n).symm h0
  rw [(skewCubeIsometry n).symm_apply_apply] at hsymm
  have hx0 := (mem_scaledCube.1 hx ⟨0, hn⟩).1
  unfold skewCubeIsometry at hsymm
  split_ifs at hsymm with hn2
  · have hc := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, by omega⟩) hsymm
    change x ⟨0, hn⟩ = givensInv ⟨0, by omega⟩ ⟨1, by omega⟩ 0 ⟨0, by omega⟩ at hc
    simp only [givensInv_apply, ↓reduceIte, PiLp.zero_apply] at hc
    linarith
  · have hc := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, hn⟩) hsymm
    simp only [IsometryEquiv.addLeft_symm, IsometryEquiv.addLeft_apply, PiLp.add_apply,
      PiLp.neg_apply, PiLp.zero_apply] at hc
    change x ⟨0, hn⟩ = -2 + 0 at hc
    linarith

/-- For every $n \ge 1$ and every $a \in \mathbb{R}$, `skewHypercubeSeq n` is distinct from the
axis-aligned cube `scaledCube n a`. -/
theorem skewHypercubeSeq_ne_scaledCube (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    skewHypercubeSeq n ≠ scaledCube n a := by
  intro heq
  rcases le_or_gt 0 a with ha | ha
  · apply zero_notMem_skewHypercubeSeq n hn
    rw [heq]
    exact mem_scaledCube.2 fun _ ↦ ⟨le_rfl, ha⟩
  · have hmem : skewCubeIsometry n 0 ∈ skewHypercubeSeq n :=
      ⟨0, mem_scaledCube.2 fun _ ↦ ⟨le_rfl, by positivity⟩, rfl⟩
    rw [heq] at hmem
    have hc := mem_scaledCube.1 hmem ⟨0, hn⟩
    linarith

/-- For every $n \ge 2$, `skewHypercubeSeq n` is genuinely rotated and is not equal to any
axis-aligned box `axisBox u v` in $\mathbb{R}^n$. -/
theorem skewHypercubeSeq_ne_axisBox {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ) :
    skewHypercubeSeq n ≠ axisBox u v := by
  intro heq
  let a : ℝ := (n : ℝ) + 3
  have ha_pos : 0 < a := by positivity
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by norm_num)
  let φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    givensRotTransIsometry i₀ i₁ hi₀₁
  have hiso : skewCubeIsometry n = φ := by
    unfold skewCubeIsometry
    split_ifs
    rfl
  have hy₀_mem : φ 0 ∈ axisBox u v := by
    rw [← heq, skewHypercubeSeq_def, hiso]
    exact ⟨0, mem_scaledCube.2 fun _ ↦ ⟨le_rfl, ha_pos.le⟩, rfl⟩
  let p₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ a
  have hp₂_mem : p₂ ∈ scaledCube n a := by
    rw [mem_scaledCube]
    intro i
    simp only [p₂, EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> constructor <;> linarith
  have hy₂_mem : φ p₂ ∈ axisBox u v := by
    rw [← heq, skewHypercubeSeq_def, hiso]
    exact ⟨p₂, hp₂_mem, rfl⟩
  let z : EuclideanSpace ℝ (Fin n) := toLp 2 fun i : Fin n ↦
    if i = i₀ then φ p₂ i₀ else φ 0 i
  have hz_box : z ∈ axisBox u v := by
    rw [mem_axisBox]
    intro i
    change u i ≤ (if i = i₀ then _ else _) ∧ (if i = i₀ then _ else _) ≤ v i
    split_ifs with hi
    · subst hi
      exact mem_axisBox.1 hy₂_mem i₀
    · exact mem_axisBox.1 hy₀_mem i
  rw [← heq, skewHypercubeSeq_def, hiso] at hz_box
  obtain ⟨x, hx, hxz⟩ := hz_box
  have hsymm := congrArg φ.symm hxz
  rw [φ.symm_apply_apply] at hsymm
  have hx0 := (mem_scaledCube.1 hx i₀).1
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₀) hsymm
  have hz₀ : z i₀ = -(4 / 5 : ℝ) * a + 2 := by
    change givensFwd i₀ i₁ p₂ i₀ = _
    simp only [givensFwd_apply, ↓reduceIte, p₂, EuclideanSpace.single, PiLp.single_apply, hi₀₁]
    ring
  have hz₁ : z i₁ = -1 := by
    change (if i₁ = i₀ then φ p₂ i₀ else givensFwd i₀ i₁ 0 i₁) = -1
    simp only [hi₀₁.symm, ↓reduceIte, givensFwd_apply, PiLp.zero_apply]
    ring
  have hx_val : x i₀ = -(12 / 25 : ℝ) * a := by
    change x i₀ = givensInv i₀ i₁ z i₀ at hc
    simp only [givensInv_apply, ↓reduceIte, hz₀, hz₁] at hc
    linarith
  linarith

/-- For every $n \ge 1$, `skewHypercubeSeq n` is an $n$-dimensional hypercube and
`skewNormalSubcubeSeq n` is a normal-sized sub-hypercube in `skewHypercubeSeq n`. -/
theorem isHypercube_and_isNormalSizedHypercubeIn_skewSeq (n : ℕ) (hn : 1 ≤ n) :
    IsHypercube (skewHypercubeSeq n) ∧
      IsNormalSizedHypercubeIn (skewHypercubeSeq n) (skewNormalSubcubeSeq n) := by
  let a : ℝ := (n : ℝ) + 3
  have ha : 0 < a := by positivity
  have hH_edge : IsHypercubeOfEdge a (skewHypercubeSeq n) :=
    (isHypercubeOfEdge_scaledCube ha).image_isometryEquiv (skewCubeIsometry n)
  let r : ℝ := 1 / ((2 * n + 1).choose n : ℝ)
  have hcb_pos : (0 : ℝ) < ((2 * n + 1).choose n : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hr_pos : 0 < r := one_div_pos.2 hcb_pos
  have hr_le : r ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.choose_pos (by omega)) hcb_pos.le
  let c : ℝ := r ^ (1 / (n : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hr_pos _
  have hc_le : c ≤ 1 := Real.rpow_le_one hr_pos.le hr_le (by positivity)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc_pow : c ^ n = r := by
    rw [← Real.rpow_natCast c n, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hn_ne,
      Real.rpow_one]
  have hK_edge : IsHypercubeOfEdge (a * c) (skewNormalSubcubeSeq n) :=
    (isHypercubeOfEdge_scaledCube (mul_pos ha hc_pos)).image_isometryEquiv (skewCubeIsometry n)
  refine ⟨hH_edge.isHypercube, isNormalSizedHypercubeIn_iff.2 ⟨hK_edge.isHypercube, ?_, ?_⟩⟩
  · refine Set.image_mono fun x hx ↦ mem_scaledCube.2 fun i ↦ ?_
    have hxi := mem_scaledCube.1 hx i
    exact ⟨hxi.1, hxi.2.trans (mul_le_of_le_one_right ha.le hc_le)⟩
  · rw [hK_edge.volume_real_eq, mul_pow, hc_pow, normalHypercubeRatio_eq hH_edge.isHypercube,
      hH_edge.edgeLength_eq hn, mul_comm]

/-- Along the non-axis-aligned witness sequence `(skewHypercubeSeq n, skewNormalSubcubeSeq n)`,
the edge-length ratio converges to $1 / 4$ as $n \to \infty$. -/
theorem tendsto_edgeLength_div_skewSeq :
    Tendsto (fun n : ℕ ↦ edgeLength (skewNormalSubcubeSeq n) / edgeLength (skewHypercubeSeq n))
      atTop (𝓝 (1 / 4 : ℝ)) :=
  tendsto_edgeLength_div_of_isNormalSizedHypercubeIn
    (fun n hn ↦ (isHypercube_and_isNormalSizedHypercubeIn_skewSeq n hn).1)
    (fun n hn ↦ (isHypercube_and_isNormalSizedHypercubeIn_skewSeq n hn).2)

end Papers.arxiv_2211_15342
