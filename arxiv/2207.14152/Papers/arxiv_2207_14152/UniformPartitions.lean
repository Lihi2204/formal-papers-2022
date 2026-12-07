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

public import Papers.arxiv_2207_14152.MongeInterlacing
public import Papers.arxiv_2207_14152.GeneralN

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform Subinterval Partitions and Universal Straddling Equations

This module evaluates exact closed-form minimum partition costs on the constant-density regions
$[0, 1/2]$ and $[1/2, 3/4]$ of `overlapUniformMeasure (1 / 2)` and establishes the universal
$(p, D)$ straddling-cell quadratic equation, half-domain distortion formula, split lower bound,
and symbolic linear remainder identity supporting Section 4 of `arXiv:2207.14152v2`.

## Main declarations

- `halfIntervalCentroid_of_le_half`, `halfIntervalVariance_of_le_half`,
  `halfIntervalCentroid_of_half_le`, `halfIntervalVariance_of_half_le`: exact centroids and
  interval variances on $[u, v] \subseteq [0, 1/2]$ and $[u, v] \subseteq [1/2, 3/4]$.
- `minPartitionCost_of_le_half`, `minPartitionCost_of_half_le`,
  `minRightFixedPartitionCost_of_half_le`: exact uniform-partition optimality and uniqueness on
  constant-density intervals.
- `evenSplitPartitionCost_eq`, `oddSplitPartitionCost_eq`: closed-form two-segment split costs.
- `straddleQuad`, `straddleHalfCost`, `straddleLinearRem`, `straddleUpperBound`: universal $(p, D)$
  straddling-cell quadratic equation, half-domain cost, linear remainder, and parallel-axis
  upper bound.
- `two_mul_straddleHalfCost_le`, `straddleHalfCost_ge_split`, `straddleCost_eq_linearRem`:
  parallel-axis upper bound, decoupled split lower bound, and symbolic remainder reduction.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Constant-density uniform reduction (Propositions 2.3 and 2.5, lines 361–430) applied to
    $[0, 1/2]$ and $[1/2, 3/4]$ and variational identities for Section 4 (Propositions 4.1–4.3 and
    Remark 4.8, lines 720–892).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Constant-Density Interval Variance and Exact Partition Formulas -/

private lemma integral_id_eq (u v : ℝ) : ∫ x in u..v, x = (v ^ 2 - u ^ 2) / 2 := by
  have h := integral_pow (a := u) (b := v) (n := 1)
  simp only [pow_one, Nat.cast_one] at h; linarith

private lemma eqOn_halfDensity_left {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    EqOn (overlapUniformDensity (1 / 2)) (fun _ ↦ 1 / 2) (uIcc u v) := fun _ hx ↦ by
  rw [uIcc_of_le huv] at hx
  have hmem : _ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hu.trans hx.1, hx.2.trans hv⟩
  rw [overlapUniformDensity_def]; simp only [hmem, ↓reduceIte]

private lemma eqOn_halfDensity_right {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 3 / 4) :
    EqOn (overlapUniformDensity (1 / 2)) (fun _ ↦ 1) (uIoc u v) := fun x hx ↦ by
  rw [uIoc_of_le huv] at hx
  have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 (hu.trans_lt hx.1)
  have h2 : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hu.trans_lt hx.1, hx.2.trans (by linarith)⟩
  rw [overlapUniformDensity_def]; simp only [h1, h2, ↓reduceIte]

/-- Conditional centroid on $[u, v] \subseteq [0, 1/2]$ equals the midpoint $(u + v)/2$. -/
theorem halfIntervalCentroid_of_le_half {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1 / 2) :
    halfIntervalCentroid u v = (u + v) / 2 := by
  have hc := eqOn_halfDensity_left hu huv.le hv
  have hm : ∫ x in u..v, overlapUniformDensity (1 / 2) x = (v - u) / 2 := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ hc hx), intervalIntegral.integral_const,
      smul_eq_mul]; ring
  have hs : ∫ x in u..v, x * overlapUniformDensity (1 / 2) x = (v ^ 2 - u ^ 2) / 4 := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ by rw [hc hx]),
      intervalIntegral.integral_mul_const, integral_id_eq]; ring
  rw [halfIntervalCentroid_def, hm, hs]
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  field_simp [hvu]; ring

/-- Interval variance on $[u, v] \subseteq [0, 1/2]$ equals $(v - u)^3 / 24$. -/
theorem halfIntervalVariance_of_le_half {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    halfIntervalVariance u v = (v - u) ^ 3 / 24 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [halfIntervalVariance_of_le le_rfl]; ring
  · have hc := eqOn_halfDensity_left hu hlt.le hv
    rw [halfIntervalVariance_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn),
      halfIntervalCentroid_of_le_half hu hlt hv,
      intervalIntegral.integral_congr (fun x hx ↦ by rw [hc hx]),
      intervalIntegral.integral_mul_const, intervalIntegral_sub_sq_eq]
    ring

/-- Conditional centroid on $[u, v] \subseteq [1/2, 3/4]$ equals the midpoint $(u + v)/2$. -/
theorem halfIntervalCentroid_of_half_le {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4) :
    halfIntervalCentroid u v = (u + v) / 2 := by
  have hc := eqOn_halfDensity_right hu huv.le hv
  have hm : ∫ x in u..v, overlapUniformDensity (1 / 2) x = v - u := by
    rw [intervalIntegral.integral_of_le huv.le,
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ hc (by rwa [uIoc_of_le huv.le])),
      setIntegral_const, Real.volume_real_Ioc_of_le huv.le, smul_eq_mul, mul_one]
  have hs : ∫ x in u..v, x * overlapUniformDensity (1 / 2) x = (v ^ 2 - u ^ 2) / 2 := by
    rw [intervalIntegral.integral_of_le huv.le,
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
        rw [hc (by rwa [uIoc_of_le huv.le]), mul_one]),
      ← intervalIntegral.integral_of_le huv.le, integral_id_eq]
  rw [halfIntervalCentroid_def, hm, hs]
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  field_simp [hvu]; ring

/-- Interval variance on $[u, v] \subseteq [1/2, 3/4]$ equals $(v - u)^3 / 12$. -/
theorem halfIntervalVariance_of_half_le {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 3 / 4) :
    halfIntervalVariance u v = (v - u) ^ 3 / 12 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [halfIntervalVariance_of_le le_rfl]; ring
  · have hc := eqOn_halfDensity_right hu hlt.le hv
    rw [halfIntervalVariance_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn),
      halfIntervalCentroid_of_half_le hu hlt hv, intervalIntegral.integral_of_le hlt.le,
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
        rw [hc (by rwa [uIoc_of_le hlt.le]), mul_one]),
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral_sub_sq_eq]
    ring

private lemma sum_cube_ge_and_eq_iff {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j)
    {L : ℝ} (hL : 0 ≤ L) (hsum : ∑ j, d j = L) :
    L ^ 3 / (k : ℝ) ^ 2 ≤ ∑ j, d j ^ 3 ∧
      (0 < L → ∑ j, d j ^ 3 = L ^ 3 / (k : ℝ) ^ 2 → ∀ j, d j = L / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let μ : ℝ := L / k
  have hμ : 0 ≤ μ := div_nonneg hL hk_pos.le
  have hid : ∑ j : Fin k, d j ^ 3 - L ^ 3 / (k : ℝ) ^ 2 =
      ∑ j : Fin k, (d j - μ) ^ 2 * (d j + 2 * μ) := by
    have hterm : ∀ j : Fin k,
        (d j - μ) ^ 2 * (d j + 2 * μ) =
          d j ^ 3 + 2 * μ ^ 3 - 3 * μ ^ 2 * d j := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum]
    simp only [μ]; field_simp [hk_pos.ne']; ring
  have hnn : ∀ j : Fin k, 0 ≤ (d j - μ) ^ 2 * (d j + 2 * μ) := fun j ↦
    mul_nonneg (sq_nonneg _) (by linarith [hd j, hμ])
  refine ⟨by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hnn j], fun hLp heq j ↦ ?_⟩
  have hμp : 0 < μ := div_pos hLp hk_pos
  have hzero : ∑ i : Fin k, (d i - μ) ^ 2 * (d i + 2 * μ) = 0 := by linarith
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hzero j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hi0 with hsq | hpos
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · linarith [hd j, hμp]

private lemma sum_cube_rightFixed_ge_and_eq_iff {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {w L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) (hsum : ∑ j, d j + w = L) :
    4 * L ^ 3 / (2 * (m : ℝ) + 1) ^ 2 ≤ ∑ j, d j ^ 3 + 4 * w ^ 3 ∧
      (0 < L → ∑ j, d j ^ 3 + 4 * w ^ 3 = 4 * L ^ 3 / (2 * (m : ℝ) + 1) ^ 2 →
        (∀ j, d j = 2 * L / (2 * (m : ℝ) + 1)) ∧ w = L / (2 * (m : ℝ) + 1)) := by
  have hden : (0 : ℝ) < 2 * m + 1 := by positivity
  let ν : ℝ := L / (2 * m + 1)
  have hν : 0 ≤ ν := div_nonneg hL hden.le
  have hid : ∑ j : Fin m, d j ^ 3 + 4 * w ^ 3 - 4 * L ^ 3 / (2 * (m : ℝ) + 1) ^ 2 =
      ∑ j : Fin m, (d j - 2 * ν) ^ 2 * (d j + 4 * ν) + 4 * (w - ν) ^ 2 * (w + 2 * ν) := by
    have hterm : ∀ j : Fin m,
        (d j - 2 * ν) ^ 2 * (d j + 4 * ν) =
          d j ^ 3 + 16 * ν ^ 3 - 12 * ν ^ 2 * d j := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum' : ∑ j : Fin m, d j = L - w := by linarith
    rw [hsum']; simp only [ν]; field_simp [hden.ne']; ring
  have hnn : ∀ j : Fin m, 0 ≤ (d j - 2 * ν) ^ 2 * (d j + 4 * ν) := fun j ↦
    mul_nonneg (sq_nonneg _) (by linarith [hd j, hν])
  have hw_nn : 0 ≤ 4 * (w - ν) ^ 2 * (w + 2 * ν) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [hw, hν])
  have hsum_nn : 0 ≤ ∑ j : Fin m, (d j - 2 * ν) ^ 2 * (d j + 4 * ν) :=
    Finset.sum_nonneg fun j _ ↦ hnn j
  refine ⟨by linarith, fun hLp heq ↦ ?_⟩
  have hνp : 0 < ν := div_pos hLp hden
  have hzero1 : ∑ j : Fin m, (d j - 2 * ν) ^ 2 * (d j + 4 * ν) = 0 := by linarith
  have hzero2 : 4 * (w - ν) ^ 2 * (w + 2 * ν) = 0 := by linarith
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hzero1 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with hsq | hpos
    · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]; ring
    · linarith [hd j, hνp]
  · rcases mul_eq_zero.mp hzero2 with hsq | hpos
    · have h0 : (w - ν) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · linarith

private lemma partition_eq_uniform_cuts {a b : ℝ} {k : ℕ} (_hk : 1 ≤ k) {y : Fin (k + 1) → ℝ}
    (hy0 : y 0 = a) (hd : ∀ j : Fin k, y j.succ - y j.castSucc = (b - a) / (k : ℝ)) :
    ∀ i : Fin (k + 1), y i = a + (i.1 : ℝ) * (b - a) / (k : ℝ) := by
  have hnat : ∀ n (hn : n ≤ k), y ⟨n, by omega⟩ = a + (n : ℝ) * (b - a) / (k : ℝ) := by
    intro n
    induction n with
    | zero => intro _; simpa using hy0
    | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hstep := hd ⟨n, by omega⟩
        change y ⟨n + 1, by omega⟩ - y ⟨n, by omega⟩ = (b - a) / (k : ℝ) at hstep
        have hgoal : a + ((n + 1 : ℕ) : ℝ) * (b - a) / (k : ℝ) =
            (a + (n : ℝ) * (b - a) / (k : ℝ)) + (b - a) / (k : ℝ) := by push_cast; ring
        linarith
  intro i; exact hnat i.1 (by omega)

private lemma uniform_cuts_isPartitionCuts {a b : ℝ} (hab : a ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    IsPartitionCuts a b k (fun i ↦ a + (i.1 : ℝ) * (b - a) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by simp, by simp [mul_div_cancel_left₀ _ hk_ne], fun i j hij ↦ ?_⟩
  dsimp only
  have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
  have hnn : 0 ≤ (b - a) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hmul : (i.1 : ℝ) * ((b - a) / (k : ℝ)) ≤ (j.1 : ℝ) * ((b - a) / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hij' hnn
  linarith [show a + (i.1 : ℝ) * (b - a) / (k : ℝ) = a + (i.1 : ℝ) * ((b - a) / (k : ℝ)) by ring,
    show a + (j.1 : ℝ) * (b - a) / (k : ℝ) = a + (j.1 : ℝ) * ((b - a) / (k : ℝ)) by ring]

private lemma sum_step_eq_sub {k : ℕ} (y : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, (y j.succ - y j.castSucc) = y (Fin.last k) - y 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' : ∑ i : Fin k, (y i.castSucc.succ - y i.castSucc.castSucc) =
          y (Fin.last k).castSucc - y 0 := by
        simpa [Fin.castSucc_succ] using ih (fun j ↦ y j.castSucc)
      rw [ih']
      change (y (Fin.last k).castSucc - y 0) +
        (y (Fin.last (k + 1)) - y (Fin.last k).castSucc) = _
      ring

/-- Exact closed-form minimum $k$-partition cost on $[a, b] \subseteq [0, 1/2]$ and uniqueness of
the uniform partition when $a < b$. -/
theorem minPartitionCost_of_le_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    minPartitionCost a b k = (b - a) ^ 3 / (24 * (k : ℝ) ^ 2) ∧
      (a < b → ∀ y, IsOptimalPartition a b k y →
        ∀ i : Fin (k + 1), y i = a + (i.1 : ℝ) * (b - a) / (k : ℝ)) := by
  let u : Fin (k + 1) → ℝ := fun i ↦ a + (i.1 : ℝ) * (b - a) / (k : ℝ)
  have hu_cuts := uniform_cuts_isPartitionCuts hab hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_cost : partitionCost k u = (b - a) ^ 3 / (24 * (k : ℝ) ^ 2) := by
    rw [partitionCost_def]
    have hterm : ∀ j : Fin k,
        halfIntervalVariance (u j.castSucc) (u j.succ) =
          (b - a) ^ 3 / (24 * (k : ℝ) ^ 3) := fun j ↦ by
      have h0 : 0 ≤ u j.castSucc := ha.trans (hu_cuts.1 ▸ hu_cuts.2.2 (Fin.zero_le _))
      have h12 : u j.succ ≤ 1 / 2 := ((hu_cuts.2.2 (Fin.le_last _)).trans_eq hu_cuts.2.1).trans hb
      rw [halfIntervalVariance_of_le_half h0 (hu_cuts.2.2 (Fin.castSucc_le_succ j)) h12]
      have hdiff : u j.succ - u j.castSucc = (b - a) / (k : ℝ) := by
        dsimp only [u]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast
        field_simp [hk_ne]; ring
      rw [hdiff]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]
  have hpc_eq : ∀ y : Fin (k + 1) → ℝ, IsPartitionCuts a b k y →
      partitionCost k y = (∑ j : Fin k, (y j.succ - y j.castSucc) ^ 3) / 24 := fun y hy ↦ by
    rw [partitionCost_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact halfIntervalVariance_of_le_half (ha.trans (hy.1 ▸ hy.2.2 (Fin.zero_le _)))
      (hy.2.2 (Fin.castSucc_le_succ j)) ((hy.2.2 (Fin.le_last _)).trans_eq hy.2.1 |>.trans hb)
  have hmin_eq : minPartitionCost a b k = (b - a) ^ 3 / (24 * (k : ℝ) ^ 2) := by
    refine le_antisymm ((minPartitionCost_le hu_cuts).trans_eq hu_cost) ?_
    rw [minPartitionCost_def]
    refine le_csInf ⟨_, u, hu_cuts, hu_cost⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    rw [hpc_eq y hy]
    have hsum : ∑ j : Fin k, (y j.succ - y j.castSucc) = b - a := by
      rw [sum_step_eq_sub, hy.1, hy.2.1]
    have hge := (sum_cube_ge_and_eq_iff hk
      (fun j ↦ sub_nonneg.mpr (hy.2.2 (Fin.castSucc_le_succ j)))
      (sub_nonneg.mpr hab) hsum).1
    have hdiv : (b - a) ^ 3 / (24 * (k : ℝ) ^ 2) = ((b - a) ^ 3 / (k : ℝ) ^ 2) / 24 := by ring
    linarith
  refine ⟨hmin_eq, fun hlt y hy i ↦ ?_⟩
  have hsum : ∑ j : Fin k, (y j.succ - y j.castSucc) = b - a := by
    rw [sum_step_eq_sub, hy.1.1, hy.1.2.1]
  have hcube : ∑ j : Fin k, (y j.succ - y j.castSucc) ^ 3 = (b - a) ^ 3 / (k : ℝ) ^ 2 := by
    have h2 := hy.2; rw [hpc_eq y hy.1, hmin_eq] at h2
    have hdiv : (b - a) ^ 3 / (24 * (k : ℝ) ^ 2) = ((b - a) ^ 3 / (k : ℝ) ^ 2) / 24 := by ring
    linarith
  have hd := (sum_cube_ge_and_eq_iff hk (fun j ↦ sub_nonneg.mpr (hy.1.2.2 (Fin.castSucc_le_succ j)))
    (sub_nonneg.mpr hab) hsum).2 (sub_pos.mpr hlt) hcube
  exact partition_eq_uniform_cuts hk hy.1.1 hd i

/-- Exact closed-form minimum $k$-partition cost on $[a, b] \subseteq [1/2, 3/4]$ and uniqueness
of the uniform partition when $a < b$. -/
theorem minPartitionCost_of_half_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    minPartitionCost a b k = (b - a) ^ 3 / (12 * (k : ℝ) ^ 2) ∧
      (a < b → ∀ y, IsOptimalPartition a b k y →
        ∀ i : Fin (k + 1), y i = a + (i.1 : ℝ) * (b - a) / (k : ℝ)) := by
  let u : Fin (k + 1) → ℝ := fun i ↦ a + (i.1 : ℝ) * (b - a) / (k : ℝ)
  have hu_cuts := uniform_cuts_isPartitionCuts hab hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_cost : partitionCost k u = (b - a) ^ 3 / (12 * (k : ℝ) ^ 2) := by
    rw [partitionCost_def]
    have hterm : ∀ j : Fin k,
        halfIntervalVariance (u j.castSucc) (u j.succ) =
          (b - a) ^ 3 / (12 * (k : ℝ) ^ 3) := fun j ↦ by
      have h0 : 1 / 2 ≤ u j.castSucc := ha.trans (hu_cuts.1 ▸ hu_cuts.2.2 (Fin.zero_le _))
      have h34 : u j.succ ≤ 3 / 4 := ((hu_cuts.2.2 (Fin.le_last _)).trans_eq hu_cuts.2.1).trans hb
      rw [halfIntervalVariance_of_half_le h0 (hu_cuts.2.2 (Fin.castSucc_le_succ j)) h34]
      have hdiff : u j.succ - u j.castSucc = (b - a) / (k : ℝ) := by
        dsimp only [u]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast
        field_simp [hk_ne]; ring
      rw [hdiff]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]
  have hpc_eq : ∀ y : Fin (k + 1) → ℝ, IsPartitionCuts a b k y →
      partitionCost k y = (∑ j : Fin k, (y j.succ - y j.castSucc) ^ 3) / 12 := fun y hy ↦ by
    rw [partitionCost_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact halfIntervalVariance_of_half_le (ha.trans (hy.1 ▸ hy.2.2 (Fin.zero_le _)))
      (hy.2.2 (Fin.castSucc_le_succ j)) ((hy.2.2 (Fin.le_last _)).trans_eq hy.2.1 |>.trans hb)
  have hmin_eq : minPartitionCost a b k = (b - a) ^ 3 / (12 * (k : ℝ) ^ 2) := by
    refine le_antisymm ((minPartitionCost_le hu_cuts).trans_eq hu_cost) ?_
    rw [minPartitionCost_def]
    refine le_csInf ⟨_, u, hu_cuts, hu_cost⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    rw [hpc_eq y hy]
    have hsum : ∑ j : Fin k, (y j.succ - y j.castSucc) = b - a := by
      rw [sum_step_eq_sub, hy.1, hy.2.1]
    have hge := (sum_cube_ge_and_eq_iff hk
      (fun j ↦ sub_nonneg.mpr (hy.2.2 (Fin.castSucc_le_succ j)))
      (sub_nonneg.mpr hab) hsum).1
    have hdiv : (b - a) ^ 3 / (12 * (k : ℝ) ^ 2) = ((b - a) ^ 3 / (k : ℝ) ^ 2) / 12 := by ring
    linarith
  refine ⟨hmin_eq, fun hlt y hy i ↦ ?_⟩
  have hsum : ∑ j : Fin k, (y j.succ - y j.castSucc) = b - a := by
    rw [sum_step_eq_sub, hy.1.1, hy.1.2.1]
  have hcube : ∑ j : Fin k, (y j.succ - y j.castSucc) ^ 3 = (b - a) ^ 3 / (k : ℝ) ^ 2 := by
    have h2 := hy.2; rw [hpc_eq y hy.1, hmin_eq] at h2
    have hdiv : (b - a) ^ 3 / (12 * (k : ℝ) ^ 2) = ((b - a) ^ 3 / (k : ℝ) ^ 2) / 12 := by ring
    linarith
  have hd := (sum_cube_ge_and_eq_iff hk (fun j ↦ sub_nonneg.mpr (hy.1.2.2 (Fin.castSucc_le_succ j)))
    (sub_nonneg.mpr hab) hsum).2 (sub_pos.mpr hlt) hcube
  exact partition_eq_uniform_cuts hk hy.1.1 hd i

/-- Exact right-fixed cell cost on $[u, b] \subseteq [1/2, 3/4]$ equals $(b - u)^3 / 3$. -/
theorem rightFixedCost_of_half_le {b u : ℝ} (hu : 1 / 2 ≤ u) (hub : u ≤ b) (hb : b ≤ 3 / 4) :
    rightFixedCost b u = (b - u) ^ 3 / 3 := by
  rw [rightFixedCost_eq_integral hub, intervalIntegral.integral_of_le hub]
  have hc := eqOn_halfDensity_right hu hub hb
  rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
      rw [hc (by rwa [uIoc_of_le hub]), mul_one]),
    ← intervalIntegral.integral_of_le hub, intervalIntegral_sub_sq_eq]
  ring

/-- Exact closed-form minimum right-fixed $m$-partition cost on $[a, b] \subseteq [1/2, 3/4]$ and
uniqueness of the optimal right-fixed cuts when $a < b$. -/
theorem minRightFixedPartitionCost_of_half_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3 / 4) (m : ℕ) :
    minRightFixedPartitionCost a b m = (b - a) ^ 3 / (3 * (2 * (m : ℝ) + 1) ^ 2) ∧
      (a < b → ∀ y, IsOptimalRightFixedPartition a b m y →
        ∀ i : Fin (m + 1), y i = a + 2 * (i.1 : ℝ) * (b - a) / (2 * (m : ℝ) + 1)) := by
  let u : Fin (m + 1) → ℝ := fun i ↦ a + 2 * (i.1 : ℝ) * (b - a) / (2 * (m : ℝ) + 1)
  have hden_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  have hden_ne : 2 * (m : ℝ) + 1 ≠ 0 := hden_pos.ne'
  have hu_rf : IsRightFixedCuts a b m u := by
    refine ⟨by simp [u], ?_, fun i j hij ↦ ?_⟩
    · dsimp only [u]; rw [Fin.val_last]
      have hle : 2 * (m : ℝ) / (2 * (m : ℝ) + 1) ≤ 1 := by rw [div_le_one hden_pos]; linarith
      nlinarith [sub_nonneg.mpr hab, show 2 * (m : ℝ) * (b - a) / (2 * (m : ℝ) + 1) =
        (2 * (m : ℝ) / (2 * (m : ℝ) + 1)) * (b - a) by ring]
    · dsimp only [u]
      have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
      have hnn : 0 ≤ 2 * (b - a) / (2 * (m : ℝ) + 1) :=
        div_nonneg (by linarith) hden_pos.le
      have hmul : (i.1 : ℝ) * (2 * (b - a) / (2 * (m : ℝ) + 1)) ≤
          (j.1 : ℝ) * (2 * (b - a) / (2 * (m : ℝ) + 1)) := mul_le_mul_of_nonneg_right hij' hnn
      linarith [show a + 2 * (i.1 : ℝ) * (b - a) / (2 * (m : ℝ) + 1) =
          a + (i.1 : ℝ) * (2 * (b - a) / (2 * (m : ℝ) + 1)) by ring,
        show a + 2 * (j.1 : ℝ) * (b - a) / (2 * (m : ℝ) + 1) =
          a + (j.1 : ℝ) * (2 * (b - a) / (2 * (m : ℝ) + 1)) by ring]
  have hu_cost : rightFixedPartitionCost b m u = (b - a) ^ 3 / (3 * (2 * (m : ℝ) + 1) ^ 2) := by
    rw [rightFixedPartitionCost_def, partitionCost_def]
    have hterm : ∀ j : Fin m,
        halfIntervalVariance (u j.castSucc) (u j.succ) =
          8 * (b - a) ^ 3 / (12 * (2 * (m : ℝ) + 1) ^ 3) := fun j ↦ by
      have h0 : 1 / 2 ≤ u j.castSucc := ha.trans (hu_rf.1 ▸ hu_rf.2.2 (Fin.zero_le _))
      have hb' : u j.succ ≤ 3 / 4 := ((hu_rf.2.2 (Fin.le_last _)).trans hu_rf.2.1).trans hb
      rw [halfIntervalVariance_of_half_le h0 (hu_rf.2.2 (Fin.castSucc_le_succ j)) hb']
      have hdiff : u j.succ - u j.castSucc = 2 * (b - a) / (2 * (m : ℝ) + 1) := by
        dsimp only [u]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast
        field_simp [hden_ne]; ring
      rw [hdiff]; field_simp [hden_ne]; ring
    have hrf : rightFixedCost b (u (Fin.last m)) =
        (b - a) ^ 3 / (3 * (2 * (m : ℝ) + 1) ^ 3) := by
      rw [rightFixedCost_of_half_le (ha.trans (hu_rf.1 ▸ hu_rf.2.2 (Fin.zero_le _)))
        hu_rf.2.1 hb]
      have hlast : b - u (Fin.last m) = (b - a) / (2 * (m : ℝ) + 1) := by
        dsimp only [u]; rw [Fin.val_last]; field_simp [hden_ne]; ring
      rw [hlast]; field_simp [hden_ne]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hrf]
    field_simp [hden_ne]; ring
  have hrf_eq : ∀ y : Fin (m + 1) → ℝ, IsRightFixedCuts a b m y →
      rightFixedPartitionCost b m y =
        (∑ j : Fin m, (y j.succ - y j.castSucc) ^ 3 + 4 * (b - y (Fin.last m)) ^ 3) / 12 := by
    intro y hy
    rw [rightFixedPartitionCost_def, partitionCost_def]
    have h1 : ∑ j : Fin m, halfIntervalVariance (y j.castSucc) (y j.succ) =
        (∑ j : Fin m, (y j.succ - y j.castSucc) ^ 3) / 12 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ halfIntervalVariance_of_half_le
        (ha.trans (hy.1 ▸ hy.2.2 (Fin.zero_le _))) (hy.2.2 (Fin.castSucc_le_succ j))
        (((hy.2.2 (Fin.le_last _)).trans hy.2.1).trans hb)
    have h2 : rightFixedCost b (y (Fin.last m)) = (b - y (Fin.last m)) ^ 3 / 3 :=
      rightFixedCost_of_half_le (ha.trans (hy.1 ▸ hy.2.2 (Fin.zero_le _))) hy.2.1 hb
    rw [h1, h2]; ring
  have hmin_eq : minRightFixedPartitionCost a b m =
      (b - a) ^ 3 / (3 * (2 * (m : ℝ) + 1) ^ 2) := by
    refine le_antisymm ((minRightFixedPartitionCost_le hu_rf).trans_eq hu_cost) ?_
    rw [minRightFixedPartitionCost_def]
    refine le_csInf ⟨_, u, hu_rf, hu_cost⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    rw [hrf_eq y hy]
    have hsum : ∑ j : Fin m, (y j.succ - y j.castSucc) + (b - y (Fin.last m)) = b - a := by
      rw [sum_step_eq_sub, hy.1]; ring
    have hge := (sum_cube_rightFixed_ge_and_eq_iff
      (fun j ↦ sub_nonneg.mpr (hy.2.2 (Fin.castSucc_le_succ j)))
      (sub_nonneg.mpr hy.2.1) (sub_nonneg.mpr hab) hsum).1
    have hdiv : (b - a) ^ 3 / (3 * (2 * (m : ℝ) + 1) ^ 2) =
        (4 * (b - a) ^ 3 / (2 * (m : ℝ) + 1) ^ 2) / 12 := by
      field_simp [hden_ne]; ring
    linarith
  refine ⟨hmin_eq, fun hlt y hy i ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; have hi0 : i = 0 := Fin.ext (by omega); subst hi0; simpa [u] using hy.1.1
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hsum : ∑ j : Fin m, (y j.succ - y j.castSucc) + (b - y (Fin.last m)) = b - a := by
      rw [sum_step_eq_sub, hy.1.1]; ring
    have hcube : ∑ j : Fin m, (y j.succ - y j.castSucc) ^ 3 + 4 * (b - y (Fin.last m)) ^ 3 =
        4 * (b - a) ^ 3 / (2 * (m : ℝ) + 1) ^ 2 := by
      have h2 := hy.2; rw [hrf_eq y hy.1, hmin_eq] at h2
      have hdiv : (b - a) ^ 3 / (3 * (2 * (m : ℝ) + 1) ^ 2) =
          (4 * (b - a) ^ 3 / (2 * (m : ℝ) + 1) ^ 2) / 12 := by
        field_simp [hden_ne]; ring
      linarith
    have hd := ((sum_cube_rightFixed_ge_and_eq_iff
      (fun j ↦ sub_nonneg.mpr (hy.1.2.2 (Fin.castSucc_le_succ j)))
      (sub_nonneg.mpr hy.1.2.1) (sub_nonneg.mpr hab) hsum).2 (sub_pos.mpr hlt) hcube).1
    let b' : ℝ := a + (m : ℝ) * (2 * (b - a) / (2 * (m : ℝ) + 1))
    have hb'_step : (b' - a) / (m : ℝ) = 2 * (b - a) / (2 * (m : ℝ) + 1) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      dsimp only [b']; field_simp [hm_ne, hden_ne]; ring
    have hpar := partition_eq_uniform_cuts (b := b') hm1 hy.1.1 (fun j ↦ by
      rw [hd j, hb'_step]) i
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [hpar]; dsimp only [b']; field_simp [hm_ne, hden_ne]; ring

/-- Closed-form algebraic formula for `evenSplitPartitionCost N k` ($1 \le k < N$). -/
theorem evenSplitPartitionCost_eq {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    evenSplitPartitionCost N k =
      1 / (192 * (k : ℝ) ^ 2) + 1 / (768 * ((N - k : ℕ) : ℝ) ^ 2) := by
  rw [evenSplitPartitionCost_def,
    (minPartitionCost_of_le_half le_rfl (by norm_num) le_rfl hk).1,
    (minPartitionCost_of_half_le le_rfl (by norm_num) le_rfl (by omega : 1 ≤ N - k)).1]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk_ne : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 / 2 - (0 : ℝ)) ^ 3 / (24 * (k : ℝ) ^ 2) = 1 / (192 * (k : ℝ) ^ 2) := by ring
  have h2 : (3 / 4 - (1 / 2 : ℝ)) ^ 3 / (12 * ((N - k : ℕ) : ℝ) ^ 2) =
      1 / (768 * ((N - k : ℕ) : ℝ) ^ 2) := by field_simp [hNk_ne]; ring
  rw [h1, h2]

/-- Closed-form algebraic formula for `oddSplitPartitionCost N k` ($1 \le k \le N$). -/
theorem oddSplitPartitionCost_eq {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    oddSplitPartitionCost N k =
      1 / (192 * (k : ℝ) ^ 2) + 1 / (192 * (2 * ((N - k : ℕ) : ℝ) + 1) ^ 2) := by
  have _ := hkN
  rw [oddSplitPartitionCost_def,
    (minPartitionCost_of_le_half le_rfl (by norm_num) le_rfl hk).1,
    (minRightFixedPartitionCost_of_half_le le_rfl (by norm_num) le_rfl (N - k)).1]
  have h1 : (1 / 2 - (0 : ℝ)) ^ 3 / (24 * (k : ℝ) ^ 2) = 1 / (192 * (k : ℝ) ^ 2) := by ring
  have h2 : (3 / 4 - (1 / 2 : ℝ)) ^ 3 / (3 * (2 * ((N - k : ℕ) : ℝ) + 1) ^ 2) =
      1 / (192 * (2 * ((N - k : ℕ) : ℝ) + 1) ^ 2) := by
    have hden : 2 * ((N - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [h1, h2]

/-! ### Straddling Cell Quadratic Equation, Half-Cost, and Linear Remainder -/

/-- Universal $(p, D)$ quadratic critical equation `straddleQuad p D c = 0` satisfied by the
centroid $c$ of the interval straddling $1/2$ in any optimal symmetric partition. -/
@[expose] noncomputable def straddleQuad (p D : ℕ) (c : ℝ) : ℝ :=
  let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
  let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
  4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1)

/-- Definitional equation for `straddleQuad`. -/
theorem straddleQuad_def (p D : ℕ) (c : ℝ) :
    straddleQuad p D c =
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) := rfl

/-- Total half-domain partition cost on $[0, 3/4]$ with straddling cell $[u, v]$ ($p$ cells left
of $u$, $D = 2q$ or $2q + 1$ subintervals right of $v$). -/
@[expose] noncomputable def straddleHalfCost (p D : ℕ) (u v : ℝ) : ℝ :=
  (if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2)) + halfIntervalVariance u v +
    (if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2))

/-- Definitional equation for `straddleHalfCost`. -/
theorem straddleHalfCost_def (p D : ℕ) (u v : ℝ) :
    straddleHalfCost p D u v =
      (if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2)) + halfIntervalVariance u v +
        (if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)) := rfl

/-- Exact linear remainder equal to `2 * straddleHalfCost p D u v` modulo `straddleQuad p D c`
for $1 \le p$ and $1 \le D$. -/
@[expose] noncomputable def straddleLinearRem (p D : ℕ) (c : ℝ) : ℝ :=
  ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) -
      4 * c * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) /
    (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) +
      (D : ℝ) * ((D : ℝ) + 2)))

/-- Definitional equation for `straddleLinearRem`. -/
theorem straddleLinearRem_def (p D : ℕ) (c : ℝ) :
    straddleLinearRem p D c =
      ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) -
          4 * c * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) /
        (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) +
          (D : ℝ) * ((D : ℝ) + 2))) :=
  rfl

/-- Parallel-axis upper bound polynomial on `2 * straddleHalfCost p D u v` evaluated at an
arbitrary reference centroid $c_0$. -/
@[expose] noncomputable def straddleUpperBound (p D : ℕ) (u v c₀ : ℝ) : ℝ :=
  2 * ((if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2)) +
    ((1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
      2 * c₀ * ((1 / 4 - u ^ 2) / 4 + (v ^ 2 - 1 / 4) / 2) +
      c₀ ^ 2 * ((1 / 2 - u) / 2 + (v - 1 / 2))) +
    (if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)))

/-- Definitional equation for `straddleUpperBound`. -/
theorem straddleUpperBound_def (p D : ℕ) (u v c₀ : ℝ) :
    straddleUpperBound p D u v c₀ =
      2 * ((if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2)) +
        ((1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
          2 * c₀ * ((1 / 4 - u ^ 2) / 4 + (v ^ 2 - 1 / 4) / 2) +
          c₀ ^ 2 * ((1 / 2 - u) / 2 + (v - 1 / 2))) +
        (if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2))) :=
  rfl

/-- Exact quadratic-integral formula for $\int_u^v (x - c_0)^2 f(x)\,dx$ when $u \le 1/2 \le v$. -/
theorem integral_sq_sub_mul_halfDensity {u v c₀ : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) :
    ∫ x in u..v, (x - c₀) ^ 2 * overlapUniformDensity (1 / 2) x =
      (1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
        2 * c₀ * ((1 / 4 - u ^ 2) / 4 + (v ^ 2 - 1 / 4) / 2) +
        c₀ ^ 2 * ((1 / 2 - u) / 2 + (v - 1 / 2)) := by
  have hadd := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_mul_halfDensity u (1 / 2) c₀)
    (intervalIntegrable_sq_mul_halfDensity (1 / 2) v c₀)).symm
  rw [hadd]
  have hL : ∫ x in u..(1 / 2 : ℝ), (x - c₀) ^ 2 * overlapUniformDensity (1 / 2) x =
      (1 / 2) * ∫ x in u..(1 / 2 : ℝ), (x - c₀) ^ 2 := by
    have hc := eqOn_halfDensity_left hu0 hu le_rfl
    rw [intervalIntegral.integral_congr (fun x hx ↦ by rw [hc hx]),
      intervalIntegral.integral_mul_const]; ring
  have hR : ∫ x in (1 / 2 : ℝ)..v, (x - c₀) ^ 2 * overlapUniformDensity (1 / 2) x =
      ∫ x in (1 / 2 : ℝ)..v, (x - c₀) ^ 2 := by
    have hc := eqOn_halfDensity_right le_rfl hv hv34
    rw [intervalIntegral.integral_of_le hv,
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
        rw [hc (by rwa [uIoc_of_le hv]), mul_one]),
      ← intervalIntegral.integral_of_le hv]
  rw [hL, hR, intervalIntegral_sub_sq_eq, intervalIntegral_sub_sq_eq]; ring

/-- Closed-form straddling centroid equation and interval variance on $[u, v]$ with
$0 \le u \le 1/2 \le v \le 3/4$ and $u < v$. -/
theorem halfIntervalVariance_straddle_eq {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v) :
    let c := halfIntervalCentroid u v
    4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1 ∧
      halfIntervalVariance u v =
        (1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 - c ^ 2 * (4 * v - 2 * u - 1) / 4 := by
  intro c
  have hden : 4 * v - 2 * u - 1 > 0 := by linarith
  have hc1 : ∫ x in u..v, x * overlapUniformDensity (1 / 2) x =
      (8 * v ^ 2 - 4 * u ^ 2 - 1) / 16 := by
    have hadd := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_halfDensity (g := id) continuous_id' u (1 / 2))
      (intervalIntegrable_mul_halfDensity (g := id) continuous_id' (1 / 2) v)).symm
    have hL : ∫ x in u..(1 / 2 : ℝ), x * overlapUniformDensity (1 / 2) x =
        (1 / 2) * ∫ x in u..(1 / 2 : ℝ), x := by
      have hc := eqOn_halfDensity_left hu0 hu le_rfl
      rw [intervalIntegral.integral_congr (fun x hx ↦ by rw [hc hx]),
        intervalIntegral.integral_mul_const]; ring
    have hR : ∫ x in (1 / 2 : ℝ)..v, x * overlapUniformDensity (1 / 2) x =
        ∫ x in (1 / 2 : ℝ)..v, x := by
      have hc := eqOn_halfDensity_right le_rfl hv hv34
      rw [intervalIntegral.integral_of_le hv,
        setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
          rw [hc (by rwa [uIoc_of_le hv]), mul_one]),
        ← intervalIntegral.integral_of_le hv]
    simp only [id_eq] at hadd
    rw [hadd, hL, hR, integral_id_eq, integral_id_eq]; ring
  have hm : ∫ x in u..v, overlapUniformDensity (1 / 2) x = (4 * v - 2 * u - 1) / 4 := by
    have hadd := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_halfDensity (g := fun _ ↦ (1 : ℝ)) continuous_const u (1 / 2))
      (intervalIntegrable_mul_halfDensity (g := fun _ ↦ (1 : ℝ)) continuous_const
        (1 / 2) v)).symm
    have hL : ∫ x in u..(1 / 2 : ℝ), overlapUniformDensity (1 / 2) x = (1 / 2 - u) / 2 := by
      have hc := eqOn_halfDensity_left hu0 hu le_rfl
      rw [intervalIntegral.integral_congr (fun x hx ↦ hc hx), intervalIntegral.integral_const,
        smul_eq_mul]; ring
    have hR : ∫ x in (1 / 2 : ℝ)..v, overlapUniformDensity (1 / 2) x = v - 1 / 2 := by
      have hc := eqOn_halfDensity_right le_rfl hv hv34
      rw [intervalIntegral.integral_of_le hv,
        setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ hc (by rwa [uIoc_of_le hv])),
        setIntegral_const, Real.volume_real_Ioc_of_le hv, smul_eq_mul, mul_one]
    simp only [one_mul] at hadd
    rw [hadd, hL, hR]; ring
  have hce : 4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1 := by
    have hc_mul : c * ((4 * v - 2 * u - 1) / 4) = (8 * v ^ 2 - 4 * u ^ 2 - 1) / 16 := by
      dsimp only [c]; rw [halfIntervalCentroid_def, hc1, hm]
      exact div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨hce, ?_⟩
  rw [halfIntervalVariance_def, ite_eq_left_iff.mpr (fun hn ↦ absurd huv hn)]
  change ∫ x in u..v, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x = _
  rw [integral_sq_sub_mul_halfDensity hu0 hu hv hv34]
  have hsub : (1 / 4 - u ^ 2) / 4 + (v ^ 2 - 1 / 4) / 2 = c * (4 * v - 2 * u - 1) / 4 := by
    linarith [hce]
  rw [hsub]; ring

/-- Parallel-axis upper bound on `2 * straddleHalfCost p D u v` for any reference $c_0$. -/
theorem two_mul_straddleHalfCost_le (p D : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v) (c₀ : ℝ) :
    2 * straddleHalfCost p D u v ≤ straddleUpperBound p D u v c₀ := by
  rw [straddleHalfCost_def, straddleUpperBound]
  have hle := halfIntervalVariance_le_integral hu0 huv hv34 c₀
  rw [integral_sq_sub_mul_halfDensity hu0 hu hv hv34] at hle
  linarith

/-- Lower bound of `straddleHalfCost p D u v` by decoupled split costs on $[0, 1/2]$ and
$[1/2, 3/4]$ (taking $u = 0$ when $p = 0$ and $v = 3/4$ when $D = 0$). -/
theorem straddleHalfCost_ge_split (p D : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (hp0 : p = 0 → u = 0) (hD0 : D = 0 → v = 3 / 4) :
    1 / (192 * ((p : ℝ) + 1) ^ 2) + 1 / (192 * ((D : ℝ) + 2) ^ 2) ≤
      straddleHalfCost p D u v := by
  have hsplit : halfIntervalVariance u (1 / 2) + halfIntervalVariance (1 / 2) v ≤
      halfIntervalVariance u v := by
    rcases eq_or_lt_of_le hu with rfl | hu_lt
    · rw [halfIntervalVariance_of_le le_rfl, zero_add]
    · rcases eq_or_lt_of_le hv with rfl | hv_lt
      · rw [halfIntervalVariance_of_le le_rfl, add_zero]
      · exact (halfIntervalVariance_strict_split hu0 hu_lt hv_lt hv34).le
  rw [halfIntervalVariance_of_le_half hu0 hu le_rfl,
    halfIntervalVariance_of_half_le le_rfl hv hv34] at hsplit
  have hleft : 1 / (192 * ((p : ℝ) + 1) ^ 2) ≤
      (if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2)) + (1 / 2 - u) ^ 3 / 24 := by
    by_cases hpz : p = 0
    · simp only [hpz, ↓reduceIte, hp0 hpz]; norm_num
    · simp only [hpz, ↓reduceIte]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpz)
      have hp1 : (0 : ℝ) < p + 1 := by positivity
      let μ := (1 : ℝ) / (2 * (p + 1))
      have h1 : 0 ≤ (u / p - μ) ^ 2 * (u / p + 2 * μ) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      have h2 : 0 ≤ (1 / 2 - u - μ) ^ 2 * (1 / 2 - u + 2 * μ) :=
        mul_nonneg (sq_nonneg _) (by linarith [show (0 : ℝ) < μ by positivity])
      have hid : (p : ℝ) * ((u / p - μ) ^ 2 * (u / p + 2 * μ)) +
          (1 / 2 - u - μ) ^ 2 * (1 / 2 - u + 2 * μ) =
          u ^ 3 / (p : ℝ) ^ 2 + (1 / 2 - u) ^ 3 - 1 / (8 * ((p : ℝ) + 1) ^ 2) := by
        dsimp only [μ]; field_simp [hp_pos.ne', hp1.ne']; ring
      have hnn : 0 ≤ u ^ 3 / (p : ℝ) ^ 2 + (1 / 2 - u) ^ 3 - 1 / (8 * ((p : ℝ) + 1) ^ 2) := by
        rw [← hid]; exact add_nonneg (mul_nonneg hp_pos.le h1) h2
      have hdiv : u ^ 3 / (24 * (p : ℝ) ^ 2) + (1 / 2 - u) ^ 3 / 24 -
          1 / (192 * ((p : ℝ) + 1) ^ 2) =
          (u ^ 3 / (p : ℝ) ^ 2 + (1 / 2 - u) ^ 3 - 1 / (8 * ((p : ℝ) + 1) ^ 2)) / 24 := by
        field_simp [hp_pos.ne', hp1.ne']; ring
      linarith
  have hright : 1 / (192 * ((D : ℝ) + 2) ^ 2) ≤
      (if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)) + (v - 1 / 2) ^ 3 / 12 := by
    by_cases hDz : D = 0
    · simp only [hDz, ↓reduceIte, hD0 hDz]; norm_num
    · simp only [hDz, ↓reduceIte]
      have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hDz)
      have hD2 : (0 : ℝ) < D + 2 := by positivity
      let ν := (1 : ℝ) / (4 * ((D : ℝ) + 2))
      let w := (3 / 4 - v) / (D : ℝ)
      let z := (v - 1 / 2) / 2
      have h1 : 0 ≤ (w - ν) ^ 2 * (w + 2 * ν) := by
        have hw0 : 0 ≤ w := div_nonneg (by linarith) hD_pos.le
        have hν0 : 0 ≤ ν := by positivity
        exact mul_nonneg (sq_nonneg _) (by linarith)
      have h2 : 0 ≤ (z - ν) ^ 2 * (z + 2 * ν) := by
        have hz0 : 0 ≤ z := by dsimp [z]; linarith
        have hν0 : 0 ≤ ν := by positivity
        exact mul_nonneg (sq_nonneg _) (by linarith)
      have hid : (D : ℝ) / 3 * ((w - ν) ^ 2 * (w + 2 * ν)) +
          2 / 3 * ((z - ν) ^ 2 * (z + 2 * ν)) =
          (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) + (v - 1 / 2) ^ 3 / 12 -
            1 / (192 * ((D : ℝ) + 2) ^ 2) := by
        dsimp only [ν, w, z]; field_simp [hD_pos.ne', hD2.ne']; ring
      have hnn : 0 ≤ (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) + (v - 1 / 2) ^ 3 / 12 -
          1 / (192 * ((D : ℝ) + 2) ^ 2) := by
        rw [← hid]; exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by norm_num) h2)
      linarith
  rw [straddleHalfCost_def]; linarith

private lemma straddle_poly_ab (a b c : ℝ) :
    let C := a * (-64 * b * c ^ 3 + 48 * b * c ^ 2 - 4 * b + 128 * c ^ 3 - 144 * c ^ 2 + 27) -
      64 * b * c ^ 3
    let Q := 2 * a * b - 9 * a + c ^ 2 * (8 * a * b - 16 * a + 8 * b) + c * (-8 * a * b + 24 * a)
    let P := -(4 * c + 1) * a * b + (8 * c + 3) * a - 4 * b * c
    let R := -(8 * a * c - 5 * a - 16 * b * c + 4 * b + 72 * c - 27)
    (a * b - 2 * a + b) * C = 2 * P * Q + a * b * R := by
  dsimp only; ring

private lemma straddle_cost_eq_linearRem_real {P D c : ℝ} (hP : P ≠ 0) (hD : D ≠ 0)
    (h2P1 : 2 * P + 1 ≠ 0) (hD1 : D + 1 ≠ 0)
    (hden_ne : 2 * (D ^ 2 + 2 * D - 1) * P * (P + 1) + D * (D + 2) ≠ 0)
    (hq : 4 * c * (4 * ((D * c + 3 / 4) / (D + 1)) - 2 * (2 * P * c / (2 * P + 1)) - 1) -
      (8 * ((D * c + 3 / 4) / (D + 1)) ^ 2 - 4 * (2 * P * c / (2 * P + 1)) ^ 2 - 1) = 0) :
    let u := 2 * P * c / (2 * P + 1)
    let v := (D * c + 3 / 4) / (D + 1)
    2 * (u ^ 3 / (24 * P ^ 2) + ((1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
        c ^ 2 * (4 * v - 2 * u - 1) / 4) + (3 / 4 - v) ^ 3 / (3 * D ^ 2)) =
      ((5 * P ^ 2 + 5 * P - D ^ 2 - 2 * D + 7) -
        4 * c * (2 * P ^ 2 + 2 * P - D ^ 2 - 2 * D + 4)) /
      (48 * (2 * (D ^ 2 + 2 * D - 1) * P * (P + 1) + D * (D + 2))) := by
  intro u v
  let A1 : ℝ := 2 * P + 1
  let B1 : ℝ := D + 1
  let a : ℝ := A1 ^ 2
  let b : ℝ := B1 ^ 2
  have hA1 : A1 ≠ 0 := h2P1
  have hB1 : B1 ≠ 0 := hD1
  have ha_ne : a ≠ 0 := pow_ne_zero 2 hA1
  have hb_ne : b ≠ 0 := pow_ne_zero 2 hB1
  have hC : 96 * a * b * (2 * (u ^ 3 / (24 * P ^ 2) + ((1 / 8 - u ^ 3) / 6 +
      (v ^ 3 - 1 / 8) / 3 - c ^ 2 * (4 * v - 2 * u - 1) / 4) +
      (3 / 4 - v) ^ 3 / (3 * D ^ 2))) =
      a * (-64 * b * c ^ 3 + 48 * b * c ^ 2 - 4 * b + 128 * c ^ 3 - 144 * c ^ 2 + 27) -
        64 * b * c ^ 3 := by
    have hu3 : u ^ 3 / (24 * P ^ 2) = P * c ^ 3 / (3 * A1 ^ 3) := by
      dsimp only [u, A1]; field_simp [hP, h2P1]; ring
    have hv3 : (3 / 4 - v) ^ 3 / (3 * D ^ 2) = D * (3 / 4 - c) ^ 3 / (3 * B1 ^ 3) := by
      dsimp only [v, B1]; field_simp [hD, hD1]; ring
    rw [hu3, hv3]
    have hP_eq : P = (A1 - 1) / 2 := by dsimp only [A1]; ring
    have hD_eq : D = B1 - 1 := by dsimp only [B1]; ring
    have hu_eq : u = (A1 - 1) * c / A1 := by dsimp only [u, A1]; field_simp [h2P1]; ring
    have hv_eq : v = ((B1 - 1) * c + 3 / 4) / B1 := by dsimp only [v, B1]; field_simp [hD1]; ring
    rw [hu_eq, hv_eq, hP_eq, hD_eq]
    dsimp only [a, b]
    field_simp [hA1, hB1]; ring
  have hQ0 : 2 * a * b - 9 * a + c ^ 2 * (8 * a * b - 16 * a + 8 * b) +
      c * (-8 * a * b + 24 * a) = 0 := by
    have hQ : 2 * a * b * (4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1)) =
        2 * a * b - 9 * a + c ^ 2 * (8 * a * b - 16 * a + 8 * b) + c * (-8 * a * b + 24 * a) := by
      dsimp only [a, b, u, v, A1, B1]; field_simp [h2P1, hD1]; ring
    rw [← hQ, show (4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1)) = 0 from hq,
      mul_zero]
  have hab_id := straddle_poly_ab a b c
  dsimp only at hab_id
  rw [hQ0, mul_zero, zero_add] at hab_id
  have hden_ab : a * b - 2 * a + b =
      2 * (2 * (D ^ 2 + 2 * D - 1) * P * (P + 1) + D * (D + 2)) := by
    dsimp only [a, b, A1, B1]; ring
  have hrem_ab : -(8 * a * c - 5 * a - 16 * b * c + 4 * b + 72 * c - 27) =
      4 * ((5 * P ^ 2 + 5 * P - D ^ 2 - 2 * D + 7) -
        4 * c * (2 * P ^ 2 + 2 * P - D ^ 2 - 2 * D + 4)) := by
    dsimp only [a, b, A1, B1]; ring
  have hclr : (a * b - 2 * a + b) * (96 * a * b *
      (2 * (u ^ 3 / (24 * P ^ 2) + ((1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
        c ^ 2 * (4 * v - 2 * u - 1) / 4) + (3 / 4 - v) ^ 3 / (3 * D ^ 2)))) =
      a * b * (4 * ((5 * P ^ 2 + 5 * P - D ^ 2 - 2 * D + 7) -
        4 * c * (2 * P ^ 2 + 2 * P - D ^ 2 - 2 * D + 4))) := by
    rw [hC, hab_id, hrem_ab]
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
  rw [eq_div_iff (show 48 * (2 * (D ^ 2 + 2 * D - 1) * P * (P + 1) + D * (D + 2)) ≠ 0 by
    exact mul_ne_zero (by norm_num) hden_ne)]
  refine mul_left_cancel₀ hab_ne ?_
  rw [hden_ab] at hclr
  linarith

/-- Exact symbolic linear remainder identity: for $1 \le p$, $1 \le D$, and any root $c$ of
`straddleQuad p D c = 0`, the total distortion `2 * straddleHalfCost p D u v` equals the linear
function `straddleLinearRem p D c`. -/
theorem straddleCost_eq_linearRem {p D : ℕ} (hp : 1 ≤ p) (hD : 1 ≤ D) {c : ℝ}
    (hu0 : 0 ≤ 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
    (hu : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2)
    (hv : 1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hv34 : ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1) ≤ 3 / 4)
    (huv : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) < ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hq : straddleQuad p D c = 0) :
    2 * straddleHalfCost p D (2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
        (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) = straddleLinearRem p D c := by
  let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
  let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
  have hv_eq := halfIntervalVariance_straddle_eq hu0 hu hv hv34 huv
  have hc_eq : halfIntervalCentroid u v = c := by
    have hden : 4 * (4 * v - 2 * u - 1) ≠ 0 := by linarith
    have hq' : 4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1 := by
      rw [straddleQuad_def] at hq; linarith
    linarith [mul_right_cancel₀ hden (by linarith [hv_eq.1, hq'] :
      halfIntervalCentroid u v * (4 * (4 * v - 2 * u - 1)) = c * (4 * (4 * v - 2 * u - 1)))]
  have hvar : halfIntervalVariance u v =
      (1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 - c ^ 2 * (4 * v - 2 * u - 1) / 4 := by
    rw [hv_eq.2, hc_eq]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2p1 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hden_pos : 0 < 2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) +
      (D : ℝ) * ((D : ℝ) + 2) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    have hD1' : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    have hDsq : 0 < (D : ℝ) ^ 2 + 2 * (D : ℝ) - 1 := by nlinarith
    positivity
  have hpz : p ≠ 0 := by omega
  have hDz : D ≠ 0 := by omega
  rw [straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpz),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hDz), hvar]
  have hq' : 4 * c * (4 * (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) -
      2 * (2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)) - 1) -
      (8 * (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) ^ 2 -
        4 * (2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)) ^ 2 - 1) = 0 := by
    simpa [straddleQuad_def] using hq
  exact straddle_cost_eq_linearRem_real hp_ne hD_ne h2p1 hD1 hden_pos.ne' hq'

end Papers.arxiv_2207_14152
