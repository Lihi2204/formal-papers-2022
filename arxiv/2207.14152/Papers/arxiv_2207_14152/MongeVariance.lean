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

public import Papers.arxiv_2207_14152.OverlapMeasure
public import Papers.arxiv_2207_14152.IntervalQuantization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monge Interval-Variance Cost and Partition Submodularity

This module develops the interval-variance Monge cost and dynamic programming submodularity
underlying Lemma 4.4 and Lemma 4.5 of `arXiv:2207.14152v2`
for the symmetric overlap uniform mixture `overlapUniformMeasure (1 / 2)` on $[0, 3/4]$.

## Main declarations

- `halfIntervalCentroid`, `halfIntervalVariance`: conditional centroid and interval variance cost
  on $[u, v] \subseteq [0, 3/4]$ under `overlapUniformDensity (1 / 2)`.
- `halfIntervalVariance_le_integral`, `halfIntervalVariance_eq_integral_iff`,
  `continuousOn_halfIntervalVariance`: parallel-axis optimality and continuity.
- `strict_monge_halfIntervalVariance`: strict Monge quadrangle inequality on $[0, 3/4]$.
- `IsPartitionCuts`, `partitionCost`, `minPartitionCost`, `IsOptimalPartition`,
  `exists_isOptimalPartition`, `strictMono_of_isOptimalPartition`, `optimal_partition_midpoint`,
  `minPartitionCost_submodular`: minimum-weight $k$-interval partitions and prefix submodularity.
- `strict_interlacing_optimalPartition`, `minPartitionCost_strictConvex`: strict cut and
  centroid interlacing and strict discrete convexity in $k$ for free $k$-interval partitions.
- `interlacing_count_step`, `discrete_sum_strictConvex_and_submodular`: threshold counting step
  and additive allocation convexity and $(N, k)$-submodularity.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Interval-variance and DP foundation for Lemma 4.4 (lines 848–850) and Lemma 4.5
    (lines 864–866), completed in `Papers.arxiv_2207_14152.MongeInterlacing`.

## Formalization Notes

None in this module; see `MongeInterlacing.lean` and `SmallN.lean` for Remark 3.1 symmetry scope.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Density Bounds, Integrability, and Interval Variance on $[0, 3/4]$ -/

/-- Bounds $0 \le f(x) \le 1$ for `overlapUniformDensity (1 / 2)`. -/
theorem halfDensity_nonneg_le_one (x : ℝ) :
    0 ≤ overlapUniformDensity (1 / 2) x ∧ overlapUniformDensity (1 / 2) x ≤ 1 := by
  rw [overlapUniformDensity_def]; split_ifs <;> norm_num

private lemma halfDensity_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx34 : x ≤ 3 / 4) :
    1 / 2 ≤ overlapUniformDensity (1 / 2) x ∧ overlapUniformDensity (1 / 2) x ≤ 1 := by
  rw [overlapUniformDensity_def]
  by_cases h1 : x ∈ Icc (0 : ℝ) (1 / 2)
  · simp only [h1, ↓reduceIte]; norm_num
  · have h2 : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨lt_of_not_ge fun h ↦ h1 ⟨hx0, h⟩, by linarith⟩
    simp only [h1, h2, ↓reduceIte]; norm_num

/-- Any continuous function times `overlapUniformDensity (1 / 2)` is interval-integrable. -/
theorem intervalIntegrable_mul_halfDensity {g : ℝ → ℝ} (hg : Continuous g) (u v : ℝ) :
    IntervalIntegrable (fun x ↦ g x * overlapUniformDensity (1 / 2) x) volume u v := by
  obtain ⟨M, hM⟩ := isCompact_uIcc (a := u) (b := v).exists_bound_of_continuousOn hg.continuousOn
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * overlapUniformDensity (1 / 2) x) volume :=
    (hg.measurable.mul (measurable_overlapUniformDensity (1 / 2))).aestronglyMeasurable
  have hint : IntegrableOn (fun x ↦ g x * overlapUniformDensity (1 / 2) x) (uIcc u v) volume :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hmeas.restrict
      ((ae_restrict_mem measurableSet_uIcc).mono fun x hx ↦ by
        obtain ⟨h0, h1⟩ := halfDensity_nonneg_le_one x
        rw [norm_mul, Real.norm_of_nonneg h0]
        exact (mul_le_mul (hM x hx) h1 h0 ((norm_nonneg _).trans (hM x hx))).trans_eq (mul_one M))
  exact ⟨hint.mono_set fun _ hx ↦ ⟨(min_le_left _ _).trans hx.1.le, hx.2.trans (le_max_right _ _)⟩,
    hint.mono_set fun _ hx ↦ ⟨(min_le_right _ _).trans hx.1.le, hx.2.trans (le_max_left _ _)⟩⟩

private lemma intervalIntegrable_halfDensity (u v : ℝ) :
    IntervalIntegrable (overlapUniformDensity (1 / 2)) volume u v := by
  simpa using intervalIntegrable_mul_halfDensity (g := fun _ ↦ (1 : ℝ)) continuous_const u v

/-- $(x - c)^2$ multiplied by `overlapUniformDensity (1 / 2)` is interval-integrable. -/
theorem intervalIntegrable_sq_mul_halfDensity (u v c : ℝ) :
    IntervalIntegrable (fun x ↦ (x - c) ^ 2 * overlapUniformDensity (1 / 2) x) volume u v :=
  intervalIntegrable_mul_halfDensity (by fun_prop) u v

/-- Continuity of $(u, v) \mapsto \int_u^v g(x) f(x)\,dx$ for continuous $g$. -/
theorem continuous_intervalIntegral_mul_halfDensity {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x * overlapUniformDensity (1 / 2) x := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, g x * overlapUniformDensity (1 / 2) x
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_mul_halfDensity hg a b) 0
  have heq : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x * overlapUniformDensity (1 / 2) x) =
      fun p ↦ F p.2 - F p.1 := by
    ext ⟨u, v⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_halfDensity hg 0 u) (intervalIntegrable_mul_halfDensity hg u v)
    dsimp only [F]; linarith
  rw [heq]; exact (hF.comp continuous_snd).sub (hF.comp continuous_fst)

/-- Positive integral $\int_u^v g(x) f(x)\,dx > 0$ when $g \ge \delta > 0$ on
$[u, v] \subseteq [0, 3/4]$. -/
theorem intervalIntegral_mul_halfDensity_pos {u v δ : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 3 / 4) (hδ : 0 < δ) {g : ℝ → ℝ} (hg : Continuous g) (hge : ∀ x ∈ Icc u v, δ ≤ g x) :
    0 < ∫ x in u..v, g x * overlapUniformDensity (1 / 2) x := by
  have hlo : ∫ x in u..v, δ / 2 ≤ ∫ x in u..v, g x * overlapUniformDensity (1 / 2) x :=
    intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
      (intervalIntegrable_mul_halfDensity hg u v) fun x hx ↦ by
        have hd := (halfDensity_bounds (hu.trans hx.1) (hx.2.trans hv)).1
        nlinarith [hge x hx]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
  linarith [mul_pos (sub_pos.mpr huv) (half_pos hδ)]

private lemma halfMass_pos {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4) :
    0 < ∫ x in u..v, overlapUniformDensity (1 / 2) x := by
  simpa using intervalIntegral_mul_halfDensity_pos hu huv hv one_pos (g := fun _ ↦ (1 : ℝ))
    continuous_const fun _ _ ↦ le_rfl

/-- Conditional centroid $\mu(u, v) = \frac{\int_u^v x f(x)\,dx}{\int_u^v f(x)\,dx}$ on $[u, v]$
for `overlapUniformDensity (1 / 2)`. -/
@[expose] noncomputable def halfIntervalCentroid (u v : ℝ) : ℝ :=
  (∫ x in u..v, x * overlapUniformDensity (1 / 2) x) /
    (∫ x in u..v, overlapUniformDensity (1 / 2) x)

/-- Definitional equation for `halfIntervalCentroid`. -/
theorem halfIntervalCentroid_def (u v : ℝ) :
    halfIntervalCentroid u v =
      (∫ x in u..v, x * overlapUniformDensity (1 / 2) x) /
        (∫ x in u..v, overlapUniformDensity (1 / 2) x) :=
  rfl

/-- Interval variance cost $W(u, v) = \int_u^v (x - \mu(u, v))^2 f(x)\,dx$ for $u < v$ (and $0$
for $v \le u$) under `overlapUniformDensity (1 / 2)`. -/
@[expose] noncomputable def halfIntervalVariance (u v : ℝ) : ℝ :=
  if u < v then
    ∫ x in u..v, (x - halfIntervalCentroid u v) ^ 2 * overlapUniformDensity (1 / 2) x
  else 0

/-- Definitional equation for `halfIntervalVariance`. -/
theorem halfIntervalVariance_def (u v : ℝ) :
    halfIntervalVariance u v =
      if u < v then
        ∫ x in u..v, (x - halfIntervalCentroid u v) ^ 2 * overlapUniformDensity (1 / 2) x
      else 0 :=
  rfl

/-- `halfIntervalVariance u v = 0` whenever $v \le u$. -/
theorem halfIntervalVariance_of_le {u v : ℝ} (hvu : v ≤ u) :
    halfIntervalVariance u v = 0 := by
  rw [halfIntervalVariance_def, ite_eq_right_iff]; intro h; exact absurd h (not_lt.mpr hvu)

/-- The conditional centroid `halfIntervalCentroid u v` lies strictly inside $(u, v)$ for every
nondegenerate subinterval $[u, v] \subseteq [0, 3/4]$. -/
theorem halfIntervalCentroid_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4) :
    halfIntervalCentroid u v ∈ Ioo u v := by
  have hm := halfMass_pos hu huv hv
  have hint_x : IntervalIntegrable (fun x ↦ x * overlapUniformDensity (1 / 2) x) volume u v :=
    intervalIntegrable_mul_halfDensity (by fun_prop) u v
  let mid := (u + v) / 2
  have hum : u < mid := by dsimp only [mid]; linarith
  have hmv : mid < v := by dsimp only [mid]; linarith
  rw [halfIntervalCentroid_def]
  constructor
  · rw [lt_div_iff₀ hm]
    have hpos1 : 0 < ∫ x in mid..v, (x - u) * overlapUniformDensity (1 / 2) x :=
      intervalIntegral_mul_halfDensity_pos (hu.trans hum.le) hmv hv (sub_pos.mpr hum)
        (by fun_prop) fun x hx ↦ by linarith [hx.1]
    have hnn0 : 0 ≤ ∫ x in u..mid, (x - u) * overlapUniformDensity (1 / 2) x :=
      intervalIntegral.integral_nonneg hum.le fun x hx ↦
        mul_nonneg (sub_nonneg.mpr hx.1) (halfDensity_nonneg_le_one x).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_halfDensity (g := fun x ↦ x - u) (by fun_prop) u mid)
      (intervalIntegrable_mul_halfDensity (g := fun x ↦ x - u) (by fun_prop) mid v)
    have hsplit : ∫ x in u..v, (x - u) * overlapUniformDensity (1 / 2) x =
        (∫ x in u..v, x * overlapUniformDensity (1 / 2) x) -
          u * ∫ x in u..v, overlapUniformDensity (1 / 2) x := by
      have hsub : (fun x ↦ (x - u) * overlapUniformDensity (1 / 2) x) =
          fun x ↦ x * overlapUniformDensity (1 / 2) x - u * overlapUniformDensity (1 / 2) x := by
        ext x; ring
      rw [hsub, intervalIntegral.integral_sub hint_x
        ((intervalIntegrable_halfDensity u v).const_mul u), intervalIntegral.integral_const_mul]
    linarith
  · rw [div_lt_iff₀ hm]
    have hpos0 : 0 < ∫ x in u..mid, (v - x) * overlapUniformDensity (1 / 2) x :=
      intervalIntegral_mul_halfDensity_pos hu hum (hmv.le.trans hv) (sub_pos.mpr hmv)
        (by fun_prop) fun x hx ↦ by linarith [hx.2]
    have hnn1 : 0 ≤ ∫ x in mid..v, (v - x) * overlapUniformDensity (1 / 2) x :=
      intervalIntegral.integral_nonneg hmv.le fun x hx ↦
        mul_nonneg (sub_nonneg.mpr hx.2) (halfDensity_nonneg_le_one x).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_halfDensity (g := fun x ↦ v - x) (by fun_prop) u mid)
      (intervalIntegrable_mul_halfDensity (g := fun x ↦ v - x) (by fun_prop) mid v)
    have hsplit : ∫ x in u..v, (v - x) * overlapUniformDensity (1 / 2) x =
        v * (∫ x in u..v, overlapUniformDensity (1 / 2) x) -
          ∫ x in u..v, x * overlapUniformDensity (1 / 2) x := by
      have hsub : (fun x ↦ (v - x) * overlapUniformDensity (1 / 2) x) =
          fun x ↦ v * overlapUniformDensity (1 / 2) x - x * overlapUniformDensity (1 / 2) x := by
        ext x; ring
      rw [hsub, intervalIntegral.integral_sub
        ((intervalIntegrable_halfDensity u v).const_mul v) hint_x,
        intervalIntegral.integral_const_mul]
    linarith

/-- `halfIntervalCentroid u v` is strictly increasing in its right endpoint $v$. -/
theorem halfIntervalCentroid_strictMono_right {u v₁ v₂ : ℝ} (hu : 0 ≤ u) (hv₁ : u < v₁)
    (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 3 / 4) :
    halfIntervalCentroid u v₁ < halfIntervalCentroid u v₂ := by
  set M₁ := ∫ x in u..v₁, overlapUniformDensity (1 / 2) x
  set M₂ := ∫ x in v₁..v₂, overlapUniformDensity (1 / 2) x
  set S₁ := ∫ x in u..v₁, x * overlapUniformDensity (1 / 2) x
  set S₂ := ∫ x in v₁..v₂, x * overlapUniformDensity (1 / 2) x
  have hM₁ : 0 < M₁ := halfMass_pos hu hv₁ (hv₁₂.le.trans hv₂)
  have hM₂ : 0 < M₂ := halfMass_pos (hu.trans hv₁.le) hv₁₂ hv₂
  have hMadd := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_halfDensity u v₁) (intervalIntegrable_halfDensity v₁ v₂)).symm
  have hSadd := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_halfDensity (g := fun x ↦ x) (by fun_prop) u v₁)
    (intervalIntegrable_mul_halfDensity (g := fun x ↦ x) (by fun_prop) v₁ v₂)).symm
  have h1 : S₁ < v₁ * M₁ :=
    (div_lt_iff₀ hM₁).mp (halfIntervalCentroid_mem_Ioo hu hv₁ (hv₁₂.le.trans hv₂)).2
  have h2 : v₁ * M₂ < S₂ :=
    (lt_div_iff₀ hM₂).mp (halfIntervalCentroid_mem_Ioo (hu.trans hv₁.le) hv₁₂ hv₂).1
  rw [halfIntervalCentroid_def, halfIntervalCentroid_def, hSadd, hMadd,
    div_lt_div_iff₀ hM₁ (add_pos hM₁ hM₂)]
  nlinarith

/-- `halfIntervalCentroid u v` is strictly increasing in its left endpoint $u$. -/
theorem halfIntervalCentroid_strictMono_left {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ < u₂)
    (hu₂ : u₂ < v) (hv : v ≤ 3 / 4) :
    halfIntervalCentroid u₁ v < halfIntervalCentroid u₂ v := by
  set M₁ := ∫ x in u₁..u₂, overlapUniformDensity (1 / 2) x
  set M₂ := ∫ x in u₂..v, overlapUniformDensity (1 / 2) x
  set S₁ := ∫ x in u₁..u₂, x * overlapUniformDensity (1 / 2) x
  set S₂ := ∫ x in u₂..v, x * overlapUniformDensity (1 / 2) x
  have hM₁ : 0 < M₁ := halfMass_pos hu₁ hu₁₂ (hu₂.le.trans hv)
  have hM₂ : 0 < M₂ := halfMass_pos (hu₁.trans hu₁₂.le) hu₂ hv
  have hMadd := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_halfDensity u₁ u₂) (intervalIntegrable_halfDensity u₂ v)).symm
  have hSadd := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_halfDensity (g := fun x ↦ x) (by fun_prop) u₁ u₂)
    (intervalIntegrable_mul_halfDensity (g := fun x ↦ x) (by fun_prop) u₂ v)).symm
  have h1 : S₁ < u₂ * M₁ :=
    (div_lt_iff₀ hM₁).mp (halfIntervalCentroid_mem_Ioo hu₁ hu₁₂ (hu₂.le.trans hv)).2
  have h2 : u₂ * M₂ < S₂ :=
    (lt_div_iff₀ hM₂).mp (halfIntervalCentroid_mem_Ioo (hu₁.trans hu₁₂.le) hu₂ hv).1
  rw [halfIntervalCentroid_def, halfIntervalCentroid_def, hSadd, hMadd,
    div_lt_div_iff₀ (add_pos hM₁ hM₂) hM₂]
  nlinarith

private lemma parallel_axis_halfInterval {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4)
    (c : ℝ) :
    ∫ x in u..v, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x =
      halfIntervalVariance u v +
        (c - halfIntervalCentroid u v) ^ 2 * (∫ x in u..v, overlapUniformDensity (1 / 2) x) := by
  let μ := halfIntervalCentroid u v
  have hM := halfMass_pos hu huv hv
  have hzero : ∫ x in u..v, (x - μ) * overlapUniformDensity (1 / 2) x = 0 := by
    have hsplit : (fun x ↦ (x - μ) * overlapUniformDensity (1 / 2) x) =
        fun x ↦ x * overlapUniformDensity (1 / 2) x - μ * overlapUniformDensity (1 / 2) x := by
      ext x; ring
    rw [hsplit, intervalIntegral.integral_sub
      (intervalIntegrable_mul_halfDensity (g := fun x ↦ x) (by fun_prop) u v)
      ((intervalIntegrable_halfDensity u v).const_mul μ), intervalIntegral.integral_const_mul]
    have hμ : μ * (∫ x in u..v, overlapUniformDensity (1 / 2) x) =
        ∫ x in u..v, x * overlapUniformDensity (1 / 2) x := by
      dsimp only [μ]; rw [halfIntervalCentroid_def, div_mul_cancel₀ _ hM.ne']
    linarith
  have hexp : (fun x ↦ (x - c) ^ 2 * overlapUniformDensity (1 / 2) x) =
      fun x ↦ ((x - μ) ^ 2 * overlapUniformDensity (1 / 2) x +
          (2 * (μ - c)) * ((x - μ) * overlapUniformDensity (1 / 2) x)) +
        (c - μ) ^ 2 * overlapUniformDensity (1 / 2) x := by ext x; ring
  have hint1 := intervalIntegrable_sq_mul_halfDensity u v μ
  have hint2 : IntervalIntegrable
      (fun x ↦ (2 * (μ - c)) * ((x - μ) * overlapUniformDensity (1 / 2) x)) volume u v :=
    (intervalIntegrable_mul_halfDensity (by fun_prop) u v).const_mul _
  have hint3 : IntervalIntegrable
      (fun x ↦ (c - μ) ^ 2 * overlapUniformDensity (1 / 2) x) volume u v :=
    (intervalIntegrable_halfDensity u v).const_mul _
  rw [hexp, intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero, halfIntervalVariance_def]
  simp only [huv, ↓reduceIte, μ]

/-- Parallel-axis lower bound: for any $0 \le u < v \le 3/4$ and any $c \in \mathbb{R}$,
`halfIntervalVariance u v` is at most $\int_u^v (x - c)^2 f(x)\,dx$. -/
theorem halfIntervalVariance_le_integral {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4)
    (c : ℝ) :
    halfIntervalVariance u v ≤ ∫ x in u..v, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x := by
  rw [parallel_axis_halfInterval hu huv hv c]
  linarith [mul_nonneg (sq_nonneg (c - halfIntervalCentroid u v)) (halfMass_pos hu huv hv).le]

/-- Parallel-axis equality characterization: $\int_u^v (x - c)^2 f(x)\,dx$ equals
`halfIntervalVariance u v` if and only if $c = \text{halfIntervalCentroid } u\ v$. -/
theorem halfIntervalVariance_eq_integral_iff {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4)
    (c : ℝ) :
    halfIntervalVariance u v = ∫ x in u..v, (x - c) ^ 2 * overlapUniformDensity (1 / 2) x ↔
      c = halfIntervalCentroid u v := by
  rw [parallel_axis_halfInterval hu huv hv c]
  have hM := halfMass_pos hu huv hv
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith :
        (c - halfIntervalCentroid u v) ^ 2 * (∫ x in u..v, overlapUniformDensity (1 / 2) x) = 0)
      with hsq | hM0
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hM0 hM.ne'
  · intro hc; rw [hc, sub_self, sq, zero_mul, zero_mul, add_zero]

/-- `halfIntervalVariance u v` is nonnegative for all $u, v \in \mathbb{R}$. -/
theorem halfIntervalVariance_nonneg (u v : ℝ) : 0 ≤ halfIntervalVariance u v := by
  rw [halfIntervalVariance_def]
  split_ifs with huv
  · exact intervalIntegral.integral_nonneg huv.le fun x _ ↦
      mul_nonneg (sq_nonneg _) (halfDensity_nonneg_le_one x).1
  · exact le_rfl

/-- Continuity of `(u, v) ↦ halfIntervalVariance u v` on $[0, 3/4] \times [0, 3/4]$. -/
theorem continuousOn_halfIntervalVariance :
    ContinuousOn (fun p : ℝ × ℝ ↦ halfIntervalVariance p.1 p.2)
      (Icc (0 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) (3 / 4)) := by
  intro p₀ hp₀
  rcases lt_trichotomy p₀.1 p₀.2 with hlt | heq | hgt
  · let M : ℝ × ℝ → ℝ := fun p ↦ ∫ x in p.1..p.2, overlapUniformDensity (1 / 2) x
    let S₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ x in p.1..p.2, x * overlapUniformDensity (1 / 2) x
    let S₂ : ℝ × ℝ → ℝ := fun p ↦ ∫ x in p.1..p.2, x ^ 2 * overlapUniformDensity (1 / 2) x
    have hM_cont : Continuous M := by
      simpa [M] using continuous_intervalIntegral_mul_halfDensity (g := fun _ ↦ (1 : ℝ))
        continuous_const
    have hS₁_cont : Continuous S₁ := continuous_intervalIntegral_mul_halfDensity (by fun_prop)
    have hS₂_cont : Continuous S₂ := continuous_intervalIntegral_mul_halfDensity (by fun_prop)
    have hform : ∀ p ∈ Icc (0 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) (3 / 4), p.1 < p.2 →
        halfIntervalVariance p.1 p.2 = S₂ p - S₁ p ^ 2 / M p := by
      intro p hp hplt
      have hpa := parallel_axis_halfInterval hp.1.1 hplt hp.2.2 0
      simp only [sub_zero, zero_sub, neg_sq] at hpa
      have hM_pos : 0 < M p := halfMass_pos hp.1.1 hplt hp.2.2
      have hsq : halfIntervalCentroid p.1 p.2 ^ 2 * M p = S₁ p ^ 2 / M p := by
        rw [halfIntervalCentroid_def]; dsimp only [S₁, M]; field_simp [hM_pos.ne']
      linarith [hpa, hsq]
    refine (hS₂_cont.continuousWithinAt.sub ((hS₁_cont.pow 2).continuousWithinAt.div
        hM_cont.continuousWithinAt (halfMass_pos hp₀.1.1 hlt hp₀.2.2).ne')).congr_of_eventuallyEq
      ?_ (hform p₀ hp₀ hlt)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt),
      self_mem_nhdsWithin] with p hplt hp
    exact hform p hp hplt
  · rw [ContinuousWithinAt, halfIntervalVariance_of_le heq.ge]
    have ht1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ |p.2 - p.1| ^ 3)
        (nhdsWithin p₀ (Icc (0 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) (3 / 4))) (nhds 0) := by
      have hc : Continuous fun p : ℝ × ℝ ↦ |p.2 - p.1| ^ 3 :=
        ((continuous_snd.sub continuous_fst).abs).pow 3
      have h0 : |p₀.2 - p₀.1| ^ 3 = 0 := by rw [heq, sub_self, abs_zero]; norm_num
      have ht := hc.continuousWithinAt (s := Icc (0 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) (3 / 4)) (x := p₀)
      rwa [ContinuousWithinAt, h0] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1
      (Filter.Eventually.of_forall fun p ↦ halfIntervalVariance_nonneg p.1 p.2) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    by_cases hlt : p.1 < p.2
    · have hup : ∫ x in p.1..p.2, (x - p.1) ^ 2 * overlapUniformDensity (1 / 2) x ≤
          ∫ x in p.1..p.2, (p.2 - p.1) ^ 2 :=
        intervalIntegral.integral_mono_on hlt.le (intervalIntegrable_sq_mul_halfDensity p.1 p.2 p.1)
          intervalIntegrable_const fun x hx ↦ by
            have hd := (halfDensity_nonneg_le_one x).2
            have hsq : (x - p.1) ^ 2 ≤ (p.2 - p.1) ^ 2 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 p.1) 2
            nlinarith [sq_nonneg (x - p.1)]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hup
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith [halfIntervalVariance_le_integral hp.1.1 hlt hp.2.2 p.1,
        show (p.2 - p.1) * (p.2 - p.1) ^ 2 = (p.2 - p.1) ^ 3 by ring]
    · rw [halfIntervalVariance_of_le (not_lt.mp hlt)]; positivity
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (halfIntervalVariance_of_le hgt.le)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_fst).mem_nhds hgt)]
      with p hp
    exact halfIntervalVariance_of_le hp.le

/-- Splitting any nondegenerate interval $[u, v] \subseteq [0, 3/4]$ at an interior point $t$
strictly decreases total interval variance. -/
theorem halfIntervalVariance_strict_split {u t v : ℝ} (hu : 0 ≤ u) (hut : u < t) (htv : t < v)
    (hv : v ≤ 3 / 4) :
    halfIntervalVariance u t + halfIntervalVariance t v < halfIntervalVariance u v := by
  set μ := halfIntervalCentroid u v
  have h1 := halfIntervalVariance_le_integral hu hut (htv.le.trans hv) μ
  have h2 := halfIntervalVariance_le_integral (hu.trans hut.le) htv hv μ
  have hadd : (∫ x in u..t, (x - μ) ^ 2 * overlapUniformDensity (1 / 2) x) +
      (∫ x in t..v, (x - μ) ^ 2 * overlapUniformDensity (1 / 2) x) =
      halfIntervalVariance u v := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sq_mul_halfDensity u t μ)
      (intervalIntegrable_sq_mul_halfDensity t v μ), halfIntervalVariance_def]
    simp only [hut.trans htv, ↓reduceIte, μ]
  have hc1 := (halfIntervalCentroid_mem_Ioo hu hut (htv.le.trans hv)).2
  have hc2 := (halfIntervalCentroid_mem_Ioo (hu.trans hut.le) htv hv).1
  by_cases hμ : μ = halfIntervalCentroid u t
  · have h2lt : halfIntervalVariance t v <
        ∫ x in t..v, (x - μ) ^ 2 * overlapUniformDensity (1 / 2) x :=
      lt_of_le_of_ne h2 fun heq ↦ by
        have := (halfIntervalVariance_eq_integral_iff (hu.trans hut.le) htv hv μ).mp heq; linarith
    linarith
  · have h1lt : halfIntervalVariance u t <
        ∫ x in u..t, (x - μ) ^ 2 * overlapUniformDensity (1 / 2) x :=
      lt_of_le_of_ne h1 fun heq ↦ hμ ((halfIntervalVariance_eq_integral_iff
        hu hut (htv.le.trans hv) μ).mp heq)
    linarith

/-- Linearity of the squared-distance difference integral against
`overlapUniformDensity (1 / 2)`. -/
theorem intervalIntegral_sq_sub_sq_mul_halfDensity (u v c₁ c₂ : ℝ) :
    ∫ x in u..v, ((x - c₁) ^ 2 - (x - c₂) ^ 2) * overlapUniformDensity (1 / 2) x =
      (∫ x in u..v, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x) -
      (∫ x in u..v, (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x) := by
  have heq : (fun x ↦ ((x - c₁) ^ 2 - (x - c₂) ^ 2) * overlapUniformDensity (1 / 2) x) =
      fun x ↦ (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x -
        (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x := by ext x; ring
  rw [heq, intervalIntegral.integral_sub (intervalIntegrable_sq_mul_halfDensity u v c₁)
    (intervalIntegrable_sq_mul_halfDensity u v c₂)]

/-- **Strict Monge Quadrangle Inequality** for `halfIntervalVariance` on $[0, 3/4]$:
for all $0 \le u_1 < u_2 \le v_1 < v_2 \le 3/4$,
$W(u_1, v_1) + W(u_2, v_2) < W(u_1, v_2) + W(u_2, v_1)$. -/
theorem strict_monge_halfIntervalVariance {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ < u₂)
    (hmid : u₂ ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 3 / 4) :
    halfIntervalVariance u₁ v₁ + halfIntervalVariance u₂ v₂ <
      halfIntervalVariance u₁ v₂ + halfIntervalVariance u₂ v₁ := by
  rcases eq_or_lt_of_le hmid with rfl | hlt
  · rw [halfIntervalVariance_of_le le_rfl, add_zero]
    exact halfIntervalVariance_strict_split hu₁ hu₁₂ hv₁₂ hv₂
  · set c₁ := halfIntervalCentroid u₁ v₂
    set c₂ := halfIntervalCentroid u₂ v₁
    have hc₂_mem := halfIntervalCentroid_mem_Ioo (hu₁.trans hu₁₂.le) hlt (hv₁₂.le.trans hv₂)
    have hI := intervalIntegrable_sq_mul_halfDensity
    have hW12 : halfIntervalVariance u₁ v₂ =
        (∫ x in u₁..u₂, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x) +
        (∫ x in u₂..v₁, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x) +
        (∫ x in v₁..v₂, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x) := by
      rw [halfIntervalVariance_def,
        intervalIntegral.integral_add_adjacent_intervals (hI u₁ u₂ c₁) (hI u₂ v₁ c₁),
        intervalIntegral.integral_add_adjacent_intervals (hI u₁ v₁ c₁) (hI v₁ v₂ c₁)]
      simp only [hu₁₂.trans (hlt.trans hv₁₂), ↓reduceIte, c₁]
    have hW21 : halfIntervalVariance u₂ v₁ =
        ∫ x in u₂..v₁, (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x := by
      rw [halfIntervalVariance_def]; simp only [hlt, ↓reduceIte, c₂]
    rcases lt_trichotomy c₁ c₂ with hc | hc | hc
    · have h1 := halfIntervalVariance_le_integral hu₁ (hu₁₂.trans hlt) (hv₁₂.le.trans hv₂) c₁
      have h2 := halfIntervalVariance_le_integral (hu₁.trans hu₁₂.le) (hlt.trans hv₁₂) hv₂ c₂
      have h1s :=
        (intervalIntegral.integral_add_adjacent_intervals (hI u₁ u₂ c₁) (hI u₂ v₁ c₁)).symm
      have h2s :=
        (intervalIntegral.integral_add_adjacent_intervals (hI u₂ v₁ c₂) (hI v₁ v₂ c₂)).symm
      have hpos := intervalIntegral_mul_halfDensity_pos (hu₁.trans (hu₁₂.le.trans hlt.le))
        hv₁₂ hv₂ (mul_pos (sub_pos.mpr hc) (by linarith [hc₂_mem.2] : 0 < 2 * v₁ - c₁ - c₂))
        (g := fun x ↦ (x - c₁) ^ 2 - (x - c₂) ^ 2) (by fun_prop) fun x hx ↦ by
          have hid : (x - c₁) ^ 2 - (x - c₂) ^ 2 = (c₂ - c₁) * (2 * x - c₁ - c₂) := by ring
          rw [hid]; nlinarith [hx.1]
      rw [intervalIntegral_sq_sub_sq_mul_halfDensity] at hpos; linarith
    · have hlt_c := halfIntervalCentroid_strictMono_right hu₁ (hu₁₂.trans hlt) hv₁₂ hv₂
      have h1lt : halfIntervalVariance u₁ v₁ <
          ∫ x in u₁..v₁, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x :=
        lt_of_le_of_ne (halfIntervalVariance_le_integral hu₁ (hu₁₂.trans hlt)
            (hv₁₂.le.trans hv₂) c₁)
          fun heq ↦ hlt_c.ne' ((halfIntervalVariance_eq_integral_iff hu₁ (hu₁₂.trans hlt)
            (hv₁₂.le.trans hv₂) c₁).mp heq)
      have h2 := halfIntervalVariance_le_integral (hu₁.trans hu₁₂.le) (hlt.trans hv₁₂) hv₂ c₁
      have h1s :=
        (intervalIntegral.integral_add_adjacent_intervals (hI u₁ u₂ c₁) (hI u₂ v₁ c₁)).symm
      have h2s :=
        (intervalIntegral.integral_add_adjacent_intervals (hI u₂ v₁ c₁) (hI v₁ v₂ c₁)).symm
      rw [← hc] at hW21; linarith
    · have h1 := halfIntervalVariance_le_integral hu₁ (hu₁₂.trans hlt) (hv₁₂.le.trans hv₂) c₂
      have h2 := halfIntervalVariance_le_integral (hu₁.trans hu₁₂.le) (hlt.trans hv₁₂) hv₂ c₁
      have h1s :=
        (intervalIntegral.integral_add_adjacent_intervals (hI u₁ u₂ c₂) (hI u₂ v₁ c₂)).symm
      have h2s :=
        (intervalIntegral.integral_add_adjacent_intervals (hI u₂ v₁ c₁) (hI v₁ v₂ c₁)).symm
      have hpos := intervalIntegral_mul_halfDensity_pos hu₁ hu₁₂ (hlt.le.trans (hv₁₂.le.trans hv₂))
        (mul_pos (sub_pos.mpr hc) (by linarith [hc₂_mem.1] : 0 < c₁ + c₂ - 2 * u₂))
        (g := fun x ↦ (x - c₁) ^ 2 - (x - c₂) ^ 2) (by fun_prop) fun x hx ↦ by
          have hid : (x - c₁) ^ 2 - (x - c₂) ^ 2 = (c₁ - c₂) * (c₁ + c₂ - 2 * x) := by ring
          rw [hid]; nlinarith [hx.2]
      rw [intervalIntegral_sq_sub_sq_mul_halfDensity] at hpos; linarith

/-! ### Minimum-Weight $k$-Interval Partitions and Prefix Submodularity -/

/-- Admissible monotone cut sequences $a = y_0 \le y_1 \le \cdots \le y_k = b$. -/
@[expose] def IsPartitionCuts (a b : ℝ) (k : ℕ) (y : Fin (k + 1) → ℝ) : Prop :=
  y 0 = a ∧ y (Fin.last k) = b ∧ Monotone y

/-- Total interval-variance cost $\sum_{j=0}^{k-1} W(y_j, y_{j+1})$ of a cut sequence. -/
@[expose] noncomputable def partitionCost (k : ℕ) (y : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j : Fin k, halfIntervalVariance (y j.castSucc) (y j.succ)

/-- Definitional equation for `partitionCost`. -/
theorem partitionCost_def (k : ℕ) (y : Fin (k + 1) → ℝ) :
    partitionCost k y = ∑ j : Fin k, halfIntervalVariance (y j.castSucc) (y j.succ) :=
  rfl

/-- Minimum $k$-interval variance partition cost on $[a, b]$. -/
@[expose] noncomputable def minPartitionCost (a b : ℝ) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ y : Fin (k + 1) → ℝ, IsPartitionCuts a b k y ∧ partitionCost k y = v}

/-- Definitional equation for `minPartitionCost`. -/
theorem minPartitionCost_def (a b : ℝ) (k : ℕ) :
    minPartitionCost a b k =
      sInf {v : ℝ | ∃ y : Fin (k + 1) → ℝ, IsPartitionCuts a b k y ∧ partitionCost k y = v} :=
  rfl

/-- Predicate asserting that `y` is an optimal $k$-interval partition of $[a, b]$. -/
@[expose] def IsOptimalPartition (a b : ℝ) (k : ℕ) (y : Fin (k + 1) → ℝ) : Prop :=
  IsPartitionCuts a b k y ∧ partitionCost k y = minPartitionCost a b k

/-- `partitionCost k y` is nonnegative for every cut sequence `y`. -/
theorem partitionCost_nonneg (k : ℕ) (y : Fin (k + 1) → ℝ) : 0 ≤ partitionCost k y := by
  rw [partitionCost_def]; exact Finset.sum_nonneg fun _ _ ↦ halfIntervalVariance_nonneg _ _

/-- Every admissible $k$-partition bounds `minPartitionCost a b k` from above. -/
theorem minPartitionCost_le {a b : ℝ} {k : ℕ} {y : Fin (k + 1) → ℝ}
    (hy : IsPartitionCuts a b k y) :
    minPartitionCost a b k ≤ partitionCost k y := by
  rw [minPartitionCost_def]
  exact csInf_le ⟨0, by rintro v ⟨z, -, rfl⟩; exact partitionCost_nonneg k z⟩ ⟨y, hy, rfl⟩

/-- Continuity of `partitionCost k` on $[a, b]^{k + 1}$ for $[a, b] \subseteq [0, 3/4]$. -/
theorem continuousOn_partitionCost {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 3 / 4) (k : ℕ) :
    ContinuousOn (partitionCost k) {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Icc a b} := by
  have hterm : ∀ j : Fin k, ContinuousOn
      (fun y : Fin (k + 1) → ℝ ↦ halfIntervalVariance (y j.castSucc) (y j.succ))
      {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Icc a b} := fun j ↦
    show ContinuousOn ((fun p : ℝ × ℝ ↦ halfIntervalVariance p.1 p.2) ∘
        fun y : Fin (k + 1) → ℝ ↦ (y j.castSucc, y j.succ))
        {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Icc a b} from
      continuousOn_halfIntervalVariance.comp
        ((continuous_apply j.castSucc).prodMk (continuous_apply j.succ)).continuousOn
        fun _ hy ↦ ⟨⟨ha.trans (hy j.castSucc).1, (hy j.castSucc).2.trans hb⟩,
          ⟨ha.trans (hy j.succ).1, (hy j.succ).2.trans hb⟩⟩
  have hsum : ∀ s : Finset (Fin k), ContinuousOn
      (fun y : Fin (k + 1) → ℝ ↦ ∑ j ∈ s, halfIntervalVariance (y j.castSucc) (y j.succ))
      {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Icc a b} := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp
    | @insert j s hj ih =>
        exact ((hterm j).add ih).congr fun _ _ ↦ Finset.sum_insert hj
  have hpeq : partitionCost k =
      fun y : Fin (k + 1) → ℝ ↦ ∑ j : Fin k, halfIntervalVariance (y j.castSucc) (y j.succ) :=
    funext (partitionCost_def k)
  rw [hpeq]
  exact hsum Finset.univ

/-- Existence of an optimal $k$-interval partition on $[a, b] \subseteq [0, 3/4]$ for $k \ge 1$. -/
theorem exists_isOptimalPartition {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ y : Fin (k + 1) → ℝ, IsOptimalPartition a b k y := by
  let S := {y : Fin (k + 1) → ℝ | IsPartitionCuts a b k y}
  have hcomp : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin (k + 1) ↦
      isCompact_Icc (a := a) (b := b)).of_isClosed_subset
      ?_ fun y hy i _ ↦ ⟨hy.1 ▸ hy.2.2 (Fin.zero_le i), (hy.2.2 (Fin.le_last i)).trans_eq hy.2.1⟩
    have hcl : S = {y | y 0 = a} ∩ {y | y (Fin.last k) = b} ∩
        ⋂ (i : Fin (k + 1)) (j : Fin (k + 1)) (_ : i ≤ j), {y | y i ≤ y j} := by
      ext y; simp [S, IsPartitionCuts, Monotone, and_assoc]
    rw [hcl]
    exact ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply (Fin.last k)) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j))
  have hne : S.Nonempty := by
    refine ⟨fun j ↦ if j = 0 then a else b, by simp, ?_, fun i j hij ↦ ?_⟩
    · have h0 : (Fin.last k : Fin (k + 1)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [h0]
    · dsimp only; split_ifs with hi hj hj
      · exact le_rfl
      · exact hab
      · subst hj; exact absurd (le_antisymm hij (Fin.zero_le i)) hi
      · exact le_rfl
  obtain ⟨y, hyS, hyMin⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_partitionCost ha hb k).mono fun y (hy : IsPartitionCuts a b k y) i ↦
      ⟨hy.1 ▸ hy.2.2 (Fin.zero_le i), (hy.2.2 (Fin.le_last i)).trans_eq hy.2.1⟩)
  refine ⟨y, hyS, le_antisymm ?_ (minPartitionCost_le hyS)⟩
  rw [minPartitionCost_def]
  exact le_csInf ⟨_, y, hyS, rfl⟩ (by rintro v ⟨z, hz, rfl⟩; exact hyMin hz)

/-- On a degenerate interval $[a, a]$, `minPartitionCost a a k = 0`. -/
theorem minPartitionCost_same (a : ℝ) (k : ℕ) :
    minPartitionCost a a k = 0 := by
  have hconst : IsPartitionCuts a a k (fun _ ↦ a) := ⟨rfl, rfl, fun _ _ _ ↦ le_rfl⟩
  have hcost : partitionCost k (fun _ ↦ a) = 0 := by
    rw [partitionCost_def]; exact Finset.sum_eq_zero fun _ _ ↦ halfIntervalVariance_of_le le_rfl
  refine le_antisymm ((minPartitionCost_le hconst).trans hcost.le) ?_
  rw [minPartitionCost_def]
  exact Real.sInf_nonneg (by rintro v ⟨y, -, rfl⟩; exact partitionCost_nonneg k y)

/-- For $k = 1$, `minPartitionCost a b 1 = halfIntervalVariance a b`. -/
theorem minPartitionCost_one {a b : ℝ} (hab : a ≤ b) :
    minPartitionCost a b 1 = halfIntervalVariance a b := by
  let y₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then a else b
  have hy₀ : IsPartitionCuts a b 1 y₀ :=
    ⟨by simp [y₀], by simp [y₀], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [y₀, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, le_refl,
          Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_one] at hij ⊢
      · exact hab
      · omega⟩
  have hc₀ : partitionCost 1 y₀ = halfIntervalVariance a b := by
    rw [partitionCost_def, Fin.sum_univ_one]; simp [y₀]
  refine le_antisymm ((minPartitionCost_le hy₀).trans hc₀.le) ?_
  rw [minPartitionCost_def]
  refine le_csInf ⟨_, y₀, hy₀, hc₀⟩ ?_
  rintro v ⟨y, hy, rfl⟩
  rw [partitionCost_def, Fin.sum_univ_one]
  change halfIntervalVariance (y 0) (y (Fin.last 1)) ≥ halfIntervalVariance a b
  rw [hy.1, hy.2.1]

/-- Append a right endpoint `b` to a cut sequence of length `k + 1`. -/
@[expose] def cutSnoc {k : ℕ} (y : Fin (k + 1) → ℝ) (b : ℝ) : Fin (k + 2) → ℝ :=
  fun j ↦ if h : j.1 ≤ k then y ⟨j.1, by omega⟩ else b

/-- Definitional equation for `cutSnoc`. -/
theorem cutSnoc_apply {k : ℕ} (y : Fin (k + 1) → ℝ) (b : ℝ) (j : Fin (k + 2)) :
    cutSnoc y b j = if h : j.1 ≤ k then y ⟨j.1, by omega⟩ else b :=
  rfl

/-- Appending `b ≥ t` extends an admissible `k`-partition of `[a, t]` to `[a, b]`. -/
theorem cutSnoc_isPartitionCuts {a t b : ℝ} {k : ℕ} {y : Fin (k + 1) → ℝ}
    (hy : IsPartitionCuts a t k y) (htb : t ≤ b) :
    IsPartitionCuts a b (k + 1) (cutSnoc y b) := by
  refine ⟨by simp [cutSnoc, hy.1], by simp [cutSnoc], fun i j hij ↦ ?_⟩
  dsimp only [cutSnoc]; split_ifs with hi hj hj
  · exact hy.2.2 (Fin.mk_le_mk.mpr hij)
  · exact ((hy.2.2 (Fin.le_last _)).trans_eq hy.2.1).trans htb
  · omega
  · exact le_rfl

/-- Partition cost of `cutSnoc y b` splits as
`partitionCost k y + halfIntervalVariance (y (Fin.last k)) b`. -/
theorem partitionCost_cutSnoc {k : ℕ} (y : Fin (k + 1) → ℝ) (b : ℝ) :
    partitionCost (k + 1) (cutSnoc y b) =
      partitionCost k y + halfIntervalVariance (y (Fin.last k)) b := by
  rw [partitionCost_def, Fin.sum_univ_castSucc, partitionCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [cutSnoc, Fin.val_castSucc, Fin.val_succ, Nat.le_of_lt j.2, Nat.succ_le_of_lt j.2,
      ↓reduceDIte]
    exact congrArg₂ halfIntervalVariance (congrArg y (Fin.ext rfl)) (congrArg y (Fin.ext rfl))
  · have hnk : ¬ (k + 1 ≤ k) := by omega
    simp only [cutSnoc, Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte, Fin.val_succ, hnk]
    exact congrArg (fun x ↦ halfIntervalVariance x b) (congrArg y (Fin.ext rfl))

/-- Drop the last cut point from a cut sequence of length `k + 2`. -/
@[expose] def cutInit {k : ℕ} (y : Fin (k + 2) → ℝ) : Fin (k + 1) → ℝ :=
  fun j ↦ y j.castSucc

/-- Definitional equation for `cutInit`. -/
theorem cutInit_apply {k : ℕ} (y : Fin (k + 2) → ℝ) (j : Fin (k + 1)) :
    cutInit y j = y j.castSucc :=
  rfl

/-- Partition cost splits into its `k`-prefix `cutInit y` plus the final interval variance. -/
theorem partitionCost_eq_init_add {k : ℕ} (y : Fin (k + 2) → ℝ) :
    partitionCost (k + 1) y =
      partitionCost k (cutInit y) + halfIntervalVariance (y (Fin.last k).castSucc)
        (y (Fin.last (k + 1))) := by
  rw [partitionCost_def, Fin.sum_univ_castSucc, partitionCost_def]; rfl

/-- Dropping the last cell of an optimal `(k + 1)`-partition yields an optimal `k`-partition. -/
theorem isOptimalPartition_init {a b : ℝ} {k : ℕ} {y : Fin (k + 2) → ℝ}
    (hy : IsOptimalPartition a b (k + 1) y) :
    IsOptimalPartition a (y (Fin.last k).castSucc) k (cutInit y) := by
  have hcuts : IsPartitionCuts a (y (Fin.last k).castSucc) k (cutInit y) :=
    ⟨hy.1.1, rfl, fun i j hij ↦ hy.1.2.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
  refine ⟨hcuts, le_antisymm ?_ (minPartitionCost_le hcuts)⟩
  rw [minPartitionCost_def]
  refine le_csInf ⟨_, cutInit y, hcuts, rfl⟩ ?_
  rintro v ⟨u, hu, rfl⟩
  have hle_b : y (Fin.last k).castSucc ≤ b := (hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1
  have hge : partitionCost (k + 1) y ≤ partitionCost (k + 1) (cutSnoc u b) := by
    rw [hy.2]; exact minPartitionCost_le (cutSnoc_isPartitionCuts hu hle_b)
  rw [partitionCost_eq_init_add y, hy.1.2.1, partitionCost_cutSnoc u b, hu.2.1] at hge
  linarith

/-- Every `m`-prefix of an optimal `k`-partition is optimal on its subinterval. -/
theorem isOptimalPartition_prefix {a b : ℝ} {k m : ℕ} (hm : m ≤ k)
    {y : Fin (k + 1) → ℝ} (hy : IsOptimalPartition a b k y) :
    IsOptimalPartition a (y ⟨m, by omega⟩) m (fun j ↦ y ⟨j.1, by omega⟩) := by
  induction k generalizing b with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      have hb : y ⟨0, by omega⟩ = b := hy.1.2.1
      rw [hb]; exact hy
  | succ k ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · have hb : y ⟨k + 1, by omega⟩ = b := hy.1.2.1
        rw [hb]; exact hy
      · exact ih (Nat.le_of_lt_succ hlt) (isOptimalPartition_init hy)

/-- Dynamic programming upper bound $D(a, b, k + 1) \le D(a, t, k) + W(t, b)$. -/
theorem minPartitionCost_succ_le {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb : b ≤ 3 / 4) {k : ℕ} (hk : 1 ≤ k) :
    minPartitionCost a b (k + 1) ≤ minPartitionCost a t k + halfIntervalVariance t b := by
  obtain ⟨y, hy⟩ := exists_isOptimalPartition ha hat (htb.trans hb) hk
  calc minPartitionCost a b (k + 1)
      ≤ partitionCost (k + 1) (cutSnoc y b) :=
        minPartitionCost_le (cutSnoc_isPartitionCuts hy.1 htb)
    _ = partitionCost k y + halfIntervalVariance (y (Fin.last k)) b := partitionCost_cutSnoc y b
    _ = minPartitionCost a t k + halfIntervalVariance t b := by rw [hy.2, hy.1.2.1]

/-- Increasing the number of subintervals from $k$ to $k + 1$ strictly reduces the minimum
partition cost on every nondegenerate interval $[a, b] \subseteq [0, 3/4]$. -/
theorem minPartitionCost_succ_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    minPartitionCost a b (k + 1) < minPartitionCost a b k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction n generalizing b with
  | zero =>
      rw [minPartitionCost_one hab.le]
      let m := (a + b) / 2
      have ham : a < m := by dsimp only [m]; linarith
      have hmb : m < b := by dsimp only [m]; linarith
      have hle := minPartitionCost_succ_le ha ham.le hmb.le hb le_rfl
      rw [minPartitionCost_one ham.le] at hle
      exact hle.trans_lt (halfIntervalVariance_strict_split ha ham hmb hb)
  | succ n ih =>
      set k := n + 1
      have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
      obtain ⟨y, hy⟩ := exists_isOptimalPartition ha hab.le hb (by omega : 1 ≤ k + 1)
      let t := y (Fin.last k).castSucc
      have hat : a ≤ t := hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _)
      have htb : t ≤ b := (hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1
      have hinit := isOptimalPartition_init hy
      have hy_eq : minPartitionCost a b (k + 1) =
          minPartitionCost a t k + halfIntervalVariance t b := by
        rw [← hy.2, partitionCost_eq_init_add y, hy.1.2.1, hinit.2]
      rcases eq_or_lt_of_le htb with htb_eq | htb_lt
      · have hih := ih hab hb
        have hle := minPartitionCost_succ_le ha hab.le le_rfl hb (by omega : 1 ≤ k + 1)
        rw [htb_eq, halfIntervalVariance_of_le le_rfl, add_zero] at hy_eq
        rw [halfIntervalVariance_of_le le_rfl, add_zero] at hle
        linarith
      · let m := (t + b) / 2
        have htm : t < m := by dsimp only [m]; linarith
        have hmb : m < b := by dsimp only [m]; linarith
        have hle1 := minPartitionCost_succ_le ha (hat.trans htm.le) hmb.le hb (by omega : 1 ≤ k + 1)
        have hle2 := minPartitionCost_succ_le ha hat htm.le (hmb.le.trans hb) hk1
        have hsp := halfIntervalVariance_strict_split (ha.trans hat) htm hmb hb
        linarith

/-- Minimum partition cost is antitone in the number of subintervals $k \ge 1$. -/
theorem minPartitionCost_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    minPartitionCost a b k₂ ≤ minPartitionCost a b k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      have hstep : minPartitionCost a b (k₁ + d + 1) ≤ minPartitionCost a b (k₁ + d) := by
        have := minPartitionCost_succ_le ha hab le_rfl hb (by omega : 1 ≤ k₁ + d)
        rwa [halfIntervalVariance_of_le le_rfl, add_zero] at this
      exact hstep.trans ih

/-- Every optimal $k$-interval partition of a nondegenerate interval $[a, b] \subseteq [0, 3/4]$
is strictly increasing. -/
theorem strictMono_of_isOptimalPartition {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) {y : Fin (k + 1) → ℝ} (hy : IsOptimalPartition a b k y) :
    StrictMono y := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction n generalizing b with
  | zero =>
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      have hi : i = 0 := Fin.ext (by omega)
      subst hi; change y 0 < y (Fin.last 1); rw [hy.1.1, hy.1.2.1]; exact hab
  | succ n ih =>
      have hk1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      let t := y (Fin.last (n + 1)).castSucc
      have hat : a ≤ t := hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _)
      have htb : t ≤ b := (hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1
      have hinit := isOptimalPartition_init hy
      have hy_eq : minPartitionCost a b (n + 2) =
          minPartitionCost a t (n + 1) + halfIntervalVariance t b := by
        rw [← hy.2, partitionCost_eq_init_add y, hy.1.2.1, hinit.2]
      have htb_lt : t < b := lt_of_le_of_ne htb fun h ↦ by
        rw [h, halfIntervalVariance_of_le le_rfl, add_zero] at hy_eq
        exact (minPartitionCost_succ_lt ha hab hb hk1).ne hy_eq
      have hat_lt : a < t := lt_of_le_of_ne hat fun h ↦ by
        rw [← h, minPartitionCost_same a (n + 1), zero_add, ← minPartitionCost_one hab.le] at hy_eq
        linarith [minPartitionCost_succ_lt ha hab hb hk1,
          minPartitionCost_antitone ha hab.le hb le_rfl hk1]
      have hsm_init : StrictMono (cutInit y) := ih hat_lt (htb.trans hb) hinit
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change t < y (Fin.last (n + 2)); rwa [hy.1.2.1]
      · exact hsm_init (Fin.castSucc_lt_succ (i := i'))

/-- Variational midpoint identity from local nonnegativity of squared-distance difference. -/
theorem midpoint_of_integral_diff_nonneg {u t v c₁ c₂ : ℝ} (hu : 0 ≤ u) (hut : u < t)
    (htv : t < v) (hv : v ≤ 3 / 4) (hc : c₁ < c₂)
    (hnonneg : ∀ s ∈ Icc u v,
      0 ≤ ∫ x in t..s, ((x - c₁) ^ 2 - (x - c₂) ^ 2) * overlapUniformDensity (1 / 2) x) :
    t = (c₁ + c₂) / 2 := by
  rcases lt_trichotomy t ((c₁ + c₂) / 2) with hlt | heq | hgt
  · let s := min v ((t + (c₁ + c₂) / 2) / 2)
    have hts : t < s := lt_min htv (by linarith)
    have hpos := intervalIntegral_mul_halfDensity_pos (hu.trans hut.le) hts
      ((min_le_left _ _).trans hv) (mul_pos (sub_pos.mpr hc) (by linarith : 0 < (c₁ + c₂) / 2 - t))
      (g := fun x ↦ (x - c₂) ^ 2 - (x - c₁) ^ 2) (by fun_prop) fun x hx ↦ by
        have hxs : x ≤ (t + (c₁ + c₂) / 2) / 2 := hx.2.trans (min_le_right _ _)
        have hid : (x - c₂) ^ 2 - (x - c₁) ^ 2 = (c₂ - c₁) * (c₁ + c₂ - 2 * x) := by ring
        rw [hid]; nlinarith
    have hneg : ∫ x in t..s, ((x - c₁) ^ 2 - (x - c₂) ^ 2) * overlapUniformDensity (1 / 2) x =
        -(∫ x in t..s, ((x - c₂) ^ 2 - (x - c₁) ^ 2) * overlapUniformDensity (1 / 2) x) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    linarith [hnonneg s ⟨hut.le.trans hts.le, min_le_left _ _⟩]
  · exact heq
  · let s := max u ((t + (c₁ + c₂) / 2) / 2)
    have hst : s < t := max_lt hut (by linarith)
    have hpos := intervalIntegral_mul_halfDensity_pos (hu.trans (le_max_left _ _)) hst
      (htv.le.trans hv) (mul_pos (sub_pos.mpr hc) (by linarith : 0 < t - (c₁ + c₂) / 2))
      (g := fun x ↦ (x - c₁) ^ 2 - (x - c₂) ^ 2) (by fun_prop) fun x hx ↦ by
        have hsx : (t + (c₁ + c₂) / 2) / 2 ≤ x := (le_max_right _ _).trans hx.1
        have hid : (x - c₁) ^ 2 - (x - c₂) ^ 2 = (c₂ - c₁) * (2 * x - c₁ - c₂) := by ring
        rw [hid]; nlinarith
    have hsymm := intervalIntegral.integral_symm
      (f := fun x ↦ ((x - c₁) ^ 2 - (x - c₂) ^ 2) * overlapUniformDensity (1 / 2) x)
      (μ := volume) s t
    linarith [hnonneg s ⟨le_max_left _ _, hst.le.trans htv.le⟩]

private lemma local_midpoint_of_min_two_intervals {u t v : ℝ} (hu : 0 ≤ u) (hut : u < t)
    (htv : t < v) (hv : v ≤ 3 / 4)
    (hmin : ∀ s ∈ Icc u v, halfIntervalVariance u t + halfIntervalVariance t v ≤
      halfIntervalVariance u s + halfIntervalVariance s v) :
    t = (halfIntervalCentroid u t + halfIntervalCentroid t v) / 2 := by
  let c₁ := halfIntervalCentroid u t
  let c₂ := halfIntervalCentroid t v
  have hc₁ := (halfIntervalCentroid_mem_Ioo hu hut (htv.le.trans hv)).2
  have hc₂ := (halfIntervalCentroid_mem_Ioo (hu.trans hut.le) htv hv).1
  refine midpoint_of_integral_diff_nonneg hu hut htv hv (hc₁.trans hc₂) fun s hs ↦ ?_
  have h1 : halfIntervalVariance u s ≤
      ∫ x in u..s, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x := by
    rcases eq_or_lt_of_le hs.1 with rfl | hus
    · rw [halfIntervalVariance_of_le le_rfl, intervalIntegral.integral_same]
    · exact halfIntervalVariance_le_integral hu hus (hs.2.trans hv) c₁
  have h2 : halfIntervalVariance s v ≤
      ∫ x in s..v, (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x := by
    rcases eq_or_lt_of_le hs.2 with rfl | hsv
    · rw [halfIntervalVariance_of_le le_rfl, intervalIntegral.integral_same]
    · exact halfIntervalVariance_le_integral (hu.trans hs.1) hsv hv c₂
  have hW1 : halfIntervalVariance u t =
      ∫ x in u..t, (x - c₁) ^ 2 * overlapUniformDensity (1 / 2) x := by
    rw [halfIntervalVariance_def]; simp only [hut, ↓reduceIte, c₁]
  have hW2 : halfIntervalVariance t v =
      ∫ x in t..v, (x - c₂) ^ 2 * overlapUniformDensity (1 / 2) x := by
    rw [halfIntervalVariance_def]; simp only [htv, ↓reduceIte, c₂]
  have hI := intervalIntegrable_sq_mul_halfDensity
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hI u t c₁) (hI t s c₁)
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hI t s c₂) (hI s v c₂)
  rw [intervalIntegral_sq_sub_sq_mul_halfDensity]; linarith [hmin s hs]

private lemma partitionCost_update_interior {k : ℕ} (y : Fin (k + 1) → ℝ)
    {j : Fin (k + 1)} (hj0 : 0 < j.1) (hjk : j.1 < k) (s : ℝ) :
    partitionCost k (Function.update y j s) - partitionCost k y =
      (halfIntervalVariance (y ⟨j.1 - 1, by omega⟩) s +
        halfIntervalVariance s (y ⟨j.1 + 1, by omega⟩)) -
      (halfIntervalVariance (y ⟨j.1 - 1, by omega⟩) (y j) +
        halfIntervalVariance (y j) (y ⟨j.1 + 1, by omega⟩)) := by
  let i₁ : Fin k := ⟨j.1 - 1, by omega⟩
  let i₂ : Fin k := ⟨j.1, hjk⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
  rw [partitionCost_def, partitionCost_def, ← Finset.sum_sub_distrib]
  have hsub : ∑ i : Fin k, (halfIntervalVariance (Function.update y j s i.castSucc)
        (Function.update y j s i.succ) - halfIntervalVariance (y i.castSucc) (y i.succ)) =
      ∑ i ∈ ({i₁, i₂} : Finset (Fin k)),
        (halfIntervalVariance (Function.update y j s i.castSucc)
          (Function.update y j s i.succ) - halfIntervalVariance (y i.castSucc) (y i.succ)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have h1 : i ≠ i₁ := fun h ↦ hi (by simp [h])
    have h2 : i ≠ i₂ := fun h ↦ hi (by simp [h])
    have hc1 : i.castSucc ≠ j := fun h ↦ h2 (Fin.ext (by simpa [i₂] using congrArg Fin.val h))
    have hc2 : i.succ ≠ j := fun h ↦ h1 (Fin.ext (by
      have := congrArg Fin.val h; simp at this; simp [i₁]; omega))
    simp [Function.update_of_ne hc1, Function.update_of_ne hc2]
  rw [hsub, Finset.sum_pair hne]
  have h1a : i₁.castSucc ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
  have h1b : i₁.succ = j := Fin.ext (by simp [i₁]; omega)
  have h2a : i₂.castSucc = j := Fin.ext rfl
  have h2b : i₂.succ ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [i₂] at this
  rw [Function.update_of_ne h1a, h1b, Function.update_self, h2a, Function.update_self,
    Function.update_of_ne h2b]
  change (halfIntervalVariance (y ⟨j.1 - 1, by omega⟩) s -
      halfIntervalVariance (y ⟨j.1 - 1, by omega⟩) (y j)) +
    (halfIntervalVariance s (y ⟨j.1 + 1, by omega⟩) -
      halfIntervalVariance (y j) (y ⟨j.1 + 1, by omega⟩)) = _
  ring

/-- **Voronoi Midpoint Optimality Condition**: every interior cut point $y_j$ of an optimal
$k$-interval partition on $[a, b] \subseteq [0, 3/4]$ is the midpoint of its two adjacent
conditional centroids. -/
theorem optimal_partition_midpoint {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) {y : Fin (k + 1) → ℝ} (hy : IsOptimalPartition a b k y)
    {j : Fin (k + 1)} (hj0 : 0 < j.1) (hjk : j.1 < k) :
    y j = (halfIntervalCentroid (y ⟨j.1 - 1, by omega⟩) (y j) +
      halfIntervalCentroid (y j) (y ⟨j.1 + 1, by omega⟩)) / 2 := by
  have hsm := strictMono_of_isOptimalPartition ha hab hb hk hy
  have hu0 : 0 ≤ y ⟨j.1 - 1, by omega⟩ := ha.trans (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
  have hut : y ⟨j.1 - 1, by omega⟩ < y j := hsm (Fin.mk_lt_mk.mpr (by omega))
  have htv : y j < y ⟨j.1 + 1, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by omega))
  have hv : y ⟨j.1 + 1, by omega⟩ ≤ 3 / 4 :=
    ((hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1).trans hb
  refine local_midpoint_of_min_two_intervals hu0 hut htv hv fun s hs ↦ ?_
  have hupd_cuts : IsPartitionCuts a b k (Function.update y j s) := by
    refine ⟨?_, ?_, fun p q hpq ↦ ?_⟩
    · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
      exact hy.1.1
    · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
      exact hy.1.2.1
    · by_cases hp : p = j
      · subst hp; by_cases hq : q = p
        · subst hq; exact le_rfl
        · rw [Function.update_self, Function.update_of_ne hq]
          exact hs.2.trans (hy.1.2.2 (Fin.mk_le_mk.mpr
            (Nat.succ_le_of_lt (lt_of_le_of_ne hpq (fun h ↦ hq (Fin.ext h.symm))))))
      · by_cases hq : q = j
        · subst hq; rw [Function.update_of_ne hp, Function.update_self]
          have hlt : p.1 < q.1 := lt_of_le_of_ne hpq (fun h ↦ hp (Fin.ext h))
          exact (hy.1.2.2 (Fin.mk_le_mk.mpr (by omega : p.1 ≤ q.1 - 1))).trans hs.1
        · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact hy.1.2.2 hpq
  have hle : partitionCost k y ≤ partitionCost k (Function.update y j s) := by
    rw [hy.2]; exact minPartitionCost_le hupd_cuts
  linarith [partitionCost_update_interior y hj0 hjk s]

/-- **Strict Prefix Submodularity of `minPartitionCost`**: for all $k \ge 1$ and
$0 \le a \le x_1 < x_2 \le 3/4$,
$D(k, x_1) + D(k + 1, x_2) < D(k, x_2) + D(k + 1, x_1)$. -/
theorem minPartitionCost_submodular {a x₁ x₂ : ℝ} (ha : 0 ≤ a) (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ ≤ 3 / 4) {k : ℕ} (hk : 1 ≤ k) :
    minPartitionCost a x₁ k + minPartitionCost a x₂ (k + 1) <
      minPartitionCost a x₂ k + minPartitionCost a x₁ (k + 1) := by
  rcases eq_or_lt_of_le hax₁ with rfl | hax₁_lt
  · rw [minPartitionCost_same a k, minPartitionCost_same a (k + 1), zero_add, add_zero]
    exact minPartitionCost_succ_lt ha hx₁₂ hx₂ hk
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    clear hk hax₁
    induction n generalizing x₁ x₂ with
    | zero =>
        rw [minPartitionCost_one hax₁_lt.le, minPartitionCost_one (hax₁_lt.trans hx₁₂).le]
        obtain ⟨y, hy⟩ := exists_isOptimalPartition ha hax₁_lt.le (hx₁₂.le.trans hx₂)
          (by omega : 1 ≤ 2)
        have hsm := strictMono_of_isOptimalPartition ha hax₁_lt (hx₁₂.le.trans hx₂)
          (by omega : 1 ≤ 2) hy
        set t := y 1
        have hat : a < t := by rw [← hy.1.1]; exact hsm (by decide : (0 : Fin 3) < 1)
        have htx₁ : t < x₁ := by rw [← hy.1.2.1]; exact hsm (by decide : (1 : Fin 3) < Fin.last 2)
        have hy_cost : minPartitionCost a x₁ 2 =
            halfIntervalVariance a t + halfIntervalVariance t x₁ := by
          rw [← hy.2, partitionCost_def, Fin.sum_univ_two]
          change halfIntervalVariance (y 0) t + halfIntervalVariance t (y (Fin.last 2)) = _
          rw [hy.1.1, hy.1.2.1]
        have hx₂_le := minPartitionCost_succ_le ha hat.le (htx₁.le.trans hx₁₂.le) hx₂ le_rfl
        rw [minPartitionCost_one hat.le] at hx₂_le
        linarith [strict_monge_halfIntervalVariance ha hat htx₁.le hx₁₂ hx₂]
    | succ n ih =>
        set m := n + 1
        have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
        obtain ⟨y₁, hy₁⟩ := exists_isOptimalPartition ha hax₁_lt.le (hx₁₂.le.trans hx₂)
          (by omega : 1 ≤ m + 2)
        obtain ⟨y₂, hy₂⟩ := exists_isOptimalPartition ha (hax₁_lt.trans hx₁₂).le hx₂
          (by omega : 1 ≤ m + 1)
        have hsm₁ := strictMono_of_isOptimalPartition ha hax₁_lt (hx₁₂.le.trans hx₂)
          (by omega : 1 ≤ m + 2) hy₁
        have hsm₂ := strictMono_of_isOptimalPartition ha (hax₁_lt.trans hx₁₂) hx₂
          (by omega : 1 ≤ m + 1) hy₂
        let t₁ := y₁ (Fin.last (m + 1)).castSucc
        let t₂ := y₂ (Fin.last m).castSucc
        have hat₁ : a < t₁ := by rw [← hy₁.1.1]; exact hsm₁ (Fin.mk_lt_mk.mpr (by simp))
        have ht₁x₁ : t₁ < x₁ := by rw [← hy₁.1.2.1]; exact hsm₁ (Fin.castSucc_lt_last _)
        have hat₂ : a < t₂ := by rw [← hy₂.1.1]; exact hsm₂ (Fin.mk_lt_mk.mpr (by simp; omega))
        have ht₂x₂ : t₂ < x₂ := by rw [← hy₂.1.2.1]; exact hsm₂ (Fin.castSucc_lt_last _)
        have hpre₁ := isOptimalPartition_init hy₁
        have hpre₂ := isOptimalPartition_init hy₂
        have hcost₁ : minPartitionCost a x₁ (m + 2) =
            minPartitionCost a t₁ (m + 1) + halfIntervalVariance t₁ x₁ := by
          rw [← hy₁.2, partitionCost_eq_init_add y₁, hy₁.1.2.1, hpre₁.2]
        have hcost₂ : minPartitionCost a x₂ (m + 1) =
            minPartitionCost a t₂ m + halfIntervalVariance t₂ x₂ := by
          rw [← hy₂.2, partitionCost_eq_init_add y₂, hy₂.1.2.1, hpre₂.2]
        rcases lt_trichotomy t₁ t₂ with ht | ht | ht
        · have hle₁ := minPartitionCost_succ_le ha hat₁.le ht₁x₁.le (hx₁₂.le.trans hx₂) hm1
          have hle₂ := minPartitionCost_succ_le ha hat₂.le ht₂x₂.le hx₂ (by omega : 1 ≤ m + 1)
          linarith [ih ht (ht₂x₂.le.trans hx₂) hat₁]
        · have hle₁ := minPartitionCost_succ_le ha hat₁.le ht₁x₁.le (hx₁₂.le.trans hx₂) hm1
          have hle₂ := minPartitionCost_succ_le ha hat₂.le ht₂x₂.le hx₂ (by omega : 1 ≤ m + 1)
          have hlt₁ : minPartitionCost a x₁ (m + 1) <
              minPartitionCost a t₁ m + halfIntervalVariance t₁ x₁ := by
            refine lt_of_le_of_ne hle₁ fun heq ↦ ?_
            let u := cutInit y₂
            have hu_cuts : IsPartitionCuts a t₁ m u := ht ▸ hpre₂.1
            let z := cutSnoc u x₁
            have hz_opt : IsOptimalPartition a x₁ (m + 1) z :=
              ⟨cutSnoc_isPartitionCuts hu_cuts ht₁x₁.le, by
                rw [partitionCost_cutSnoc, hpre₂.2, hu_cuts.2.1]
                change minPartitionCost a t₂ m + halfIntervalVariance t₁ x₁ = _
                rw [← ht, heq]⟩
            have hmid_z := optimal_partition_midpoint ha hax₁_lt (hx₁₂.le.trans hx₂)
              (by omega : 1 ≤ m + 1) hz_opt (j := ⟨m, by omega⟩) (by dsimp; omega) (by dsimp; omega)
            have hmid_y₂ := optimal_partition_midpoint ha (hax₁_lt.trans hx₁₂) hx₂
              (by omega : 1 ≤ m + 1) hy₂ (j := ⟨m, by omega⟩) (by dsimp; omega) (by dsimp; omega)
            have hzm : z ⟨m, by omega⟩ = t₂ := by simp [z, cutSnoc, u, cutInit, t₂, Fin.last]
            have hzprev : z ⟨m - 1, by omega⟩ = y₂ ⟨m - 1, by omega⟩ := by
              simp [z, cutSnoc, u, cutInit]
            have hznext : z ⟨m + 1, by omega⟩ = x₁ := by simp [z, cutSnoc]
            have hy₂m : y₂ ⟨m, by omega⟩ = t₂ := congrArg y₂ (Fin.ext rfl)
            have hy₂next : y₂ ⟨m + 1, by omega⟩ = x₂ := hy₂.1.2.1
            rw [hzm, hzprev, hznext] at hmid_z
            rw [hy₂m, hy₂next] at hmid_y₂
            linarith [halfIntervalCentroid_strictMono_right (ha.trans hat₂.le)
              (ht ▸ ht₁x₁) hx₁₂ hx₂]
          have hct : minPartitionCost a t₂ m = minPartitionCost a t₁ m := by rw [ht]
          have hct1 : minPartitionCost a t₂ (m + 1) = minPartitionCost a t₁ (m + 1) := by rw [ht]
          have hwt : halfIntervalVariance t₂ x₂ = halfIntervalVariance t₁ x₂ := by rw [ht]
          linarith
        · have ht₂x₁ : t₂ < x₁ := ht.trans ht₁x₁
          have hle₁ := minPartitionCost_succ_le ha hat₂.le ht₂x₁.le (hx₁₂.le.trans hx₂) hm1
          have hle₂ := minPartitionCost_succ_le ha hat₁.le (ht₁x₁.le.trans hx₁₂.le) hx₂
            (by omega : 1 ≤ m + 1)
          linarith [strict_monge_halfIntervalVariance (ha.trans hat₂.le) ht ht₁x₁.le hx₁₂ hx₂]


/-! ### Strict Cut and Centroid Interlacing and Discrete Convexity/Submodularity -/

/-- Backward submodularity step $y_j \le z_{j+1}$ for optimal partitions. -/
theorem cut_le_succ_of_submodular {a : ℝ} (ha : 0 ≤ a) {N : ℕ}
    {y : Fin (N + 1) → ℝ} {z : Fin (N + 2) → ℝ}
    (hy_top : y (Fin.last N) ≤ 3 / 4) (hz_top : z (Fin.last (N + 1)) ≤ 3 / 4)
    (hy : IsOptimalPartition a (y (Fin.last N)) N y)
    (hz : IsOptimalPartition a (z (Fin.last (N + 1))) (N + 1) z)
    (hsm_y : StrictMono y) (hsm_z : StrictMono z)
    (hlast : y (Fin.last N) ≤ z (Fin.last (N + 1))) :
    ∀ j : Fin (N + 1), y j ≤ z j.succ := by
  have hback : ∀ d (hd : d ≤ N), y ⟨N - d, by omega⟩ ≤ z ⟨N - d + 1, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa [Fin.last] using hlast
    | succ d ih =>
        intro hd
        let j := N - (d + 1)
        have hjN : j < N := by omega
        by_cases hj0 : j = 0
        · have hy0 : y ⟨j, by omega⟩ = a := by simpa [hj0] using hy.1.1
          have hz01 : a < z ⟨j + 1, by omega⟩ := by
            rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp))
          linarith
        · have hj1 : 1 ≤ j := by omega
          have hnext : y ⟨j + 1, by omega⟩ ≤ z ⟨j + 2, by omega⟩ := by
            have h := ih (by omega)
            have e1 : (⟨j + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ :=
              Fin.ext (by dsimp [j]; omega)
            have e2 : (⟨j + 2, by omega⟩ : Fin (N + 2)) = ⟨N - d + 1, by omega⟩ :=
              Fin.ext (by dsimp [j]; omega)
            rwa [e1, e2]
          by_contra hlt_neg; push Not at hlt_neg
          let yj := y ⟨j, by omega⟩
          let yj1 := y ⟨j + 1, by omega⟩
          let zj1 := z ⟨j + 1, by omega⟩
          let zj2 := z ⟨j + 2, by omega⟩
          have hlt_neg' : zj1 < yj := hlt_neg
          have hayj : a < yj := by rw [← hy.1.1]; exact hsm_y (Fin.mk_lt_mk.mpr (by simp; omega))
          have hazj1 : a < zj1 := by rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp))
          have hy_step : yj < yj1 := hsm_y (Fin.mk_lt_mk.mpr (by omega))
          have hz_step : zj1 < zj2 := hsm_z (Fin.mk_lt_mk.mpr (by omega))
          have hyj1_le : yj1 ≤ 3 / 4 := (hy.1.2.2 (Fin.le_last _)).trans hy_top
          have hzj2_le : zj2 ≤ 3 / 4 := (hz.1.2.2 (Fin.le_last _)).trans hz_top
          have hpy := isOptimalPartition_prefix (m := j + 1) (by omega) hy
          have hpz := isOptimalPartition_prefix (m := j + 2) (by omega) hz
          have hpy_i := isOptimalPartition_init hpy
          have hpz_i := isOptimalPartition_init hpz
          have hcy : minPartitionCost a yj1 (j + 1) =
              minPartitionCost a yj j + halfIntervalVariance yj yj1 := by
            rw [← hpy.2, partitionCost_eq_init_add, hpy_i.2]; rfl
          have hcz : minPartitionCost a zj2 (j + 2) =
              minPartitionCost a zj1 (j + 1) + halfIntervalVariance zj1 zj2 := by
            rw [← hpz.2, partitionCost_eq_init_add, hpz_i.2]; rfl
          have hle_y := minPartitionCost_succ_le ha hazj1.le (hlt_neg'.le.trans hy_step.le)
            hyj1_le hj1
          have hle_z := minPartitionCost_succ_le ha hayj.le (hy_step.le.trans hnext) hzj2_le
            (by omega : 1 ≤ j + 1)
          have hsub := minPartitionCost_submodular ha hazj1.le hlt_neg'
            (hy_step.le.trans hyj1_le) hj1
          have hmonge : halfIntervalVariance zj1 yj1 + halfIntervalVariance yj zj2 ≤
              halfIntervalVariance zj1 zj2 + halfIntervalVariance yj yj1 := by
            rcases eq_or_lt_of_le (show yj1 ≤ zj2 from hnext) with heq | hlt
            · rw [heq]
            · exact (strict_monge_halfIntervalVariance (ha.trans hazj1.le) hlt_neg' hy_step.le
                hlt hzj2_le).le
          linarith
  intro j
  have h := hback (N - j.1) (Nat.sub_le N j.1)
  have e1 : y j = y ⟨N - (N - j.1), by omega⟩ := congrArg y (Fin.ext (by dsimp; omega))
  have e2 : z j.succ = z ⟨N - (N - j.1) + 1, by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
  linarith

/-- Forward midpoint sharpening $y_j < z_{j+1}$ ($j < N$) from $y_j \le z_{j+1}$. -/
theorem cut_lt_succ_of_le_succ {a : ℝ} (ha : 0 ≤ a) {N : ℕ}
    {y : Fin (N + 1) → ℝ} {z : Fin (N + 2) → ℝ}
    (hy_top : y (Fin.last N) ≤ 3 / 4) (hz_top : z (Fin.last (N + 1)) ≤ 3 / 4)
    (hy : IsOptimalPartition a (y (Fin.last N)) N y)
    (hz : IsOptimalPartition a (z (Fin.last (N + 1))) (N + 1) z)
    (hsm_y : StrictMono y) (hsm_z : StrictMono z)
    (hweak : ∀ j : Fin (N + 1), y j ≤ z j.succ) :
    ∀ j : Fin (N + 1), j.1 < N → y j < z j.succ := by
  have hfwd : ∀ m (hm : m < N), y ⟨m, by omega⟩ < z ⟨m + 1, by omega⟩ := by
    intro m
    induction m with
    | zero =>
        intro _
        have hy0 : y ⟨0, by omega⟩ = a := hy.1.1
        have hz01 : a < z ⟨1, by omega⟩ := by
          rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp))
        linarith
    | succ m ih =>
        intro hm
        have hprev : y ⟨m, by omega⟩ < z ⟨m + 1, by omega⟩ := ih (by omega)
        have hcur : y ⟨m + 1, by omega⟩ ≤ z ⟨m + 2, by omega⟩ := hweak ⟨m + 1, by omega⟩
        have hnext : y ⟨m + 2, by omega⟩ ≤ z ⟨m + 3, by omega⟩ := hweak ⟨m + 2, by omega⟩
        refine lt_of_le_of_ne hcur fun heq ↦ ?_
        have hayN : a < y (Fin.last N) := by
          rw [← hy.1.1]; exact hsm_y (Fin.mk_lt_mk.mpr (by simp; omega))
        have hazN : a < z (Fin.last (N + 1)) := by
          rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp))
        have hmid_y : y ⟨m + 1, by omega⟩ =
            (halfIntervalCentroid (y ⟨m, by omega⟩) (y ⟨m + 1, by omega⟩) +
              halfIntervalCentroid (y ⟨m + 1, by omega⟩) (y ⟨m + 2, by omega⟩)) / 2 :=
          optimal_partition_midpoint ha hayN hy_top (by omega) hy
            (j := ⟨m + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        have hmid_z : z ⟨m + 2, by omega⟩ =
            (halfIntervalCentroid (z ⟨m + 1, by omega⟩) (z ⟨m + 2, by omega⟩) +
              halfIntervalCentroid (z ⟨m + 2, by omega⟩) (z ⟨m + 3, by omega⟩)) / 2 :=
          optimal_partition_midpoint ha hazN hz_top (by omega) hz
            (j := ⟨m + 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        have heq' : y ⟨m + 1, by omega⟩ = z ⟨m + 2, by omega⟩ := heq
        have hcL : halfIntervalCentroid (y ⟨m, by omega⟩) (y ⟨m + 1, by omega⟩) <
            halfIntervalCentroid (z ⟨m + 1, by omega⟩) (z ⟨m + 2, by omega⟩) := by
          rw [← heq']
          exact halfIntervalCentroid_strictMono_left
            (ha.trans (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))) hprev
            (by rw [heq']; exact hsm_z (Fin.mk_lt_mk.mpr (by omega)))
            ((hy.1.2.2 (Fin.le_last _)).trans hy_top)
        have hcR : halfIntervalCentroid (y ⟨m + 1, by omega⟩) (y ⟨m + 2, by omega⟩) ≤
            halfIntervalCentroid (z ⟨m + 2, by omega⟩) (z ⟨m + 3, by omega⟩) := by
          rw [heq']
          rcases eq_or_lt_of_le hnext with heq2 | hlt2
          · rw [heq2]
          · exact (halfIntervalCentroid_strictMono_right
              (ha.trans (hz.1.1 ▸ hz.1.2.2 (Fin.zero_le _)))
              (by rw [← heq']; exact hsm_y (Fin.mk_lt_mk.mpr (by omega))) hlt2
              ((hz.1.2.2 (Fin.le_last _)).trans hz_top)).le
        linarith
  intro j hj; exact hfwd j.1 hj

/-- Backward Monge sharpening $z_j < y_j$ ($j > 0$) from $z_N < y_N$. -/
theorem succ_lt_cut_of_monge {a : ℝ} (ha : 0 ≤ a) {N : ℕ}
    {y : Fin (N + 1) → ℝ} {z : Fin (N + 2) → ℝ}
    (hy_top : y (Fin.last N) ≤ 3 / 4) (hz_top : z (Fin.last (N + 1)) ≤ 3 / 4)
    (hy : IsOptimalPartition a (y (Fin.last N)) N y)
    (hz : IsOptimalPartition a (z (Fin.last (N + 1))) (N + 1) z)
    (hsm_y : StrictMono y) (hsm_z : StrictMono z)
    (hlast_lt : z (Fin.last N).castSucc < y (Fin.last N)) :
    ∀ j : Fin (N + 1), 0 < j.1 → z j.castSucc < y j := by
  have hback : ∀ d (hd : d < N), z ⟨N - d, by omega⟩ < y ⟨N - d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa [Fin.last] using hlast_lt
    | succ d ih =>
        intro hd
        let j := N - (d + 1)
        have hj1 : 1 ≤ j := by omega
        have hnext : z ⟨j + 1, by omega⟩ < y ⟨j + 1, by omega⟩ := by
          have h := ih (by omega)
          have e1 : z ⟨j + 1, by omega⟩ = z ⟨N - d, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp [j]; omega))
          have e2 : y ⟨j + 1, by omega⟩ = y ⟨N - d, by omega⟩ :=
            congrArg y (Fin.ext (by dsimp [j]; omega))
          linarith
        let yj := y ⟨j, by omega⟩
        let yj1 := y ⟨j + 1, by omega⟩
        let zj := z ⟨j, by omega⟩
        let zj1 := z ⟨j + 1, by omega⟩
        have hayj : a < yj := by rw [← hy.1.1]; exact hsm_y (Fin.mk_lt_mk.mpr (by simp; omega))
        have hazj : a < zj := by rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp; omega))
        have hy_step : yj < yj1 := hsm_y (Fin.mk_lt_mk.mpr (by omega))
        have hz_step : zj < zj1 := hsm_z (Fin.mk_lt_mk.mpr (by omega))
        have hyj1_le : yj1 ≤ 3 / 4 := (hy.1.2.2 (Fin.le_last _)).trans hy_top
        have hzj1_le : zj1 ≤ 3 / 4 := (hz.1.2.2 (Fin.le_last _)).trans hz_top
        have hpy := isOptimalPartition_prefix (m := j + 1) (by omega) hy
        have hpz := isOptimalPartition_prefix (m := j + 1) (by omega) hz
        have hpy_i := isOptimalPartition_init hpy
        have hpz_i := isOptimalPartition_init hpz
        have hcy : minPartitionCost a yj1 (j + 1) =
            minPartitionCost a yj j + halfIntervalVariance yj yj1 := by
          rw [← hpy.2, partitionCost_eq_init_add, hpy_i.2]; rfl
        have hcz : minPartitionCost a zj1 (j + 1) =
            minPartitionCost a zj j + halfIntervalVariance zj zj1 := by
          rw [← hpz.2, partitionCost_eq_init_add, hpz_i.2]; rfl
        have hle : zj ≤ yj := by
          by_contra hlt_neg; push Not at hlt_neg
          have hle_z :=
            minPartitionCost_succ_le ha hayj.le (hlt_neg.le.trans hz_step.le) hzj1_le hj1
          have hle_y := minPartitionCost_succ_le ha hazj.le (hz_step.le.trans hnext.le) hyj1_le hj1
          linarith [strict_monge_halfIntervalVariance (ha.trans hayj.le) hlt_neg hz_step.le
            hnext hyj1_le]
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have heq' : zj = yj := heq
        let u : Fin (j + 1) → ℝ := fun i ↦ y ⟨i.1, by omega⟩
        have hu_opt : IsOptimalPartition a yj j u :=
          isOptimalPartition_prefix (m := j) (by omega) hy
        let z' := cutSnoc u zj1
        have hyj_lt_zj1 : yj < zj1 := by rw [← heq']; exact hz_step
        have hz'_opt : IsOptimalPartition a zj1 (j + 1) z' :=
          ⟨cutSnoc_isPartitionCuts hu_opt.1 hyj_lt_zj1.le, by
            rw [partitionCost_cutSnoc, hu_opt.2, hu_opt.1.2.1, ← heq', hcz]⟩
        have hmid_z' := optimal_partition_midpoint ha (hazj.trans hz_step) hzj1_le
          (by omega : 1 ≤ j + 1) hz'_opt (j := ⟨j, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        have hmid_y := optimal_partition_midpoint ha (hayj.trans (hy_step.trans_le
            (hy.1.2.2 (Fin.le_last _)))) hy_top (by omega : 1 ≤ N) hy
          (j := ⟨j, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        have hz'j : z' ⟨j, by omega⟩ = yj := by simp [z', cutSnoc_apply, u, yj]
        have hz'prev : z' ⟨j - 1, by omega⟩ = y ⟨j - 1, by omega⟩ := by
          simp [z', cutSnoc_apply, u]
        have hz'next : z' ⟨j + 1, by omega⟩ = zj1 := by simp [z', cutSnoc_apply]
        rw [hz'j, hz'prev, hz'next] at hmid_z'
        change yj = (halfIntervalCentroid (y ⟨j - 1, by omega⟩) yj +
          halfIntervalCentroid yj yj1) / 2 at hmid_y
        linarith [halfIntervalCentroid_strictMono_right (ha.trans hayj.le)
          hyj_lt_zj1 hnext hyj1_le]
  intro j hj
  have h := hback (N - j.1) (by omega)
  have e1 : z j.castSucc = z ⟨N - (N - j.1), by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
  have e2 : y j = y ⟨N - (N - j.1), by omega⟩ := congrArg y (Fin.ext (by dsimp; omega))
  linarith

/-- Strict centroid interlacing deduced from cut interlacing. -/
theorem centroids_interlace_of_cuts {N : ℕ} {y : Fin (N + 1) → ℝ} {z : Fin (N + 2) → ℝ}
    (hy0 : 0 ≤ y 0) (hz0 : 0 ≤ z 0) (hy_top : y (Fin.last N) ≤ 3 / 4)
    (hz_top : z (Fin.last (N + 1)) ≤ 3 / 4) (hsm_y : StrictMono y) (hsm_z : StrictMono z)
    (hle_l : ∀ j : Fin (N + 1), z j.castSucc ≤ y j)
    (hlt_l : ∀ j : Fin (N + 1), 0 < j.1 → z j.castSucc < y j)
    (hlt_r : ∀ j : Fin N, y j.castSucc < z j.succ.castSucc)
    (hle_r : ∀ j : Fin (N + 1), y j ≤ z j.succ) :
    ∀ j : Fin N,
      halfIntervalCentroid (z j.castSucc.castSucc) (z j.castSucc.succ) <
        halfIntervalCentroid (y j.castSucc) (y j.succ) ∧
      halfIntervalCentroid (y j.castSucc) (y j.succ) <
        halfIntervalCentroid (z j.succ.castSucc) (z j.succ.succ) := by
  intro j
  have hyj_ge0 : 0 ≤ y j.castSucc := hy0.trans (hsm_y.monotone (Fin.zero_le _))
  have hzj_ge0 : 0 ≤ z j.castSucc.castSucc := hz0.trans (hsm_z.monotone (Fin.zero_le _))
  have hyj1_le : y j.succ ≤ 3 / 4 := (hsm_y.monotone (Fin.le_last _)).trans hy_top
  have hzj2_le : z j.succ.succ ≤ 3 / 4 := (hsm_z.monotone (Fin.le_last _)).trans hz_top
  have hzj1_eq : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
  have h1 : z j.castSucc.castSucc ≤ y j.castSucc := hle_l j.castSucc
  have h2 : y j.castSucc < z j.castSucc.succ := hzj1_eq ▸ hlt_r j
  have h3 : z j.castSucc.succ < y j.succ := hzj1_eq ▸ hlt_l j.succ (by simp)
  have h4 : y j.succ ≤ z j.succ.succ := hle_r j.succ
  constructor
  · have hleft : halfIntervalCentroid (z j.castSucc.castSucc) (z j.castSucc.succ) ≤
        halfIntervalCentroid (y j.castSucc) (z j.castSucc.succ) := by
      rcases eq_or_lt_of_le h1 with heq | hlt
      · rw [heq]
      · exact (halfIntervalCentroid_strictMono_left hzj_ge0 hlt h2 (h3.le.trans hyj1_le)).le
    exact hleft.trans_lt (halfIntervalCentroid_strictMono_right hyj_ge0 h2 h3 hyj1_le)
  · have hleft : halfIntervalCentroid (y j.castSucc) (y j.succ) <
        halfIntervalCentroid (z j.succ.castSucc) (y j.succ) :=
      halfIntervalCentroid_strictMono_left hyj_ge0 (hlt_r j) (hlt_l j.succ (by simp)) hyj1_le
    have hright : halfIntervalCentroid (z j.succ.castSucc) (y j.succ) ≤
        halfIntervalCentroid (z j.succ.castSucc) (z j.succ.succ) := by
      rcases eq_or_lt_of_le h4 with heq | hlt
      · rw [heq]
      · exact (halfIntervalCentroid_strictMono_right (hyj_ge0.trans (hlt_r j).le)
          (hlt_l j.succ (by simp)) hlt hzj2_le).le
    exact hleft.trans_le hright

/-- **Strict Interlacing of Optimal $N$- and $(N+1)$-Partitions (Even-$n$ Core)**:
for any $N \ge 1$ and any optimal $N$-partition $y$ and optimal $(N+1)$-partition $z$ of
$[a, b] \subseteq [0, 3/4]$, their interior cuts and conditional centroids strictly interlace. -/
theorem strict_interlacing_optimalPartition {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    {N : ℕ} (hN : 1 ≤ N) {y : Fin (N + 1) → ℝ} {z : Fin (N + 2) → ℝ}
    (hy : IsOptimalPartition a b N y) (hz : IsOptimalPartition a b (N + 1) z) :
    (∀ j : Fin (N + 1), 0 < j.1 → z j.castSucc < y j) ∧
      (∀ j : Fin N, y j.castSucc < z j.succ.castSucc) ∧
      (∀ j : Fin N,
        halfIntervalCentroid (z j.castSucc.castSucc) (z j.castSucc.succ) <
          halfIntervalCentroid (y j.castSucc) (y j.succ) ∧
        halfIntervalCentroid (y j.castSucc) (y j.succ) <
          halfIntervalCentroid (z j.succ.castSucc) (z j.succ.succ)) := by
  have hsm_y := strictMono_of_isOptimalPartition ha hab hb hN hy
  have hsm_z := strictMono_of_isOptimalPartition ha hab hb (by omega) hz
  have hy' : IsOptimalPartition a (y (Fin.last N)) N y := hy.1.2.1.symm ▸ hy
  have hz' : IsOptimalPartition a (z (Fin.last (N + 1))) (N + 1) z := hz.1.2.1.symm ▸ hz
  have hweak := cut_le_succ_of_submodular ha (hy.1.2.1.trans_le hb) (hz.1.2.1.trans_le hb)
    hy' hz' hsm_y hsm_z (by rw [hy.1.2.1, hz.1.2.1])
  have hlt_r_all := cut_lt_succ_of_le_succ ha (hy.1.2.1.trans_le hb) (hz.1.2.1.trans_le hb)
    hy' hz' hsm_y hsm_z hweak
  have hlast_lt : z (Fin.last N).castSucc < y (Fin.last N) := by
    rw [hy.1.2.1, ← hz.1.2.1]; exact hsm_z (Fin.castSucc_lt_last _)
  have hlt_l := succ_lt_cut_of_monge ha (hy.1.2.1.trans_le hb) (hz.1.2.1.trans_le hb)
    hy' hz' hsm_y hsm_z hlast_lt
  have hle_l : ∀ j : Fin (N + 1), z j.castSucc ≤ y j := fun j ↦ by
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0; rw [hy.1.1]; exact hz.1.1.le
    · exact (hlt_l j (Nat.pos_of_ne_zero hj)).le
  have hlt_r : ∀ j : Fin N, y j.castSucc < z j.succ.castSucc := fun j ↦ hlt_r_all j.castSucc j.2
  exact ⟨hlt_l, hlt_r, centroids_interlace_of_cuts (hy.1.1.symm ▸ ha) (hz.1.1.symm ▸ ha)
    (hy.1.2.1.trans_le hb) (hz.1.2.1.trans_le hb) hsm_y hsm_z hle_l hlt_l hlt_r hweak⟩


/-- **Strict Discrete Convexity of `minPartitionCost`**: for any $0 \le a < b \le 3/4$ and
$k \ge 1$, $2 D(a, b, k + 1) < D(a, b, k) + D(a, b, k + 2)$. -/
theorem minPartitionCost_strictConvex {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * minPartitionCost a b (k + 1) < minPartitionCost a b k + minPartitionCost a b (k + 2) := by
  obtain ⟨y, hy⟩ := exists_isOptimalPartition ha hab.le hb hk
  obtain ⟨z, hz⟩ := exists_isOptimalPartition ha hab.le hb (by omega : 1 ≤ k + 2)
  have hsm_y := strictMono_of_isOptimalPartition ha hab hb hk hy
  have hsm_z := strictMono_of_isOptimalPartition ha hab hb (by omega : 1 ≤ k + 2) hz
  obtain ⟨u, hu⟩ := exists_isOptimalPartition ha hab.le hb (by omega : 1 ≤ k + 1)
  have hint1 := strict_interlacing_optimalPartition ha hab hb hk hy hu
  have hint2 := strict_interlacing_optimalPartition ha hab hb (by omega : 1 ≤ k + 1) hu hz
  let tk1 := z (Fin.last (k + 1)).castSucc
  have hz_init := isOptimalPartition_init hz
  have hcz : minPartitionCost a b (k + 2) =
      minPartitionCost a tk1 (k + 1) + halfIntervalVariance tk1 b := by
    rw [← hz.2, partitionCost_eq_init_add, hz.1.2.1, hz_init.2]
  have hatk1 : a < tk1 := by rw [← hz.1.1]; exact hsm_z (Fin.mk_lt_mk.mpr (by simp))
  have htk1_lt_b : tk1 < b := by rw [← hz.1.2.1]; exact hsm_z (Fin.castSucc_lt_last _)
  have hle1 := minPartitionCost_succ_le ha hatk1.le htk1_lt_b.le hb hk
  have hsub := minPartitionCost_submodular ha hatk1.le htk1_lt_b hb hk
  linarith



/-- **Threshold Counting Step from Strict Interlacing**: if $c : \mathrm{Fin}\,N \to \mathbb{R}$
and $d : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$ strictly interlace ($d_j < c_j < d_{j+1}$), then
the counts on either side of any threshold $\tau$ increase by $(+1, 0)$ or $(0, +1)$. -/
theorem interlacing_count_step {N : ℕ} {c : Fin N → ℝ} {d : Fin (N + 1) → ℝ} (τ : ℝ)
    (hint : ∀ j : Fin N, d j.castSucc < c j ∧ c j < d j.succ) :
    let kc := (Finset.univ.filter fun j : Fin N ↦ c j ≤ τ).card
    let mc := (Finset.univ.filter fun j : Fin N ↦ τ < c j).card
    let kd := (Finset.univ.filter fun j : Fin (N + 1) ↦ d j ≤ τ).card
    let md := (Finset.univ.filter fun j : Fin (N + 1) ↦ τ < d j).card
    (kd = kc + 1 ∧ md = mc) ∨ (kd = kc ∧ md = mc + 1) := by
  intro kc mc kd md
  have hsum_c : kc + mc = N := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun j ↦ c j ≤ τ)
    simpa [kc, mc, not_le] using h
  have hsum_d : kd + md = N + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (N + 1))))
      (p := fun j ↦ d j ≤ τ)
    simpa [kd, md, not_le] using h
  have hk_le : kc ≤ kd := by
    refine Finset.card_le_card_of_injOn Fin.castSucc ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (hint j).1.le.trans hj
  have hm_le : mc ≤ md := by
    refine Finset.card_le_card_of_injOn Fin.succ ?_ (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans (hint j).2
  omega

/-- **Discrete Strict Convexity and $(N, k)$-Submodularity**: for any two strictly convex
sequences $f_1, f_2 : \mathbb{N} \to \mathbb{R}$ on $\mathbb{N}_{\ge 1}$, the additive allocation
cost $g(N, k) = f_1(k) + f_2(N - k)$ is strictly convex in $k$ and strictly submodular in $(N, k)$,
so optimal allocations satisfy $k^*(N) \le k^*(N + 1) \le k^*(N) + 1$. -/
theorem discrete_sum_strictConvex_and_submodular {f₁ f₂ : ℕ → ℝ}
    (hf₁ : ∀ n, 1 ≤ n → 2 * f₁ (n + 1) < f₁ n + f₁ (n + 2))
    (hf₂ : ∀ n, 1 ≤ n → 2 * f₂ (n + 1) < f₂ n + f₂ (n + 2)) :
    let g : ℕ → ℕ → ℝ := fun N k ↦ f₁ k + f₂ (N - k)
    (∀ N k, 2 ≤ k → k + 2 ≤ N → 2 * g N k < g N (k - 1) + g N (k + 1)) ∧
      (∀ N k k', 1 ≤ k → k < k' → k' < N → g N k + g (N + 1) k' < g N k' + g (N + 1) k) ∧
      (∀ N k₁ k₂, 1 ≤ k₁ → k₁ < N → 1 ≤ k₂ → k₂ < N + 1 →
        (∀ k, 1 ≤ k → k < N → g N k₁ ≤ g N k) →
        (∀ k, 1 ≤ k → k < N + 1 → g (N + 1) k₂ ≤ g (N + 1) k) →
        k₁ ≤ k₂ ∧ k₂ ≤ k₁ + 1) := by
  intro g
  have hdiff_mono : ∀ (f : ℕ → ℝ), (∀ n, 1 ≤ n → 2 * f (n + 1) < f n + f (n + 2)) →
      ∀ m n, 1 ≤ m → m < n → f (m + 1) - f m < f (n + 1) - f n := by
    intro f hf m n hm hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
    clear hmn
    induction d with
    | zero => linarith [hf m hm]
    | succ d ih =>
        have h2 := hf (m + 1 + d) (by omega)
        have e1 : f (m.succ + (d + 1) + 1) = f (m + 1 + d + 2) := congrArg f (by omega)
        have e2 : f (m.succ + (d + 1)) = f (m + 1 + d + 1) := congrArg f (by omega)
        have e3 : f (m.succ + d + 1) = f (m + 1 + d + 1) := rfl
        have e4 : f (m.succ + d) = f (m + 1 + d) := rfl
        rw [e1, e2]; rw [e3, e4] at ih; linarith
  have hconv : ∀ N k, 2 ≤ k → k + 2 ≤ N → 2 * g N k < g N (k - 1) + g N (k + 1) := by
    intro N k hk hkN
    have h1 := hf₁ (k - 1) (by omega)
    have h2 := hf₂ (N - (k + 1)) (by omega)
    have e1 : f₁ (k - 1 + 1) = f₁ k := congrArg f₁ (by omega)
    have e2 : f₁ (k - 1 + 2) = f₁ (k + 1) := congrArg f₁ (by omega)
    have e3 : f₂ (N - (k + 1) + 1) = f₂ (N - k) := congrArg f₂ (by omega)
    have e4 : f₂ (N - (k + 1) + 2) = f₂ (N - (k - 1)) := congrArg f₂ (by omega)
    rw [e1, e2] at h1; rw [e3, e4] at h2
    dsimp only [g]; linarith
  have hsub : ∀ N k k', 1 ≤ k → k < k' → k' < N →
      g N k + g (N + 1) k' < g N k' + g (N + 1) k := by
    intro N k k' hk hkk' hk'N
    have hd := hdiff_mono f₂ hf₂ (N - k') (N - k) (by omega) (by omega)
    have e1 : f₂ (N - k' + 1) = f₂ (N + 1 - k') := congrArg f₂ (by omega)
    have e2 : f₂ (N - k + 1) = f₂ (N + 1 - k) := congrArg f₂ (by omega)
    rw [e1, e2] at hd; dsimp only [g]; linarith
  refine ⟨hconv, hsub, fun N k₁ k₂ hk₁ hk₁N hk₂ hk₂N hmin₁ hmin₂ ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt; push Not at hlt
    have hs := hsub N k₂ k₁ hk₂ hlt hk₁N
    linarith [hmin₁ k₂ hk₂ (hlt.trans hk₁N), hmin₂ k₁ hk₁ (hk₁N.trans (Nat.lt_succ_self N))]
  · by_contra hgt; push Not at hgt
    have hd := hdiff_mono f₁ hf₁ k₁ (k₂ - 1) hk₁ (by omega)
    have e1 : f₁ (k₂ - 1 + 1) = f₁ k₂ := congrArg f₁ (by omega)
    rw [e1] at hd
    have h1 := hmin₁ (k₁ + 1) (by omega) (by omega)
    have h2 := hmin₂ (k₂ - 1) (by omega) (by omega)
    have hdiff2 : f₂ (N + 1 - (k₂ - 1)) - f₂ (N + 1 - k₂) ≤ f₂ (N - k₁) - f₂ (N - (k₁ + 1)) := by
      rcases eq_or_lt_of_le (by omega : N + 1 - k₂ ≤ N - (k₁ + 1)) with heq | hlt
      · have ea : f₂ (N + 1 - (k₂ - 1)) = f₂ (N - k₁) := congrArg f₂ (by omega)
        have eb : f₂ (N + 1 - k₂) = f₂ (N - (k₁ + 1)) := congrArg f₂ heq
        linarith
      · have hm := hdiff_mono f₂ hf₂ (N + 1 - k₂) (N - (k₁ + 1)) (by omega) hlt
        have ea : f₂ (N + 1 - k₂ + 1) = f₂ (N + 1 - (k₂ - 1)) := congrArg f₂ (by omega)
        have eb : f₂ (N - (k₁ + 1) + 1) = f₂ (N - k₁) := congrArg f₂ (by omega)
        rw [ea, eb] at hm; exact hm.le
    dsimp only [g] at h1 h2; linarith

end Papers.arxiv_2207_14152
