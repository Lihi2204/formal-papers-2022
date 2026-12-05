module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilqar Ramazanli, "Performance of
   Distribution Regression with Doubling Measure under the seek of Closest Point",
   arXiv:2203.00155 (v1), https://arxiv.org/abs/2203.00155. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00155.DoublingMeasure
public import Papers.arxiv_2203_00155.Algorithm
public import Papers.arxiv_2203_00155.NearestNeighbor
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Non-Degenerate Distribution Witnesses and Proof-Display Repairs

This module constructs concrete non-degenerate probability spaces of doubling dimension $d$
parameterizing $d$-dimensional product Bernoulli distributions, and provides formal counterexamples
and repairs for two intermediate proof-display discrepancies in the proof of the expected
closest-point distance bound in Ilqar Ramazanli, *"Performance of Distribution Regression with
Doubling Measure under the seek of Closest Point"* (`arXiv:2203.00155v1`).

## Main declarations

- `Papers.arxiv_2203_00155.UnitCubeDist`,
  `Papers.arxiv_2203_00155.uniformUnitIntervalMeasure`,
  `Papers.arxiv_2203_00155.uniformCubeMeasure`,
  `Papers.arxiv_2203_00155.isProbabilityMeasure_uniformUnitIntervalMeasure`,
  `Papers.arxiv_2203_00155.isProbabilityMeasure_uniformCubeMeasure`: the $d$-dimensional unit cube
  $[0, 1]^d$ equipped with the uniform product Lebesgue probability measure.
- `Papers.arxiv_2203_00155.uniformUnitIntervalMeasure_closedBall`,
  `Papers.arxiv_2203_00155.uniformCubeMeasure_closedBall_one`,
  `Papers.arxiv_2203_00155.hasDoublingDimension_uniformCubeMeasure`,
  `Papers.arxiv_2203_00155.exists_dist_pos_uniformCubeMeasure`: exact closed-ball measure
  formula on $[0, 1]$, unit measure on radius-$1$ closed balls, exact doubling dimension $d$ for
  every $d \in \mathbb{N}$, and nontriviality witness for $d \ge 1$.
- `Papers.arxiv_2203_00155.productBernoulliLaw`,
  `Papers.arxiv_2203_00155.isProbabilityMeasure_productBernoulliLaw`,
  `Papers.arxiv_2203_00155.productBernoulliLaw_injective`: injective parameterization of
  $d$-dimensional product Bernoulli distributions on $\{0, 1\}^d$ by `UnitCubeDist d`.
- `Papers.arxiv_2203_00155.counterexample_dyadic_layer_cake_eq`,
  `Papers.arxiv_2203_00155.repaired_dyadic_layer_cake_le`: counterexample and repaired
  inequality for the dyadic layer-cake expectation identity.
- `Papers.arxiv_2203_00155.counterexample_shifted_dyadic_sum_lt_zero`,
  `Papers.arxiv_2203_00155.repaired_shifted_dyadic_sum_le`: counterexample to the
  index-shifted dyadic difference bound and telescoping identity for the unshifted shell series.
- `Papers.arxiv_2203_00155.intendedDomain_joint_witness_two`: joint non-vacuity instantiation of
  the dyadic shell series bound, expected nearest-neighbor distance rate, and finite-sample
  algorithm accuracy guarantee on the $2$-dimensional product-Bernoulli distribution space.

## Source correspondence

- `arXiv:2203.00155v1` (`main.tex`, Section `Main Results`):
  non-degenerate doubling probability spaces (`UnitCubeDist`, `uniformCubeMeasure`,
  `hasDoublingDimension_uniformCubeMeasure`, `productBernoulliLaw`), dyadic layer-cake
  counterexample and repair (`counterexample_dyadic_layer_cake_eq`,
  `repaired_dyadic_layer_cake_le`), and shifted dyadic difference counterexample and repair
  (`counterexample_shifted_dyadic_sum_lt_zero`, `repaired_shifted_dyadic_sum_le`).

## Formalization Notes

Two intermediate proof displays in `main.tex`
(Section `Main Results`) contain discrepancies that do not affect the final asymptotic bound:
1. The dyadic layer-cake display writes an equality
   $\mathbb{E}[t] = \sum_{i=0}^{\infty} 2^{-i} \mathbb{P}(2^{-(i+1)} < t \le 2^{-i})$ for a
   $[0, 1]$-valued random variable $t$, which fails whenever $t$ charges the interior of a dyadic
   shell (`counterexample_dyadic_layer_cake_eq`), whereas the upper bound $\le$ holds for all
   measurable $[0, 1]$-valued random variables (`repaired_dyadic_layer_cake_le`).
2. When substituting the dyadic shell bound into the expectation sum, the display shifts the
   exponent index down by $1$ to
   $\sum_{i=0}^{\infty} 2^{-i} ([1 - 2^{-id}]^m - [1 - 2^{-(i-1)d}]^m)$, producing a negative
   $i = 0$ term $-(1 - 2^d)^m$ and a strictly negative total sum for $d = 1, m = 2$
   (`counterexample_shifted_dyadic_sum_lt_zero`), whereas the unshifted shell difference series
   telescopes to $\sum_{i=0}^{\infty} 2^{-(i+1)} (1 - 2^{-(i+1)d})^m$
   (`repaired_shifted_dyadic_sum_le`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2203_00155

/-! ### Uniform unit cube and product Bernoulli distributions -/

/-- The `d`-dimensional unit cube `[0, 1]^d` equipped with the supremum metric, parameterizing
`d`-dimensional product Bernoulli distributions on `Fin d → Bool`. -/
abbrev UnitCubeDist (d : ℕ) : Type := Fin d → unitInterval

/-- The uniform Lebesgue probability measure on `unitInterval`. -/
def uniformUnitIntervalMeasure : Measure unitInterval :=
  Measure.comap ((↑) : unitInterval → ℝ) volume

/-- Unfolding lemma for `uniformUnitIntervalMeasure`. -/
lemma uniformUnitIntervalMeasure_def :
    uniformUnitIntervalMeasure = Measure.comap ((↑) : unitInterval → ℝ) volume := rfl

private lemma uniformUnitIntervalMeasure_eq_volume :
    uniformUnitIntervalMeasure = (volume : Measure unitInterval) := rfl

/-- `uniformUnitIntervalMeasure` is a probability measure on `unitInterval`. -/
instance isProbabilityMeasure_uniformUnitIntervalMeasure :
    IsProbabilityMeasure uniformUnitIntervalMeasure := by
  rw [uniformUnitIntervalMeasure_eq_volume]
  infer_instance

/-- The uniform product Lebesgue probability measure on `UnitCubeDist d`. -/
def uniformCubeMeasure (d : ℕ) : Measure (UnitCubeDist d) :=
  Measure.pi fun _ : Fin d ↦ uniformUnitIntervalMeasure

/-- Unfolding lemma for `uniformCubeMeasure`. -/
lemma uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d = Measure.pi fun _ : Fin d ↦ uniformUnitIntervalMeasure := rfl

/-- `uniformCubeMeasure d` is a probability measure on `UnitCubeDist d`. -/
instance isProbabilityMeasure_uniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) := by
  rw [uniformCubeMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Exact `uniformUnitIntervalMeasure` of any closed ball `Metric.closedBall c r` in
`unitInterval`. -/
theorem uniformUnitIntervalMeasure_closedBall (c : unitInterval) (r : ℝ) :
    uniformUnitIntervalMeasure (Metric.closedBall c r) =
      ENNReal.ofReal (min 1 ((c : ℝ) + r) - max 0 ((c : ℝ) - r)) := by
  rw [uniformUnitIntervalMeasure_eq_volume, unitInterval.volume_apply]
  have himg : ((↑) : unitInterval → ℝ) '' Metric.closedBall c r =
      Set.Icc (max 0 ((c : ℝ) - r)) (min 1 ((c : ℝ) + r)) := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq,
      Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [abs_le] at hy
      exact ⟨⟨y.2.1, by linarith⟩, ⟨y.2.2, by linarith⟩⟩
    · rintro ⟨⟨hx0, hxc1⟩, ⟨hx1, hxc2⟩⟩
      refine ⟨⟨x, hx0, hx1⟩, ?_, rfl⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  rw [himg, Real.volume_Icc]

/-- Every closed ball of radius `1` in `UnitCubeDist d` has `uniformCubeMeasure d` equal to
`1`. -/
theorem uniformCubeMeasure_closedBall_one {d : ℕ} (s : UnitCubeDist d) :
    uniformCubeMeasure d (Metric.closedBall s 1) = 1 := by
  rw [uniformCubeMeasure_def, closedBall_pi s zero_le_one, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [uniformUnitIntervalMeasure_closedBall]
  have hmin : min 1 ((s j : ℝ) + 1) = 1 := min_eq_left (by linarith [(s j).2.1])
  have hmax : max 0 ((s j : ℝ) - 1) = 0 := max_eq_left (by linarith [(s j).2.2])
  rw [hmin, hmax, sub_zero, ENNReal.ofReal_one]

private lemma uniformUnitIntervalMeasure_closedBall_doubling (c : unitInterval)
    {r ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    uniformUnitIntervalMeasure (Metric.closedBall c r) ≤
      ENNReal.ofReal (1 / ε) * uniformUnitIntervalMeasure (Metric.closedBall c (ε * r)) := by
  rw [uniformUnitIntervalMeasure_closedBall, uniformUnitIntervalMeasure_closedBall]
  set u : ℝ := min 1 ((c : ℝ) + r)
  set v : ℝ := max 0 ((c : ℝ) - r)
  set u' : ℝ := (1 - ε) * (c : ℝ) + ε * u
  set v' : ℝ := (1 - ε) * (c : ℝ) + ε * v
  have hc0 : 0 ≤ (c : ℝ) := c.2.1
  have hc1 : (c : ℝ) ≤ 1 := c.2.2
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ≤ (c : ℝ) + r := min_le_right _ _
  have hv0 : 0 ≤ v := le_max_left _ _
  have hv2 : (c : ℝ) - r ≤ v := le_max_right _ _
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hu'_min : u' ≤ min 1 ((c : ℝ) + ε * r) :=
    le_min (by nlinarith) (by nlinarith)
  have hv'_max : max 0 ((c : ℝ) - ε * r) ≤ v' :=
    max_le (by nlinarith) (by nlinarith)
  have hscaled : ε * (u - v) ≤ min 1 ((c : ℝ) + ε * r) - max 0 ((c : ℝ) - ε * r) := by
    have huv : ε * (u - v) = u' - v' := by ring
    linarith
  have hdiv : u - v ≤ (1 / ε) * (min 1 ((c : ℝ) + ε * r) - max 0 ((c : ℝ) - ε * r)) := by
    rw [one_div, le_inv_mul_iff₀ hε]
    exact hscaled
  calc ENNReal.ofReal (u - v)
    _ ≤ ENNReal.ofReal ((1 / ε) * (min 1 ((c : ℝ) + ε * r) - max 0 ((c : ℝ) - ε * r))) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal (1 / ε) *
          ENNReal.ofReal (min 1 ((c : ℝ) + ε * r) - max 0 ((c : ℝ) - ε * r)) :=
        ENNReal.ofReal_mul (one_div_nonneg.mpr hε.le)

/-- For every `d : ℕ`, `uniformCubeMeasure d` on `UnitCubeDist d` has doubling dimension
`(d : ℝ)`. -/
theorem hasDoublingDimension_uniformCubeMeasure (d : ℕ) :
    HasDoublingDimension (uniformCubeMeasure d) (d : ℝ) := by
  rw [hasDoublingDimension_iff]
  intro s r ε hr hε hε1
  rw [uniformCubeMeasure_def, closedBall_pi s hr.le, closedBall_pi s (mul_pos hε hr).le,
    Measure.pi_pi, Measure.pi_pi]
  have hprod : (∏ j : Fin d, uniformUnitIntervalMeasure (Metric.closedBall (s j) r)) ≤
      ∏ j : Fin d,
        (ENNReal.ofReal (1 / ε) * uniformUnitIntervalMeasure (Metric.closedBall (s j) (ε * r))) :=
    Finset.prod_le_prod fun j _ ↦
      uniformUnitIntervalMeasure_closedBall_doubling (s j) hε hε1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hpow : (ENNReal.ofReal (1 / ε)) ^ d = ENNReal.ofReal ((1 / ε) ^ (d : ℝ)) := by
    rw [← ENNReal.ofReal_pow (one_div_nonneg.mpr hε.le), Real.rpow_natCast]
  rwa [hpow] at hprod

/-- For `1 ≤ d`, `UnitCubeDist d` admits two points at strictly positive distance whose
positive-radius closed balls all have strictly positive `uniformCubeMeasure d`. -/
theorem exists_dist_pos_uniformCubeMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : UnitCubeDist d, 0 < dist x y ∧
      ∀ δ > 0, 0 < uniformCubeMeasure d (Metric.closedBall x δ) ∧
        0 < uniformCubeMeasure d (Metric.closedBall y δ) := by
  let x : UnitCubeDist d := fun _ ↦ 0
  let y : UnitCubeDist d := fun _ ↦ 1
  refine ⟨x, y, ?_, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · have hcoord : (0 : ℝ) < dist (x ⟨0, hd⟩) (y ⟨0, hd⟩) := by
      simp [x, y, Subtype.dist_eq, Real.dist_eq]
    exact hcoord.trans_le (dist_le_pi_dist x y ⟨0, hd⟩)
  · exact (hasDoublingDimension_uniformCubeMeasure d).measure_closedBall_pos
      uniformCubeMeasure_closedBall_one x hδ
  · exact (hasDoublingDimension_uniformCubeMeasure d).measure_closedBall_pos
      uniformCubeMeasure_closedBall_one y hδ

/-- Product Bernoulli probability measure on `Fin d → Bool` parameterized by
`p : UnitCubeDist d`. -/
def productBernoulliLaw (d : ℕ) (p : UnitCubeDist d) : Measure (Fin d → Bool) :=
  Measure.pi fun j ↦ ProbabilityTheory.bernoulliMeasure true false (p j)

/-- Unfolding lemma for `productBernoulliLaw`. -/
lemma productBernoulliLaw_def (d : ℕ) (p : UnitCubeDist d) :
    productBernoulliLaw d p =
      Measure.pi fun j ↦ ProbabilityTheory.bernoulliMeasure true false (p j) := rfl

/-- `productBernoulliLaw d p` is a probability measure on `Fin d → Bool`. -/
instance isProbabilityMeasure_productBernoulliLaw (d : ℕ) (p : UnitCubeDist d) :
    IsProbabilityMeasure (productBernoulliLaw d p) := by
  rw [productBernoulliLaw_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- The parameterization `p ↦ productBernoulliLaw d p` from `UnitCubeDist d` into probability
measures on `Fin d → Bool` is injective. -/
theorem productBernoulliLaw_injective (d : ℕ) :
    Function.Injective (productBernoulliLaw d) := by
  intro p q hpq
  ext j
  have hmeas : ∀ p' : UnitCubeDist d,
      productBernoulliLaw d p'
        (Set.univ.pi fun k : Fin d ↦ if k = j then ({true} : Set Bool) else Set.univ) =
        ((unitInterval.toNNReal (p' j) : ℝ≥0) : ℝ≥0∞) := fun p' ↦ by
    rw [productBernoulliLaw_def, Measure.pi_pi]
    have hterm : ∀ k : Fin d,
        ProbabilityTheory.bernoulliMeasure true false (p' k)
          (if k = j then ({true} : Set Bool) else Set.univ) =
          if k = j then ((unitInterval.toNNReal (p' j) : ℝ≥0) : ℝ≥0∞) else 1 := fun k ↦ by
      split_ifs with hkj
      · subst hkj
        exact ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem (p' k)
          (MeasurableSet.singleton true) (Set.mem_singleton true) (by decide)
      · exact measure_univ
    simp_rw [hterm]
    simp
  have heq := congrArg (fun μ : Measure (Fin d → Bool) ↦
    μ (Set.univ.pi fun k : Fin d ↦ if k = j then ({true} : Set Bool) else Set.univ)) hpq
  rw [hmeas p, hmeas q, ENNReal.coe_inj] at heq
  exact congrArg NNReal.toReal heq

/-! ### Formal counterexamples and repairs for intermediate proof displays -/

/-- Counterexample to the dyadic layer-cake equality on `(UnitCubeDist 1, uniformCubeMeasure 1)`:
for the constant `[0, 1]`-valued random variable `t := fun _ ↦ 3 / 4`, the expectation equals
`3 / 4` whereas the dyadic shell series sums to `1`. -/
theorem counterexample_dyadic_layer_cake_eq :
    let t : UnitCubeDist 1 → ℝ := fun _ ↦ 3 / 4
    ∫ x, t x ∂(uniformCubeMeasure 1) ≠
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        (uniformCubeMeasure 1).real {x | (1 / 2 : ℝ) ^ (i + 1) < t x ∧ t x ≤ (1 / 2 : ℝ) ^ i} := by
  intro t
  have hint : ∫ x, t x ∂(uniformCubeMeasure 1) = 3 / 4 := by
    simp [t]
  have hterm : ∀ i : ℕ, (1 / 2 : ℝ) ^ i *
      (uniformCubeMeasure 1).real {x | (1 / 2 : ℝ) ^ (i + 1) < t x ∧ t x ≤ (1 / 2 : ℝ) ^ i} =
      if i = 0 then 1 else 0 := fun i ↦ by
    rcases i with _ | i
    · have hset : {x : UnitCubeDist 1 | (1 / 2 : ℝ) ^ (0 + 1) < t x ∧
          t x ≤ (1 / 2 : ℝ) ^ 0} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, t]
        norm_num
      rw [hset]
      simp
    · have hle : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero i)
      have hset : {x : UnitCubeDist 1 | (1 / 2 : ℝ) ^ (i + 1 + 1) < t x ∧
          t x ≤ (1 / 2 : ℝ) ^ (i + 1)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le, t]
        intro _
        linarith
      rw [hset]
      simp
  simp_rw [hterm, tsum_ite_eq]
  rw [hint]
  norm_num

/-- Repaired dyadic layer-cake inequality: for any probability space `(Ξ, ℙ)` and measurable
random variable `t : Ξ → ℝ` taking values in `[0, 1]` almost surely, the expectation of `t`
is bounded above by the dyadic shell series. -/
theorem repaired_dyadic_layer_cake_le {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    [IsProbabilityMeasure ℙ] {t : Ξ → ℝ} (ht : Measurable t)
    (ht01 : ∀ᵐ ξ ∂ℙ, t ξ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ξ, t ξ ∂ℙ ≤
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        ℙ.real {ξ | (1 / 2 : ℝ) ^ (i + 1) < t ξ ∧ t ξ ≤ (1 / 2 : ℝ) ^ i} := by
  let A : ℕ → Set Ξ := fun i ↦ {ξ | (1 / 2 : ℝ) ^ (i + 1) < t ξ ∧ t ξ ≤ (1 / 2 : ℝ) ^ i}
  have hA : ∀ i : ℕ, MeasurableSet (A i) := fun i ↦
    (measurableSet_lt measurable_const ht).inter (measurableSet_le ht measurable_const)
  let g : ℕ → Ξ → ℝ≥0∞ := fun i ↦ (A i).indicator (fun _ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ i))
  have hg : ∀ i : ℕ, Measurable (g i) := fun i ↦ measurable_const.indicator (hA i)
  have hpt : ∀ᵐ ξ ∂ℙ, ENNReal.ofReal (t ξ) ≤ ∑' i : ℕ, g i ξ := by
    filter_upwards [ht01] with ξ hξ
    by_cases ht0 : t ξ = 0
    · rw [ht0, ENNReal.ofReal_zero]
      exact bot_le
    · have hpos : 0 < t ξ := lt_of_le_of_ne hξ.1 (Ne.symm ht0)
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < t ξ :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
          (gt_mem_nhds hpos)).exists
      classical
      let n : ℕ := Nat.find hex
      have hn_spec : (1 / 2 : ℝ) ^ n < t ξ := Nat.find_spec hex
      have hn_pos : 0 < n := by
        by_contra hn0
        rw [not_lt, Nat.le_zero] at hn0
        rw [hn0, pow_zero] at hn_spec
        linarith [hξ.2]
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hi_spec : (1 / 2 : ℝ) ^ (i + 1) < t ξ := by simpa [hi] using hn_spec
      have hi_le : t ξ ≤ (1 / 2 : ℝ) ^ i := by
        refine not_lt.mp (Nat.find_min hex ?_)
        omega
      have hmem : ξ ∈ A i := ⟨hi_spec, hi_le⟩
      calc ENNReal.ofReal (t ξ)
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ i) := ENNReal.ofReal_le_ofReal hi_le
        _ = g i ξ :=
            (Set.indicator_of_mem hmem (fun _ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ i))).symm
        _ ≤ ∑' j : ℕ, g j ξ := le_tsum (fun j ↦ g j ξ) i
  have hlin : ∫⁻ ξ, ENNReal.ofReal (t ξ) ∂ℙ ≤
      ∑' i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ i) * ℙ (A i) := by
    calc ∫⁻ ξ, ENNReal.ofReal (t ξ) ∂ℙ
      _ ≤ ∫⁻ ξ, ∑' i : ℕ, g i ξ ∂ℙ := lintegral_mono_ae hpt
      _ = ∑' i : ℕ, ∫⁻ ξ, g i ξ ∂ℙ := lintegral_tsum fun i ↦ (hg i).aemeasurable
      _ = ∑' i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ i) * ℙ (A i) := by
          refine tsum_congr fun i ↦ ?_
          rw [lintegral_indicator_const (hA i), mul_comm]
  let f : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i * ℙ.real (A i)
  have hf_nonneg : ∀ i : ℕ, 0 ≤ f i := fun i ↦
    mul_nonneg (by positivity) measureReal_nonneg
  have hf_le : ∀ i : ℕ, f i ≤ (1 / 2 : ℝ) ^ i := fun i ↦
    mul_le_of_le_one_right (by positivity) measureReal_le_one
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg hf_le
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hterm_eq : ∀ i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ i) * ℙ (A i) = ENNReal.ofReal (f i) :=
    fun i ↦ by
      dsimp only [f]
      rw [Measure.real_def, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top ℙ (A i))]
  simp_rw [hterm_eq] at hlin
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum] at hlin
  have hnonneg : 0 ≤ᵐ[ℙ] t := ht01.mono fun _ h ↦ h.1
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg ht.aestronglyMeasurable]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hf_nonneg)] at htoReal

/-- Counterexample to the index-shifted dyadic difference bound for `d = 1` and `m = 2`: the
shifted infinite series is strictly negative, whereas the expected minimum distance from
`s = 0` to `2` independent samples from `uniformCubeMeasure 1` is nonnegative, so the
claimed upper bound fails. -/
theorem counterexample_shifted_dyadic_sum_lt_zero :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ((1 - (1 / 2 : ℝ) ^ (i : ℤ)) ^ 2 - (1 - (1 / 2 : ℝ) ^ ((i : ℤ) - 1)) ^ 2)) < 0 ∧
    0 ≤ ∫ ω : Fin 2 → UnitCubeDist 1,
      (Finset.univ.inf' Finset.univ_nonempty
        fun j : Fin 2 ↦ dist (0 : UnitCubeDist 1) (ω j))
      ∂(Measure.pi fun _ : Fin 2 ↦ uniformCubeMeasure 1) ∧
    ¬ ((∫ ω : Fin 2 → UnitCubeDist 1,
        (Finset.univ.inf' Finset.univ_nonempty
          fun j : Fin 2 ↦ dist (0 : UnitCubeDist 1) (ω j))
        ∂(Measure.pi fun _ : Fin 2 ↦ uniformCubeMeasure 1)) ≤
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        ((1 - (1 / 2 : ℝ) ^ (i : ℤ)) ^ 2 -
          (1 - (1 / 2 : ℝ) ^ ((i : ℤ) - 1)) ^ 2)) := by
  let g : ℕ → ℝ := fun i ↦
    (1 / 2 : ℝ) ^ i *
      ((1 - (1 / 2 : ℝ) ^ (i : ℤ)) ^ 2 - (1 - (1 / 2 : ℝ) ^ ((i : ℤ) - 1)) ^ 2)
  have hg0 : g 0 = -1 := by
    simp only [g, pow_zero, one_mul, CharP.cast_eq_zero, zpow_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    norm_num
  have hg1 : g 1 = 1 / 8 := by
    simp only [g, pow_one, Nat.cast_one, zpow_one, sub_self, zpow_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    norm_num
  have hdiff_abs : ∀ k : ℕ,
      |(1 - (1 / 2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ 2 -
        (1 - (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1)) ^ 2| ≤ 1 := fun k ↦ by
    have h1_nonneg : 0 ≤ (1 / 2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) := by positivity
    have h1_le : (1 / 2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) ≤ 1 :=
      zpow_le_one₀ (by norm_num) (by norm_num) (by omega)
    have h2_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) := by positivity
    have h2_le : (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) ≤ 1 :=
      zpow_le_one₀ (by norm_num) (by norm_num) (by omega)
    have hs1_nonneg : 0 ≤ (1 - (1 / 2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ 2 := by positivity
    have hs1_le : (1 - (1 / 2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ 2 ≤ 1 := by nlinarith
    have hs2_nonneg : 0 ≤ (1 - (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1)) ^ 2 := by positivity
    have hs2_le : (1 - (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1)) ^ 2 ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm_le : ∀ i : ℕ, ‖g i‖ ≤ (1 / 2 : ℝ) ^ i := fun i ↦ by
    rcases i with _ | k
    · rw [hg0, Real.norm_eq_abs, abs_neg, abs_one, pow_zero]
    · dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hdiff_abs k)
  have hg_sum : Summable g :=
    Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) hnorm_le
  have hg_tail_sum : Summable (fun k : ℕ ↦ g (k + 2)) :=
    (summable_nat_add_iff 2).mpr hg_sum
  have hgeom2 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have htail_le : (∑' k : ℕ, g (k + 2)) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) := by
    refine hg_tail_sum.tsum_le_tsum (fun k ↦ ?_) hgeom2
    exact (le_abs_self (g (k + 2))).trans (by simpa [Real.norm_eq_abs] using hnorm_le (k + 2))
  have hgeom2_eq : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 := by
    have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) = fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k
      ring
    rw [hpow, tsum_mul_left,
      tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hsum_lt : (∑' i : ℕ, g i) < 0 := by
    have hsplit : (∑' i : ℕ, g i) = g 0 + (g 1 + ∑' k : ℕ, g (k + 2)) := by
      rw [hg_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hg_sum).tsum_eq_zero_add]
    rw [hsplit, hg0, hg1]
    linarith
  have hexp_nonneg : 0 ≤ ∫ ω : Fin 2 → UnitCubeDist 1,
      (Finset.univ.inf' Finset.univ_nonempty
        fun j : Fin 2 ↦ dist (0 : UnitCubeDist 1) (ω j))
      ∂(Measure.pi fun _ : Fin 2 ↦ uniformCubeMeasure 1) :=
    integral_nonneg fun ω ↦ Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ dist_nonneg
  exact ⟨hsum_lt, hexp_nonneg, by linarith⟩

/-- Repaired dyadic difference identity: for all `d ≥ 0` and `m ≥ 1`, the unshifted dyadic
difference series from the shell bound telescopes to the convergent series
`∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m`. -/
theorem repaired_shifted_dyadic_sum_le {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m -
        (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m)) =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
        (1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m := by
  let a : ℕ → ℝ := fun i ↦ (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m
  have ha0 : a 0 = 0 := by
    simp only [a, CharP.cast_eq_zero, zero_mul, Real.rpow_zero, sub_self]
    exact zero_pow (by omega)
  have ha_bounds : ∀ i : ℕ, 0 ≤ a i ∧ a i ≤ 1 := fun i ↦ by
    have hr_nonneg : 0 ≤ (1 / 2 : ℝ) ^ ((i : ℝ) * d) := by positivity
    have hr_le : (1 / 2 : ℝ) ^ ((i : ℝ) * d) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg i) hd)
    exact ⟨pow_nonneg (by linarith) m, pow_le_one₀ (by linarith) (by linarith)⟩
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * (a (i + 1) - a i)) =
        (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * a (i + 1)) +
          (1 / 2 : ℝ) ^ N * a N := fun N ↦ by
    induction N with
    | zero => simp [ha0]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        ring
  have hlhs_sum : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (a (i + 1) - a i) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun i ↦ ?_
    have h1 := ha_bounds (i + 1)
    have h2 := ha_bounds i
    have habs : |a (i + 1) - a i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) habs
  have hrhs_sum : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * a (i + 1) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (by positivity) (ha_bounds (i + 1)).1)
      (fun i ↦ ?_)
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    calc (1 / 2 : ℝ) ^ (i + 1) * a (i + 1)
      _ ≤ (1 / 2 : ℝ) ^ (i + 1) * 1 :=
          mul_le_mul_of_nonneg_left (ha_bounds (i + 1)).2 (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ i := by
          rw [mul_one, pow_succ]
          linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i]
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * (a (i + 1) - a i))
      atTop (𝓝 (∑' i : ℕ, (1 / 2 : ℝ) ^ i * (a (i + 1) - a i))) :=
    hlhs_sum.hasSum.tendsto_sum_nat
  have htend_rhs1 : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * a (i + 1))
      atTop (𝓝 (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * a (i + 1))) :=
    hrhs_sum.hasSum.tendsto_sum_nat
  have htend_rem : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * a N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (ha_bounds N).1]
    exact mul_le_of_le_one_right (by positivity) (ha_bounds N).2
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * (a (i + 1) - a i))
      atTop (𝓝 ((∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * a (i + 1)) + 0)) := by
    simp_rw [hpartial]
    exact htend_rhs1.add htend_rem
  rw [add_zero] at htend_rhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-! ### Joint Intended-Domain Instantiation -/

/-- Joint intended-domain non-vacuity witness on the $2$-dimensional product-Bernoulli space
`UnitCubeDist 2` equipped with `uniformCubeMeasure 2` and $2$-Lipschitz regression function
`f p = (p 0 : ℝ) + (p 1 : ℝ)`: all doubling, normalization, Lipschitz, expected nearest-neighbor
distance, and finite-sample algorithm accuracy hypotheses hold simultaneously. -/
theorem intendedDomain_joint_witness_two (s : UnitCubeDist 2) {m : ℕ} (hm : 0 < m) :
    let Ψ : Measure (UnitCubeDist 2) := uniformCubeMeasure 2
    let f : UnitCubeDist 2 → ℝ := fun p ↦ (p 0 : ℝ) + (p 1 : ℝ)
    HasDoublingDimension Ψ 2 ∧
    Ψ (Metric.closedBall s 1) = 1 ∧
    LipschitzWith 2 f ∧
    (∫ ω : Fin m → UnitCubeDist 2, minDist s ω ∂(Measure.pi fun _ ↦ Ψ) ≤
      (2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / (2 : ℝ)))) ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ((9 * 2 / (ε * δ)) * (2 / (Real.exp 1 - 2) + 1)) ^ (2 : ℝ) ≤ (m : ℝ) →
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Ψ).real
        {ω | ∀ (Phat : UnitCubeDist 2) (PhatSeq : ℕ → UnitCubeDist 2),
          dist s Phat ≤ ε / (9 * 2) →
          (∀ (j : ℕ) (hj : j < m), dist (PhatSeq j) (ω ⟨j, hj⟩) ≤ ε / (9 * 2)) →
          ∃ y, estimatedClosestPointBounded ε 2 Phat PhatSeq
            (fun j ↦ if hj : j < m then f (ω ⟨j, hj⟩) else 0) m = some y ∧
            |f s - y| ≤ ε}) := by
  intro Ψ f
  have hΨ : HasDoublingDimension Ψ 2 := by
    simpa [Ψ] using hasDoublingDimension_uniformCubeMeasure 2
  have hs1 : Ψ (Metric.closedBall s 1) = 1 := uniformCubeMeasure_closedBall_one s
  have hf : LipschitzWith 2 f := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Real.dist_eq]
    have h0 : |(p 0 : ℝ) - (q 0 : ℝ)| ≤ dist p q := by
      simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist p q 0
    have h1 : |(p 1 : ℝ) - (q 1 : ℝ)| ≤ dist p q := by
      simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist p q 1
    have habs : |(p 0 : ℝ) + (p 1 : ℝ) - ((q 0 : ℝ) + (q 1 : ℝ))| ≤
        |(p 0 : ℝ) - (q 0 : ℝ)| + |(p 1 : ℝ) - (q 1 : ℝ)| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le ((p 0 : ℝ) - (q 0 : ℝ)) ((p 1 : ℝ) - (q 1 : ℝ))
    have htwo : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
    rw [htwo]
    linarith
  refine ⟨hΨ, hs1, hf, expected_minDist_le hΨ (by norm_num) hs1 hm, ?_⟩
  intro ε δ hε hδ hm_bound
  exact prob_estimatedClosestPointBounded_succeeds_ge hΨ (by norm_num) hs1 hε (by norm_num) hδ 2
    (by norm_num) hf hm hm_bound

end Papers.arxiv_2203_00155

