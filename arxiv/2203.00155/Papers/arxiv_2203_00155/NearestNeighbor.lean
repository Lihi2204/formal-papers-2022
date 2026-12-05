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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expected Nearest-Neighbor Distance Under Doubling Measures

Formalization under standard Lean axioms of the nearest-neighbor distance concentration,
expected closest-point distance bounds, and finite-sample probability guarantees for the
adaptive closest-point distribution regression algorithm from Ilqar Ramazanli,
*"Performance of Distribution Regression with Doubling Measure under the seek of Closest Point"*
(`arXiv:2203.00155v1`).

## Main declarations

- `Papers.arxiv_2203_00155.minDist`, `Papers.arxiv_2203_00155.minDist_def`,
  `Papers.arxiv_2203_00155.minDist_eq_inf'`, `Papers.arxiv_2203_00155.minDist_nonneg`,
  `Papers.arxiv_2203_00155.minDist_le`, `Papers.arxiv_2203_00155.minDist_gt_iff`,
  `Papers.arxiv_2203_00155.measurable_minDist`, `Papers.arxiv_2203_00155.minDistFinset`,
  `Papers.arxiv_2203_00155.minDistFinset_def`,
  `Papers.arxiv_2203_00155.minDistFinset_eq_inf'`,
  `Papers.arxiv_2203_00155.minDistFinset_nonneg`,
  `Papers.arxiv_2203_00155.minDistFinset_le`,
  `Papers.arxiv_2203_00155.minDist_eq_minDistFinset_image`: nearest-neighbor distance from a
  query point to a finite sample tuple or finite subset.
- `Papers.arxiv_2203_00155.measure_minDist_gt_inv_two_pow_le`,
  `Papers.arxiv_2203_00155.measureReal_minDist_gt_inv_two_pow_le`,
  `Papers.arxiv_2203_00155.measureReal_minDist_comp_gt_inv_two_pow_le`: dyadic tail
  probability bounds $(1 - 2^{-id})^m$ for $m$ i.i.d. draws from a doubling measure.
- `Papers.arxiv_2203_00155.summable_dyadic_prob_minDist`,
  `Papers.arxiv_2203_00155.summable_dyadic_diff`,
  `Papers.arxiv_2203_00155.sum_dyadic_prob_minDist_le`,
  `Papers.arxiv_2203_00155.sum_dyadic_prob_minDist_comp_le`: dyadic shell series summability
  and domination by the doubling-dimension difference series.
- `Papers.arxiv_2203_00155.integrable_minDist`,
  `Papers.arxiv_2203_00155.integral_minDist_le_sum_dyadic`,
  `Papers.arxiv_2203_00155.tsum_dyadic_diff_eq`: integrability of `minDist`, dyadic shell
  expectation bound, and summation-by-parts identity.
- `Papers.arxiv_2203_00155.expected_minDist_le_sharp`,
  `Papers.arxiv_2203_00155.expected_minDist_le`,
  `Papers.arxiv_2203_00155.expected_minDist_comp_le`,
  `Papers.arxiv_2203_00155.expected_minDist_le_of_support_nontrivial`,
  `Papers.arxiv_2203_00155.expected_minDist_isBigO`: non-asymptotic and $\mathcal{O}(m^{-1/d})$
  asymptotic upper bounds on expected nearest-neighbor distance.
- `Papers.arxiv_2203_00155.prob_minDist_gt_le`,
  `Papers.arxiv_2203_00155.prob_estimatedClosestPointBounded_succeeds_ge`: Markov tail bound and
  high-probability $\varepsilon$-accuracy guarantee for `estimatedClosestPointBounded`.

## Source correspondence

From `main.tex` (`arXiv:2203.00155v1`, Section 4 `Main Results`):

- Dyadic tail probability bounds for $m$ independent draws (`measure_minDist_gt_inv_two_pow_le`,
  `measureReal_minDist_gt_inv_two_pow_le`, `measureReal_minDist_comp_gt_inv_two_pow_le`).
- Dyadic shell series inequality (`sum_dyadic_prob_minDist_le`,
  `sum_dyadic_prob_minDist_comp_le`).
- Expected closest-point distance bounds (`expected_minDist_le_sharp`, `expected_minDist_le`,
  `expected_minDist_comp_le`, `expected_minDist_le_of_support_nontrivial`,
  `expected_minDist_isBigO`).
- Finite-sample probability guarantee for the closest-point regression algorithm
  (`prob_minDist_gt_le`, `prob_estimatedClosestPointBounded_succeeds_ge`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00155

/-! ### Minimum distance to a finite sample -/

/-- Minimum distance from a query point `s : Ω` to a finite sample `ω : Fin m → Ω`, defaulting to
`0` when `m = 0`. -/
def minDist {Ω : Type*} [PseudoMetricSpace Ω] {m : ℕ} (s : Ω) (ω : Fin m → Ω) : ℝ :=
  if h : 0 < m then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ dist s (ω j)) else 0

/-- Unfolding lemma for `minDist`. -/
lemma minDist_def {Ω : Type*} [PseudoMetricSpace Ω] {m : ℕ} (s : Ω) (ω : Fin m → Ω) :
    minDist s ω =
      if h : 0 < m then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ dist s (ω j))
      else 0 :=
  rfl

/-- When `0 < m`, `minDist s ω` equals `Finset.univ.inf'` of `dist s (ω j)`. -/
@[simp, grind =]
lemma minDist_eq_inf' {Ω : Type*} [PseudoMetricSpace Ω] {m : ℕ} (hm : 0 < m)
    (s : Ω) (ω : Fin m → Ω) :
    minDist s ω = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ dist s (ω j)) := by
  rw [minDist_def]
  split_ifs
  rfl

/-- `minDist s ω` is always nonnegative. -/
lemma minDist_nonneg {Ω : Type*} [PseudoMetricSpace Ω] {m : ℕ} (s : Ω) (ω : Fin m → Ω) :
    0 ≤ minDist s ω := by
  rw [minDist_def]
  split_ifs with hm
  · exact Finset.le_inf' _ _ fun j _ ↦ dist_nonneg
  · exact le_rfl

/-- `minDist s ω` is at most the distance `dist s (ω j)` to any sample point `ω j`. -/
lemma minDist_le {Ω : Type*} [PseudoMetricSpace Ω] {m : ℕ} (s : Ω) (ω : Fin m → Ω) (j : Fin m) :
    minDist s ω ≤ dist s (ω j) := by
  rw [minDist_eq_inf' (Fin.pos j)]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- For `0 < m`, `r < minDist s ω` holds if and only if `r < dist s (ω j)` for all `j : Fin m`. -/
lemma minDist_gt_iff {Ω : Type*} [PseudoMetricSpace Ω] {m : ℕ} (hm : 0 < m)
    (s : Ω) (ω : Fin m → Ω) (r : ℝ) :
    r < minDist s ω ↔ ∀ j : Fin m, r < dist s (ω j) := by
  rw [minDist_eq_inf' hm]
  exact ⟨fun h j ↦ lt_of_lt_of_le h (Finset.inf'_le _ (Finset.mem_univ j)),
    fun h ↦ (Finset.lt_inf'_iff (H := ⟨⟨0, hm⟩, Finset.mem_univ _⟩)).mpr fun j _ ↦ h j⟩

/-- For any point `s : Ω` in a pseudometric space with measurable open sets, `minDist s` is
measurable on `Fin m → Ω` with the product σ-algebra. -/
@[fun_prop]
lemma measurable_minDist {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {m : ℕ} (s : Ω) :
    Measurable (minDist s (m := m)) := by
  refine measurable_of_Ioi fun r ↦ ?_
  change MeasurableSet {ω : Fin m → Ω | r < minDist s ω}
  by_cases hm : 0 < m
  · have hset : {ω : Fin m → Ω | r < minDist s ω} =
        ⋂ j : Fin m, (fun ω : Fin m → Ω ↦ ω j) ⁻¹' {x : Ω | r < dist s x} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact minDist_gt_iff hm s ω r
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hopen : IsOpen {x : Ω | r < dist s x} :=
      isOpen_lt continuous_const (continuous_const.dist continuous_id)
    exact hopen.measurableSet.preimage (measurable_pi_apply j)
  · have hset : {ω : Fin m → Ω | r < minDist s ω} = if r < 0 then Set.univ else ∅ := by
      ext ω
      simp only [minDist_def, dite_eq_right_iff.mpr fun h ↦ absurd h hm]
      split_ifs with hr <;> simp [hr]
    rw [hset]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty

/-- Minimum distance from a query point `s : Ω` to a finite set `S : Finset Ω`, defaulting to `0`
when `S` is empty. -/
def minDistFinset {Ω : Type*} [PseudoMetricSpace Ω] (s : Ω) (S : Finset Ω) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun x ↦ dist s x) else 0

/-- Unfolding lemma for `minDistFinset`. -/
lemma minDistFinset_def {Ω : Type*} [PseudoMetricSpace Ω] (s : Ω) (S : Finset Ω) :
    minDistFinset s S = if h : S.Nonempty then S.inf' h (fun x ↦ dist s x) else 0 :=
  rfl

/-- For a nonempty finite set `S`, `minDistFinset s S` equals `S.inf' hS (fun x ↦ dist s x)`. -/
@[simp, grind =]
lemma minDistFinset_eq_inf' {Ω : Type*} [PseudoMetricSpace Ω] {s : Ω} {S : Finset Ω}
    (hS : S.Nonempty) :
    minDistFinset s S = S.inf' hS (fun x ↦ dist s x) := by
  rw [minDistFinset_def]
  split_ifs
  rfl

/-- `minDistFinset s S` is always nonnegative. -/
lemma minDistFinset_nonneg {Ω : Type*} [PseudoMetricSpace Ω] (s : Ω) (S : Finset Ω) :
    0 ≤ minDistFinset s S := by
  rw [minDistFinset_def]
  split_ifs with hS
  · exact Finset.le_inf' _ _ fun x _ ↦ dist_nonneg
  · exact le_rfl

/-- `minDistFinset s S` is at most `dist s x` for every `x ∈ S`. -/
lemma minDistFinset_le {Ω : Type*} [PseudoMetricSpace Ω] {s x : Ω} {S : Finset Ω}
    (hx : x ∈ S) :
    minDistFinset s S ≤ dist s x := by
  rw [minDistFinset_eq_inf' ⟨x, hx⟩]
  exact Finset.inf'_le _ hx

/-- For `0 < m`, `minDist s ω` coincides with `minDistFinset s (Finset.univ.image ω)`. -/
theorem minDist_eq_minDistFinset_image {Ω : Type*} [PseudoMetricSpace Ω] [DecidableEq Ω]
    {m : ℕ} (hm : 0 < m) (s : Ω) (ω : Fin m → Ω) :
    minDist s ω = minDistFinset s (Finset.univ.image ω) := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [minDist_eq_inf' hm, minDistFinset_eq_inf' (huniv.image ω), Finset.inf'_image]
  rfl

/-! ### Tail probability bounds for independent draws -/

private lemma map_eq_pi {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} {Ψ : Measure Ω} {m : ℕ} {X : Fin m → Ξ → Ω}
    (hIndep : ProbabilityTheory.iIndepFun X ℙ) (hMeas : ∀ j, AEMeasurable (X j) ℙ)
    (hDist : ∀ j, ℙ.map (X j) = Ψ) :
    ℙ.map (fun ξ j ↦ X j ξ) = Measure.pi (fun _ : Fin m ↦ Ψ) := by
  rw [hIndep.map_fun_eq_pi_map hMeas]
  congr 1
  funext j
  exact hDist j

private lemma measureReal_comp_preimage_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} {Ψ : Measure Ω} {m : ℕ} {X : Fin m → Ξ → Ω}
    (hIndep : ProbabilityTheory.iIndepFun X ℙ) (hMeas : ∀ j, AEMeasurable (X j) ℙ)
    (hDist : ∀ j, ℙ.map (X j) = Ψ) {S : Set (Fin m → Ω)} (hS : MeasurableSet S) :
    ℙ.real ((fun ξ j ↦ X j ξ) ⁻¹' S) = (Measure.pi fun _ : Fin m ↦ Ψ).real S := by
  have hX_meas : AEMeasurable (fun ξ j ↦ X j ξ) ℙ := AEMeasurable.of_eval fun j ↦ hMeas j
  rw [Measure.real, Measure.real, ← Measure.map_apply_of_aemeasurable hX_meas hS,
    map_eq_pi hIndep hMeas hDist]

/-- Dyadic tail bound in `ℝ≥0∞`: for `m > 0` i.i.d. draws from a doubling probability measure `Ψ`
with `Ψ (Metric.closedBall s 1) = 1`, the probability that `minDist s ω > (1 / 2) ^ i` is at most
`ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (i * d)) ^ m)`. -/
theorem measure_minDist_gt_inv_two_pow_le {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (hΨ : HasDoublingDimension Ψ d) {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1)
    {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Ψ) {ω | (1 / 2 : ℝ) ^ i < minDist s ω} ≤
      ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) := by
  have hd : 0 ≤ d := hΨ.nonneg_of_measure_closedBall_one ⟨s, hs⟩
  let B : Set Ω := Metric.closedBall s ((1 / 2 : ℝ) ^ i)
  have hset : {ω : Fin m → Ω | (1 / 2 : ℝ) ^ i < minDist s ω} =
      Set.pi Set.univ fun _ : Fin m ↦ Bᶜ := by
    ext ω
    simp [B, minDist_gt_iff hm, dist_comm]
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hball : ENNReal.ofReal ((1 / 2 : ℝ) ^ ((i : ℝ) * d)) ≤ Ψ B :=
    hΨ.measure_closedBall_inv_two_pow_ge hd hs i
  have hp_nonneg : 0 ≤ (1 / 2 : ℝ) ^ ((i : ℝ) * d) := by positivity
  have hp_le : (1 / 2 : ℝ) ^ ((i : ℝ) * d) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg i) hd)
  have hcompl_le : Ψ Bᶜ ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) := by
    rw [measure_compl hB_meas (measure_ne_top Ψ B), measure_univ, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub 1 hp_nonneg]
    exact tsub_le_tsub_left hball _
  calc (Ψ Bᶜ) ^ m
    _ ≤ (ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d))) ^ m := pow_le_pow_left' hcompl_le m
    _ = ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) :=
        (ENNReal.ofReal_pow (sub_nonneg.mpr hp_le) m).symm

/-- Real-valued dyadic tail bound for `Measure.pi`: the probability that
`minDist s ω > (1 / 2) ^ i` is at most `(1 - (1 / 2 : ℝ) ^ (i * d)) ^ m`. -/
theorem measureReal_minDist_gt_inv_two_pow_le {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {d : ℝ} (hΨ : HasDoublingDimension Ψ d) {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1)
    {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Ψ).real {ω | (1 / 2 : ℝ) ^ i < minDist s ω} ≤
      (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m := by
  have hd : 0 ≤ d := hΨ.nonneg_of_measure_closedBall_one ⟨s, hs⟩
  have hp_le : (1 / 2 : ℝ) ^ ((i : ℝ) * d) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg i) hd)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (measure_minDist_gt_inv_two_pow_le hΨ hs hm i)
  rwa [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp_le) m)] at h

/-- Real-valued dyadic tail bound for an arbitrary family of `m > 0` mutually independent random
variables `X : Fin m → Ξ → Ω` with common law `Ψ`. -/
theorem measureReal_minDist_comp_gt_inv_two_pow_le {Ω Ξ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [MeasurableSpace Ξ]
    {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {ℙ : Measure Ξ}
    {d : ℝ} (hΨ : HasDoublingDimension Ψ d) {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1)
    {m : ℕ} (hm : 0 < m) {X : Fin m → Ξ → Ω} (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hMeas : ∀ j, AEMeasurable (X j) ℙ) (hDist : ∀ j, ℙ.map (X j) = Ψ) (i : ℕ) :
    ℙ.real {ξ | (1 / 2 : ℝ) ^ i < minDist s (fun j ↦ X j ξ)} ≤
      (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m := by
  have hS : MeasurableSet {ω : Fin m → Ω | (1 / 2 : ℝ) ^ i < minDist s ω} :=
    measurableSet_lt measurable_const (measurable_minDist s)
  change ℙ.real ((fun ξ j ↦ X j ξ) ⁻¹' {ω : Fin m → Ω | (1 / 2 : ℝ) ^ i < minDist s ω}) ≤ _
  rw [measureReal_comp_preimage_eq hIndep hMeas hDist hS]
  exact measureReal_minDist_gt_inv_two_pow_le hΨ hs hm i

/-! ### Dyadic shell series and summation by parts -/

private lemma summable_dyadic_sub {f : ℕ → ℝ} (hf_bdd : ∃ C : ℝ, ∀ n, |f n| ≤ C) :
    Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (f (i + 1) - f i) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hgeom : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (2 * C) :=
    summable_geometric_two.mul_right (2 * C)
  refine Summable.of_norm_bounded hgeom fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |f (i + 1) - f i|
    _ ≤ |f (i + 1)| + |f i| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC (i + 1)) (hC i)
    _ = 2 * C := by ring

private lemma tsum_dyadic_sub_eq {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf_bdd : ∃ C : ℝ, ∀ n, |f n| ≤ C) :
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (f (i + 1) - f i) =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * f (i + 1) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hL : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (f (i + 1) - f i) :=
    summable_dyadic_sub ⟨C, hC⟩
  have hR : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * f (i + 1) := by
    have hgeom : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * ((1 / 2 : ℝ) * C) :=
      summable_geometric_two.mul_right ((1 / 2 : ℝ) * C)
    refine Summable.of_norm_bounded hgeom fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), pow_succ']
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i * |f (i + 1)|
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i * C :=
          mul_le_mul_of_nonneg_left (hC (i + 1)) (by positivity)
      _ = (1 / 2 : ℝ) ^ i * ((1 / 2 : ℝ) * C) := by ring
  have hpart : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * (f (i + 1) - f i) =
        (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * f (i + 1)) +
          (1 / 2 : ℝ) ^ N * f N := by
    intro N
    induction N with
    | zero => simp [hf0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have hrem : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * f N) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (f := fun N : ℕ ↦ ‖(1 / 2 : ℝ) ^ N * f N‖)
      (g := fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * C) (fun N ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC N) (by positivity)
    · simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const C
  have htendR : Tendsto (fun N : ℕ ↦
      (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * f (i + 1)) + (1 / 2 : ℝ) ^ N * f N)
      atTop (𝓝 ((∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * f (i + 1)) + 0)) :=
    hR.tendsto_sum_tsum_nat.add hrem
  simp only [← hpart, add_zero] at htendR
  exact tendsto_nhds_unique hL.tendsto_sum_tsum_nat htendR

private lemma measureReal_dyadic_shell_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (i : ℕ) :
    μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < f ω ∧ f ω ≤ (1 / 2 : ℝ) ^ i} =
      μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < f ω} -
        μ.real {ω | (1 / 2 : ℝ) ^ i < f ω} := by
  let S₁ : Set α := {ω | (1 / 2 : ℝ) ^ (i + 1) < f ω}
  let S₂ : Set α := {ω | (1 / 2 : ℝ) ^ i < f ω}
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_const hf
  have hsub : S₂ ⊆ S₁ := fun ω hω ↦
    (pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (Nat.lt_succ_self i)).trans hω
  have hsdiff : S₁ \ S₂ =
      {ω | (1 / 2 : ℝ) ^ (i + 1) < f ω ∧ f ω ≤ (1 / 2 : ℝ) ^ i} := by
    ext ω
    simp [S₁, S₂]
  rw [← hsdiff, measureReal_sdiff hsub hS₂]

private lemma summable_dyadic_shell {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    Summable fun i : ℕ ↦
      (1 / 2 : ℝ) ^ i * μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < f ω ∧ f ω ≤ (1 / 2 : ℝ) ^ i} := by
  have hsum : Summable fun i : ℕ ↦
      (1 / 2 : ℝ) ^ i *
        (μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < f ω} -
         μ.real {ω | (1 / 2 : ℝ) ^ i < f ω}) :=
    summable_dyadic_sub (f := fun i ↦ μ.real {ω | (1 / 2 : ℝ) ^ i < f ω})
      ⟨1, fun n ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
  exact hsum.congr fun i ↦ by rw [measureReal_dyadic_shell_eq μ hf i]

private lemma abs_dyadic_pow_sub_le_one {d : ℝ} (hd : 0 ≤ d) (m n : ℕ) :
    |(1 - (1 / 2 : ℝ) ^ ((n : ℝ) * d)) ^ m| ≤ 1 := by
  have hp_nonneg : 0 ≤ (1 / 2 : ℝ) ^ ((n : ℝ) * d) := by positivity
  have hp_le : (1 / 2 : ℝ) ^ ((n : ℝ) * d) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hd)
  have hsub_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ ((n : ℝ) * d) := sub_nonneg.mpr hp_le
  have hsub_le : 1 - (1 / 2 : ℝ) ^ ((n : ℝ) * d) ≤ 1 := sub_le_self 1 hp_nonneg
  rw [abs_of_nonneg (pow_nonneg hsub_nonneg m)]
  exact pow_le_one₀ hsub_nonneg hsub_le

/-- Unconditional summability of the dyadic shell probability series for `minDist`. -/
theorem summable_dyadic_prob_minDist {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (Ψ : Measure Ω) [IsProbabilityMeasure Ψ] (s : Ω) (m : ℕ) :
    Summable fun i : ℕ ↦
      (1 / 2 : ℝ) ^ i *
        (Measure.pi fun _ : Fin m ↦ Ψ).real
          {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} :=
  summable_dyadic_shell (measurable_minDist s)

/-- Unconditional summability of the dyadic shell difference series for any exponent `d ≥ 0`. -/
theorem summable_dyadic_diff {d : ℝ} (hd : 0 ≤ d) (m : ℕ) :
    Summable fun i : ℕ ↦
      (1 / 2 : ℝ) ^ i *
        ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m -
         (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) :=
  summable_dyadic_sub (f := fun n : ℕ ↦ (1 - (1 / 2 : ℝ) ^ ((n : ℝ) * d)) ^ m)
    ⟨1, fun n ↦ abs_dyadic_pow_sub_le_one hd m n⟩

/-- Dyadic shell series bound: the dyadic shell series of `minDist` is bounded above by the
corresponding doubling-dimension difference series. -/
theorem sum_dyadic_prob_minDist_le {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (hΨ : HasDoublingDimension Ψ d) {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1) (m : ℕ) :
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      (Measure.pi fun _ : Fin m ↦ Ψ).real
        {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} ≤
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m -
       (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) := by
  let μ : Measure (Fin m → Ω) := Measure.pi fun _ ↦ Ψ
  change (∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i}) ≤ _
  by_cases hm : 0 < m
  · have hd : 0 ≤ d := hΨ.nonneg_of_measure_closedBall_one ⟨s, hs⟩
    let p : ℕ → ℝ := fun i ↦ μ.real {ω | (1 / 2 : ℝ) ^ i < minDist s ω}
    let q : ℕ → ℝ := fun i ↦ (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m
    have hq0 : q 0 = 0 := by simp [q, hm.ne']
    have hp0 : p 0 = 0 := by
      have hp_nonneg : 0 ≤ p 0 := measureReal_nonneg
      have hp_le : p 0 ≤ q 0 := measureReal_minDist_gt_inv_two_pow_le hΨ hs hm 0
      linarith
    have hp_bdd : ∃ C : ℝ, ∀ n, |p n| ≤ C :=
      ⟨1, fun n ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
    have hq_bdd : ∃ C : ℝ, ∀ n, |q n| ≤ C :=
      ⟨1, fun n ↦ abs_dyadic_pow_sub_le_one hd m n⟩
    have hL_congr : ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} =
        ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (p (i + 1) - p i) :=
      tsum_congr fun i ↦ by rw [measureReal_dyadic_shell_eq μ (measurable_minDist s) i]
    rw [hL_congr]
    change (∑' i : ℕ, (1 / 2 : ℝ) ^ i * (p (i + 1) - p i)) ≤
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (q (i + 1) - q i)
    rw [tsum_dyadic_sub_eq hp0 hp_bdd, tsum_dyadic_sub_eq hq0 hq_bdd]
    have hsumP : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * p (i + 1) := by
      refine Summable.of_norm_bounded (summable_geometric_two.mul_right (1 / 2 : ℝ)) fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) ^ (i + 1) * |p (i + 1)|
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) * 1 :=
            mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) (by positivity)
        _ = (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) := by ring
    have hsumQ : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * q (i + 1) := by
      refine Summable.of_norm_bounded (summable_geometric_two.mul_right (1 / 2 : ℝ)) fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) ^ (i + 1) * |q (i + 1)|
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) * 1 :=
            mul_le_mul_of_nonneg_left (abs_dyadic_pow_sub_le_one hd m (i + 1)) (by positivity)
        _ = (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) := by ring
    refine Summable.tsum_le_tsum (fun i ↦ ?_) hsumP hsumQ
    exact mul_le_mul_of_nonneg_left (measureReal_minDist_gt_inv_two_pow_le hΨ hs hm (i + 1))
      (by positivity)
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have hL_zero : ∀ i : ℕ,
        (1 / 2 : ℝ) ^ i *
          μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} = 0 := by
      intro i
      have hempty :
          {ω : Fin 0 → Ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧
            minDist s ω ≤ (1 / 2 : ℝ) ^ i} = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hlt, _⟩
        have hmd : minDist s ω = 0 := by simp [minDist_def]
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) by positivity]
      rw [hempty, measureReal_empty, mul_zero]
    have hR_zero : ∀ i : ℕ,
        (1 / 2 : ℝ) ^ i *
          ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ 0 -
           (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ 0) = 0 := fun i ↦ by
      simp
    simp_rw [hL_zero, hR_zero, tsum_zero, le_rfl]

/-- Dyadic shell series bound for an arbitrary family of `m` mutually independent random
variables `X : Fin m → Ξ → Ω` with common law `Ψ`. -/
theorem sum_dyadic_prob_minDist_comp_le {Ω Ξ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [MeasurableSpace Ξ] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {ℙ : Measure Ξ} {d : ℝ} (hΨ : HasDoublingDimension Ψ d)
    {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1) (m : ℕ) {X : Fin m → Ξ → Ω}
    (hIndep : ProbabilityTheory.iIndepFun X ℙ) (hMeas : ∀ j, AEMeasurable (X j) ℙ)
    (hDist : ∀ j, ℙ.map (X j) = Ψ) :
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ℙ.real {ξ | (1 / 2 : ℝ) ^ (i + 1) < minDist s (fun j ↦ X j ξ) ∧
        minDist s (fun j ↦ X j ξ) ≤ (1 / 2 : ℝ) ^ i} ≤
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m -
       (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) := by
  have hmeas_shell : ∀ i : ℕ, MeasurableSet
      {ω : Fin m → Ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} :=
    fun i ↦ (measurableSet_lt measurable_const (measurable_minDist s)).inter
      (measurableSet_le (measurable_minDist s) measurable_const)
  have hcongr : ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ℙ.real {ξ | (1 / 2 : ℝ) ^ (i + 1) < minDist s (fun j ↦ X j ξ) ∧
        minDist s (fun j ↦ X j ξ) ≤ (1 / 2 : ℝ) ^ i} =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        (Measure.pi fun _ : Fin m ↦ Ψ).real
          {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} := by
    refine tsum_congr fun i ↦ ?_
    have hpre : {ξ | (1 / 2 : ℝ) ^ (i + 1) < minDist s (fun j ↦ X j ξ) ∧
        minDist s (fun j ↦ X j ξ) ≤ (1 / 2 : ℝ) ^ i} =
        (fun ξ j ↦ X j ξ) ⁻¹'
          {ω : Fin m → Ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} :=
      rfl
    rw [hpre, measureReal_comp_preimage_eq hIndep hMeas hDist (hmeas_shell i)]
  rw [hcongr]
  exact sum_dyadic_prob_minDist_le hΨ hs m

/-! ### Dyadic expectation inequality and summation-by-parts identity -/

private lemma ae_minDist_le_one {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1) (m : ℕ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin m ↦ Ψ), minDist s ω ≤ 1 := by
  by_cases hm : 0 < m
  · let j₀ : Fin m := ⟨0, hm⟩
    have hmeas : MeasurableSet (Metric.closedBall s 1)ᶜ :=
      Metric.isClosed_closedBall.measurableSet.compl
    have hnull : (Measure.pi fun _ : Fin m ↦ Ψ)
        ((fun ω : Fin m → Ω ↦ ω j₀) ⁻¹' (Metric.closedBall s 1)ᶜ) = 0 := by
      rw [(measurePreserving_eval (fun _ : Fin m ↦ Ψ) j₀).measure_preimage hmeas.nullMeasurableSet,
        measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top Ψ _),
        hs, measure_univ, tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hω ⊢
    rw [dist_comm]
    exact hω.trans_le (minDist_le s ω j₀)
  · refine ae_of_all _ fun ω ↦ ?_
    simp [minDist_def, dite_eq_right_iff.mpr fun h ↦ absurd h hm]

/-- Integrability of `minDist s` under the product measure `Measure.pi fun _ : Fin m ↦ Ψ` when
`Ψ (Metric.closedBall s 1) = 1`. -/
theorem integrable_minDist {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1) (m : ℕ) :
    Integrable (minDist s (m := m)) (Measure.pi fun _ : Fin m ↦ Ψ) := by
  refine Integrable.of_bound (measurable_minDist s).aestronglyMeasurable 1 ?_
  filter_upwards [ae_minDist_le_one hs m] with ω hω
  rw [Real.norm_of_nonneg (minDist_nonneg s ω)]
  exact hω

private lemma exists_dyadic_shell_of_pos_of_le_one {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    ∃ i : ℕ, (1 / 2 : ℝ) ^ (i + 1) < t ∧ t ≤ (1 / 2 : ℝ) ^ i := by
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < t :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds ht_pos)).exists
  classical
  set n₀ := Nat.find hex
  have hn₀_lt : (1 / 2 : ℝ) ^ n₀ < t := Nat.find_spec hex
  cases hn₀_eq : n₀ with
  | zero =>
    rw [hn₀_eq, pow_zero] at hn₀_lt
    linarith
  | succ i =>
    refine ⟨i, hn₀_eq ▸ hn₀_lt, ?_⟩
    by_contra hnot
    push Not at hnot
    have hi_lt : i < n₀ := by omega
    exact Nat.find_min hex hi_lt hnot

/-- Dyadic expectation upper bound: the expected value of `minDist s` under `Measure.pi` is at
most the dyadic shell series. -/
theorem integral_minDist_le_sum_dyadic {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1) (m : ℕ) :
    ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ) ≤
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        (Measure.pi fun _ : Fin m ↦ Ψ).real
          {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} := by
  let μ : Measure (Fin m → Ω) := Measure.pi fun _ ↦ Ψ
  change (∫ ω : Fin m → Ω, minDist s ω ∂μ) ≤
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      μ.real {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i}
  let A : ℕ → Set (Fin m → Ω) := fun i ↦
    {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i}
  have hA_meas : ∀ i : ℕ, MeasurableSet (A i) := fun i ↦
    (measurableSet_lt measurable_const (measurable_minDist s)).inter
      (measurableSet_le (measurable_minDist s) measurable_const)
  have hA_disj : ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hij_lt
      linarith [hωi.1, hωj.2]
    · have hpow : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hji_lt
      linarith [hωj.1, hωi.2]
  let F : ℕ → (Fin m → Ω) → ℝ := fun N ω ↦
    ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω
  let g : (Fin m → Ω) → ℝ := fun ω ↦
    ∑' i : ℕ, (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω
  have hF_eq : ∀ N : ℕ,
      F N = ∑ i ∈ Finset.range N, (A i).indicator (fun _ : Fin m → Ω ↦ (1 / 2 : ℝ) ^ i) :=
    fun N ↦ by ext ω; simp [F]
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) μ := fun N ↦ by
    rw [hF_eq N]
    exact Finset.aestronglyMeasurable_sum (Finset.range N) fun i _ ↦
      aestronglyMeasurable_const.indicator (hA_meas i)
  have hF_bound_pt : ∀ (N : ℕ) (ω : Fin m → Ω), ‖F N ω‖ ≤ (1 : ℝ) := fun N ω ↦ by
    have hnonneg : 0 ≤ F N ω := Finset.sum_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    rw [Real.norm_of_nonneg hnonneg]
    dsimp only [F]
    by_cases hex : ∃ i ∈ Finset.range N, ω ∈ A i
    · obtain ⟨i₀, hi₀_mem, hi₀_in⟩ := hex
      have hsum_eq :
          (∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω) =
            (1 / 2 : ℝ) ^ i₀ := by
        refine (Finset.sum_eq_single_of_mem
          (f := fun i ↦ (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω) i₀ hi₀_mem
          fun j _ hj_ne ↦ ?_).trans (Set.indicator_of_mem hi₀_in _)
        exact Set.indicator_of_notMem (fun hωj ↦ (hA_disj hj_ne).notMem_of_mem_left hωj hi₀_in) _
      rw [hsum_eq]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hex i hi) _]
      exact zero_le_one
  have hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ F N ω) atTop (𝓝 (g ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hsum_ω : Summable fun i : ℕ ↦ (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω := by
      by_cases hex : ∃ i₀ : ℕ, ω ∈ A i₀
      · obtain ⟨i₀, hi₀⟩ := hex
        refine summable_of_ne_finset_zero (s := {i₀}) fun j hj ↦ ?_
        rw [Finset.mem_singleton] at hj
        exact Set.indicator_of_notMem (fun hωj ↦ (hA_disj hj).notMem_of_mem_left hωj hi₀) _
      · push Not at hex
        have hzero : (fun i : ℕ ↦ (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω) = 0 := by
          ext i
          exact Set.indicator_of_notMem (hex i) _
        rw [hzero]
        exact summable_zero
    exact hsum_ω.tendsto_sum_tsum_nat
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ ω, F N ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas (integrable_const 1)
      (fun N ↦ ae_of_all _ (hF_bound_pt N)) hg_lim
  have hF_int : ∀ N : ℕ,
      ∫ ω, F N ω ∂μ = ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * μ.real (A i) := by
    intro N
    have hterm_int : ∀ i ∈ Finset.range N,
        Integrable ((A i).indicator fun _ : Fin m → Ω ↦ (1 / 2 : ℝ) ^ i) μ := fun i _ ↦
      (integrable_const ((1 / 2 : ℝ) ^ i)).indicator (hA_meas i)
    dsimp only [F]
    rw [integral_finsetSum (Finset.range N) hterm_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const ((1 / 2 : ℝ) ^ i) (hA_meas i), smul_eq_mul, mul_comm]
  have hg_int_eq : ∫ ω, g ω ∂μ = ∑' i : ℕ, (1 / 2 : ℝ) ^ i * μ.real (A i) := by
    have htend_sum : Tendsto (fun N : ℕ ↦ ∫ ω, F N ω ∂μ) atTop
        (𝓝 (∑' i : ℕ, (1 / 2 : ℝ) ^ i * μ.real (A i))) := by
      have hts := (summable_dyadic_prob_minDist Ψ s m).tendsto_sum_tsum_nat
      change Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * μ.real (A i)) atTop
        (𝓝 (∑' i : ℕ, (1 / 2 : ℝ) ^ i * μ.real (A i))) at hts
      simpa only [← hF_int] using hts
    exact tendsto_nhds_unique htend_int htend_sum
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound
      (aemeasurable_of_tendsto_metrizable_ae atTop
        (fun N ↦ (hF_meas N).aemeasurable) hg_lim).aestronglyMeasurable 1 ?_
    filter_upwards [hg_lim] with ω hω
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hω)
      (Eventually.of_forall fun N ↦ hF_bound_pt N ω)
  have hle_ae : ∀ᵐ ω ∂μ, minDist s ω ≤ g ω := by
    filter_upwards [ae_minDist_le_one hs m] with ω hω_le
    rcases eq_or_lt_of_le (minDist_nonneg s ω) with hzero | hpos
    · rw [← hzero]
      exact tsum_nonneg fun i ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    · obtain ⟨i₀, hi₀_lt, hi₀_le⟩ := exists_dyadic_shell_of_pos_of_le_one hpos hω_le
      have hi₀_in : ω ∈ A i₀ := ⟨hi₀_lt, hi₀_le⟩
      have hg_eq : g ω = (1 / 2 : ℝ) ^ i₀ := by
        dsimp only [g]
        refine (tsum_eq_single (f := fun i ↦ (A i).indicator (fun _ ↦ (1 / 2 : ℝ) ^ i) ω)
          i₀ fun j hj ↦ ?_).trans (Set.indicator_of_mem hi₀_in _)
        exact Set.indicator_of_notMem (fun hωj ↦ (hA_disj hj).notMem_of_mem_left hωj hi₀_in) _
      rw [hg_eq]
      exact hi₀_le
  rw [← hg_int_eq]
  exact integral_mono_ae (integrable_minDist hs m) hg_int hle_ae

/-- Summation-by-parts identity for the dyadic shell difference series when `d ≥ 0` and `0 < m`. -/
theorem tsum_dyadic_diff_eq {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (hm : 0 < m) :
    ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
      ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m -
       (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) =
    ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
      (1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m := by
  let q : ℕ → ℝ := fun i ↦ (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m
  have hq0 : q 0 = 0 := by simp [q, hm.ne']
  exact tsum_dyadic_sub_eq hq0 ⟨1, fun n ↦ abs_dyadic_pow_sub_le_one hd m n⟩

/-! ### Expected nearest-neighbor distance bounds -/

private lemma mul_exp_neg_le_exp_neg_one (z : ℝ) : z * Real.exp (-z) ≤ Real.exp (-1) := by
  have h1 : z ≤ Real.exp (z - 1) := by
    have h := Real.add_one_le_exp (z - 1)
    linarith
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  calc z * Real.exp (-z)
    _ ≤ Real.exp (z - 1) * Real.exp (-z) := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    _ = Real.exp ((z - 1) + (-z)) := (Real.exp_add (z - 1) (-z)).symm
    _ = Real.exp (-1) := by ring_nf

private lemma dyadic_term_le_pow {d : ℝ} (hd : 0 ≤ d) (m j : ℕ) :
    (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ ((j : ℝ) * d)) ^ m ≤ (1 / 2 : ℝ) ^ j := by
  have hp_nonneg : 0 ≤ (1 / 2 : ℝ) ^ ((j : ℝ) * d) := by positivity
  have hp_le : (1 / 2 : ℝ) ^ ((j : ℝ) * d) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg j) hd)
  have hpow_le : (1 - (1 / 2 : ℝ) ^ ((j : ℝ) * d)) ^ m ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp_le) (sub_le_self 1 hp_nonneg)
  exact mul_le_of_le_one_right (by positivity) hpow_le

private lemma dyadic_exp_ratio_le {d : ℝ} (hd : 1 ≤ d) {m : ℕ} {x : ℝ}
    (h2xd_eq_m : (2 : ℝ) ^ (x * d) = m) {j : ℕ} (hj2_lt_x : ((j + 2 : ℕ) : ℝ) < x) :
    (1 / 2 : ℝ) ^ (j + 1) * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d)) ≤
      (2 / Real.exp 1) *
        ((1 / 2 : ℝ) ^ (j + 2) * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d))) := by
  have hd_nonneg : 0 ≤ d := zero_le_one.trans hd
  have h2jd_le_m : (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) ≤ m := by
    rw [← h2xd_eq_m]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right hj2_lt_x.le hd_nonneg)
  have h2jd_pos : (0 : ℝ) < (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) := by positivity
  have hm_div_ge : 1 ≤ (m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) :=
    (one_le_div h2jd_pos).mpr h2jd_le_m
  have h2d_sub_ge : 1 ≤ (2 : ℝ) ^ d - 1 := by
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hd
    linarith
  have hexp_diff_ge : 1 ≤ (m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) * ((2 : ℝ) ^ d - 1) :=
    one_le_mul_of_one_le_of_one_le hm_div_ge h2d_sub_ge
  have hpow_rel : (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) =
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d) * (2 : ℝ) ^ d := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    push_cast
    ring
  have hexp_arg : -(m : ℝ) / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d) +
      (m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) * ((2 : ℝ) ^ d - 1) =
      -(m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d) := by
    rw [hpow_rel]
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d) := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    field_simp [h1.ne', h2.ne']
    ring
  have hexp_le : Real.exp 1 * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d)) ≤
      Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d)) := by
    rw [← Real.exp_add, add_comm (1 : ℝ)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow_half_step : (1 / 2 : ℝ) ^ (j + 1) = 2 * (1 / 2 : ℝ) ^ (j + 2) := by
    rw [pow_succ' (1 / 2 : ℝ) (j + 1)]
    ring
  calc (1 / 2 : ℝ) ^ (j + 1) * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d))
    _ = (2 / Real.exp 1) * ((1 / 2 : ℝ) ^ (j + 2) *
        (Real.exp 1 * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * d)))) := by
        rw [hpow_half_step]
        field_simp [hexp1_pos.ne']
    _ ≤ (2 / Real.exp 1) * ((1 / 2 : ℝ) ^ (j + 2) *
        Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * d))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma dyadic_exp_last_le {d : ℝ} (hd : 1 ≤ d) {m : ℕ} {x : ℝ}
    (h2xd_eq_m : (2 : ℝ) ^ (x * d) = m) (K₂ : ℕ) (hK1_lt_x : ((K₂ + 1 : ℕ) : ℝ) < x) :
    (1 / 2 : ℝ) ^ (K₂ + 1) * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((K₂ + 1 : ℕ) : ℝ) * d)) ≤
      Real.exp (-1) * (2 : ℝ) ^ (-x) := by
  let θ : ℝ := ((K₂ + 2 : ℕ) : ℝ) - x
  let u : ℝ := (2 : ℝ) ^ (-θ)
  have hK_real : ((K₂ + 2 : ℕ) : ℝ) = ((K₂ + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hpow_half : (1 / 2 : ℝ) ^ (K₂ + 1) = 2 * u * (2 : ℝ) ^ (-x) := by
    have h1 : (1 / 2 : ℝ) ^ (K₂ + 1) = 2 * (1 / 2 : ℝ) ^ (K₂ + 2) := by
      rw [pow_succ' (1 / 2 : ℝ) (K₂ + 1)]
      ring
    rw [h1, one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (K₂ + 2), ← Real.rpow_neg zero_le_two]
    have hnegK : -((K₂ + 2 : ℕ) : ℝ) = -θ + -x := by dsimp only [θ]; ring
    rw [hnegK, Real.rpow_add zero_lt_two]
    dsimp only [u]
    ring
  have hexp_bound : Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((K₂ + 1 : ℕ) : ℝ) * d)) ≤
      Real.exp (-(2 * u)) := by
    rw [neg_div]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hη_pos : 0 < x - ((K₂ + 1 : ℕ) : ℝ) := sub_pos.mpr hK1_lt_x
    have hη_eq : x - ((K₂ + 1 : ℕ) : ℝ) = 1 - θ := by
      dsimp only [θ]
      linarith [hK_real]
    have h2u_eq : 2 * u = (2 : ℝ) ^ (1 - θ) := by
      dsimp only [u]
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one]
    have hexp_le : 1 - θ ≤ x * d - ((K₂ + 1 : ℕ) : ℝ) * d := by
      rw [← hη_eq, ← sub_mul]
      exact le_mul_of_one_le_right hη_pos.le hd
    calc 2 * u
      _ = (2 : ℝ) ^ (1 - θ) := h2u_eq
      _ ≤ (2 : ℝ) ^ (x * d - ((K₂ + 1 : ℕ) : ℝ) * d) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = (m : ℝ) / (2 : ℝ) ^ (((K₂ + 1 : ℕ) : ℝ) * d) := by
          rw [Real.rpow_sub zero_lt_two, h2xd_eq_m]
  calc (1 / 2 : ℝ) ^ (K₂ + 1) * Real.exp (-(m : ℝ) / (2 : ℝ) ^ (((K₂ + 1 : ℕ) : ℝ) * d))
    _ ≤ (2 * u * (2 : ℝ) ^ (-x)) * Real.exp (-(2 * u)) := by
        rw [hpow_half]
        exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = ((2 * u) * Real.exp (-(2 * u))) * (2 : ℝ) ^ (-x) := by ring
    _ ≤ Real.exp (-1) * (2 : ℝ) ^ (-x) :=
        mul_le_mul_of_nonneg_right (mul_exp_neg_le_exp_neg_one (2 * u)) (by positivity)

private lemma prefix_dyadic_pow_sum_le {d : ℝ} (hd : 1 ≤ d) (m : ℕ) {x : ℝ}
    (h2xd_eq_m : (2 : ℝ) ^ (x * d) = m) (K₂ : ℕ) (hK1_lt_x : ((K₂ + 1 : ℕ) : ℝ) < x) :
    ∑ i ∈ Finset.range (K₂ + 1),
      (1 / 2 : ℝ) ^ (i + 1) * (1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m ≤
    (1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x) := by
  have hd_nonneg : 0 ≤ d := zero_le_one.trans hd
  have hexp1_gt : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp one_ne_zero
    linarith
  have hexp1_sub_pos : 0 < Real.exp 1 - 2 := sub_pos.mpr hexp1_gt
  let b : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ ((j : ℝ) * d)) ^ m
  let a : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j * Real.exp (-(m : ℝ) / (2 : ℝ) ^ ((j : ℝ) * d))
  have hb_le_a : ∀ j : ℕ, b j ≤ a j := fun j ↦ by
    dsimp only [b, a]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hp_le : (1 / 2 : ℝ) ^ ((j : ℝ) * d) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg j) hd_nonneg)
    have h1 : 1 - (1 / 2 : ℝ) ^ ((j : ℝ) * d) ≤
        Real.exp (-((1 / 2 : ℝ) ^ ((j : ℝ) * d))) := by
      have h := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ ((j : ℝ) * d)))
      linarith
    have hpow : (1 - (1 / 2 : ℝ) ^ ((j : ℝ) * d)) ^ m ≤
        (Real.exp (-((1 / 2 : ℝ) ^ ((j : ℝ) * d)))) ^ m :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp_le) h1 m
    have hexp_eq : (Real.exp (-((1 / 2 : ℝ) ^ ((j : ℝ) * d)))) ^ m =
        Real.exp (-(m : ℝ) / (2 : ℝ) ^ ((j : ℝ) * d)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [one_div, Real.inv_rpow zero_le_two]
      ring
    exact hpow.trans_eq hexp_eq
  let r : ℝ := 2 / Real.exp 1
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (Real.exp_pos 1)).mpr hexp1_gt
  have hratio : ∀ j : ℕ, j < K₂ → a (j + 1) ≤ r * a (j + 2) := fun j hj ↦ by
    have hj2_le : ((j + 2 : ℕ) : ℝ) ≤ ((K₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show j + 2 ≤ K₂ + 1 by omega)
    exact dyadic_exp_ratio_le hd h2xd_eq_m (hj2_le.trans_lt hK1_lt_x)
  have ha_iter : ∀ (k i : ℕ), i + k = K₂ → a (i + 1) ≤ r ^ k * a (K₂ + 1) := by
    intro k
    induction k with
    | zero =>
      intro i hik
      have hi : i = K₂ := by omega
      subst hi
      simp
    | succ k ih =>
      intro i hik
      have hi_lt : i < K₂ := by omega
      have hik' : (i + 1) + k = K₂ := by omega
      calc a (i + 1)
        _ ≤ r * a (i + 2) := hratio i hi_lt
        _ ≤ r * (r ^ k * a (K₂ + 1)) :=
            mul_le_mul_of_nonneg_left (ih (i + 1) hik') hr_nonneg
        _ = r ^ (k + 1) * a (K₂ + 1) := by rw [pow_succ']; ring
  have hsum_a : ∑ i ∈ Finset.range (K₂ + 1), a (i + 1) ≤ (1 - r)⁻¹ * a (K₂ + 1) := by
    have ha_le : ∀ i ∈ Finset.range (K₂ + 1), a (i + 1) ≤ r ^ (K₂ - i) * a (K₂ + 1) := fun i hi ↦
      ha_iter (K₂ - i) i (by rw [Finset.mem_range] at hi; omega)
    have hrefl : ∑ i ∈ Finset.range (K₂ + 1), r ^ (K₂ - i) =
        ∑ k ∈ Finset.range (K₂ + 1), r ^ k := by
      simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k ↦ r ^ k) (K₂ + 1)
    have hgeom_le : ∑ k ∈ Finset.range (K₂ + 1), r ^ k ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr_nonneg hr_lt]
      exact (summable_geometric_of_lt_one hr_nonneg hr_lt).sum_le_tsum
        (Finset.range (K₂ + 1)) fun k _ ↦ pow_nonneg hr_nonneg k
    calc ∑ i ∈ Finset.range (K₂ + 1), a (i + 1)
      _ ≤ ∑ i ∈ Finset.range (K₂ + 1), r ^ (K₂ - i) * a (K₂ + 1) :=
          Finset.sum_le_sum ha_le
      _ = (∑ i ∈ Finset.range (K₂ + 1), r ^ (K₂ - i)) * a (K₂ + 1) :=
          (Finset.sum_mul ..).symm
      _ = (∑ k ∈ Finset.range (K₂ + 1), r ^ k) * a (K₂ + 1) := by rw [hrefl]
      _ ≤ (1 - r)⁻¹ * a (K₂ + 1) := mul_le_mul_of_nonneg_right hgeom_le (by positivity)
  have ha_last : a (K₂ + 1) ≤ Real.exp (-1) * (2 : ℝ) ^ (-x) :=
    dyadic_exp_last_le hd h2xd_eq_m K₂ hK1_lt_x
  have hcoeff_eq : (1 - r)⁻¹ * Real.exp (-1) = 1 / (Real.exp 1 - 2) := by
    dsimp only [r]
    rw [Real.exp_neg]
    have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    field_simp [hexp1_pos.ne', hexp1_sub_pos.ne']
  change ∑ i ∈ Finset.range (K₂ + 1), b (i + 1) ≤ (1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x)
  calc ∑ i ∈ Finset.range (K₂ + 1), b (i + 1)
    _ ≤ ∑ i ∈ Finset.range (K₂ + 1), a (i + 1) :=
        Finset.sum_le_sum fun i _ ↦ hb_le_a (i + 1)
    _ ≤ (1 - r)⁻¹ * a (K₂ + 1) := hsum_a
    _ ≤ (1 - r)⁻¹ * (Real.exp (-1) * (2 : ℝ) ^ (-x)) :=
        mul_le_mul_of_nonneg_left ha_last (inv_nonneg.mpr (sub_nonneg.mpr hr_lt.le))
    _ = (1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x) := by rw [← mul_assoc, hcoeff_eq]

private lemma tsum_dyadic_pow_bound {d : ℝ} (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) :
    ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
      (1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m ≤
    (2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d)) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hd_nonneg : 0 ≤ d := hd_pos.le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let b : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ ((j : ℝ) * d)) ^ m
  have hb_nonneg : ∀ j : ℕ, 0 ≤ b j := fun j ↦ by
    have hp_le : (1 / 2 : ℝ) ^ ((j : ℝ) * d) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg (Nat.cast_nonneg j) hd_nonneg)
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp_le) m)
  have hb_sum : Summable fun i : ℕ ↦ b (i + 1) := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_right (1 / 2 : ℝ)) fun i ↦ ?_
    rw [Real.norm_of_nonneg (hb_nonneg (i + 1))]
    refine (dyadic_term_le_pow hd_nonneg m (i + 1)).trans_eq ?_
    rw [pow_succ]
  let x : ℝ := Real.log m / (d * Real.log 2)
  have hx_nonneg : 0 ≤ x := div_nonneg (Real.log_nonneg hm_ge_one) (mul_pos hd_pos hlog2_pos).le
  have h2xd_eq_m : (2 : ℝ) ^ (x * d) = m := by
    have hxd : x * d = Real.log m / Real.log 2 := by
      dsimp only [x]
      field_simp [hd_pos.ne']
    rw [hxd, Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2_pos.ne',
      Real.exp_log hm_pos]
  have h2negx_eq : (2 : ℝ) ^ (-x) = (m : ℝ) ^ (-(1 / d)) := by
    rw [← h2xd_eq_m, ← Real.rpow_mul zero_le_two]
    congr 1
    field_simp [hd_pos.ne']
  let K : ℕ := Nat.ceil x
  have hx_le_K : x ≤ (K : ℝ) := Nat.le_ceil x
  have hinv2K_le : (1 / 2 : ℝ) ^ K ≤ (2 : ℝ) ^ (-x) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hx_le_K)
  have htail_le : ∑' i : ℕ, b (i + K + 1) ≤ (1 / 2 : ℝ) ^ K := by
    have htail_sum : Summable fun i : ℕ ↦ b (i + K + 1) :=
      (summable_nat_add_iff K).mpr hb_sum
    have hgeom_sum : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ i :=
      summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (K + 1))
    have hterm : ∀ i : ℕ, b (i + K + 1) ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ i := fun i ↦ by
      refine (dyadic_term_le_pow hd_nonneg m (i + K + 1)).trans ?_
      rw [show i + K + 1 = (K + 1) + i by ring, pow_add]
    calc ∑' i : ℕ, b (i + K + 1)
      _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ i :=
          htail_sum.tsum_le_tsum hterm hgeom_sum
      _ = (1 / 2 : ℝ) ^ (K + 1) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ (K + 1) * 2 := by rw [tsum_geometric_two]
      _ = (1 / 2 : ℝ) ^ K := by rw [pow_succ]; ring
  change (∑' i : ℕ, b (i + 1)) ≤ (2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d))
  rw [← hb_sum.sum_add_tsum_nat_add K]
  have hexp1_gt : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp one_ne_zero
    linarith
  cases hK_eq : K with
  | zero =>
    rw [hK_eq] at htail_le hx_le_K
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, add_zero, pow_zero] at htail_le ⊢
    have h1_le : (1 : ℝ) ≤ 2 + 1 / (Real.exp 1 - 2) := by
      have hpos : 0 ≤ 1 / (Real.exp 1 - 2) := sub_pos.mpr hexp1_gt |>.le |> one_div_nonneg.mpr
      linarith
    have hx0 : x = 0 := le_antisymm (by simpa using hx_le_K) hx_nonneg
    calc ∑' i : ℕ, b (i + 1)
      _ ≤ 1 := htail_le
      _ = 1 * (2 : ℝ) ^ (-x) := by simp [hx0]
      _ ≤ (2 + 1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x) :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = (2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d)) := by rw [h2negx_eq]
  | succ K₁ =>
    have hinv2K1_le : (1 / 2 : ℝ) ^ (K₁ + 1) ≤ (2 : ℝ) ^ (-x) := by
      simpa [hK_eq] using hinv2K_le
    have hmid_le : b (K₁ + 1) ≤ (2 : ℝ) ^ (-x) :=
      (dyadic_term_le_pow hd_nonneg m (K₁ + 1)).trans hinv2K1_le
    have htail_le' : ∑' i : ℕ, b (i + (K₁ + 1) + 1) ≤ (2 : ℝ) ^ (-x) := by
      simpa [hK_eq] using htail_le.trans hinv2K_le
    have hhead_le : ∑ i ∈ Finset.range K₁, b (i + 1) ≤
        (1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x) := by
      cases hK1_eq : K₁ with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have hpos : 0 ≤ 1 / (Real.exp 1 - 2) := sub_pos.mpr hexp1_gt |>.le |> one_div_nonneg.mpr
        positivity
      | succ K₂ =>
        have hK1_lt_x : ((K₂ + 1 : ℕ) : ℝ) < x :=
          Nat.lt_ceil.mp (by omega)
        exact prefix_dyadic_pow_sum_le hd m h2xd_eq_m K₂ hK1_lt_x
    rw [Finset.sum_range_succ]
    calc (∑ i ∈ Finset.range K₁, b (i + 1)) + b (K₁ + 1) + ∑' i : ℕ, b (i + (K₁ + 1) + 1)
      _ ≤ (1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-x) :=
          add_le_add (add_le_add hhead_le hmid_le) htail_le'
      _ = (2 + 1 / (Real.exp 1 - 2)) * (2 : ℝ) ^ (-x) := by ring
      _ = (2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d)) := by rw [h2negx_eq]

/-- Sharp non-asymptotic upper bound on the expected nearest-neighbor distance: for a probability
measure `Ψ` with doubling dimension `d ≥ 1` and `Ψ (Metric.closedBall s 1) = 1`, the expected
minimum distance from `s` to `m > 0` i.i.d. draws is at most
`(2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d))`. -/
theorem expected_minDist_le_sharp {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (hΨ : HasDoublingDimension Ψ d) (hd : 1 ≤ d) {s : Ω}
    (hs : Ψ (Metric.closedBall s 1) = 1) {m : ℕ} (hm : 0 < m) :
    ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ) ≤
      (2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d)) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  calc ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ)
    _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
          (Measure.pi fun _ : Fin m ↦ Ψ).real
            {ω | (1 / 2 : ℝ) ^ (i + 1) < minDist s ω ∧ minDist s ω ≤ (1 / 2 : ℝ) ^ i} :=
        integral_minDist_le_sum_dyadic hs m
    _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
          ((1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m -
           (1 - (1 / 2 : ℝ) ^ ((i : ℝ) * d)) ^ m) :=
        sum_dyadic_prob_minDist_le hΨ hs m
    _ = ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
          (1 - (1 / 2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * d)) ^ m :=
        tsum_dyadic_diff_eq hd0 hm
    _ ≤ (2 + 1 / (Real.exp 1 - 2)) * (m : ℝ) ^ (-(1 / d)) :=
        tsum_dyadic_pow_bound hd hm

private lemma two_add_inv_exp_sub_two_le :
    2 + 1 / (Real.exp 1 - 2) ≤ 2 / (Real.exp 1 - 2) + 1 := by
  have hexp_gt : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp one_ne_zero
    linarith
  have hexp_lt : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  have hsub_pos : 0 < Real.exp 1 - 2 := sub_pos.mpr hexp_gt
  have hsub_lt_one : Real.exp 1 - 2 < 1 := sub_lt_iff_lt_add.mpr (by linarith)
  have hone_le_inv : 1 ≤ 1 / (Real.exp 1 - 2) := (one_le_div hsub_pos).mpr hsub_lt_one.le
  have htwo_div : 2 / (Real.exp 1 - 2) = 1 / (Real.exp 1 - 2) + 1 / (Real.exp 1 - 2) := by ring
  linarith

/-- Non-asymptotic upper bound on the expected nearest-neighbor distance: for a probability
measure `Ψ` with doubling dimension `d ≥ 1` and `Ψ (Metric.closedBall s 1) = 1`, the expected
minimum distance from `s` to `m > 0` i.i.d. draws is at most
`(2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / d))`. -/
theorem expected_minDist_le {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (hΨ : HasDoublingDimension Ψ d) (hd : 1 ≤ d) {s : Ω}
    (hs : Ψ (Metric.closedBall s 1) = 1) {m : ℕ} (hm : 0 < m) :
    ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ) ≤
      (2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / d)) := by
  refine (expected_minDist_le_sharp hΨ hd hs hm).trans ?_
  exact mul_le_mul_of_nonneg_right two_add_inv_exp_sub_two_le
    (Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- Non-asymptotic expected nearest-neighbor distance bound for an arbitrary family of `m > 0`
mutually independent random variables `X : Fin m → Ξ → Ω` with common law `Ψ`. -/
theorem expected_minDist_comp_le {Ω Ξ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [MeasurableSpace Ξ] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {ℙ : Measure Ξ} {d : ℝ} (hΨ : HasDoublingDimension Ψ d)
    (hd : 1 ≤ d) {s : Ω} (hs : Ψ (Metric.closedBall s 1) = 1) {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ξ → Ω} (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hMeas : ∀ j, AEMeasurable (X j) ℙ) (hDist : ∀ j, ℙ.map (X j) = Ψ) :
    ∫ ξ, minDist s (fun j ↦ X j ξ) ∂ℙ ≤
      (2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / d)) := by
  have hX_meas : AEMeasurable (fun ξ j ↦ X j ξ) ℙ := AEMeasurable.of_eval fun j ↦ hMeas j
  rw [← integral_map hX_meas (measurable_minDist s).aestronglyMeasurable,
    map_eq_pi hIndep hMeas hDist]
  exact expected_minDist_le hΨ hd hs hm

/-- Expected nearest-neighbor distance bound on a second-countable pseudometric space when
`Measure.support Ψ` contains at least two points at positive distance, deriving `1 ≤ d`
automatically. -/
theorem expected_minDist_le_of_support_nontrivial {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
    {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ} (hΨ : HasDoublingDimension Ψ d)
    (h1 : ∀ x : Ω, Ψ (Metric.closedBall x 1) = 1)
    (hsupp : ∃ x y : Ω, x ∈ Measure.support Ψ ∧ y ∈ Measure.support Ψ ∧ 0 < dist x y)
    (s : Ω) {m : ℕ} (hm : 0 < m) :
    ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ) ≤
      (2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / d)) :=
  expected_minDist_le hΨ (hΨ.one_le_of_support_nontrivial h1 hsupp) (h1 s) hm

/-- Asymptotic $\mathcal{O}(m^{-1/d})$ upper bound on the expected nearest-neighbor distance as
$m \to \infty$. -/
theorem expected_minDist_isBigO {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (hΨ : HasDoublingDimension Ψ d) (hd : 1 ≤ d) {s : Ω}
    (hs : Ψ (Metric.closedBall s 1) = 1) :
    (fun m : ℕ ↦ ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / d))) := by
  refine Asymptotics.IsBigO.of_bound (2 / (Real.exp 1 - 2) + 1) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
  have hint_nonneg : 0 ≤ ∫ ω : Fin m → Ω, minDist s ω ∂(Measure.pi fun _ ↦ Ψ) :=
    integral_nonneg fun ω ↦ minDist_nonneg s ω
  have hrpow_nonneg : 0 ≤ (m : ℝ) ^ (-(1 / d)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  rw [Real.norm_of_nonneg hint_nonneg, Real.norm_of_nonneg hrpow_nonneg]
  exact expected_minDist_le hΨ hd hs hm

/-! ### Finite-sample probability and algorithm hit guarantees -/

/-- Markov tail bound for `minDist`: for `τ > 0`, `d ≥ 1`, and `m > 0`,
`(Measure.pi fun _ : Fin m ↦ Ψ).real {ω | τ ≤ minDist s ω} ≤
((2 / (Real.exp 1 - 2) + 1) / τ) * (m : ℝ) ^ (-(1 / d))`. -/
theorem prob_minDist_gt_le {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ] {d : ℝ}
    (hΨ : HasDoublingDimension Ψ d) (hd : 1 ≤ d) {s : Ω}
    (hs : Ψ (Metric.closedBall s 1) = 1) {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ) :
    (Measure.pi fun _ : Fin m ↦ Ψ).real {ω | τ ≤ minDist s ω} ≤
      ((2 / (Real.exp 1 - 2) + 1) / τ) * (m : ℝ) ^ (-(1 / d)) := by
  let μ : Measure (Fin m → Ω) := Measure.pi fun _ ↦ Ψ
  let E : Set (Fin m → Ω) := {ω | τ ≤ minDist s ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (measurable_minDist s)
  have hle : ∀ ω : Fin m → Ω, E.indicator (fun _ ↦ τ) ω ≤ minDist s ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact hω
    · rw [Set.indicator_of_notMem hω]
      exact minDist_nonneg s ω
  have hint_ind : Integrable (E.indicator fun _ : Fin m → Ω ↦ τ) μ :=
    (integrable_const τ).indicator hE_meas
  have hmarkov : τ * μ.real E ≤ ∫ ω : Fin m → Ω, minDist s ω ∂μ := by
    calc τ * μ.real E
      _ = μ.real E • τ := by rw [smul_eq_mul, mul_comm]
      _ = ∫ ω : Fin m → Ω, E.indicator (fun _ ↦ τ) ω ∂μ :=
          (integral_indicator_const τ hE_meas).symm
      _ ≤ ∫ ω : Fin m → Ω, minDist s ω ∂μ :=
          integral_mono hint_ind (integrable_minDist hs m) hle
  have hexp : τ * μ.real E ≤ (2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / d)) :=
    hmarkov.trans (expected_minDist_le hΨ hd hs hm)
  calc μ.real E
    _ ≤ ((2 / (Real.exp 1 - 2) + 1) * (m : ℝ) ^ (-(1 / d))) / τ :=
        (le_div_iff₀' hτ).mpr hexp
    _ = ((2 / (Real.exp 1 - 2) + 1) / τ) * (m : ℝ) ^ (-(1 / d)) := by ring

/-- High-probability $\varepsilon$-accuracy guarantee for `estimatedClosestPointBounded`: when
$f : \Omega \to \mathbb{R}$ is $L$-Lipschitz, $\Psi(\overline{B}(P, 1)) = 1$, $\Psi$ has doubling
dimension $d \ge 1$, and
$$m \ge \left(\frac{9L}{\varepsilon \delta} \left(\frac{2}{e - 2} + 1\right)\right)^d,$$
with probability at least $1 - \delta$ over $m$ i.i.d. draws $\omega \sim \Psi^{\otimes m}$, any
estimates $\widehat{P}$ and $\widehat{P}_0, \dots, \widehat{P}_{m-1}$ within $\varepsilon / (9L)$
of $P$ and $\omega_0, \dots, \omega_{m-1}$ cause `estimatedClosestPointBounded` to terminate within
horizon $m$ and return $y$ satisfying $|f(P) - y| \le \varepsilon$. -/
theorem prob_estimatedClosestPointBounded_succeeds_ge {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {Ψ : Measure Ω} [IsProbabilityMeasure Ψ]
    {d : ℝ} (hΨ : HasDoublingDimension Ψ d) (hd : 1 ≤ d) {P : Ω}
    (hP1 : Ψ (Metric.closedBall P 1) = 1) {ε L δ : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hδ : 0 < δ) (Lnn : ℝ≥0) (hLnn : (Lnn : ℝ) = L) {f : Ω → ℝ}
    (hf : LipschitzWith Lnn f) {m : ℕ} (hm : 0 < m)
    (hm_bound : ((9 * L / (ε * δ)) * (2 / (Real.exp 1 - 2) + 1)) ^ d ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ Ψ).real
      {ω | ∀ (Phat : Ω) (PhatSeq : ℕ → Ω),
        dist P Phat ≤ ε / (9 * L) →
        (∀ (j : ℕ) (hj : j < m), dist (PhatSeq j) (ω ⟨j, hj⟩) ≤ ε / (9 * L)) →
        ∃ y, estimatedClosestPointBounded ε L Phat PhatSeq
          (fun j ↦ if hj : j < m then f (ω ⟨j, hj⟩) else 0) m = some y ∧
          |f P - y| ≤ ε} := by
  let μ : Measure (Fin m → Ω) := Measure.pi fun _ ↦ Ψ
  let τ : ℝ := ε / (9 * L)
  have hτ : 0 < τ := by positivity
  let Close : Set (Fin m → Ω) := {ω | minDist P ω ≤ τ}
  let Good : Set (Fin m → Ω) :=
    {ω | ∀ (Phat : Ω) (PhatSeq : ℕ → Ω),
      dist P Phat ≤ ε / (9 * L) →
      (∀ (j : ℕ) (hj : j < m), dist (PhatSeq j) (ω ⟨j, hj⟩) ≤ ε / (9 * L)) →
      ∃ y, estimatedClosestPointBounded ε L Phat PhatSeq
        (fun j ↦ if hj : j < m then f (ω ⟨j, hj⟩) else 0) m = some y ∧
        |f P - y| ≤ ε}
  have hClose_sub_Good : Close ⊆ Good := by
    intro ω hω Phat PhatSeq hP hSeq
    have hinf : Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ dist P (ω j)) ≤ τ := by
      rw [← minDist_eq_inf' hm]
      exact hω
    obtain ⟨i₀, _, hi₀⟩ := (Finset.inf'_le_iff (H := ⟨⟨0, hm⟩, Finset.mem_univ _⟩)).mp hinf
    have hstop₀ : dist (PhatSeq i₀) Phat ≤ ε / (3 * L) :=
      exists_stopping_index_of_dist_le hL (Pseq := fun _ ↦ ω i₀) (dist_comm P Phat ▸ hP) hi₀
        (dist_comm (PhatSeq i₀) (ω i₀) ▸ hSeq i₀.1 i₀.isLt)
    have hex : ∃ i : Fin m, dist (PhatSeq i) Phat ≤ ε / (3 * L) := ⟨i₀, hstop₀⟩
    let j : Fin m := Fin.find (fun i : Fin m ↦ dist (PhatSeq i) Phat ≤ ε / (3 * L)) hex
    have hj_idx : estimatedClosestPointIndex ε L Phat PhatSeq m = some j :=
      estimatedClosestPointIndex_some_iff.mpr
        ⟨Fin.find_spec hex, fun _ hk ↦ lt_of_not_ge (Fin.find_min hex hk)⟩
    have hj_stop : dist (PhatSeq j) Phat ≤ ε / (3 * L) :=
      estimatedClosestPointIndex_spec hj_idx
    let Yseq : ℕ → ℝ := fun k ↦ if hk : k < m then f (ω ⟨k, hk⟩) else 0
    have hYj : Yseq j = f (ω j) := by
      dsimp only [Yseq]
      split_ifs with hj_lt
      · rfl
      · exact absurd j.isLt hj_lt
    have herr : |f P - Yseq j| ≤ ε := by
      rw [hYj]
      exact (lipschitz_regression_error_le hε hL Lnn hLnn (Pseq := fun _ ↦ ω j)
        hf hP hj_stop (hSeq j.1 j.isLt)).2
    refine ⟨Yseq j, ?_, herr⟩
    rw [estimatedClosestPointBounded_apply, hj_idx]
    rfl
  have hClose_meas : MeasurableSet Close :=
    measurableSet_le (measurable_minDist P) measurable_const
  have hcompl_sub : Closeᶜ ⊆ {ω : Fin m → Ω | τ ≤ minDist P ω} := fun ω hω ↦
    le_of_not_ge (by simpa [Close] using hω)
  have hcompl_le_tail : μ.real Closeᶜ ≤
      ((2 / (Real.exp 1 - 2) + 1) / τ) * (m : ℝ) ^ (-(1 / d)) :=
    (measureReal_mono hcompl_sub).trans (prob_minDist_gt_le hΨ hd hP1 hm hτ)
  have hexp_gt : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp one_ne_zero
    linarith
  have hexp_sub_pos : 0 < Real.exp 1 - 2 := sub_pos.mpr hexp_gt
  let C : ℝ := (9 * L / ε) * (2 / (Real.exp 1 - 2) + 1)
  have hC_pos : 0 < C := by positivity
  have hC_eq : (2 / (Real.exp 1 - 2) + 1) / τ = C := by
    dsimp only [C, τ]
    field_simp [hε.ne', hL.ne']
  have hC_div_eq : (9 * L / (ε * δ)) * (2 / (Real.exp 1 - 2) + 1) = C / δ := by
    dsimp only [C]
    ring
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hm_rpow_le : (m : ℝ) ^ (-(1 / d)) ≤ δ / C := by
    rw [hC_div_eq] at hm_bound
    have hneg_nonpos : -(1 / d) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hrpow : (m : ℝ) ^ (-(1 / d)) ≤ ((C / δ) ^ d) ^ (-(1 / d)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm_bound hneg_nonpos
    have hrpow_eq : ((C / δ) ^ d) ^ (-(1 / d)) = δ / C := by
      rw [← Real.rpow_mul (by positivity)]
      have hmul : d * -(1 / d) = (-1 : ℝ) := by field_simp [hd_pos.ne']
      rw [hmul, Real.rpow_neg_one, inv_div]
    exact hrpow.trans_eq hrpow_eq
  have htail_le_delta : ((2 / (Real.exp 1 - 2) + 1) / τ) * (m : ℝ) ^ (-(1 / d)) ≤ δ := by
    rw [hC_eq]
    calc C * (m : ℝ) ^ (-(1 / d))
      _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_left hm_rpow_le hC_pos.le
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'
  have hcompl_le : μ.real Closeᶜ ≤ δ := hcompl_le_tail.trans htail_le_delta
  have hClose_compl : μ.real Closeᶜ = 1 - μ.real Close := by
    rw [measureReal_compl (μ := μ) hClose_meas]
    simp [Measure.real]
  have hClose_ge : 1 - δ ≤ μ.real Close := by linarith
  exact hClose_ge.trans (measureReal_mono hClose_sub_Good)

end Papers.arxiv_2203_00155
