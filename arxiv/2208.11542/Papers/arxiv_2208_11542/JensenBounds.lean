module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v2), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11542.Defs
import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite-Sample Coverage Representation and Sharp Jensen Bounds
Formalizes finite-sample coverage formulas and non-asymptotic Jensen upper bounds for global
random search in Noonan and Zhigljavsky (`arXiv:2208.11542v2`), under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2208.11542».conditional_coverage_eq_one_sub_pow`,
  `Papers.«arxiv-2208.11542».expectedCoverage_eq_one_sub_integral`: i.i.d. coverage formulas.
* `Papers.«arxiv-2208.11542».expectedCoverage_le_average_jensen`,
  `Papers.«arxiv-2208.11542».expectedCoverage_deltaCube_le_naive_jensen`,
  `Papers.«arxiv-2208.11542».expectedCoverage_deltaCube_le_refined_jensen`: average, `1 / 2`,
  and sharp `3 / 4` (`1 / 2 ≤ δ`) Jensen upper bounds.
* `Papers.«arxiv-2208.11542».reflectCoord`, `Papers.«arxiv-2208.11542».foldToUpperHalf`,
  `Papers.«arxiv-2208.11542».identDistrib_ballCubeProb_upperHalfCube`,
  `Papers.«arxiv-2208.11542».normalizedBallCubeRatio`,
  `Papers.«arxiv-2208.11542».counterexample_refined_jensen_lt_half`.

## Source correspondence
Corresponds to `global_random_search.tex` (`arXiv:2208.11542v2`),
Sections 3.1–3.3 (lines 670–735 & 807; Equations `(3.6)`–`(3.7)`, `(3.8)` `\label{Jensen_naive}`,
`(3.9)` `\label{Jensen_main}`, `(3.10)` `\label{Jensen_approx}`) and Section 4.1 (lines 909–910).
Extending `(3.9)` to `C_δ` (lines 909–910) requires `1 / 2 ≤ δ` and fails for `0 < δ < 1 / 2`
(`counterexample_refined_jensen_lt_half`; see `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2208_11542
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

/-! ### Finite-sample i.i.d. coverage representations -/

private lemma integrable_bdd01 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ :=
  Integrable.of_mem_Icc 0 1 hf.aemeasurable (Filter.Eventually.of_forall hb)
private lemma measureReal_prod_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := by
  have hm : Measurable (fun x ↦ ν.real (Prod.mk x ⁻¹' s)) := by
    simp_rw [Measure.real]; exact ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left hs)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hm.aestronglyMeasurable, show (∫⁻ x, ENNReal.ofReal (ν.real (Prod.mk x ⁻¹' s)) ∂μ) =
      (μ.prod ν) s from (lintegral_congr fun _ ↦
        ENNReal.ofReal_toReal (measure_ne_top ν _)).trans (Measure.prod_apply hs).symm,
    Measure.real]
private lemma preimage_dist_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Prod.mk u ⁻¹' {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ≤ r} =
      closedBall u r := by ext x; simp [dist_comm]
private lemma measurableSet_dist_le (d : ℕ) (r : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ≤ r} :=
  (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
private lemma measurable_closedBall_prob {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (r : ℝ) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ P.real (closedBall u r)) := by
  simp_rw [Measure.real, ← preimage_dist_le _ r]
  exact ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left (measurableSet_dist_le d r))
private lemma integrable_one_sub_closedBall_prob_pow {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P_target] [IsProbabilityMeasure P_sample] (n : ℕ) (r : ℝ) :
    Integrable (fun u ↦ (1 - P_sample.real (closedBall u r)) ^ n) P_target :=
  integrable_bdd01 P_target ((measurable_const.sub (measurable_closedBall_prob P_sample r)
    ).pow_const n) fun _ ↦ ⟨pow_nonneg (sub_nonneg.mpr measureReal_le_one) n,
      pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 measureReal_nonneg)⟩

/-- Conditional coverage probability of a fixed point `u` by `n` i.i.d. points from `P_sample`. -/
theorem conditional_coverage_eq_one_sub_pow {d n : ℕ} [NeZero n]
    (P_sample : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_sample]
    (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (Measure.pi fun _ : Fin n ↦ P_sample).real {pts | designDist u pts ≤ r} =
      1 - (1 - P_sample.real (closedBall u r)) ^ n := by
  rw [show {pts : Fin n → EuclideanSpace ℝ (Fin d) | designDist u pts ≤ r} =
      (Set.pi univ fun _ : Fin n ↦ (closedBall u r)ᶜ)ᶜ by
    ext pts; simp only [mem_ofPred_eq, designDist_le_iff, mem_compl_iff, mem_pi, mem_univ,
      forall_true_left, mem_closedBall, dist_comm, not_forall, not_not],
    probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦
      isClosed_closedBall.measurableSet.compl), Measure.real, Measure.pi_pi, Finset.prod_const,
    Finset.card_fin, ENNReal.toReal_pow, ← Measure.real,
    probReal_compl_eq_one_sub isClosed_closedBall.measurableSet]
/-- Expected coverage probability as the `P_target`-average of conditional coverage. -/
theorem expectedCoverage_eq_integral_cond {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_sample] (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage P_target P_sample n r =
      ∫ u, (1 - (1 - P_sample.real (closedBall u r)) ^ n) ∂P_target := by
  have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) |
      designDist p.1 p.2 ≤ r} := by
    simp_rw [designDist_def]; exact (isClosed_le (Continuous.finset_inf'_apply
      Finset.univ_nonempty fun j _ ↦ continuous_fst.dist ((continuous_apply j).comp
        continuous_snd)) continuous_const).measurableSet
  rw [expectedCoverage_def, measureReal_prod_eq_integral _ _ hs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦
    conditional_coverage_eq_one_sub_pow P_sample u r)
/-- Expected coverage probability written as `1 - E_U[(1 - P_X(‖U - X‖ ≤ r))^n]`. -/
theorem expectedCoverage_eq_one_sub_integral {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_target] [IsProbabilityMeasure P_sample] (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage P_target P_sample n r =
      1 - ∫ u, (1 - P_sample.real (closedBall u r)) ^ n ∂P_target := by
  rw [expectedCoverage_eq_integral_cond, integral_sub (integrable_const 1)
    (integrable_one_sub_closedBall_prob_pow P_target P_sample n r)]; simp
/-- Finite-`n` expected coverage on `[0, 1]^d` under uniform sampling on `C_δ` (`0 < δ`). -/
theorem expectedCoverage_deltaCube_eq (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r =
      1 - ∫ u, (1 - ballCubeProb d δ u r) ^ n ∂(EuclideanSpace.unitCubeMeasure d) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [expectedCoverage_eq_one_sub_integral]; simp_rw [ballCubeProb_def]
/-- Finite-`n` expected coverage on `[0, 1]^d` under uniform sampling on `[0, 1]^d`. -/
theorem expectedCoverage_unitCube_eq (d n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d)
        (EuclideanSpace.unitCubeMeasure d) n r =
      1 - ∫ u, (1 - ballCubeProb d 1 u r) ^ n ∂(EuclideanSpace.unitCubeMeasure d) := by
  simpa only [deltaCubeMeasure_one] using expectedCoverage_deltaCube_eq d zero_lt_one n r

/-! ### Average-intersection Jensen upper bound -/

/-- The joint probability `P_{U, X}(‖U - X‖ ≤ r)` equals `E_U[P_X(‖U - X‖ ≤ r)]`. -/
theorem joint_dist_prob_eq_integral {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_sample] (r : ℝ) :
    (P_target.prod P_sample).real {p | dist p.1 p.2 ≤ r} =
      ∫ u, P_sample.real (closedBall u r) ∂P_target := by
  rw [measureReal_prod_eq_integral _ _ (measurableSet_dist_le d r)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    dsimp only; rw [preimage_dist_le])
/-- Universal Jensen upper bound `F_d(r, X_n) ≤ 1 - (1 - P_{U, X}(‖U - X‖ ≤ r))^n`. -/
theorem expectedCoverage_le_average_jensen {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_target] [IsProbabilityMeasure P_sample] (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage P_target P_sample n r ≤
      1 - (1 - (P_target.prod P_sample).real {p | dist p.1 p.2 ≤ r}) ^ n := by
  have hconv1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun p : ℝ ↦ 1 - p) :=
    (convexOn_const 1 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1))
  have hj := (hconv1.pow (fun _ hp ↦ sub_nonneg.mpr hp.2) n).map_integral_le
    ((continuous_const.sub continuous_id).pow n).continuousOn isClosed_Icc
    (Filter.Eventually.of_forall fun u ↦
      (⟨measureReal_nonneg, measureReal_le_one⟩ : P_sample.real (closedBall u r) ∈ Icc 0 1))
    (integrable_bdd01 P_target (measurable_closedBall_prob P_sample r) fun _ ↦
      ⟨measureReal_nonneg, measureReal_le_one⟩)
    (integrable_one_sub_closedBall_prob_pow P_target P_sample n r)
  rw [expectedCoverage_eq_one_sub_integral, joint_dist_prob_eq_integral]; exact sub_le_sub_left hj 1
/-- Average-intersection Jensen upper bound for `U ~ Unif([0, 1]^d)` and `X_i ~ Unif(C_δ)`. -/
theorem expectedCoverage_deltaCube_le_average_jensen (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
      1 - (1 - ((EuclideanSpace.unitCubeMeasure d).prod (deltaCubeMeasure d δ)).real
        {p | dist p.1 p.2 ≤ r}) ^ n := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  exact expectedCoverage_le_average_jensen
    (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r
/-- Average-intersection Jensen upper bound on `[0, 1]^d` (`δ = 1`). -/
theorem expectedCoverage_unitCube_le_average_jensen (d n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d)
        (EuclideanSpace.unitCubeMeasure d) n r ≤
      1 - (1 - ((EuclideanSpace.unitCubeMeasure d).prod
          (EuclideanSpace.unitCubeMeasure d)).real
        {p | dist p.1 p.2 ≤ r}) ^ n :=
  expectedCoverage_le_average_jensen
    (EuclideanSpace.unitCubeMeasure d) (EuclideanSpace.unitCubeMeasure d) n r

/-! ### Coordinatewise symmetry, center monotonicity, and the naive `1 / 2` bound -/

private lemma max_one_sub_eq_abs (x : ℝ) : max x (1 - x) = |x - 1 / 2| + 1 / 2 := by
  rcases le_total x (1 / 2) with h | h <;>
    [rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)];
      rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]] <;> ring
private noncomputable def sliceLen (δ ρ a : ℝ) : ℝ :=
  max 0 (min (1 / 2 + δ / 2) (a + ρ) - max (1 / 2 - δ / 2) (a - ρ))
private lemma sliceLen_one_sub (δ ρ a : ℝ) : sliceLen δ ρ (1 - a) = sliceLen δ ρ a := by
  simp only [sliceLen]; congr 1; simp only [min_def, max_def]; split_ifs <;> linarith
private lemma sliceLen_anti_ge_half {δ ρ a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) :
    sliceLen δ ρ b ≤ sliceLen δ ρ a := by
  simp only [sliceLen, max_le_iff, le_max_left, true_and]
  rcases le_total (1 / 2 + δ / 2) (a + ρ) with h1 | h1 <;> refine le_trans ?_ (le_max_right _ _)
  · rw [min_eq_left h1, min_eq_left (by linarith : 1 / 2 + δ / 2 ≤ b + ρ)]
    linarith [max_le_max_left (1 / 2 - δ / 2) (by linarith : a - ρ ≤ b - ρ)]
  · rw [min_eq_right h1, max_eq_right (by linarith : 1 / 2 - δ / 2 ≤ a - ρ),
      max_eq_right (by linarith : 1 / 2 - δ / 2 ≤ b - ρ)]
    linarith [min_le_right (1 / 2 + δ / 2) (b + ρ)]
private lemma sliceLen_anti_abs {δ ρ a b : ℝ} (hab : |a - 1 / 2| ≤ |b - 1 / 2|) :
    sliceLen δ ρ b ≤ sliceLen δ ρ a := by
  have hmax (x : ℝ) : sliceLen δ ρ (max x (1 - x)) = sliceLen δ ρ x := by
    rcases le_total x (1 - x) with h | h <;> simp [h, sliceLen_one_sub]
  rw [← hmax b, ← hmax a]; exact sliceLen_anti_ge_half
    (by linarith [max_one_sub_eq_abs a, abs_nonneg (a - 1 / 2)])
    (by linarith [max_one_sub_eq_abs a, max_one_sub_eq_abs b])
private lemma sliceLen_midpoint_le {δ ρ : ℝ} (hδ : 1 / 2 ≤ δ) (hρ : 0 ≤ ρ) (z : ℝ) :
    sliceLen δ ρ z + sliceLen δ ρ (3 / 2 - z) ≤ 2 * sliceLen δ ρ (3 / 4) := by
  let f (x : ℝ) : ℝ := min (1 / 2 + δ / 2) (x + ρ) - max (1 / 2 - δ / 2) (x - ρ)
  have hf0 : 0 ≤ f (3 / 4) := by dsimp [f]; simp only [min_def, max_def]; split_ifs <;> linarith
  have hf1 (x : ℝ) : f x ≤ 2 * f (3 / 4) := by
    dsimp [f]; rcases le_total (1 / 2 + δ / 2) (3 / 4 + ρ) with h1 | h1 <;>
      rcases le_total (1 / 2 - δ / 2) (3 / 4 - ρ) with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
      linarith [min_le_right (1 / 2 + δ / 2) (x + ρ), le_max_right (1 / 2 - δ / 2) (x - ρ),
        min_le_left (1 / 2 + δ / 2) (x + ρ), le_max_left (1 / 2 - δ / 2) (x - ρ)]
  have hsum : f z + f (3 / 2 - z) ≤ 2 * f (3 / 4) := by
    dsimp [f]; rcases le_total (1 / 2 + δ / 2) (3 / 4 + ρ) with h1 | h1 <;>
      rcases le_total (1 / 2 - δ / 2) (3 / 4 - ρ) with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
      linarith [min_le_left (1 / 2 + δ / 2) (z + ρ), min_le_left (1 / 2 + δ / 2) (3 / 2 - z + ρ),
        min_le_right (1 / 2 + δ / 2) (z + ρ), min_le_right (1 / 2 + δ / 2) (3 / 2 - z + ρ),
        le_max_left (1 / 2 - δ / 2) (z - ρ), le_max_left (1 / 2 - δ / 2) (3 / 2 - z - ρ),
        le_max_right (1 / 2 - δ / 2) (z - ρ), le_max_right (1 / 2 - δ / 2) (3 / 2 - z - ρ)]
  change max 0 (f z) + max 0 (f (3 / 2 - z)) ≤ 2 * max 0 (f (3 / 4)); rw [max_eq_right hf0]
  rcases le_total 0 (f z) with hz | hz <;> rcases le_total 0 (f (3 / 2 - z)) with hz' | hz'
  · rw [max_eq_right hz, max_eq_right hz']; exact hsum
  · rw [max_eq_right hz, max_eq_left hz']; linarith [hf1 z]
  · rw [max_eq_left hz, max_eq_right hz']; linarith [hf1 (3 / 2 - z)]
  · rw [max_eq_left hz, max_eq_left hz']; linarith
private noncomputable def slice1D (δ a R : ℝ) : ℝ := δ⁻¹ * sliceLen δ √R a
private noncomputable def sliceProb (d : ℕ) (δ : ℝ) (c : Fin d → ℝ) (R : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ).real {x | ∑ i : Fin d, (x i - c i) ^ 2 ≤ R}
private lemma coordUniform_quad_eq {δ : ℝ} (hδ : 0 < δ) (a R : ℝ) :
    (coordUniformMeasure δ).real {t : ℝ | (t - a) ^ 2 ≤ R} = slice1D δ a R := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [show {t : ℝ | (t - a) ^ 2 ≤ R} = ∅ by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      linarith [sq_nonneg (t - a)], measureReal_empty, slice1D, Real.sqrt_eq_zero_of_nonpos hR.le,
      sliceLen, add_zero, sub_zero, max_eq_left (by
        linarith [min_le_right (1 / 2 + δ / 2) a, le_max_right (1 / 2 - δ / 2) a]), mul_zero]
  · have hset : {t : ℝ | (t - a) ^ 2 ≤ R} = Icc (a - √R) (a + √R) := by
      ext t; simp only [mem_ofPred_eq, mem_Icc]
      have hsq : (t - a) ^ 2 ≤ R ↔ |t - a| ≤ √R := by
        (conv_lhs => rw [← Real.sq_sqrt hR]); rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg R)]
      rw [hsq, abs_sub_le_iff]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hset, Measure.real,
      show coordUniformMeasure δ = volume[|Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2)] from
        ProbabilityTheory.uniformMeasure_eq_cond_Icc _ _,
      ProbabilityTheory.cond_apply measurableSet_Icc volume, Real.volume_Icc,
      show (1 / 2 + δ / 2 : ℝ) - (1 / 2 - δ / 2) = δ by ring, Icc_inter_Icc,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hδ.le,
      slice1D]; congr 1; simp only [sliceLen]
    rcases le_total 0 (min (1 / 2 + δ / 2) (a + √R) - max (1 / 2 - δ / 2) (a - √R)) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right h]
    · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]
private lemma continuous_slice1D (δ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ slice1D δ p.1 p.2) := by
  simp_rw [slice1D, sliceLen]; fun_prop
private lemma measurable_sliceProb (d : ℕ) (δ : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × ℝ ↦ sliceProb d δ p.1 p.2) := by
  have hs : MeasurableSet {q : ((Fin d → ℝ) × ℝ) × (Fin d → ℝ) |
      ∑ i : Fin d, (q.2 i - q.1.1 i) ^ 2 ≤ q.1.2} := measurableSet_le
    (Finset.measurable_sum _ fun i _ ↦ (((measurable_pi_apply i).comp measurable_snd).sub
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).pow_const 2)
    (measurable_snd.comp measurable_fst)
  simp_rw [sliceProb, Measure.real]
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs)
private lemma integrable_slice1D {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) {fa fR : α → ℝ} (ha : Measurable fa)
    (hR : Measurable fR) : Integrable (fun x ↦ slice1D δ (fa x) (fR x)) μ :=
  (integrable_bdd01 μ ((continuous_slice1D δ).measurable.comp (ha.prodMk hR)) fun x ↦ by
    have : IsProbabilityMeasure (coordUniformMeasure δ) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    rw [Function.comp_apply, ← coordUniform_quad_eq hδ]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩).congr
    (Filter.Eventually.of_forall fun _ ↦ by rw [Function.comp_apply])
private lemma integrable_sliceProb {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (d : ℕ) {δ : ℝ} (hδ : 0 < δ) {fc : α → Fin d → ℝ} {fR : α → ℝ}
    (hc : Measurable fc) (hR : Measurable fR) :
    Integrable (fun x ↦ sliceProb d δ (fc x) (fR x)) μ :=
  (integrable_bdd01 μ ((measurable_sliceProb d δ).comp (hc.prodMk hR)) fun x ↦ by
    have : IsProbabilityMeasure (coordUniformMeasure δ) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    rw [Function.comp_apply, sliceProb]; exact ⟨measureReal_nonneg, measureReal_le_one⟩).congr
    (Filter.Eventually.of_forall fun _ ↦ by rw [Function.comp_apply])
private lemma piFinSuccAbove_zero_symm_eq_cons {d : ℕ} (t : ℝ) (y : Fin d → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm (t, y) = Fin.cons t y := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [MeasurableEquiv.piFinSuccAbove]
private lemma measurableSet_quadSlice (d : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    MeasurableSet {x : Fin d → ℝ | ∑ i, (x i - c i) ^ 2 ≤ R} :=
  measurableSet_le (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).sub measurable_const).pow_const 2) measurable_const
private lemma measureReal_preimage_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {π : Measure γ}
    {e : α × β → γ} (he : MeasurePreserving e (μ.prod ν) π) {s : Set γ} (hs : MeasurableSet s) :
    π.real s = ∫ x, ν.real (Prod.mk x ⁻¹' (e ⁻¹' s)) ∂μ := by
  rw [Measure.real, ← he.measure_preimage hs.nullMeasurableSet, ← Measure.real,
    measureReal_prod_eq_integral μ ν (he.measurable hs)]
private lemma sliceProb_succ_eq_integral_head (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : Fin (d + 1) → ℝ) (R : ℝ) : sliceProb (d + 1) δ c R =
      ∫ t, sliceProb d δ (c ∘ Fin.succ) (R - (t - c 0) ^ 2) ∂(coordUniformMeasure δ) := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [sliceProb, measureReal_preimage_prod
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ coordUniformMeasure δ) 0).symm)
    (measurableSet_quadSlice (d + 1) c R)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  rw [show Prod.mk t ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm ⁻¹'
      {x | ∑ i, (x i - c i) ^ 2 ≤ R}) =
      {y : Fin d → ℝ | ∑ j, (y j - c j.succ) ^ 2 ≤ R - (t - c 0) ^ 2} by
    ext y; simp only [mem_preimage, mem_ofPred_eq, piFinSuccAbove_zero_symm_eq_cons,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; constructor <;> intro _ <;> linarith]; rfl
private lemma sliceProb_succ_eq_integral_tail (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : Fin (d + 1) → ℝ) (R : ℝ) : sliceProb (d + 1) δ c R =
      ∫ y, slice1D δ (c 0) (R - ∑ j : Fin d, (y j - c j.succ) ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ) := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ coordUniformMeasure δ) 0).symm
  rw [sliceProb, measureReal_preimage_prod (hmp.comp (Measure.measurePreserving_swap
    (μ := Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ) (ν := coordUniformMeasure δ)))
    (measurableSet_quadSlice (d + 1) c R)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [show Prod.mk y ⁻¹' (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm ∘
      Prod.swap) ⁻¹' {x | ∑ i, (x i - c i) ^ 2 ≤ R}) =
      {t : ℝ | (t - c 0) ^ 2 ≤ R - ∑ j, (y j - c j.succ) ^ 2} by
    ext t; simp only [mem_preimage, Function.comp_apply, Prod.swap_prod_mk, mem_ofPred_eq,
      piFinSuccAbove_zero_symm_eq_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    constructor <;> intro _ <;> linarith, coordUniform_quad_eq hδ]
private lemma sliceProb_anti_abs {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (c₁ c₂ : Fin d → ℝ) (R : ℝ), (∀ i : Fin d, |c₁ i - 1 / 2| ≤ |c₂ i - 1 / 2|) →
      sliceProb d δ c₂ R ≤ sliceProb d δ c₁ R := by
  induction d with
  | zero => intro c₁ c₂ R _; rw [Subsingleton.elim c₁ c₂]
  | succ d ih =>
    have : IsProbabilityMeasure (coordUniformMeasure δ) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    intro c₁ c₂ R hle; let cm : Fin (d + 1) → ℝ := Fin.cons (c₁ 0) (c₂ ∘ Fin.succ)
    refine (?_ : sliceProb (d + 1) δ c₂ R ≤ sliceProb (d + 1) δ cm R).trans ?_
    · rw [sliceProb_succ_eq_integral_tail d hδ c₂ R, sliceProb_succ_eq_integral_tail d hδ cm R]
      simp only [cm, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      exact integral_mono (integrable_slice1D _ hδ (by fun_prop) (by fun_prop))
        (integrable_slice1D _ hδ (by fun_prop) (by fun_prop)) fun _ ↦
        mul_le_mul_of_nonneg_left (sliceLen_anti_abs (hle 0)) (inv_nonneg.mpr hδ.le)
    · rw [sliceProb_succ_eq_integral_head d hδ cm R, sliceProb_succ_eq_integral_head d hδ c₁ R]
      simp only [cm, Fin.cons_zero, show cm ∘ Fin.succ = c₂ ∘ Fin.succ by ext j; simp [cm]]
      exact integral_mono (integrable_sliceProb _ d hδ (by fun_prop) (by fun_prop))
        (integrable_sliceProb _ d hδ (by fun_prop) (by fun_prop)) fun _ ↦ ih _ _ _ fun j ↦
          hle j.succ
private lemma ballCubeProb_eq_sliceProb {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ballCubeProb d δ u r = sliceProb d δ u.ofLp (r ^ 2) := by
  rw [ballCubeProb_def, Measure.real, show closedBall u r =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' {x : Fin d → ℝ | ∑ i, (x i - u i) ^ 2 ≤ r ^ 2} by
    ext x; simp only [mem_closedBall, dist_eq_norm, mem_preimage, mem_ofPred_eq,
      ← norm_sub_sq_eq_sum]; exact (sq_le_sq₀ (norm_nonneg _) hr).symm,
    (measurePreserving_ofLp_deltaCubeMeasure d hδ).measure_preimage
      (measurableSet_quadSlice d u.ofLp (r ^ 2)).nullMeasurableSet]; rfl

/-- Coordinate reflection map flipping coordinate `i` across `1 / 2`: `u_i ↦ 1 - u_i`. -/
noncomputable def reflectCoord (d : ℕ) (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update u.ofLp i (1 - u i))
theorem reflectCoord_def (d : ℕ) (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    reflectCoord d i u = WithLp.toLp 2 (Function.update u.ofLp i (1 - u i)) := by rfl
@[simp] theorem reflectCoord_apply_same (d : ℕ) (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    reflectCoord d i u i = 1 - u i := by simp [reflectCoord_def]
@[simp] theorem reflectCoord_apply_ne (d : ℕ) {i j : Fin d} (hij : j ≠ i)
    (u : EuclideanSpace ℝ (Fin d)) : reflectCoord d i u j = u j := by simp [reflectCoord_def, hij]
/-- `ballCubeProb d δ u r` decreases as each coordinate moves farther from `1 / 2`. -/
theorem ballCubeProb_anti_abs_sub_half {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u v : EuclideanSpace ℝ (Fin d)} (h : ∀ i : Fin d, |u i - 1 / 2| ≤ |v i - 1 / 2|) (r : ℝ) :
    ballCubeProb d δ v r ≤ ballCubeProb d δ u r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [ballCubeProb_of_neg d δ v hr, ballCubeProb_of_neg d δ u hr]
  · rw [ballCubeProb_eq_sliceProb hδ v hr, ballCubeProb_eq_sliceProb hδ u hr]
    exact sliceProb_anti_abs hδ u.ofLp v.ofLp (r ^ 2) h
private lemma ballCubeProb_eq_of_abs_sub_half_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u v : EuclideanSpace ℝ (Fin d)} (h : ∀ i : Fin d, |u i - 1 / 2| = |v i - 1 / 2|) (r : ℝ) :
    ballCubeProb d δ u r = ballCubeProb d δ v r :=
  le_antisymm (ballCubeProb_anti_abs_sub_half hδ (fun i ↦ (h i).symm.le) r)
    (ballCubeProb_anti_abs_sub_half hδ (fun i ↦ (h i).le) r)
/-- Reflecting any coordinate `u_i ↦ 1 - u_i` preserves `ballCubeProb d δ u r`. -/
theorem ballCubeProb_reflectCoord (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeProb d δ (reflectCoord d i u) r = ballCubeProb d δ u r := by
  refine ballCubeProb_eq_of_abs_sub_half_eq hδ (fun j ↦ ?_) r; by_cases hj : j = i
  · subst hj; rw [reflectCoord_apply_same, show 1 - u j - 1 / 2 = -(u j - 1 / 2) by ring, abs_neg]
  · rw [reflectCoord_apply_ne d hj]
/-- The cube center `constVec d (1 / 2)` maximizes `ballCubeProb d δ u r` over all `u ∈ ℝ^d`. -/
theorem ballCubeProb_le_half (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeProb d δ u r ≤ ballCubeProb d δ (constVec d (1 / 2)) r :=
  ballCubeProb_anti_abs_sub_half hδ (fun _ ↦ by simp [abs_nonneg]) r
/-- Naive `1 / 2`-centered upper bound for uniform sampling on `C_δ` (`0 < δ`). -/
theorem expectedCoverage_deltaCube_le_naive_jensen (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
      1 - (1 - ballCubeProb d δ (constVec d (1 / 2)) r) ^ n := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [expectedCoverage_deltaCube_eq d hδ n r]; refine sub_le_sub_left ?_ 1
  have hint : Integrable (fun u ↦ (1 - ballCubeProb d δ u r) ^ n)
      (EuclideanSpace.unitCubeMeasure d) := by
    simp_rw [ballCubeProb_def]; exact integrable_one_sub_closedBall_prob_pow _ _ n r
  rw [show (1 - ballCubeProb d δ (constVec d (1 / 2)) r) ^ n =
    ∫ _, (1 - ballCubeProb d δ (constVec d (1 / 2)) r) ^ n
      ∂(EuclideanSpace.unitCubeMeasure d) by simp]
  exact integral_mono (integrable_const _) hint fun u ↦
    pow_le_pow_left₀ (sub_nonneg.mpr (ballCubeProb_le_one d δ _ r))
      (sub_le_sub_left (ballCubeProb_le_half d hδ u r) 1) n
/-- Naive `1 / 2`-centered upper bound on `[0, 1]^d` (`δ = 1`). -/
theorem expectedCoverage_unitCube_le_naive_jensen (d n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d)
        (EuclideanSpace.unitCubeMeasure d) n r ≤
      1 - (1 - ballCubeProb d 1 (constVec d (1 / 2)) r) ^ n := by
  simpa [deltaCubeMeasure_one] using expectedCoverage_deltaCube_le_naive_jensen d zero_lt_one n r

/-! ### Half-cube folding law identity and sharp refined `3 / 4`-Jensen bound -/

/-- Coordinatewise folding `u_i ↦ max u_i (1 - u_i)` onto the upper half-cube `[1 / 2, 1]^d`. -/
noncomputable def foldToUpperHalf (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ max (u i) (1 - u i))
theorem foldToUpperHalf_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    foldToUpperHalf d u = WithLp.toLp 2 (fun i : Fin d ↦ max (u i) (1 - u i)) := by rfl
@[simp] theorem foldToUpperHalf_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    foldToUpperHalf d u i = max (u i) (1 - u i) := by rfl
/-- `foldToUpperHalf d` maps `[0, 1]^d` into `[1 / 2, 1]^d`. -/
theorem foldToUpperHalf_mem_upperHalfCube {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ EuclideanSpace.unitCube d) : foldToUpperHalf d u ∈ upperHalfCube d := by
  rw [mem_upperHalfCube]; intro i; have hi := EuclideanSpace.mem_unitCube_iff.mp hu i
  rw [foldToUpperHalf_apply]
  exact ⟨by linarith [max_one_sub_eq_abs (u i), abs_nonneg (u i - 1 / 2)],
    max_le hi.2 (by linarith [hi.1])⟩
private lemma measurePreserving_ofLp_upperHalfCube (d : ℕ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (lebesgueUniformOn (upperHalfCube d))
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hm := (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), lebesgueUniformOn_def,
    ProbabilityTheory.cond_apply (measurableSet_upperHalfCube d) volume,
    show upperHalfCube d ∩ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi univ s =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi univ (fun i ↦ Icc (1 / 2 : ℝ) 1 ∩ s i) by
      ext x; simp only [mem_inter_iff, mem_upperHalfCube, mem_preimage, mem_pi, mem_univ,
        forall_true_left]; exact forall_and.symm,
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun i ↦ measurableSet_Icc.inter (hs i)).nullMeasurableSet,
    volume_pi_pi, volume_upperHalfCube d,
    show (ENNReal.ofReal ((1 / 2 : ℝ) ^ d))⁻¹ = ∏ _i : Fin d, (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ by
      rw [Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow (by positivity),
        ENNReal.inv_pow], ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [ProbabilityTheory.uniformMeasure_eq_cond_Icc (1 / 2 : ℝ) 1,
      ProbabilityTheory.cond_apply measurableSet_Icc volume (s i), Real.volume_Icc,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
private lemma measurePreserving_foldCoord : MeasurePreserving (fun t : ℝ ↦ max t (1 - t))
    (coordUniformMeasure 1) (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) := by
  have hm : Measurable (fun t : ℝ ↦ max t (1 - t)) := by fun_prop
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs,
    show coordUniformMeasure 1 = volume[|Icc (1 / 2 - 1 / 2 : ℝ) (1 / 2 + 1 / 2)] from
      ProbabilityTheory.uniformMeasure_eq_cond_Icc _ _,
    ProbabilityTheory.uniformMeasure_eq_cond_Icc (1 / 2 : ℝ) 1,
    ProbabilityTheory.cond_apply measurableSet_Icc volume,
    ProbabilityTheory.cond_apply measurableSet_Icc volume, Real.volume_Icc, Real.volume_Icc,
    show (1 / 2 + 1 / 2 : ℝ) - (1 / 2 - 1 / 2) = 1 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_one, inv_one, one_mul,
    show Icc (1 / 2 - 1 / 2 : ℝ) (1 / 2 + 1 / 2) = Icc (0 : ℝ) 1 by norm_num,
    ← Icc_union_Ioc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    union_inter_distrib_right,
    measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1.2, h2.1.1])
      (measurableSet_Ioc.inter (hm hs)),
    show Icc (0 : ℝ) (1 / 2) ∩ (fun t : ℝ ↦ max t (1 - t)) ⁻¹' s =
      (fun t : ℝ ↦ 1 - t) ⁻¹' (Icc (1 / 2 : ℝ) 1 ∩ s) by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_preimage]
      constructor <;> rintro ⟨⟨_, _⟩, ht⟩ <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
        simpa [max_eq_right (by linarith : t ≤ 1 - t)] using ht,
    ((volume : Measure ℝ).measurePreserving_sub_left 1).measure_preimage
      (measurableSet_Icc.inter hs).nullMeasurableSet,
    show Ioc (1 / 2 : ℝ) 1 ∩ (fun t : ℝ ↦ max t (1 - t)) ⁻¹' s = Ioc (1 / 2 : ℝ) 1 ∩ s by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_preimage]
      exact and_congr_right fun ⟨_, _⟩ ↦ by rw [max_eq_left (by linarith)],
    inter_comm (Ioc (1 / 2 : ℝ) 1) s, ← Measure.restrict_apply hs,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_apply hs, inter_comm s, ← two_mul]
  congr 1; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by positivity), inv_inv, ENNReal.ofReal_ofNat]
/-- `foldToUpperHalf d` pushes `Unif([0, 1]^d)` forward to `Unif([1 / 2, 1]^d)`. -/
theorem measurePreserving_foldToUpperHalf (d : ℕ) :
    MeasurePreserving (foldToUpperHalf d) (EuclideanSpace.unitCubeMeasure d)
      (lebesgueUniformOn (upperHalfCube d)) := by
  have : IsProbabilityMeasure (coordUniformMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hm : Measurable (fun (y : Fin d → ℝ) (i : Fin d) ↦ max (y i) (1 - y i)) := by fun_prop
  have hpi : MeasurePreserving (fun (y : Fin d → ℝ) (i : Fin d) ↦ max (y i) (1 - y i))
      (Measure.pi fun _ : Fin d ↦ coordUniformMeasure 1)
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) :=
    ⟨hm, (Measure.pi_eq fun s hs ↦ by
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
        show (fun (y : Fin d → ℝ) (i : Fin d) ↦ max (y i) (1 - y i)) ⁻¹' Set.pi univ s =
          Set.pi univ (fun i : Fin d ↦ (fun t : ℝ ↦ max t (1 - t)) ⁻¹' s i) by ext y; simp,
        Measure.pi_pi]; exact Finset.prod_congr rfl fun i _ ↦
        measurePreserving_foldCoord.measure_preimage (hs i).nullMeasurableSet).symm⟩
  have hm_to := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have h3 : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1)
      (lebesgueUniformOn (upperHalfCube d)) :=
    ⟨hm_to, by rw [← (measurePreserving_ofLp_upperHalfCube d).map_eq, Measure.map_map hm_to
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable]; simp [Function.comp_def]⟩
  exact h3.comp (hpi.comp
    (deltaCubeMeasure_one d ▸ measurePreserving_ofLp_deltaCubeMeasure d zero_lt_one))
/-- Folding `u` into `[1 / 2, 1]^d` preserves `ballCubeProb d δ u r` (`0 < δ`). -/
theorem ballCubeProb_foldToUpperHalf (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeProb d δ (foldToUpperHalf d u) r = ballCubeProb d δ u r :=
  ballCubeProb_eq_of_abs_sub_half_eq hδ (fun i ↦ by
    rw [foldToUpperHalf_apply, max_one_sub_eq_abs, add_sub_cancel_right, abs_abs]) r
/-- Law identity of `ballCubeProb` under `Unif([0, 1]^d)` and `Unif([1 / 2, 1]^d)`. -/
theorem identDistrib_ballCubeProb_upperHalfCube (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    IdentDistrib (fun u ↦ ballCubeProb d δ u r) (fun z ↦ ballCubeProb d δ z r)
      (EuclideanSpace.unitCubeMeasure d) (lebesgueUniformOn (upperHalfCube d)) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  have hm : Measurable (fun z ↦ ballCubeProb d δ z r) := by
    simp_rw [ballCubeProb_def]; exact measurable_closedBall_prob (deltaCubeMeasure d δ) r
  refine ⟨hm.aemeasurable, hm.aemeasurable, ?_⟩
  conv_lhs => rw [show (fun u ↦ ballCubeProb d δ u r) =
      (fun z ↦ ballCubeProb d δ z r) ∘ foldToUpperHalf d from
    funext fun u ↦ (ballCubeProb_foldToUpperHalf d hδ u r).symm,
    ← Measure.map_map hm (measurePreserving_foldToUpperHalf d).measurable,
    (measurePreserving_foldToUpperHalf d).map_eq]
/-- Expectation of `ballCubeProb` over `Unif([0, 1]^d)` equals that over `Unif([1 / 2, 1]^d)`. -/
theorem integral_ballCubeProb_eq_upperHalfCube (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ∫ u, ballCubeProb d δ u r ∂(EuclideanSpace.unitCubeMeasure d) =
      ∫ z, ballCubeProb d δ z r ∂(lebesgueUniformOn (upperHalfCube d)) :=
  (identDistrib_ballCubeProb_upperHalfCube d hδ r).integral_eq
private lemma measurePreserving_sub_three_halves :
    MeasurePreserving (fun z : ℝ ↦ 3 / 2 - z)
      (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1)
      (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) := by
  have hm : Measurable (fun z : ℝ ↦ 3 / 2 - z) := by fun_prop
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, ProbabilityTheory.uniformMeasure_eq_cond_Icc (1 / 2 : ℝ) 1,
    ProbabilityTheory.cond_apply measurableSet_Icc volume,
    ProbabilityTheory.cond_apply measurableSet_Icc volume]; congr 1
  rw [show Icc (1 / 2 : ℝ) 1 ∩ (fun z : ℝ ↦ 3 / 2 - z) ⁻¹' s =
      (fun z : ℝ ↦ 3 / 2 - z) ⁻¹' (Icc (1 / 2 : ℝ) 1 ∩ s) by
    ext z; simp only [mem_inter_iff, mem_Icc, mem_preimage]; refine and_congr_left fun _ ↦ ?_
    constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩]
  exact ((volume : Measure ℝ).measurePreserving_sub_left (3 / 2)).measure_preimage
    (measurableSet_Icc.inter hs).nullMeasurableSet
private lemma integral_slice1D_upperHalf_le {δ : ℝ} (hδ : 1 / 2 ≤ δ) (R : ℝ) :
    ∫ z, slice1D δ z R ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) ≤
      slice1D δ (3 / 4) R := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hδ0 : 0 < δ := by linarith
  have hint := integrable_slice1D (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) hδ0
    (fa := fun z ↦ z) (fR := fun _ ↦ R) measurable_id measurable_const
  have hint_r := integrable_slice1D (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) hδ0
    (fa := fun z ↦ 3 / 2 - z) (fR := fun _ ↦ R) (by fun_prop) measurable_const
  have href : ∫ z, slice1D δ (3 / 2 - z) R ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) =
      ∫ z, slice1D δ z R ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) := by
    have hmap := integral_map (μ := TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1)
      measurePreserving_sub_three_halves.measurable.aemeasurable
      ((continuous_slice1D δ).comp (continuous_id.prodMk
        (continuous_const (y := R)))).aestronglyMeasurable
    rw [measurePreserving_sub_three_halves.map_eq] at hmap; exact hmap.symm
  have h2 : 2 * ∫ z, slice1D δ z R ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) ≤
      2 * slice1D δ (3 / 4) R := by
    rw [show 2 * ∫ z, slice1D δ z R ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) =
        ∫ z, (slice1D δ z R + slice1D δ (3 / 2 - z) R)
          ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) by
        rw [integral_add hint hint_r, href, two_mul],
      show 2 * slice1D δ (3 / 4) R =
        ∫ _, 2 * slice1D δ (3 / 4) R ∂(TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) by
          rw [integral_const, probReal_univ, one_smul]]
    refine integral_mono (hint.add hint_r) (integrable_const _) fun z ↦ ?_
    simp only [slice1D]; rw [← mul_add, mul_left_comm]; exact mul_le_mul_of_nonneg_left
      (sliceLen_midpoint_le hδ (Real.sqrt_nonneg R) z) (inv_nonneg.mpr hδ0.le)
  linarith
private lemma integral_upperHalf_sliceProb_le (d : ℕ) {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    ∀ R : ℝ,
      ∫ z, sliceProb d δ z R
          ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) ≤
        sliceProb d δ (fun _ ↦ 3 / 4) R := by
  have hδ0 : 0 < δ := by linarith
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  induction d with
  | zero =>
    intro R; simp_rw [show ∀ z : Fin 0 → ℝ, sliceProb 0 δ z R =
      sliceProb 0 δ (fun _ ↦ 3 / 4) R from fun z ↦ by rw [Subsingleton.elim z _]]
    rw [integral_const, probReal_univ, one_smul]
  | succ d ih =>
    intro R; have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) 0).symm
    have hint_prod := integrable_sliceProb
      ((TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1).prod
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1))
      (d + 1) hδ0 (fR := fun _ ↦ R) hmp.measurable measurable_const
    rw [← hmp.integral_comp' (fun z ↦ sliceProb (d + 1) δ z R), integral_prod _ hint_prod]
    have hm_cons : Measurable (fun z₀ : ℝ ↦
        Fin.cons (α := fun _ ↦ ℝ) z₀ (fun _ : Fin d ↦ (3 / 4 : ℝ))) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_id' (fun _ ↦ measurable_const) i
    refine (integral_mono hint_prod.integral_prod_left
      (integrable_sliceProb (TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1) (d + 1) hδ0
        (fR := fun _ ↦ R) hm_cons measurable_const) fun z₀ ↦ ?_).trans ?_
    · simp_rw [piFinSuccAbove_zero_symm_eq_cons, sliceProb_succ_eq_integral_head d hδ0,
        Fin.cons_zero, show ∀ zt : Fin d → ℝ, (Fin.cons z₀ zt) ∘ Fin.succ = zt from
          fun _ ↦ by ext j; simp]
      have hj := integrable_sliceProb
        ((Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1).prod
          (coordUniformMeasure δ))
        d hδ0 (fc := fun p ↦ p.1) (fR := fun p ↦ R - (p.2 - z₀) ^ 2) (by fun_prop) (by fun_prop)
      have hr := integrable_sliceProb (coordUniformMeasure δ) d hδ0
        (fc := fun _ ↦ fun _ ↦ 3 / 4) (fR := fun t ↦ R - (t - z₀) ^ 2) (by fun_prop) (by fun_prop)
      rw [← integral_prod _ hj, integral_prod_symm _ hj]
      exact integral_mono hj.integral_prod_right hr fun _ ↦ by dsimp only; exact ih _
    · simp_rw [sliceProb_succ_eq_integral_tail d hδ0, Fin.cons_zero, Fin.cons_succ]
      have h1d := integrable_slice1D
        ((TauCeti.Probability.uniformMeasure (1 / 2 : ℝ) 1).prod
          (Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ)) hδ0
        (fa := fun p ↦ p.1) (fR := fun p ↦ R - ∑ j : Fin d, (p.2 j - 3 / 4) ^ 2)
        (by fun_prop) (by fun_prop)
      have h34 := integrable_slice1D (Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ) hδ0
        (fa := fun _ ↦ 3 / 4) (fR := fun y ↦ R - ∑ j : Fin d, (y j - 3 / 4) ^ 2)
        (by fun_prop) (by fun_prop)
      rw [← integral_prod _ h1d, integral_prod_symm _ h1d]
      exact integral_mono h1d.integral_prod_right h34 fun _ ↦ by
        dsimp only; exact integral_slice1D_upperHalf_le hδ _
/-- For `1 / 2 ≤ δ`, the `[1 / 2, 1]^d` mean of `ballCubeProb` is at most that at `3 / 4`. -/
theorem integral_upperHalfCube_ballCubeProb_le_three_quarters (d : ℕ) {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (r : ℝ) : ∫ z, ballCubeProb d δ z r ∂(lebesgueUniformOn (upperHalfCube d)) ≤
      ballCubeProb d δ (constVec d (3 / 4)) r := by
  have hδ0 : 0 < δ := by linarith
  rcases lt_or_ge r 0 with hr | hr
  · simp_rw [ballCubeProb_of_neg d δ _ hr]; simp
  · simp_rw [ballCubeProb_eq_sliceProb hδ0 _ hr, ofLp_constVec]
    have hmp := measurePreserving_ofLp_upperHalfCube d
    have hcomp := (measurable_sliceProb d δ).comp
      (measurable_id.prodMk (measurable_const (a := r ^ 2)))
    have hmap := integral_map (μ := lebesgueUniformOn (upperHalfCube d))
      hmp.measurable.aemeasurable hcomp.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm.le.trans (integral_upperHalf_sliceProb_le d hδ (r ^ 2))
/-- For `1 / 2 ≤ δ`, the average-intersection Jensen bound is at most the `3 / 4` bound. -/
theorem average_jensen_le_refined_jensen (d : ℕ) {δ : ℝ} (hδ : 1 / 2 ≤ δ) (n : ℕ) (r : ℝ) :
    1 - (1 - ((EuclideanSpace.unitCubeMeasure d).prod (deltaCubeMeasure d δ)).real
      {p | dist p.1 p.2 ≤ r}) ^ n ≤
      1 - (1 - ballCubeProb d δ (constVec d (3 / 4)) r) ^ n := by
  have hδ0 : 0 < δ := by linarith
  have := isProbabilityMeasure_deltaCubeMeasure d hδ0
  have hle : ((EuclideanSpace.unitCubeMeasure d).prod (deltaCubeMeasure d δ)).real
      {p | dist p.1 p.2 ≤ r} ≤ ballCubeProb d δ (constVec d (3 / 4)) r := by
    rw [joint_dist_prob_eq_integral]; simp_rw [← ballCubeProb_def]
    rw [integral_ballCubeProb_eq_upperHalfCube d hδ0 r]
    exact integral_upperHalfCube_ballCubeProb_le_three_quarters d hδ r
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (ballCubeProb_le_one d δ _ r))
    (sub_le_sub_left hle 1) n) 1
/-- Sharp refined `3 / 4`-centered Jensen upper bound on `C_δ` when `1 / 2 ≤ δ`. -/
theorem expectedCoverage_deltaCube_le_refined_jensen (d : ℕ) {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
      1 - (1 - ballCubeProb d δ (constVec d (3 / 4)) r) ^ n :=
  (expectedCoverage_deltaCube_le_average_jensen d (by linarith) n r).trans
    (average_jensen_le_refined_jensen d hδ n r)
/-- Refined `3 / 4`-centered Jensen upper bound on `[0, 1]^d` (`δ = 1`). -/
theorem expectedCoverage_unitCube_le_refined_jensen (d n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (EuclideanSpace.unitCubeMeasure d) n r ≤
      1 - (1 - ballCubeProb d 1 (constVec d (3 / 4)) r) ^ n := by
  simpa only [deltaCubeMeasure_one] using
    expectedCoverage_deltaCube_le_refined_jensen d (by norm_num : (1 / 2 : ℝ) ≤ 1) n r

/-! ### Ordering chain, analytical observations, and `δ < 1 / 2` counterexample -/

/-- For `0 < δ`, the `3 / 4`-centered Jensen bound is at most the `1 / 2`-centered bound. -/
theorem refined_jensen_le_naive_jensen (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (r : ℝ) :
    1 - (1 - ballCubeProb d δ (constVec d (3 / 4)) r) ^ n ≤
      1 - (1 - ballCubeProb d δ (constVec d (1 / 2)) r) ^ n :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (ballCubeProb_le_one d δ _ r))
    (sub_le_sub_left (ballCubeProb_le_half d hδ (constVec d (3 / 4)) r) 1) n) 1
/-- Complete ordering chain of the three Jensen upper bounds when `1 / 2 ≤ δ`. -/
theorem jensen_bounds_chain (d : ℕ) {δ : ℝ} (hδ : 1 / 2 ≤ δ) (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
      1 - (1 - ((EuclideanSpace.unitCubeMeasure d).prod (deltaCubeMeasure d δ)).real
        {p | dist p.1 p.2 ≤ r}) ^ n ∧
    1 - (1 - ((EuclideanSpace.unitCubeMeasure d).prod (deltaCubeMeasure d δ)).real
      {p | dist p.1 p.2 ≤ r}) ^ n ≤
      1 - (1 - ballCubeProb d δ (constVec d (3 / 4)) r) ^ n ∧
    1 - (1 - ballCubeProb d δ (constVec d (3 / 4)) r) ^ n ≤
      1 - (1 - ballCubeProb d δ (constVec d (1 / 2)) r) ^ n :=
  ⟨expectedCoverage_deltaCube_le_average_jensen d (by linarith) n r,
    average_jensen_le_refined_jensen d hδ n r, refined_jensen_le_naive_jensen d (by linarith) n r⟩
private lemma closedBall_constVec_half_subset_deltaCube (d : ℕ) {δ r : ℝ} (hr : r ≤ δ / 2) :
    closedBall (constVec d (1 / 2)) r ⊆ deltaCube d δ := by
  rcases lt_or_ge r 0 with hrneg | hr0
  · rw [closedBall_eq_empty.mpr hrneg]; exact empty_subset _
  · intro x hx; rw [mem_deltaCube]; intro i; rw [mem_closedBall, dist_eq_norm] at hx
    have hsq : (x i - 1 / 2) ^ 2 ≤ r ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - 1 / 2)) (Finset.mem_univ i)).trans
        ((norm_sub_constVec_sq x (1 / 2)).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hx 2))
    have habs : |x i - 1 / 2| ≤ r := by simpa only [abs_of_nonneg hr0] using sq_le_sq.mp hsq
    rw [abs_sub_le_iff] at habs; exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
/-- Any closed ball of radius `r ≤ 1 / 2` centered at `(1 / 2, ..., 1 / 2)` lies in `[0, 1]^d`. -/
theorem closedBall_constVec_half_subset_unitCube (d : ℕ) {r : ℝ} (hr : r ≤ 1 / 2) :
    closedBall (constVec d (1 / 2)) r ⊆ EuclideanSpace.unitCube d :=
  deltaCube_one d ▸ closedBall_constVec_half_subset_deltaCube d (by linarith)
/-- For `0 ≤ r ≤ 1 / 2`, `P_X(‖1 / 2 - X‖ ≤ r) = V_d r^d` on `[0, 1]^d`. -/
theorem ballCubeProb_one_half_eq_unitBallVolume (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ballCubeProb d 1 (constVec d (1 / 2)) r = EuclideanSpace.unitBallVolume d * r ^ d := by
  rw [ballCubeProb_def, deltaCubeMeasure_one, ← lebesgueUniformOn_unitCube,
    lebesgueUniformOn_real_of_subset (EuclideanSpace.measurableSet_unitCube d)
      (closedBall_constVec_half_subset_unitCube d hr),
    volumeReal_closedBall_eq _ hr0, volumeReal_unitCube, div_one]
/-- For `0 ≤ r ≤ 1 / 2`, the naive Jensen bound on `[0, 1]^d` equals `1 - (1 - V_d r^d)^n`. -/
theorem naive_jensen_unitCube_eq_of_le_half (d n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    1 - (1 - ballCubeProb d 1 (constVec d (1 / 2)) r) ^ n =
      1 - (1 - EuclideanSpace.unitBallVolume d * r ^ d) ^ n := by
  rw [ballCubeProb_one_half_eq_unitBallVolume d hr0 hr]
/-- Normalized ball-cube intersection ratio `P_X(‖U - X‖ ≤ r) / (V_d r^d)` on `[0, 1]^d`. -/
noncomputable def normalizedBallCubeRatio (d : ℕ) (r : ℝ) (U : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ballCubeProb d 1 U r / (EuclideanSpace.unitBallVolume d * r ^ d)
theorem normalizedBallCubeRatio_def (d : ℕ) (r : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    normalizedBallCubeRatio d r U =
      ballCubeProb d 1 U r / (EuclideanSpace.unitBallVolume d * r ^ d) := by rfl
/-- For `0 < r`, the normalized ball-cube intersection ratio is nonnegative. -/
theorem normalizedBallCubeRatio_nonneg (d : ℕ) {r : ℝ} (hr : 0 < r)
    (U : EuclideanSpace ℝ (Fin d)) : 0 ≤ normalizedBallCubeRatio d r U :=
  div_nonneg (ballCubeProb_nonneg d 1 U r)
    (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos hr d)).le
/-- For `0 < r`, the normalized ball-cube intersection ratio is at most `1`. -/
theorem normalizedBallCubeRatio_le_one (d : ℕ) {r : ℝ} (hr : 0 < r)
    (U : EuclideanSpace ℝ (Fin d)) : normalizedBallCubeRatio d r U ≤ 1 := by
  rw [normalizedBallCubeRatio_def,
    div_le_one (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos hr d)),
    ballCubeProb_def, deltaCubeMeasure_one, ← lebesgueUniformOn_unitCube,
    lebesgueUniformOn_real_apply (EuclideanSpace.measurableSet_unitCube d),
    volumeReal_unitCube, div_one, ← volumeReal_closedBall_eq U hr.le]
  exact measureReal_mono inter_subset_right
    (by rw [volume_closedBall_eq U hr.le]; exact ENNReal.ofReal_ne_top)
/-- When `closedBall U r ⊆ EuclideanSpace.unitCube d` and `0 < r`, the ratio equals `1`. -/
theorem normalizedBallCubeRatio_eq_one_of_subset (d : ℕ) {r : ℝ} (hr : 0 < r)
    {U : EuclideanSpace ℝ (Fin d)} (hsub : closedBall U r ⊆ EuclideanSpace.unitCube d) :
    normalizedBallCubeRatio d r U = 1 := by
  rw [normalizedBallCubeRatio_def, ballCubeProb_def, deltaCubeMeasure_one,
    ← lebesgueUniformOn_unitCube,
    lebesgueUniformOn_real_of_subset (EuclideanSpace.measurableSet_unitCube d) hsub,
    volumeReal_unitCube, div_one, volumeReal_closedBall_eq U hr.le,
    div_self (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos hr d)).ne']
/-- When `closedBall U r ⊄ EuclideanSpace.unitCube d` and `0 < r`, the ratio is `< 1`. -/
theorem normalizedBallCubeRatio_lt_one_of_not_subset (d : ℕ) {r : ℝ} (hr : 0 < r)
    {U : EuclideanSpace ℝ (Fin d)} (hnot : ¬ closedBall U r ⊆ EuclideanSpace.unitCube d) :
    normalizedBallCubeRatio d r U < 1 := by
  obtain ⟨x, hx_ball, hx_not⟩ := Set.not_subset.mp hnot
  have hopen : IsOpen (EuclideanSpace.unitCube d)ᶜ :=
    (EuclideanSpace.isClosed_unitCube d).isOpen_compl
  have hpos := (hopen.inter isOpen_ball).measure_pos volume
    (mem_closure_iff.mp ((closure_ball U hr.ne').symm ▸ hx_ball)
      (EuclideanSpace.unitCube d)ᶜ hopen hx_not)
  have hfin : volume (closedBall U r) ≠ ∞ := by
    rw [volume_closedBall_eq U hr.le]; exact ENNReal.ofReal_ne_top
  have hfin_i : volume (EuclideanSpace.unitCube d ∩ closedBall U r) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
  have hlt : volume (EuclideanSpace.unitCube d ∩ closedBall U r) < volume (closedBall U r) := by
    rw [inter_comm]
    conv_rhs => rw [← measure_inter_add_sdiff (μ := volume) (closedBall U r)
      (EuclideanSpace.measurableSet_unitCube d)]
    exact ENNReal.lt_add_right (by simpa [inter_comm] using hfin_i)
      (hpos.trans_le (measure_mono (t := closedBall U r \ EuclideanSpace.unitCube d)
        fun _ hy ↦ ⟨ball_subset_closedBall hy.2, hy.1⟩)).ne'
  rw [normalizedBallCubeRatio_def,
    div_lt_one (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos hr d)),
    ballCubeProb_def, deltaCubeMeasure_one, ← lebesgueUniformOn_unitCube,
    lebesgueUniformOn_real_apply (EuclideanSpace.measurableSet_unitCube d),
    volumeReal_unitCube, div_one, ← volumeReal_closedBall_eq U hr.le,
    Measure.real, Measure.real]
  exact (ENNReal.toReal_lt_toReal hfin_i hfin).mpr hlt
/-- For `1 ≤ d`, `δ = 1`, `r = 1 / 2`, the `3 / 4` Jensen bound is strictly `<` the `1 / 2` one. -/
theorem refined_jensen_lt_naive_jensen_at_half {d : ℕ} (hd : 1 ≤ d) (n : ℕ) [NeZero n] :
    1 - (1 - ballCubeProb d 1 (constVec d (3 / 4)) (1 / 2)) ^ n <
      1 - (1 - ballCubeProb d 1 (constVec d (1 / 2)) (1 / 2)) ^ n := by
  have hnot : ¬ closedBall (constVec d (3 / 4)) (1 / 2) ⊆ EuclideanSpace.unitCube d := by
    intro hsub; let i0 : Fin d := ⟨0, hd⟩
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (Function.update (fun _ : Fin d ↦ (3 / 4 : ℝ)) i0 (5 / 4))
    have hy : y ∈ closedBall (constVec d (3 / 4)) (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_sub_constVec_sq, Finset.sum_eq_single i0
        (fun j _ hj ↦ by simp [y, hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [y]; norm_num
    have hyc := EuclideanSpace.mem_unitCube_iff.mp (hsub hy) i0
    simp [y] at hyc; linarith [hyc.2]
  have hrat := normalizedBallCubeRatio_lt_one_of_not_subset d (by positivity) hnot
  rw [normalizedBallCubeRatio_def,
    div_lt_one (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos (by positivity) d)),
    ← ballCubeProb_one_half_eq_unitBallVolume d (by positivity) le_rfl] at hrat
  exact sub_lt_sub_left (pow_lt_pow_left₀ (sub_lt_sub_left hrat 1)
    (sub_nonneg.mpr (ballCubeProb_le_one d 1 _ _)) (NeZero.ne n)) 1
private lemma expectedCoverage_deltaCube_pos (d : ℕ) {δ r : ℝ} (hδ : 0 < δ) (n : ℕ) [NeZero n]
    (hr : 0 < r) :
    0 < expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ; let ρ := min (1 / 2) (min (δ / 2) (r / 2))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall (constVec d (1 / 2)) ρ
  have hpos {δ' : ℝ} (hδ' : 0 < δ') (hsub : ρ ≤ δ' / 2) : 0 < (deltaCubeMeasure d δ').real B := by
    rw [deltaCubeMeasure_def, lebesgueUniformOn_real_of_subset (measurableSet_deltaCube d δ')
      (closedBall_constVec_half_subset_deltaCube d hsub),
      volumeReal_closedBall_eq _ hρ.le, volumeReal_deltaCube d hδ'.le]
    exact div_pos (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos hρ d)) (pow_pos hδ' d)
  have hsub : B ×ˢ Set.pi univ (fun _ : Fin n ↦ B) ⊆ {p | designDist p.1 p.2 ≤ r} := by
    rintro ⟨u, pts⟩ ⟨hu, hpts⟩; have hρr : ρ ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have htri := dist_triangle_right u (pts 0) (constVec d (1 / 2))
    exact (designDist_le u pts 0).trans
      (by linarith [mem_closedBall.mp hu, mem_closedBall.mp (hpts 0 (mem_univ 0))])
  rw [expectedCoverage_def, ← deltaCubeMeasure_one d]
  refine (?_ : 0 < ((deltaCubeMeasure d 1).prod (Measure.pi fun _ : Fin n ↦ deltaCubeMeasure d δ)
    ).real (B ×ˢ Set.pi univ (fun _ : Fin n ↦ B))).trans_le (measureReal_mono hsub)
  rw [measureReal_prod_prod, show (Measure.pi fun _ : Fin n ↦ deltaCubeMeasure d δ).real
      (univ.pi fun _ ↦ B) = ((deltaCubeMeasure d δ).real B) ^ n by
        simp [Measure.real, Measure.pi_pi]]
  exact mul_pos (hpos zero_lt_one (min_le_left _ _))
    (pow_pos (hpos hδ ((min_le_right _ _).trans (min_le_left _ _))) n)
/-- At `d = 50`, `δ = 2 / 5`, `r = 3 / 10`, `ballCubeProb` at `(3 / 4, ..., 3 / 4)` is `0`. -/
theorem ballCubeProb_counterexample_eq_zero :
    ballCubeProb 50 (2 / 5) (constVec 50 (3 / 4)) (3 / 10) = 0 := by
  have hdisj : deltaCube 50 (2 / 5) ∩ closedBall (constVec 50 (3 / 4)) (3 / 10) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_deltaCube, mem_closedBall, dist_eq_norm,
      mem_empty_iff_false, iff_false, not_and]; intro hx hball
    have hsum : (1 / 8 : ℝ) ≤ ‖x - constVec 50 (3 / 4)‖ ^ 2 := by
      rw [norm_sub_constVec_sq, show (1 / 8 : ℝ) = ∑ _i : Fin 50, (1 / 400 : ℝ) by norm_num]
      exact Finset.sum_le_sum fun i _ ↦ by have hi := (hx i).2; nlinarith
    linarith [pow_le_pow_left₀ (norm_nonneg _) hball 2]
  rw [ballCubeProb_def, deltaCubeMeasure_def,
    lebesgueUniformOn_real_apply (measurableSet_deltaCube 50 _),
    hdisj, measureReal_empty, zero_div]
/-- Counterexample showing the `3 / 4` Jensen bound fails for `0 < δ < 1 / 2` (`δ = 2 / 5`). -/
theorem counterexample_refined_jensen_lt_half (n : ℕ) [NeZero n] :
    1 - (1 - ballCubeProb 50 (2 / 5) (constVec 50 (3 / 4)) (3 / 10)) ^ n <
      expectedCoverage (EuclideanSpace.unitCubeMeasure 50)
        (deltaCubeMeasure 50 (2 / 5)) n (3 / 10) := by
  rw [ballCubeProb_counterexample_eq_zero]
  norm_num
  exact expectedCoverage_deltaCube_pos 50 (by positivity) n (by positivity)

end Papers.arxiv_2208_11542
