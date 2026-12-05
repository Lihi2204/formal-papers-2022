module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.Norms
public import Papers.lipics_itcs_2022_22.LTFNoiseStability
public import Papers.lipics_itcs_2022_22.PerturbedLTF
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzSmoothing
import CslibFrontier.Foundations.BooleanAnalysis.Invariance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Regular Halfspace Invariance and Agreement of Correlated Regular LTFs (Lemma 2.13)

This module formalizes 2D regular halfspace invariance and Section 2.6, Lemma 2.13 of
Bhattiprolu–Lee–Tulsiani (ITCS 2022):

* **2D regular halfspace invariance**: for unit vectors `u, v` with `‖u‖_{ℓ_∞}, ‖v‖_{ℓ_∞} ≤ δ`,
  `Pr[⟨u, x⟩ ≥ 0 ∧ ⟨v, x⟩ ≤ 0] ≤ arccos(⟨u, v⟩) / (2 π) + 14 δ^(1/6)`.
* **Counterexample to the literal constant `4 √2` in Lemma 2.13**: antipodal odd-length regular
  vectors `b = -a` of norm `1 / (4 π)` disagree with probability `1`, whereas
  `4 √2 ‖a - b‖_{ℓ_2} = 2 √2 / π < 0.901 < 1`.
* **Repaired Lemma 2.13**: replacing `4 √2` by the sharp Jordan-inequality constant `2 π` yields
  `Pr[sgn(⟨a, x⟩) ≠ sgn(⟨b, x⟩)] ≤ 2 π ‖a - b‖_{ℓ_2} + 45 ε^(1/6)`.

## Main results

* `Papers.lipics_itcs_2022_22.halfspace_inter_invariance_le`: 2D regular halfspace invariance.
* `Papers.lipics_itcs_2022_22.lemma_2_13_literal_counterexample`: counterexample to the literal
  constant `4 √2` in Lemma 2.13.
* `Papers.lipics_itcs_2022_22.regularLTF_disagreement_le`: repaired Lemma 2.13 with sharp
  constant `2 π`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset MeasureTheory ProbabilityTheory Real Set
open Cslib.BitString
open scoped BigOperators NNReal ENNReal Topology RealInnerProductSpace Interval

private lemma abs_coord_le_top {ι : Type*} [Fintype ι] {a : ι → ℝ} {ε : ℝ}
    (h : ellPNorm ⊤ a ≤ ε) (i : ι) : |a i| ≤ ε := by
  rw [ellPNorm_top] at h
  exact (show |a i| ≤ ‖a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i).trans h

private lemma unit_smul_ellPNorm_two {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : 0 < ellPNorm 2 a) :
    ellPNorm 2 ((ellPNorm 2 a)⁻¹ • a) = 1 := by
  rw [ellPNorm_two]
  have hsum : ∑ i, a i ^ 2 = ellPNorm 2 a ^ 2 := by
    rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have h1 : ∑ i, ((ellPNorm 2 a)⁻¹ • a) i ^ 2 = (ellPNorm 2 a)⁻¹ ^ 2 * ∑ i, a i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [h1, hsum, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha.ne'), Real.sqrt_one]

private lemma unit_smul_ellPNorm_top_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {ε : ℝ}
    (ha : 0 < ellPNorm 2 a) (ha_inf : ellPNorm ⊤ a ≤ ε) :
    ellPNorm ⊤ ((ellPNorm 2 a)⁻¹ • a) ≤ ε / ellPNorm 2 a := by
  rw [ellPNorm_top] at ha_inf ⊢
  rw [pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg a).trans ha_inf) ha.le)]
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ha,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    ((show |a i| ≤ ‖a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i).trans ha_inf) ha.le

/-! ### Part 1: 2D Regular Halfspace Invariance -/

private noncomputable def smoothStep (h : ℝ) : ℝ → ℝ :=
  (Real.movingAverage h)^[3] fun s => max 0 (min 1 ((4 * h - s) / h))

private lemma lipschitzWith_smoothRamp {h : ℝ} (hh : 0 < h) :
    LipschitzWith h⁻¹.toNNReal fun s : ℝ => max 0 (min 1 ((4 * h - s) / h)) := by
  have haff : LipschitzWith h⁻¹.toNNReal fun s : ℝ => (4 * h - s) / h :=
    LipschitzWith.of_dist_le_mul fun s s' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hh).le, div_sub_div_same,
        abs_div, abs_of_pos hh, show 4 * h - s - (4 * h - s') = -(s - s') by ring, abs_neg,
        div_eq_inv_mul]
  exact (haff.const_min 1).const_max 0

private lemma contDiff_smoothStep (h : ℝ) : ContDiff ℝ 3 (smoothStep h) :=
  Real.contDiff_iterate_movingAverage (by fun_prop) 3

private lemma smoothStep_mem_Icc {h : ℝ} (hh : 0 < h) (s : ℝ) :
    smoothStep h s ∈ Icc (0 : ℝ) 1 :=
  Real.iterate_movingAverage_mem_Icc (lipschitzWith_smoothRamp hh).continuous hh 3
    fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma smoothStep_eq_one_of_nonpos {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ≤ 0) :
    smoothStep h s = 1 := by
  refine le_antisymm (smoothStep_mem_Icc hh s).2
    (Real.iterate_movingAverage_mem_Icc (a := 1) (b := 1)
      (lipschitzWith_smoothRamp hh).continuous hh 3 fun t ht => ?_).1
  have ht2 : t ≤ s + 3 * h := by simpa using ht.2
  have h1 : 1 ≤ (4 * h - t) / h := by rw [le_div_iff₀ hh]; nlinarith
  simp [min_eq_left h1]

private lemma smoothStep_eq_zero_of_ge {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 4 * h ≤ s) :
    smoothStep h s = 0 := by
  refine le_antisymm (Real.iterate_movingAverage_mem_Icc (a := 0) (b := 0)
    (lipschitzWith_smoothRamp hh).continuous hh 3 fun t ht => ?_).2 (smoothStep_mem_Icc hh s).1
  have h0 : (4 * h - t) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hh.le
  simp [min_eq_right (h0.trans zero_le_one), h0]

private lemma abs_iteratedDeriv_smoothStep_le {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : k < 3) (s : ℝ) :
    |iteratedDeriv (k + 1) (smoothStep h) s| ≤ 2 ^ k / h ^ (k + 1) := by
  refine ((lipschitzWith_smoothRamp hh).abs_iteratedDeriv_iterate_movingAverage_le
      hh hk s).trans_eq ?_
  rw [Real.coe_toNNReal _ (inv_pos.2 hh).le]
  field_simp
  ring

private lemma iteratedDeriv_comp_affine {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (c d : ℝ) (x : ℝ) :
    iteratedDeriv n (fun z => f (c + d * z)) x = d ^ n * iteratedDeriv n f (c + d * x) := by
  have h1 : iteratedDeriv n (fun z => (fun y => f (c + y)) (d * z)) x =
      d ^ n * iteratedDeriv n (fun y => f (c + y)) (d * x) :=
    congrFun (iteratedDeriv_comp_const_mul (f := fun y => f (c + y))
      (hf.comp (contDiff_const.add contDiff_id)) d) x
  rw [h1, iteratedDeriv_comp_const_add]

private lemma abs_iteratedDeriv_three_prod_smoothStep_le {h : ℝ} (hh : 0 < h)
    (c₁ d₁ c₂ d₂ z : ℝ) :
    |iteratedDeriv 3 (fun s => smoothStep h (c₁ + d₁ * s) * smoothStep h (c₂ + d₂ * s)) z| ≤
      10 * (|d₁| ^ 3 + |d₂| ^ 3) / h ^ 3 := by
  let f₁ : ℝ → ℝ := fun s => smoothStep h (c₁ + d₁ * s)
  let f₂ : ℝ → ℝ := fun s => smoothStep h (c₂ + d₂ * s)
  have hf₁ : ContDiffAt ℝ 3 f₁ z :=
    ((contDiff_smoothStep h).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
  have hf₂ : ContDiffAt ℝ 3 f₂ z :=
    ((contDiff_smoothStep h).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
  change |iteratedDeriv 3 (f₁ * f₂) z| ≤ _
  rw [iteratedDeriv_mul hf₁ hf₂]
  have hsum : ∑ k ∈ range 4, (Nat.choose 3 k : ℝ) * iteratedDeriv k f₁ z *
        iteratedDeriv (3 - k) f₂ z =
      f₁ z * iteratedDeriv 3 f₂ z + 3 * iteratedDeriv 1 f₁ z * iteratedDeriv 2 f₂ z +
        3 * iteratedDeriv 2 f₁ z * iteratedDeriv 1 f₂ z + iteratedDeriv 3 f₁ z * f₂ z := by
    simp [Finset.sum_range_succ, Nat.choose]
  rw [hsum]
  have hb0 (c d : ℝ) : |smoothStep h (c + d * z)| ≤ 1 := by
    have hm := smoothStep_mem_Icc hh (c + d * z)
    rw [abs_of_nonneg hm.1]; exact hm.2
  have hb (c d : ℝ) (k : ℕ) (hk : k < 3) :
      |iteratedDeriv (k + 1) (fun s => smoothStep h (c + d * s)) z| ≤
        2 ^ k * |d| ^ (k + 1) / h ^ (k + 1) := by
    have hcd : ContDiff ℝ (k + 1 : ℕ) (smoothStep h) :=
      (contDiff_smoothStep h).of_le (by exact_mod_cast Nat.succ_le_of_lt hk)
    rw [iteratedDeriv_comp_affine hcd, abs_mul, abs_pow]
    have := abs_iteratedDeriv_smoothStep_le hh hk (c + d * z)
    calc |d| ^ (k + 1) * |iteratedDeriv (k + 1) (smoothStep h) (c + d * z)|
        ≤ |d| ^ (k + 1) * (2 ^ k / h ^ (k + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ k * |d| ^ (k + 1) / h ^ (k + 1) := by ring
  have hf1_0 : |f₁ z| ≤ 1 := hb0 c₁ d₁
  have hf2_0 : |f₂ z| ≤ 1 := hb0 c₂ d₂
  have hf1_1 : |iteratedDeriv 1 f₁ z| ≤ |d₁| / h := by simpa using hb c₁ d₁ 0 (by omega)
  have hf2_1 : |iteratedDeriv 1 f₂ z| ≤ |d₂| / h := by simpa using hb c₂ d₂ 0 (by omega)
  have hf1_2 : |iteratedDeriv 2 f₁ z| ≤ 2 * |d₁| ^ 2 / h ^ 2 := by
    simpa using hb c₁ d₁ 1 (by omega)
  have hf2_2 : |iteratedDeriv 2 f₂ z| ≤ 2 * |d₂| ^ 2 / h ^ 2 := by
    simpa using hb c₂ d₂ 1 (by omega)
  have hf1_3 : |iteratedDeriv 3 f₁ z| ≤ 4 * |d₁| ^ 3 / h ^ 3 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb c₁ d₁ 2 (by omega)
  have hf2_3 : |iteratedDeriv 3 f₂ z| ≤ 4 * |d₂| ^ 3 / h ^ 3 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb c₂ d₂ 2 (by omega)
  have ht1 : |f₁ z * iteratedDeriv 3 f₂ z| ≤ 4 * |d₂| ^ 3 / h ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul hf1_0 hf2_3 (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have ht2 : |3 * iteratedDeriv 1 f₁ z * iteratedDeriv 2 f₂ z| ≤
      6 * |d₁| * |d₂| ^ 2 / h ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |iteratedDeriv 1 f₁ z| * |iteratedDeriv 2 f₂ z|
        ≤ 3 * (|d₁| / h) * (2 * |d₂| ^ 2 / h ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf1_1 (by norm_num)) hf2_2
            (abs_nonneg _) (by positivity)
      _ = 6 * |d₁| * |d₂| ^ 2 / h ^ 3 := by ring
  have ht3 : |3 * iteratedDeriv 2 f₁ z * iteratedDeriv 1 f₂ z| ≤
      6 * |d₁| ^ 2 * |d₂| / h ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |iteratedDeriv 2 f₁ z| * |iteratedDeriv 1 f₂ z|
        ≤ 3 * (2 * |d₁| ^ 2 / h ^ 2) * (|d₂| / h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf1_2 (by norm_num)) hf2_1
            (abs_nonneg _) (by positivity)
      _ = 6 * |d₁| ^ 2 * |d₂| / h ^ 3 := by ring
  have ht4 : |iteratedDeriv 3 f₁ z * f₂ z| ≤ 4 * |d₁| ^ 3 / h ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hf1_3 hf2_0 (abs_nonneg _) (by positivity)).trans (by ring_nf; rfl)
  have hamgm : |d₁| ^ 2 * |d₂| + |d₁| * |d₂| ^ 2 ≤ |d₁| ^ 3 + |d₂| ^ 3 := by
    nlinarith [sq_nonneg (|d₁| - |d₂|), abs_nonneg d₁, abs_nonneg d₂]
  have htri1 := abs_add_le (f₁ z * iteratedDeriv 3 f₂ z +
    3 * iteratedDeriv 1 f₁ z * iteratedDeriv 2 f₂ z +
    3 * iteratedDeriv 2 f₁ z * iteratedDeriv 1 f₂ z) (iteratedDeriv 3 f₁ z * f₂ z)
  have htri2 := abs_add_le (f₁ z * iteratedDeriv 3 f₂ z +
    3 * iteratedDeriv 1 f₁ z * iteratedDeriv 2 f₂ z)
    (3 * iteratedDeriv 2 f₁ z * iteratedDeriv 1 f₂ z)
  have htri3 := abs_add_le (f₁ z * iteratedDeriv 3 f₂ z)
    (3 * iteratedDeriv 1 f₁ z * iteratedDeriv 2 f₂ z)
  have hsum_le : 4 * |d₂| ^ 3 / h ^ 3 + 6 * |d₁| * |d₂| ^ 2 / h ^ 3 +
      6 * |d₁| ^ 2 * |d₂| / h ^ 3 + 4 * |d₁| ^ 3 / h ^ 3 ≤
      10 * (|d₁| ^ 3 + |d₂| ^ 3) / h ^ 3 := by
    rw [show 4 * |d₂| ^ 3 / h ^ 3 + 6 * |d₁| * |d₂| ^ 2 / h ^ 3 +
        6 * |d₁| ^ 2 * |d₂| / h ^ 3 + 4 * |d₁| ^ 3 / h ^ 3 =
        (4 * (|d₁| ^ 3 + |d₂| ^ 3) + 6 * (|d₁| ^ 2 * |d₂| + |d₁| * |d₂| ^ 2)) / h ^ 3 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

private lemma measureReal_gauss_halfspace_inter {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (hu : ellPNorm 2 u = 1) (hv : ellPNorm 2 v = 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {ω : ι → ℝ | 0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0} ≤
      arccos (u ⬝ᵥ v) / (2 * π) := by
  set u' : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  set v' : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hu' : ‖u'‖ = 1 := by
    rw [← sqrt_dotProduct_self_eq_norm, dotProduct]
    have h := ellPNorm_two u; rw [hu] at h
    simpa [sq] using h.symm
  have hv' : ‖v'‖ = 1 := by
    rw [← sqrt_dotProduct_self_eq_norm, dotProduct]
    have h := ellPNorm_two v; rw [hv] at h
    simpa [sq] using h.symm
  have huv_in : ⟪u', v'⟫ = u ⬝ᵥ v := by
    simp [u', v', EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hshep := measureReal_stdGaussian_zero_mem_uIoc_eq_arccos hu' hv'
  rw [huv_in] at hshep
  let E := EuclideanSpace ℝ ι
  have hmu' : Measurable (fun x : E => ⟪u', x⟫) :=
    (Continuous.inner continuous_const continuous_id).measurable
  have hmv' : Measurable (fun x : E => ⟪v', x⟫) :=
    (Continuous.inner continuous_const continuous_id).measurable
  let A : Set E := {x | ⟪v', x⟫ < 0 ∧ 0 ≤ ⟪u', x⟫}
  let B : Set E := {x | ⟪u', x⟫ < 0 ∧ 0 ≤ ⟪v', x⟫}
  have hAm : MeasurableSet A :=
    (measurableSet_lt hmv' measurable_const).inter (measurableSet_le measurable_const hmu')
  have hBm : MeasurableSet B :=
    (measurableSet_lt hmu' measurable_const).inter (measurableSet_le measurable_const hmv')
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hA hB => by linarith [hA.2, hB.1]
  have hunion : A ∪ B = {x : E | (0 : ℝ) ∈ Ι ⟪u', x⟫ ⟪v', x⟫} := by
    ext x
    simp only [mem_union, A, B, mem_ofPred_eq, mem_uIoc]
    tauto
  have hsum_AB : (stdGaussian E).real A + (stdGaussian E).real B = arccos (u ⬝ᵥ v) / π := by
    rw [← measureReal_union hdisj hBm, hunion, hshep]
  have hnull (w : E) (hw : ‖w‖ = 1) : (stdGaussian E).real {x | ⟪w, x⟫ = 0} = 0 := by
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    have h := stdGaussian_inner_mem_le hw0 (measurableSet_singleton (0 : ℝ))
    simp only [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at h
    rw [measureReal_def, show {x : E | ⟪w, x⟫ = 0} = {x : E | ⟪w, x⟫ ∈ ({0} : Set ℝ)} from rfl,
      h, ENNReal.toReal_zero]
  have hsym_E : (stdGaussian E).map (fun x : E => -x) = stdGaussian E := by
    have hmp := measurePreserving_toLp_pi_gaussianReal ι
    have hpi_neg : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun ω : ι → ℝ => -ω) =
        Measure.pi fun _ : ι => gaussianReal 0 1 := by
      have hmap := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
        (f := fun _ (s : ℝ) => -s) (fun _ => measurable_neg.aemeasurable)
      change (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x i => -x i) = _
      simpa [gaussianReal_zero_map_neg] using hmap
    have hcomm : (fun x : E => -x) ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ (fun ω : ι → ℝ => -ω) := rfl
    rw [← hmp.map_eq, Measure.map_map measurable_neg hmp.measurable, hcomm,
      ← Measure.map_map hmp.measurable measurable_neg, hpi_neg]
  have hA_eq_B : (stdGaussian E).real A = (stdGaussian E).real B := by
    have h1 : (stdGaussian E).real A ≤ (stdGaussian E).real B := by
      have hpre : (fun x : E => -x) ⁻¹' A ⊆ B ∪ {x | ⟪u', x⟫ = 0} := by
        intro x hx
        simp only [Set.mem_preimage, A, mem_ofPred_eq, inner_neg_right] at hx
        by_cases hu0 : ⟪u', x⟫ = 0
        · exact Or.inr hu0
        · exact Or.inl ⟨lt_of_le_of_ne (by linarith) hu0, by linarith⟩
      calc (stdGaussian E).real A
          = ((stdGaussian E).map (fun x : E => -x)).real A := by rw [hsym_E]
        _ = (stdGaussian E).real ((fun x : E => -x) ⁻¹' A) :=
            map_measureReal_apply measurable_neg hAm
        _ ≤ (stdGaussian E).real (B ∪ {x | ⟪u', x⟫ = 0}) := measureReal_mono hpre
        _ ≤ (stdGaussian E).real B + (stdGaussian E).real {x | ⟪u', x⟫ = 0} :=
            measureReal_union_le _ _
        _ = (stdGaussian E).real B := by rw [hnull u' hu', add_zero]
    have h2 : (stdGaussian E).real B ≤ (stdGaussian E).real A := by
      have hpre : (fun x : E => -x) ⁻¹' B ⊆ A ∪ {x | ⟪v', x⟫ = 0} := by
        intro x hx
        simp only [Set.mem_preimage, B, mem_ofPred_eq, inner_neg_right] at hx
        by_cases hv0 : ⟪v', x⟫ = 0
        · exact Or.inr hv0
        · exact Or.inl ⟨lt_of_le_of_ne (by linarith) hv0, by linarith⟩
      calc (stdGaussian E).real B
          = ((stdGaussian E).map (fun x : E => -x)).real B := by rw [hsym_E]
        _ = (stdGaussian E).real ((fun x : E => -x) ⁻¹' B) :=
            map_measureReal_apply measurable_neg hBm
        _ ≤ (stdGaussian E).real (A ∪ {x | ⟪v', x⟫ = 0}) := measureReal_mono hpre
        _ ≤ (stdGaussian E).real A + (stdGaussian E).real {x | ⟪v', x⟫ = 0} :=
            measureReal_union_le _ _
        _ = (stdGaussian E).real A := by rw [hnull v' hv', add_zero]
    linarith
  have hA_val : (stdGaussian E).real A = arccos (u ⬝ᵥ v) / (2 * π) := by
    have h2 : arccos (u ⬝ᵥ v) / π = 2 * (arccos (u ⬝ᵥ v) / (2 * π)) := by ring
    linarith
  let K : Set E := {x | 0 ≤ ⟪u', x⟫ ∧ ⟪v', x⟫ ≤ 0}
  have hKm : MeasurableSet K :=
    (measurableSet_le measurable_const hmu').inter (measurableSet_le hmv' measurable_const)
  have hK_sub : K ⊆ A ∪ {x | ⟪v', x⟫ = 0} := fun x ⟨h1, h2⟩ =>
    (eq_or_lt_of_le h2).elim (fun h => Or.inr h) (fun h => Or.inl ⟨h, h1⟩)
  have hpi_eq : {ω : ι → ℝ | 0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0} = {ω : ι → ℝ | WithLp.toLp 2 ω ∈ K} := by
    ext ω
    change (0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0) ↔
      (0 ≤ ⟪WithLp.toLp 2 u, WithLp.toLp 2 ω⟫ ∧ ⟪WithLp.toLp 2 v, WithLp.toLp 2 ω⟫ ≤ 0)
    rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct_comm]
  rw [hpi_eq, measureReal_pi_gaussianReal_eq hKm]
  calc (stdGaussian E).real K
      ≤ (stdGaussian E).real (A ∪ {x | ⟪v', x⟫ = 0}) := measureReal_mono hK_sub
    _ ≤ (stdGaussian E).real A + (stdGaussian E).real {x | ⟪v', x⟫ = 0} :=
        measureReal_union_le _ _
    _ = arccos (u ⬝ᵥ v) / (2 * π) := by rw [hA_val, hnull v' hv', add_zero]

/-- **2D Regular Halfspace Invariance**: for unit vectors `u, v` with
`‖u‖_{ℓ_∞}, ‖v‖_{ℓ_∞} ≤ δ`, the Rademacher probability `Pr[⟨u, x⟩ ≥ 0 ∧ ⟨v, x⟩ ≤ 0]` is at most
`arccos(⟨u, v⟩) / (2 π) + 14 δ^(1/6)`. -/
theorem halfspace_inter_invariance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hu2 : ellPNorm 2 u = 1) (hv2 : ellPNorm 2 v = 1)
    (hu_inf : ellPNorm ⊤ u ≤ δ) (hv_inf : ellPNorm ⊤ v ≤ δ) :
    (dens {x : ι → Bool | 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0} : ℝ) ≤
      arccos (∑ i, u i * v i) / (2 * π) + 14 * δ ^ (1 / 6 : ℝ) := by
  by_cases hδ1 : 1 ≤ δ
  · have hpow : (1 : ℝ) ≤ δ ^ (1 / 6 : ℝ) := Real.one_le_rpow hδ1 (by norm_num)
    have harc : 0 ≤ arccos (∑ i, u i * v i) / (2 * π) :=
      div_nonneg (arccos_nonneg _) (by positivity)
    have hdens : (dens {x : ι → Bool |
        0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0} : ℝ) ≤ 1 := by
      exact_mod_cast Finset.dens_le_one
    linarith
  push Not at hδ1
  have hδ_pos : 0 < δ := by
    by_contra h0
    have hδ0 : δ = 0 := le_antisymm (not_lt.mp h0) hδ
    have hu0 : u = 0 := funext fun i => abs_nonpos_iff.mp (by
      simpa [hδ0] using abs_coord_le_top hu_inf i)
    have : ellPNorm 2 u = 0 := by rw [hu0, ellPNorm_two]; simp
    linarith
  have hu2_sum : ∑ i, u i ^ 2 = 1 := by
    have h := ellPNorm_two u; rw [hu2] at h
    have hsq := congrArg (· ^ 2) h.symm
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq; simpa using hsq
  have hv2_sum : ∑ i, v i ^ 2 = 1 := by
    have h := ellPNorm_two v; rw [hv2] at h
    have hsq := congrArg (· ^ 2) h.symm
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq; simpa using hsq
  set h : ℝ := δ ^ (1 / 4 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos hδ_pos _
  let F : (ι → ℝ) → ℝ := fun ω => smoothStep h (-(u ⬝ᵥ ω)) * smoothStep h (v ⬝ᵥ ω)
  have hcont_dot (w : ι → ℝ) : Continuous (fun ω : ι → ℝ => w ⬝ᵥ ω) := by
    change Continuous (fun ω : ι → ℝ => ∑ i, w i * ω i); fun_prop
  have hF_cont : Continuous F :=
    ((contDiff_smoothStep h).continuous.comp (hcont_dot u).neg).mul
      ((contDiff_smoothStep h).continuous.comp (hcont_dot v))
  have hF_01 (ω : ι → ℝ) : 0 ≤ F ω ∧ F ω ≤ 1 := by
    have h1 := smoothStep_mem_Icc hh (-(u ⬝ᵥ ω))
    have h2 := smoothStep_mem_Icc hh (v ⬝ᵥ ω)
    exact ⟨mul_nonneg h1.1 h2.1, by dsimp only [F]; nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  let μ : ι → Measure ℝ := fun _ => Cslib.BitString.rademacher
  let ν : ι → Measure ℝ := fun _ => gaussianReal 0 1
  have hF_int (s : Finset ι) : Integrable F (Measure.pi (s.piecewise ν μ)) := by
    have := isProbabilityMeasure_piecewise μ ν s
    exact (integrable_const (1 : ℝ)).mono' hF_cont.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hF_01 ω).1]; exact (hF_01 ω).2)
  -- Step 1: Rademacher probability ≤ ∫ F d(Measure.pi μ)
  have hrad_le : (dens {x : ι → Bool |
      0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0} : ℝ) ≤
      ∫ ω, F ω ∂Measure.pi μ := by
    rw [Cslib.BitString.integral_pi_rademacher F, ← Fintype.expect_boole]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases hx : 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0
    · simp only [hx.1, hx.2, and_self, ↓reduceIte, F, dotProduct]
      rw [smoothStep_eq_one_of_nonpos hh (by linarith [hx.1]),
        smoothStep_eq_one_of_nonpos hh hx.2, mul_one]
    · simp only [hx, ↓reduceIte]; exact (hF_01 _).1
  -- Step 2: Lindeberg hybrid bound |∫ F dμ - ∫ F dν| ≤ 10 δ / h³
  have hmom_rad_gauss :
      ∀ j ≤ 2, ∫ s, s ^ j ∂Cslib.BitString.rademacher = ∫ s, s ^ j ∂gaussianReal 0 1 := by
    intro j hj
    interval_cases j
    · simp
    · simp only [pow_one]
      rw [Cslib.BitString.integral_rademacher, integral_id_gaussianReal]; norm_num
    · rw [Cslib.BitString.integral_rademacher, integral_sq_gaussianReal]; norm_num
  have hrad_m3 : ∫ s, |s| ^ 3 ∂Cslib.BitString.rademacher = 1 := by
    rw [Cslib.BitString.integral_rademacher]; norm_num
  have hgauss_m3 : ∫ s, |s| ^ 3 ∂gaussianReal 0 1 ≤ 2 := integral_abs_pow_three_gaussianReal_le
  have hlind : |∫ ω, F ω ∂Measure.pi μ - ∫ ω, F ω ∂Measure.pi ν| ≤
      ∑ t : ι, 5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 := by
    refine abs_integral_pi_sub_le_sum μ ν (fun t => 5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3) ?_
    intro s t ht
    have := isProbabilityMeasure_piecewise μ ν s
    rw [integral_pi_piecewise_insert_sub μ ν ht hF_int]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt (ω : ι → ℝ) :
        |∫ z, F (Function.update ω t z) ∂ν t - ∫ z, F (Function.update ω t z) ∂μ t| ≤
          5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 := by
      set c₁ : ℝ := -(∑ j ∈ univ.erase t, u j * ω j)
      set c₂ : ℝ := ∑ j ∈ univ.erase t, v j * ω j
      let ψ : ℝ → ℝ := fun z => smoothStep h (c₁ + (-u t) * z) * smoothStep h (c₂ + v t * z)
      have hψ_eq (z : ℝ) : F (Function.update ω t z) = ψ (0 + z * 1) := by
        simp only [F, ψ, dotProduct, zero_add, mul_one, c₁, c₂]
        have hu_up : ∑ j, u j * Function.update ω t z j =
            (∑ j ∈ univ.erase t, u j * ω j) + u t * z := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self, add_comm]
          congr 1
          exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hv_up : ∑ j, v j * Function.update ω t z j =
            (∑ j ∈ univ.erase t, v j * ω j) + v t * z := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self, add_comm]
          congr 1
          exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hu_up, hv_up]; ring_nf
      simp_rw [hψ_eq]
      rw [abs_sub_comm]
      have hψ_cd : ContDiff ℝ 3 ψ :=
        ((contDiff_smoothStep h).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
          ((contDiff_smoothStep h).comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
      have hψ_d3 (z : ℝ) : |iteratedDeriv 3 ψ z| ≤ 10 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 := by
        have h := abs_iteratedDeriv_three_prod_smoothStep_le hh c₁ (-u t) c₂ (v t) z
        rwa [abs_neg] at h
      have hrep := abs_integral_sub_integral_le_of_moments (μ := Cslib.BitString.rademacher)
        (ν := gaussianReal 0 1) (n := 2)
        (Cslib.BitString.hasInvarianceMoments_rademacher.memLp_four.mono_exponent (by norm_num))
        (by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 3)
        hmom_rad_gauss hψ_cd hψ_d3 0 1
      calc |∫ z, ψ (0 + z * 1) ∂μ t - ∫ z, ψ (0 + z * 1) ∂ν t|
          ≤ (10 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3) / (Nat.factorial 3 : ℝ) * |1| ^ 3 *
              (∫ z, |z| ^ 3 ∂Cslib.BitString.rademacher +
                ∫ z, |z| ^ 3 ∂gaussianReal 0 1) := hrep
        _ ≤ (10 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3) / 6 * 1 * (1 + 2) := by
            rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num, abs_one, one_pow, hrad_m3]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hgauss_m3) (by positivity)
        _ = 5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 := by ring
    have he1 : Function.update (s.piecewise ν μ) t (ν t) = (insert t s).piecewise ν μ :=
      (Finset.piecewise_insert (s := s) (j := t) (f := ν) (g := μ)).symm
    have he2 : Function.update (s.piecewise ν μ) t (μ t) = s.piecewise ν μ := by
      rw [← Finset.piecewise_eq_of_notMem s ν μ ht, Function.update_eq_self]
    calc ∫ ω, |∫ z, F (Function.update ω t z) ∂ν t -
            ∫ z, F (Function.update ω t z) ∂μ t| ∂Measure.pi (s.piecewise ν μ)
        ≤ ∫ _ : ι → ℝ, (5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3) ∂Measure.pi (s.piecewise ν μ) := by
          refine integral_mono ?_ (integrable_const _) hpt
          exact ((integrable_integral_update_measure (s.piecewise ν μ) t (ν t)
            (he1.symm ▸ hF_int (insert t s))).sub
            (integrable_integral_update_measure (s.piecewise ν μ) t (μ t)
            (he2.symm ▸ hF_int s))).abs
      _ = 5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 := by
          rw [integral_const, probReal_univ, one_smul]
  have hsum_cub : ∑ t : ι, 5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 ≤ 10 * δ / h ^ 3 := by
    have h1 : ∑ t : ι, |u t| ^ 3 ≤ δ := by
      calc ∑ t, |u t| ^ 3 = ∑ t, |u t| * u t ^ 2 :=
            sum_congr rfl fun t _ => by rw [← sq_abs (u t)]; ring
        _ ≤ ∑ t, δ * u t ^ 2 := sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_right (abs_coord_le_top hu_inf t) (sq_nonneg _)
        _ = δ := by rw [← mul_sum, hu2_sum, mul_one]
    have h2 : ∑ t : ι, |v t| ^ 3 ≤ δ := by
      calc ∑ t, |v t| ^ 3 = ∑ t, |v t| * v t ^ 2 :=
            sum_congr rfl fun t _ => by rw [← sq_abs (v t)]; ring
        _ ≤ ∑ t, δ * v t ^ 2 := sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_right (abs_coord_le_top hv_inf t) (sq_nonneg _)
        _ = δ := by rw [← mul_sum, hv2_sum, mul_one]
    have heq : ∑ t : ι, 5 * (|u t| ^ 3 + |v t| ^ 3) / h ^ 3 =
        5 * ((∑ t, |u t| ^ 3) + (∑ t, |v t| ^ 3)) / h ^ 3 := by
      rw [← sum_div, ← mul_sum, sum_add_distrib]
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Step 3: Gaussian integral ∫ F dν ≤ arccos(u ⬝ᵥ v) / (2 π) + 4 h
  have hgauss_le : ∫ ω, F ω ∂Measure.pi ν ≤ arccos (u ⬝ᵥ v) / (2 * π) + 4 * h := by
    let S_all : Set (ι → ℝ) := {ω | -4 * h ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 4 * h}
    have hS_m : MeasurableSet S_all :=
      (measurableSet_le measurable_const (hcont_dot u).measurable).inter
        (measurableSet_le (hcont_dot v).measurable measurable_const)
    have hF_le_ind (ω : ι → ℝ) : F ω ≤ S_all.indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hmem : ω ∈ S_all
      · rw [indicator_of_mem hmem]; exact (hF_01 ω).2
      · rw [indicator_of_notMem hmem]
        simp only [S_all, mem_ofPred_eq, not_and_or, not_le] at hmem
        rcases hmem with h1 | h2
        · simp only [F]; rw [smoothStep_eq_zero_of_ge hh (by linarith), zero_mul]
        · simp only [F]; rw [smoothStep_eq_zero_of_ge hh h2.le, mul_zero]
    have hI_le : ∫ ω, F ω ∂Measure.pi ν ≤ (Measure.pi ν).real S_all := by
      calc ∫ ω, F ω ∂Measure.pi ν
          ≤ ∫ ω, S_all.indicator (fun _ => (1 : ℝ)) ω ∂Measure.pi ν :=
            integral_mono (by simpa using hF_int Finset.univ)
              ((integrable_const (1 : ℝ)).indicator hS_m) hF_le_ind
        _ = (Measure.pi ν).real S_all := by
            rw [integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]
    let S_u : Set (ι → ℝ) := {ω | u ⬝ᵥ ω ∈ Icc (-4 * h) 0}
    let S_v : Set (ι → ℝ) := {ω | v ⬝ᵥ ω ∈ Icc 0 (4 * h)}
    have hS_sub : S_all ⊆ {ω | 0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0} ∪ S_u ∪ S_v := by
      intro ω ⟨h1, h2⟩
      by_cases hu0 : u ⬝ᵥ ω < 0
      · exact Or.inl (Or.inr ⟨h1, hu0.le⟩)
      · by_cases hv0 : 0 < v ⬝ᵥ ω
        · exact Or.inr ⟨hv0.le, h2⟩
        · exact Or.inl (Or.inl ⟨not_lt.mp hu0, not_lt.mp hv0⟩)
    have hband (w : ι → ℝ) (hw : ellPNorm 2 w = 1) (a b : ℝ) (hab : a ≤ b) :
        (Measure.pi ν).real {ω | w ⬝ᵥ ω ∈ Icc a b} ≤ (b - a) / √(2 * π) := by
      have hw_norm : ‖WithLp.toLp 2 w‖₊ ^ 2 = (1 : ℝ≥0) := by
        ext
        rw [NNReal.coe_pow, coe_nnNorm, NNReal.coe_one, ← sqrt_dotProduct_self_eq_norm,
          Real.sq_sqrt (by simpa [dotProduct, sq] using sum_nonneg fun i _ => sq_nonneg (w i))]
        have h := ellPNorm_two w; rw [hw] at h
        have hsq := congrArg (· ^ 2) h.symm
        rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        simpa [dotProduct, sq] using hsq
      have hmap : (Measure.pi ν).map (w ⬝ᵥ ·) = gaussianReal 0 1 := by
        simpa [ν, hw_norm] using pi_gaussianReal_map_dotProduct w
      rw [show {ω : ι → ℝ | w ⬝ᵥ ω ∈ Icc a b} = (w ⬝ᵥ ·) ⁻¹' Icc a b from rfl,
        ← map_measureReal_apply (hcont_dot w).measurable measurableSet_Icc, hmap, measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (sub_nonneg.mpr hab) (by positivity)) ?_
      refine (gaussianReal_le_ofReal_mul_volume 0 one_ne_zero (Icc a b)).trans ?_
      rw [Real.volume_Icc, NNReal.coe_one, mul_one, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_eq_div]
    have hSu : (Measure.pi ν).real S_u ≤ 2 * h := by
      have := hband u hu2 (-4 * h) 0 (by linarith)
      have hsq : (2 : ℝ) ≤ √(2 * π) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_three]
      have hdiv : (0 - -4 * h) / √(2 * π) ≤ (4 * h) / 2 := by
        rw [show (0 : ℝ) - -4 * h = 4 * h by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq
      linarith
    have hSv : (Measure.pi ν).real S_v ≤ 2 * h := by
      have := hband v hv2 0 (4 * h) (by linarith)
      have hsq : (2 : ℝ) ≤ √(2 * π) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_three]
      have hdiv : (4 * h - 0) / √(2 * π) ≤ (4 * h) / 2 := by
        rw [sub_zero]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq
      linarith
    have hK := measureReal_gauss_halfspace_inter u v hu2 hv2
    calc ∫ ω, F ω ∂Measure.pi ν ≤ (Measure.pi ν).real S_all := hI_le
      _ ≤ (Measure.pi ν).real ({ω | 0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0} ∪ S_u ∪ S_v) :=
          measureReal_mono hS_sub
      _ ≤ (Measure.pi ν).real ({ω | 0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0} ∪ S_u) + (Measure.pi ν).real S_v :=
          measureReal_union_le _ _
      _ ≤ (Measure.pi ν).real {ω | 0 ≤ u ⬝ᵥ ω ∧ v ⬝ᵥ ω ≤ 0} +
            (Measure.pi ν).real S_u + (Measure.pi ν).real S_v :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ arccos (u ⬝ᵥ v) / (2 * π) + 4 * h := by linarith
  -- Combine Steps 1, 2, 3 with h = δ^(1/4) ≤ δ^(1/6)
  have h10 : 10 * δ / h ^ 3 = 10 * h := by
    have hh4 : h ^ 4 = δ := by
      rw [← Real.rpow_natCast h 4, show h = δ ^ (1 / 4 : ℝ) from rfl,
        ← Real.rpow_mul hδ_pos.le]
      norm_num
    field_simp
    nlinarith
  have hh_le : h ≤ δ ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1.le (by norm_num)
  have hdot : ∑ i, u i * v i = u ⬝ᵥ v := rfl
  rw [hdot]
  have hdiff : ∫ ω, F ω ∂Measure.pi μ - ∫ ω, F ω ∂Measure.pi ν ≤ 10 * δ / h ^ 3 :=
    (le_abs_self _).trans (hlind.trans hsum_cub)
  linarith

/-! ### Part 2: Counterexample 2 to Literal Lemma 2.13 and Sharp Repaired Lemma 2.13 -/

/-- **Counterexample to the literal constant `4 √2` in Lemma 2.13**: for every error constant
`C : ℝ`, there exist an odd dimension `R`, regular vectors `a, b : Fin R → ℝ` with
`‖a‖_{ℓ_2} = ‖b‖_{ℓ_2} = 1 / (4 π)` and `‖a‖_{ℓ_∞} = ‖b‖_{ℓ_∞} = ε > 0`, such that the
disagreement probability equals `1` while the literal Lemma 2.13 right-hand side
`4 √2 ‖a - b‖_{ℓ_2} + C ε^(1/6) = 2 √2 / π + C ε^(1/6)` is strictly less than `1`. -/
theorem lemma_2_13_literal_counterexample (C : ℝ) :
    ∃ (R : ℕ) (a b : Fin R → ℝ) (ε : ℝ),
      0 < ε ∧
      1 / (4 * π) ≤ ellPNorm 2 a ∧ 1 / (4 * π) ≤ ellPNorm 2 b ∧
      ellPNorm ⊤ a ≤ ε ∧ ellPNorm ⊤ b ≤ ε ∧
      4 * √2 * ellPNorm 2 (a - b) + C * ε ^ (1 / 6 : ℝ) <
        (dens {x : Fin R → Bool | ltf a 0 x ≠ ltf b 0 x} : ℝ) := by
  have hgap : (0 : ℝ) < 1 - 2 * √2 / π := by
    have h2 : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have : 2 * √2 / π < 1 := by rw [div_lt_one Real.pi_pos]; linarith
    linarith
  set K : ℝ := max (|C| + 1) 1
  have hK : 0 < K := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((K / (1 - 2 * √2 / π)) ^ 12)
  let R : ℕ := 2 * m + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set ε : ℝ := 1 / (4 * π * √(R : ℝ))
  have hε_pos : 0 < ε := by positivity
  let a : Fin R → ℝ := fun _ => ε
  let b : Fin R → ℝ := fun _ => -ε
  refine ⟨R, a, b, ε, hε_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ellPNorm_two]
    have hsum : ∑ _ : Fin R, ε ^ 2 = (1 / (4 * π)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [ε, div_pow, one_pow, mul_pow, Real.sq_sqrt hR_pos.le]
      field_simp
    rw [hsum, Real.sqrt_sq (by positivity)]
  · rw [ellPNorm_two]
    have hsum : ∑ _ : Fin R, (-ε) ^ 2 = (1 / (4 * π)) ^ 2 := by
      simp_rw [neg_sq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [ε, div_pow, one_pow, mul_pow, Real.sq_sqrt hR_pos.le]
      field_simp
    rw [hsum, Real.sqrt_sq (by positivity)]
  · rw [ellPNorm_top, pi_norm_le_iff_of_nonneg hε_pos.le]
    intro i; simp [a, Real.norm_eq_abs, abs_of_pos hε_pos]
  · rw [ellPNorm_top, pi_norm_le_iff_of_nonneg hε_pos.le]
    intro i; simp [b, Real.norm_eq_abs, abs_of_pos hε_pos]
  · have hab2 : ellPNorm 2 (a - b) = 1 / (2 * π) := by
      rw [ellPNorm_two]
      have hsum : ∑ i : Fin R, (a - b) i ^ 2 = (1 / (2 * π)) ^ 2 := by
        have hpt (i : Fin R) : (a - b) i = 2 * ε := by simp [a, b]; ring
        simp_rw [hpt]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [ε, mul_pow, div_pow, one_pow, Real.sq_sqrt hR_pos.le]
        field_simp; ring
      rw [hsum, Real.sqrt_sq (by positivity)]
    have hdens_one : (dens {x : Fin R → Bool | ltf a 0 x ≠ ltf b 0 x} : ℝ) = 1 := by
      rw [← Fintype.expect_boole]
      have hall (x : Fin R → Bool) : ltf a 0 x ≠ ltf b 0 x := by
        have hsum_ne : ∑ i : Fin R, signVal (x i) ≠ 0 := by
          let S_int : ℤ := ∑ i : Fin R, if x i then (-1 : ℤ) else 1
          have hcast : (S_int : ℝ) = ∑ i : Fin R, signVal (x i) := by
            simp only [S_int, Int.cast_sum]
            refine sum_congr rfl fun i _ => ?_
            cases x i <;> simp [signVal]
          rw [← hcast]
          intro h0
          have hS0 : S_int = 0 := Int.cast_eq_zero.mp h0
          have hz : (S_int : ZMod 2) = (R : ZMod 2) := by
            simp only [S_int, Int.cast_sum]
            have hpt (i : Fin R) : ((if x i then (-1 : ℤ) else 1 : ℤ) : ZMod 2) = 1 := by
              cases x i <;> decide
            simp_rw [hpt]
            simp
          rw [hS0, Int.cast_zero] at hz
          have hR1 : (R : ZMod 2) = 1 := by
            simp [R, show (2 : ZMod 2) = 0 by decide]
          rw [hR1] at hz
          exact zero_ne_one hz
        have ha_ne : ∑ i : Fin R, a i * signVal (x i) ≠ 0 := by
          simp only [a, ← mul_sum]
          exact mul_ne_zero hε_pos.ne' hsum_ne
        have hb_eq : ∑ i : Fin R, b i * signVal (x i) = -(∑ i : Fin R, a i * signVal (x i)) := by
          simp only [a, b, neg_mul, Finset.sum_neg_distrib]
        rw [ltf_eq, ltf_eq, sub_zero, sub_zero, hb_eq, sgn_neg_of_ne_zero ha_ne]
        intro heq
        have h1 : |sgn (∑ i : Fin R, a i * signVal (x i))| = 1 := abs_sgn _
        have h0 : sgn (∑ i : Fin R, a i * signVal (x i)) = 0 := by linarith
        rw [h0, abs_zero] at h1; norm_num at h1
      simp [hall]
    rw [hab2, hdens_one]
    have h1 : 4 * √2 * (1 / (2 * π)) = 2 * √2 / π := by ring
    rw [h1]
    have hε_ub : ε ^ (1 / 6 : ℝ) < (1 - 2 * √2 / π) / K := by
      have h4pi : (1 : ℝ) ≤ 4 * π := by linarith [Real.pi_gt_three]
      have hε_le : ε ≤ 1 / √(R : ℝ) := by
        simp only [ε]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (le_mul_of_one_le_left (by positivity) h4pi)
      have hR_gt : (K / (1 - 2 * √2 / π)) ^ 12 < (R : ℝ) := by
        have : (m : ℝ) < (R : ℝ) := by
          have : m < R := by omega
          exact_mod_cast this
        linarith
      have hpow12 : (ε ^ (1 / 6 : ℝ)) ^ (12 : ℝ) < ((1 - 2 * √2 / π) / K) ^ (12 : ℝ) := by
        rw [← Real.rpow_mul hε_pos.le, show (1 / 6 : ℝ) * 12 = (2 : ℝ) by norm_num,
          Real.rpow_two, show ((1 - 2 * √2 / π) / K) ^ (12 : ℝ) =
            ((1 - 2 * √2 / π) / K) ^ (12 : ℕ) by exact Real.rpow_natCast _ 12]
        have hsq : ε ^ 2 ≤ 1 / (R : ℝ) := by
          calc ε ^ 2 ≤ (1 / √(R : ℝ)) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
            _ = 1 / (R : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt hR_pos.le]
        have hinv : 1 / (R : ℝ) < ((1 - 2 * √2 / π) / K) ^ 12 := by
          rw [div_lt_iff₀ hR_pos]
          have hrecip : ((1 - 2 * √2 / π) / K) ^ 12 * (K / (1 - 2 * √2 / π)) ^ 12 = 1 := by
            rw [← mul_pow, div_mul_div_cancel₀ hK.ne', div_self hgap.ne', one_pow]
          nlinarith [pow_pos (div_pos hgap hK) 12]
        linarith
      by_contra hge
      push Not at hge
      have := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 12)
      linarith
    have hC_le : C * ε ^ (1 / 6 : ℝ) ≤ K * ε ^ (1 / 6 : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε_pos.le _)
      exact (le_abs_self C).trans ((by linarith : |C| ≤ |C| + 1).trans (le_max_left _ _))
    have hK_lt : K * ε ^ (1 / 6 : ℝ) < 1 - 2 * √2 / π := by
      have := mul_lt_mul_of_pos_left hε_ub hK
      rwa [mul_div_cancel₀ _ hK.ne'] at this
    linarith

/-- **Repaired Lemma 2.13 (Agreement of Correlated Regular LTFs)**: for `a, b : ι → ℝ` with
`‖a‖_{ℓ_2}, ‖b‖_{ℓ_2} ≥ 1 / (4 π)` and `‖a‖_{ℓ_∞}, ‖b‖_{ℓ_∞} ≤ ε`,
`Pr[sgn(⟨a, x⟩) ≠ sgn(⟨b, x⟩)] ≤ 2 π ‖a - b‖_{ℓ_2} + 45 ε^(1/6)`. -/
theorem regularLTF_disagreement_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (ha2 : 1 / (4 * π) ≤ ellPNorm 2 a) (hb2 : 1 / (4 * π) ≤ ellPNorm 2 b)
    (ha_inf : ellPNorm ⊤ a ≤ ε) (hb_inf : ellPNorm ⊤ b ≤ ε) :
    (dens {x : ι → Bool | ltf a 0 x ≠ ltf b 0 x} : ℝ) ≤
      2 * π * ellPNorm 2 (a - b) + 45 * ε ^ (1 / 6 : ℝ) := by
  have ha2_pos : 0 < ellPNorm 2 a := lt_of_lt_of_le (by positivity) ha2
  have hb2_pos : 0 < ellPNorm 2 b := lt_of_lt_of_le (by positivity) hb2
  set u : ι → ℝ := (ellPNorm 2 a)⁻¹ • a
  set v : ι → ℝ := (ellPNorm 2 b)⁻¹ • b
  have hu2 : ellPNorm 2 u = 1 := unit_smul_ellPNorm_two ha2_pos
  have hv2 : ellPNorm 2 v = 1 := unit_smul_ellPNorm_two hb2_pos
  have hinv_a : (ellPNorm 2 a)⁻¹ ≤ 4 * π := by
    rw [inv_le_comm₀ ha2_pos (by positivity)]; simpa [one_div] using ha2
  have hinv_b : (ellPNorm 2 b)⁻¹ ≤ 4 * π := by
    rw [inv_le_comm₀ hb2_pos (by positivity)]; simpa [one_div] using hb2
  set δ : ℝ := 4 * π * ε
  have hδ : 0 ≤ δ := by positivity
  have hu_inf : ellPNorm ⊤ u ≤ δ :=
    (unit_smul_ellPNorm_top_le ha2_pos ha_inf).trans (by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hinv_a hε)
  have hv_inf : ellPNorm ⊤ v ≤ δ :=
    (unit_smul_ellPNorm_top_le hb2_pos hb_inf).trans (by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hinv_b hε)
  -- Step 1: ‖u - v‖_2 ≤ 4 π ‖a - b‖_2 by AM-GM
  have hu2_sum : ∑ i, u i ^ 2 = 1 := by
    have h := ellPNorm_two u; rw [hu2] at h
    have hsq := congrArg (· ^ 2) h.symm
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq; simpa using hsq
  have hv2_sum : ∑ i, v i ^ 2 = 1 := by
    have h := ellPNorm_two v; rw [hv2] at h
    have hsq := congrArg (· ^ 2) h.symm
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq; simpa using hsq
  have huv_le : ellPNorm 2 (u - v) ≤ 4 * π * ellPNorm 2 (a - b) := by
    have ha_sum : ∑ i, a i ^ 2 = ellPNorm 2 a ^ 2 := by
      rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have hb_sum : ∑ i, b i ^ 2 = ellPNorm 2 b ^ 2 := by
      rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have hab_dot : ∑ i, a i * b i = ellPNorm 2 a * ellPNorm 2 b * ∑ i, u i * v i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [u, v, Pi.smul_apply, smul_eq_mul]
      field_simp [ha2_pos.ne', hb2_pos.ne']
    have hab_sq : ellPNorm 2 (a - b) ^ 2 =
        ellPNorm 2 a ^ 2 + ellPNorm 2 b ^ 2 - 2 * ellPNorm 2 a * ellPNorm 2 b * ∑ i, u i * v i := by
      rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      have hpt (i : ι) : (a - b) i ^ 2 = a i ^ 2 + b i ^ 2 - 2 * (a i * b i) := by
        simp only [Pi.sub_apply]; ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [ha_sum, hb_sum, hab_dot]; ring
    have huv_sq : ellPNorm 2 (u - v) ^ 2 = 2 - 2 * ∑ i, u i * v i := by
      rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      have hpt (i : ι) : (u - v) i ^ 2 = u i ^ 2 + v i ^ 2 - 2 * (u i * v i) := by
        simp only [Pi.sub_apply]; ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [hu2_sum, hv2_sum]; ring
    have hsq_ge : (1 / (4 * π)) ^ 2 * ellPNorm 2 (u - v) ^ 2 ≤ ellPNorm 2 (a - b) ^ 2 := by
      have hamgm : 2 * ellPNorm 2 a * ellPNorm 2 b ≤ ellPNorm 2 a ^ 2 + ellPNorm 2 b ^ 2 := by
        nlinarith [sq_nonneg (ellPNorm 2 a - ellPNorm 2 b)]
      have h1 : ellPNorm 2 a * ellPNorm 2 b * ellPNorm 2 (u - v) ^ 2 ≤ ellPNorm 2 (a - b) ^ 2 := by
        rw [hab_sq, huv_sq]; nlinarith
      have h2 : (1 / (4 * π)) ^ 2 ≤ ellPNorm 2 a * ellPNorm 2 b := by
        rw [sq]; exact mul_le_mul ha2 hb2 (by positivity) ha2_pos.le
      exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
    have hsq_le : ellPNorm 2 (u - v) ^ 2 ≤ (4 * π * ellPNorm 2 (a - b)) ^ 2 := by
      have hpi_sq : 0 < (4 * π) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hsq_ge hpi_sq.le
      have hl : (4 * π) ^ 2 * ((1 / (4 * π)) ^ 2 * ellPNorm 2 (u - v) ^ 2) =
          ellPNorm 2 (u - v) ^ 2 := by field_simp
      rw [hl] at this
      exact this.trans_eq (by ring)
    have hnn1 : 0 ≤ ellPNorm 2 (u - v) := by rw [ellPNorm_two]; exact Real.sqrt_nonneg _
    have hnn2 : 0 ≤ 4 * π * ellPNorm 2 (a - b) :=
      mul_nonneg (by positivity) (by rw [ellPNorm_two]; exact Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (ellPNorm 2 (u - v) - 4 * π * ellPNorm 2 (a - b))]
  -- Step 2: Disagreement ≤ 2 Pr[⟨u, x⟩ ≥ 0 ∧ ⟨v, x⟩ ≤ 0]
  have hdis_le : (dens {x : ι → Bool | ltf a 0 x ≠ ltf b 0 x} : ℝ) ≤
      2 * (dens {x : ι → Bool |
        0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0} : ℝ) := by
    have hpt (x : ι → Bool) :
        (if ltf a 0 x ≠ ltf b 0 x then (1 : ℝ) else 0) ≤
          (if 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0 then 1 else 0) +
          (if 0 ≤ ∑ i, u i * signVal (!x i) ∧ ∑ i, v i * signVal (!x i) ≤ 0 then 1 else 0) := by
      have hu_eq : ∑ i, u i * signVal (x i) = (ellPNorm 2 a)⁻¹ * ∑ i, a i * signVal (x i) := by
        simp only [u, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      have hv_eq : ∑ i, v i * signVal (x i) = (ellPNorm 2 b)⁻¹ * ∑ i, b i * signVal (x i) := by
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      have huneg : ∑ i, u i * signVal (!x i) = -(∑ i, u i * signVal (x i)) := by
        simp [signVal_not, Finset.sum_neg_distrib]
      have hvneg : ∑ i, v i * signVal (!x i) = -(∑ i, v i * signVal (x i)) := by
        simp [signVal_not, Finset.sum_neg_distrib]
      by_cases hne : ltf a 0 x ≠ ltf b 0 x
      · rw [ite_eq_left hne]
        rw [ltf_eq, ltf_eq, sub_zero, sub_zero] at hne
        by_cases ha0 : 0 ≤ ∑ i, a i * signVal (x i)
        · have hb0 : ∑ i, b i * signVal (x i) < 0 := by
            by_contra hb_ge; push Not at hb_ge
            exact hne (by rw [sgn_of_nonneg ha0, sgn_of_nonneg hb_ge])
          have h1 : 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0 := by
            rw [hu_eq, hv_eq]
            exact ⟨mul_nonneg (inv_nonneg.mpr ha2_pos.le) ha0,
              mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hb2_pos.le) hb0.le⟩
          rw [ite_eq_left h1]
          split_ifs <;> norm_num
        · push Not at ha0
          have hb0 : 0 ≤ ∑ i, b i * signVal (x i) := by
            by_contra hb_lt; push Not at hb_lt
            exact hne (by rw [sgn_of_neg ha0, sgn_of_neg hb_lt])
          have h2 : 0 ≤ ∑ i, u i * signVal (!x i) ∧ ∑ i, v i * signVal (!x i) ≤ 0 := by
            rw [huneg, hvneg, hu_eq, hv_eq]
            exact ⟨neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
              (inv_nonneg.mpr ha2_pos.le) ha0.le),
              neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hb2_pos.le) hb0)⟩
          rw [ite_eq_left h2]
          split_ifs <;> norm_num
      · rw [ite_eq_right hne]; split_ifs <;> norm_num
    rw [← Fintype.expect_boole, ← Fintype.expect_boole]
    have hcomp : 𝔼 x : ι → Bool,
          (if 0 ≤ ∑ i, u i * signVal (!x i) ∧ ∑ i, v i * signVal (!x i) ≤ 0 then (1 : ℝ) else 0) =
        𝔼 x : ι → Bool,
          (if 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0 then (1 : ℝ) else 0) :=
      Fintype.expect_comp_not (f := fun x : ι → Bool =>
        if 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0 then (1 : ℝ) else 0)
    calc 𝔼 x : ι → Bool, (if ltf a 0 x ≠ ltf b 0 x then (1 : ℝ) else 0)
        ≤ 𝔼 x : ι → Bool,
            ((if 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0 then (1 : ℝ) else 0) +
             (if 0 ≤ ∑ i, u i * signVal (!x i) ∧ ∑ i, v i * signVal (!x i) ≤ 0 then 1 else 0)) :=
          Finset.expect_le_expect fun x _ => hpt x
      _ = 2 * 𝔼 x : ι → Bool,
            (if 0 ≤ ∑ i, u i * signVal (x i) ∧ ∑ i, v i * signVal (x i) ≤ 0 then (1 : ℝ)
             else 0) := by
          rw [Finset.expect_add_distrib, hcomp]; ring
  -- Step 3: Jordan's inequality: arccos(⟨u, v⟩) / π ≤ (1 / 2) ‖u - v‖_2
  have hjordan : arccos (∑ i, u i * v i) / π ≤ (1 / 2) * ellPNorm 2 (u - v) := by
    set ρ : ℝ := ∑ i, u i * v i
    set θ : ℝ := arccos ρ
    have hρ_mem : ρ ∈ Icc (-1 : ℝ) 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      rw [hu2_sum, hv2_sum, mul_one] at hcs
      have habs : |ρ| ≤ 1 := by
        rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hcs).trans_eq Real.sqrt_one
      exact abs_le.mp habs
    have hθ_nn : 0 ≤ θ := arccos_nonneg ρ
    have hθ_le : θ ≤ π := arccos_le_pi ρ
    have hj : θ / π ≤ sin (θ / 2) := by
      have := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ π / 2)
      linarith [show 2 / π * (θ / 2) = θ / π by field_simp]
    have hsin_sq : (2 * sin (θ / 2)) ^ 2 = ellPNorm 2 (u - v) ^ 2 := by
      have hcos : cos θ = ρ := cos_arccos hρ_mem.1 hρ_mem.2
      have hhalf : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
        have := Real.cos_two_mul (θ / 2)
        have h1 : sin (θ / 2) ^ 2 + cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        rw [show 2 * (θ / 2) = θ by ring] at this
        linarith
      have huv_sq : ellPNorm 2 (u - v) ^ 2 = 2 - 2 * ρ := by
        rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        have hpt (i : ι) : (u - v) i ^ 2 = u i ^ 2 + v i ^ 2 - 2 * (u i * v i) := by
          simp only [Pi.sub_apply]; ring
        simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
        rw [hu2_sum, hv2_sum]; ring
      rw [mul_pow, hhalf, hcos, huv_sq]; ring
    have hsin_nn : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hnorm_nn : 0 ≤ ellPNorm 2 (u - v) := by rw [ellPNorm_two]; exact Real.sqrt_nonneg _
    have hsin_eq : 2 * sin (θ / 2) = ellPNorm 2 (u - v) := by
      nlinarith [sq_nonneg (2 * sin (θ / 2) - ellPNorm 2 (u - v))]
    linarith
  -- Step 4: Combine with 2D halfspace invariance
  have hinv := halfspace_inter_invariance_le u v hδ hu2 hv2 hu_inf hv_inf
  have h4pi_pow : 28 * (4 * π * ε) ^ (1 / 6 : ℝ) ≤ 45 * ε ^ (1 / 6 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hε, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε _)
    have h1 : (4 * π) ^ (1 / 6 : ℝ) ≤ (1.55 : ℝ) := by
      have h6 : ((4 * π) ^ (1 / 6 : ℝ)) ^ (6 : ℝ) ≤ (1.55 : ℝ) ^ (6 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
        have := Real.pi_lt_d4
        linarith
      by_contra hgt; push Not at hgt
      have := Real.rpow_lt_rpow (by norm_num) hgt (by norm_num : (0 : ℝ) < 6)
      linarith
    linarith
  calc (dens {x : ι → Bool | ltf a 0 x ≠ ltf b 0 x} : ℝ)
      ≤ 2 * (arccos (∑ i, u i * v i) / (2 * π) + 14 * δ ^ (1 / 6 : ℝ)) := by linarith
    _ = arccos (∑ i, u i * v i) / π + 28 * (4 * π * ε) ^ (1 / 6 : ℝ) := by ring
    _ ≤ (1 / 2) * ellPNorm 2 (u - v) + 45 * ε ^ (1 / 6 : ℝ) := by linarith
    _ ≤ (1 / 2) * (4 * π * ellPNorm 2 (a - b)) + 45 * ε ^ (1 / 6 : ℝ) := by linarith
    _ = 2 * π * ellPNorm 2 (a - b) + 45 * ε ^ (1 / 6 : ℝ) := by ring

end Papers.lipics_itcs_2022_22
