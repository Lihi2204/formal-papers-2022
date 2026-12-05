module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.BallNormalApprox
public import Papers.arxiv_2211_04406.GaussianLowerBound
public import Papers.arxiv_2211_04406.NormalApproxConvolution
public import Papers.arxiv_2211_04406.Preliminaries
public import Papers.arxiv_2211_04406.RandomCoding
public import Papers.arxiv_2211_04406.SphericalImproved

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Normal Approximation Proof of the Spherical-Code Lower Bound

This module formalizes the spherical sum upper-tail normal approximation
(`\label{ineq:apx-spherical}`), Proof 1 of `\label{thm:lb-spherical}`, and the Section 12 remarks
(`\label{rk:worse-spherical}`, `\label{eqn:compare-spherical-vs-ee}`,
`\label{eqn:spherical-bad-low-rate}`) of `arXiv:2211.04406` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».sphereSumMeasure_tail_le_gaussian`: spherical sum upper-tail normal
  approximation (`\label{ineq:apx-spherical}`) for all `L ≥ 2`, `P > 0`, `n ≥ 1`, and `η ≥ 0`.
- `Papers.«arxiv-2211.04406».sphericalLowerBound`, `sphericalLowerBound_def`,
  `Papers.«arxiv-2211.04406».lb_spherical_via_normal_approx`: Proof 1 of
  `\label{thm:lb-spherical}` via normal approximation and random coding with expurgation.
- `Papers.«arxiv-2211.04406».sphericalLowerBound_le_improved`,
  `Papers.«arxiv-2211.04406».tendsto_sphericalLowerBound_atTop`,
  `Papers.«arxiv-2211.04406».sphericalLowerBound_two`,
  `Papers.«arxiv-2211.04406».sphericalLowerBound_at_plotkin`,
  `Papers.«arxiv-2211.04406».tendsto_sphericalLowerBound_zero`: remarks on the behavior of the
  bound (`\label{rk:worse-spherical}`, `\label{eqn:compare-spherical-vs-ee}`,
  `\label{eqn:spherical-bad-low-rate}`).

## Source correspondence

Corresponds to Section 12 (`\label{thm:lb-spherical}`, `\label{eqn:bound-spherical}`,
`\label{rk:worse-spherical}`, `\label{eqn:compare-spherical-vs-ee}`) and Section 12.1
(`\label{sec:spherical-normal-apx}`, `\label{ineq:apx-spherical}`,
`\label{eqn:spherical-bad-low-rate}`) of `arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

/-! ### Spherical Sum Upper-Tail Normal Approximation (`\label{ineq:apx-spherical}`) -/

private lemma chiSquaredMeasure_Ici_sub_le {n : ℕ} (hn : 2 ≤ n) {t Δ : ℝ}
    (hΔ : 0 ≤ Δ) (ht : Δ ≤ t) :
    chiSquaredMeasure (n : ℝ) (Ici (t - Δ)) ≤
      ENNReal.ofReal (Real.exp (Δ / 2)) * chiSquaredMeasure (n : ℝ) (Ici t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_nn : 0 ≤ (n : ℝ) / 2 - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rw [chiSquaredMeasure_eq_withDensity hn_pos, withDensity_apply _ measurableSet_Ici,
    withDensity_apply _ measurableSet_Ici,
    ← lintegral_const_mul _ (measurable_chiSquaredPDF (n : ℝ)),
    show ∫⁻ v in Ici t, ENNReal.ofReal (Real.exp (Δ / 2)) * chiSquaredPDF (n : ℝ) v =
        ∫⁻ u in Ici (t - Δ), ENNReal.ofReal (Real.exp (Δ / 2)) *
          chiSquaredPDF (n : ℝ) (u + Δ) by
      rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
        ← lintegral_add_right_eq_self _ Δ]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ici (t - Δ)
      · rw [Set.indicator_of_mem hu,
          Set.indicator_of_mem (by simp only [mem_Ici] at hu ⊢; linarith)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (fun h ↦ hu (by simp only [mem_Ici] at h ⊢; linarith))]]
  refine setLIntegral_mono' measurableSet_Ici fun u hu ↦ ?_
  have hu_nn : 0 ≤ u := by simp only [mem_Ici] at hu; linarith
  rw [chiSquaredPDF_eq_ofReal, chiSquaredPDF_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [chiSquaredPDFReal_of_nonneg hu_nn, chiSquaredPDFReal_of_nonneg (by linarith),
    show Real.exp (-u / 2) = Real.exp (Δ / 2) * Real.exp (-(u + Δ) / 2) by
      rw [← Real.exp_add]; congr 1; ring,
    ← mul_div_assoc (Real.exp (Δ / 2))]
  have hden_pos : 0 < 2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (half_pos hn_pos))
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu_nn (by linarith : u ≤ u + Δ) hexp_nn)
    (by positivity)).trans_eq (by ring)

private lemma chiSquaredMeasure_one_Ici_pos (B : ℝ) (hB : 0 ≤ B) :
    0 < chiSquaredMeasure (1 : ℝ) (Ici B) := by
  rw [chiSquaredMeasure_eq_withDensity one_pos, withDensity_apply _ measurableSet_Ici]
  have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  set c : ℝ := (B + 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(B + 2) / 2) /
    (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))
  have hc_pos : 0 < c := by positivity
  have hlow : ENNReal.ofReal c ≤ ∫⁻ x in Icc (B + 1) (B + 2), chiSquaredPDF (1 : ℝ) x := by
    rw [show ENNReal.ofReal c = ∫⁻ _x in Icc (B + 1) (B + 2), ENNReal.ofReal c by
      rw [setLIntegral_const, Real.volume_Icc, show B + 2 - (B + 1) = 1 by ring,
        ENNReal.ofReal_one, mul_one]]
    refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
    rw [chiSquaredPDF_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [chiSquaredPDFReal_of_nonneg (by linarith [hx.1]),
      show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
    have hx_pos : 0 < x := by linarith [hx.1]
    have hpow : (B + 2) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
        (Real.rpow_le_rpow hx_pos.le hx.2 (by norm_num))
    exact div_le_div_of_nonneg_right (mul_le_mul hpow (Real.exp_le_exp.2 (by linarith [hx.2]))
      (Real.exp_pos _).le (by positivity)) (by positivity)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc_pos)
    (hlow.trans (lintegral_mono_set fun x hx ↦ show B ≤ x by linarith [hx.1]))

private lemma chiSquaredMeasure_Ici_ge_one {n : ℕ} (hn : 1 ≤ n) (B : ℝ) :
    chiSquaredMeasure (1 : ℝ) (Ici B) ≤ chiSquaredMeasure (n : ℝ) (Ici B) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - 1 : ℕ))
  rw [show chiSquaredMeasure (n : ℝ) =
      chiSquaredMeasure (1 : ℝ) ∗ chiSquaredMeasure ((n - 1 : ℕ) : ℝ) by
      rw [chiSquaredMeasure_conv_chiSquaredMeasure zero_le_one (Nat.cast_nonneg _),
        Nat.cast_sub hn, Nat.cast_one, add_sub_cancel],
    Measure.conv, Measure.map_apply measurable_add measurableSet_Ici]
  have hnn : chiSquaredMeasure ((n - 1 : ℕ) : ℝ) (Ici (0 : ℝ)) = 1 := by
    rw [← measure_univ (μ := chiSquaredMeasure ((n - 1 : ℕ) : ℝ))]
    exact measure_congr (by
      filter_upwards [ae_nonneg_chiSquaredMeasure ((n - 1 : ℕ) : ℝ)] with x hx; simp [hx])
  calc chiSquaredMeasure (1 : ℝ) (Ici B)
      = ((chiSquaredMeasure (1 : ℝ)).prod (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)))
          (Ici B ×ˢ Ici (0 : ℝ)) := by rw [Measure.prod_prod, hnn, mul_one]
    _ ≤ _ := measure_mono fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ by
        simp only [mem_preimage, mem_Ici] at ha hb ⊢; linarith

private lemma gaussSumMeasure_tail_eq_chiSquared (n : ℕ) {P : ℝ} (hP : 0 < P)
    {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    (gaussSumMeasure n P L) {y | (L : ℝ) * P * t ≤ ‖y‖ ^ 2} =
      chiSquaredMeasure (n : ℝ) (Ici t) := by
  have hLP : 0 < (L : ℝ) * P := mul_pos (by exact_mod_cast hL) hP
  have hlaw := hasLaw_inv_mul_norm_sq_multivariateGaussian n hLP
  rw [gaussSumMeasure_def, ← hlaw.map_eq, Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 1; ext y
  simp only [mem_preimage, mem_Ici, mem_ofPred_eq]; rw [inv_mul_eq_div, le_div_iff₀' hLP]

private lemma uniformBallMeasure_eq_map_sphere_prod_beta {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) :
    uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R =
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (betaMeasure (n : ℝ) 1)).map
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          (R * p.2) • (p.1 : EuclideanSpace ℝ (Fin n))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  let e0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [PiLp.norm_single]⟩
  have hpol := TauCeti.Probability.map_sphereDirection_prod_uniformBallMeasure
    (E := EuclideanSpace ℝ (Fin n)) e0 0 hR
  simp only [sub_zero, finrank_euclideanSpace_fin] at hpol
  rw [← hpol, Measure.map_map (by fun_prop)
    ((TauCeti.measurable_sphereDirection e0).prodMk (measurable_norm.div_const R)),
    show (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        (R * p.2) • (p.1 : EuclideanSpace ℝ (Fin n))) ∘
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.sphereDirection e0 x, ‖x‖ / R)) = id by
      funext x; simp only [Function.comp_apply, id_eq, mul_div_cancel₀ _ hR.ne']
      exact TauCeti.norm_smul_sphereDirection e0 x, Measure.map_id]

public section

/-- Spherical sum upper-tail normal approximation (`\label{ineq:apx-spherical}`): for every
`P > 0` and `L ≥ 2`, there exists `κ > 0` independent of `n` and `η` such that for all `n ≥ 1`
and `η ≥ 0`,
`P(‖∑_{i=1}^L X_i‖² ≥ n L P (1 + η)) ≤ κ * P(‖∑_{i=1}^L \tilde X_i‖² ≥ n L P (1 + η))`. -/
theorem sphereSumMeasure_tail_le_gaussian {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 1 ≤ n → ∀ η : ℝ, 0 ≤ η →
      (sphereSumMeasure n P L) {y | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖y‖ ^ 2} ≤
        ENNReal.ofReal κ *
          (gaussSumMeasure n P L) {y | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖y‖ ^ 2} := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1 : 1 ≤ L := by omega
  set c_small : ℝ := (chiSquaredMeasure (1 : ℝ) (Ici (8 * (L : ℝ) ^ 2))).toReal
  have hc_small_pos : 0 < c_small := by
    have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
    exact ENNReal.toReal_pos (chiSquaredMeasure_one_Ici_pos _ (by positivity)).ne'
      (measure_ne_top _ _)
  obtain ⟨κ_ball, hκ_ball_pos, hκ_ball⟩ := apx_spherical_ball_measure_uniform hL
  set κ : ℝ := max (c_small⁻¹) ((2 : ℝ) ^ L * κ_ball * Real.exp (2 * (L : ℝ)))
  refine ⟨κ, lt_of_lt_of_le (inv_pos.2 hc_small_pos) (le_max_left _ _), fun n hn η hη ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  have hR_sq : R ^ 2 = (n : ℝ) * P := Real.sq_sqrt (mul_pos hn_pos hP).le
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  let fSph : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ R • (u : EuclideanSpace ℝ (Fin n))
  have hfSph_meas : Measurable fSph := by fun_prop
  have _ : IsProbabilityMeasure ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map fSph) :=
    (Measure.isProbabilityMeasure_map_iff hfSph_meas.aemeasurable).2 inferInstance
  set S : Set (EuclideanSpace ℝ (Fin n)) := {y | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖y‖ ^ 2}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  let μS : Measure (Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Measure.pi fun _ : Fin L ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hsum_fSph : Measurable fun u : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∑ i : Fin L, fSph (u i) :=
    Finset.measurable_sum _ fun i _ ↦ hfSph_meas.comp (measurable_pi_apply i)
  have hsum_map : sphereSumMeasure n P L = μS.map (fun u ↦ ∑ i : Fin L, fSph (u i)) := by
    rw [sphereSumMeasure_def, convolutionPower_eq_map_sum,
      (Measure.pi_map_pi fun _ ↦ hfSph_meas.aemeasurable).symm,
      Measure.map_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_iff.2 fun i ↦ hfSph_meas.comp (measurable_pi_apply i)
          : Measurable fun u : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            fun i ↦ fSph (u i))]
    rfl
  by_cases hη_gt : (L : ℝ) < 1 + η
  · rw [hsum_map, Measure.map_apply hsum_fSph hS_meas,
      show (fun u : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ∑ i : Fin L, fSph (u i)) ⁻¹' S = ∅ by
        ext u; simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have htri : ‖∑ i : Fin L, fSph (u i)‖ ≤ (L : ℝ) * R :=
          (norm_sum_le _ _).trans_eq <| by
            simp [fSph, norm_smul, Real.norm_of_nonneg hR_pos.le,
              fun i ↦ mem_sphere_zero_iff_norm.1 (u i).2]
        have hsq : ‖∑ i : Fin L, fSph (u i)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ((n : ℝ) * P) :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by rw [mul_pow, hR_sq])
        have := mul_lt_mul_of_pos_left hη_gt (show 0 < (n : ℝ) * (L : ℝ) * P by positivity)
        linarith, measure_empty]
    exact bot_le
  push Not at hη_gt
  have hS_eq : S = {y | (L : ℝ) * P * ((n : ℝ) * (1 + η)) ≤ ‖y‖ ^ 2} := by
    ext y; simp only [S, mem_ofPred_eq]; ring_nf
  by_cases hn_large : 8 * L ≤ n
  · have hn2 : 2 ≤ n := by omega
    set α : ℝ := 1 + 1 / (n : ℝ)
    have hα_pos : 0 < α := by positivity
    have hα1 : 1 ≤ α := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / n by positivity]
    set P' : ℝ := α ^ 2 * P
    have hP'_pos : 0 < P' := by positivity
    set R' : ℝ := α * R
    have hR'_pos : 0 < R' := mul_pos hα_pos hR_pos
    have hR'_eq : Real.sqrt ((n : ℝ) * P') = R' := by
      dsimp only [P', R', R]
      rw [show (n : ℝ) * (α ^ 2 * P) = α ^ 2 * ((n : ℝ) * P) by ring,
        Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le]
    have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R') :=
      isProbabilityMeasure_uniformBallMeasure hR'_pos.le
    have hmap_norm := TauCeti.Probability.map_norm_sub_div_uniformBallMeasure
      (E := EuclideanSpace ℝ (Fin n)) 0 hR'_pos
    simp only [sub_zero, finrank_euclideanSpace_fin] at hmap_norm
    have _ : IsProbabilityMeasure (betaMeasure (n : ℝ) 1) := by
      rw [← hmap_norm]
      exact (Measure.isProbabilityMeasure_map_iff (measurable_norm.div_const R').aemeasurable).2
        inferInstance
    let μR : Measure (Fin L → ℝ) := Measure.pi fun _ : Fin L ↦ betaMeasure (n : ℝ) 1
    let gSum : (Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × (Fin L → ℝ) →
        EuclideanSpace ℝ (Fin n) :=
      fun p ↦ ∑ i : Fin L, (R' * p.2 i) • (p.1 i : EuclideanSpace ℝ (Fin n))
    have hgSum_meas : Measurable gSum := Finset.measurable_sum _ fun i _ ↦
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)).smul
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
    have hball_map : ballSumMeasure n P' L = (μS.prod μR).map gSum := by
      rw [ballSumMeasure_def, hR'_eq, convolutionPower_eq_map_sum,
        uniformBallMeasure_eq_map_sphere_prod_beta hn hR'_pos]
      let fPair : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → EuclideanSpace ℝ (Fin n) :=
        fun p ↦ (R' * p.2) • (p.1 : EuclideanSpace ℝ (Fin n))
      have hfPair_meas : Measurable fPair := by fun_prop
      have hmp_inv := measurePreserving_arrowProdEquivProdArrow
        (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ℝ (Fin L)
        (fun _ ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (fun _ ↦ betaMeasure (n : ℝ) 1)
      rw [(Measure.pi_map_pi fun _ ↦ hfPair_meas.aemeasurable).symm, ← hmp_inv.symm.map_eq,
        Measure.map_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          (measurable_pi_iff.2 fun i ↦ hfPair_meas.comp (measurable_pi_apply i)
            : Measurable fun z : Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
              fun i ↦ fPair (z i)),
        Measure.map_map (by fun_prop) hmp_inv.symm.measurable]
      rfl
    have hhalf_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    let E_R : Set (Fin L → ℝ) := Set.univ.pi fun _ : Fin L ↦ Icc α⁻¹ 1
    have hbeta_ge : (1 / 2 : ℝ≥0∞) ≤ betaMeasure (n : ℝ) 1 (Icc α⁻¹ 1) := by
      rw [← hmap_norm, Measure.map_apply (measurable_norm.div_const R') measurableSet_Icc]
      have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin n)) (α⁻¹ * R') ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) R' :=
        ball_subset_ball (mul_le_of_le_one_left hR'_pos.le (inv_le_one_of_one_le₀ hα1))
      have hdiff : uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R'
          (ball 0 R' \ ball 0 (α⁻¹ * R')) = 1 - ENNReal.ofReal ((α⁻¹) ^ n) := by
        rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet (measure_ne_top _ _),
          uniformBallMeasure_apply hR'_pos.ne', Set.inter_self,
          ENNReal.div_self (measure_ball_pos volume 0 hR'_pos).ne' measure_ball_lt_top.ne,
          uniformBallMeasure_apply hR'_pos.ne', Set.inter_eq_right.2 hsub_ball,
          ← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
          ← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
          Metric.volume_real_ball_euclideanSpace_of_pos n (mul_pos (inv_pos.2 hα_pos) hR'_pos),
          Metric.volume_real_ball_euclideanSpace_of_pos n hR'_pos,
          ← ENNReal.ofReal_div_of_pos (mul_pos (Metric.unitBallVolume_pos n) (pow_pos hR'_pos n)),
          mul_pow]
        congr 2; field_simp [Metric.unitBallVolume_ne_zero n, (pow_pos hR'_pos n).ne']
      have hinv_le : (α⁻¹) ^ n ≤ 1 / 2 := by
        have hbern := one_add_mul_le_pow
          (by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity] : (-2 : ℝ) ≤ 1 / (n : ℝ)) n
        rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne']] at hbern
        rw [inv_pow, one_div]; exact inv_anti₀ two_pos (by dsimp only [α]; linarith)
      calc (1 / 2 : ℝ≥0∞)
          = 1 - ENNReal.ofReal (1 / 2) := by
            rw [hhalf_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
            congr 1; norm_num
        _ ≤ 1 - ENNReal.ofReal ((α⁻¹) ^ n) :=
            tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hinv_le) 1
        _ = uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R'
              (ball 0 R' \ ball 0 (α⁻¹ * R')) := hdiff.symm
        _ ≤ _ := measure_mono fun x ⟨hx1, hx2⟩ ↦ by
            rw [mem_ball_zero_iff] at hx1 hx2; push Not at hx2
            exact ⟨(le_div_iff₀ hR'_pos).2 hx2, (div_le_one hR'_pos).2 hx1.le⟩
    have hμR_ge : ((1 / 2 : ℝ≥0∞) ^ L) ≤ μR E_R := by
      dsimp only [μR, E_R]; rw [Measure.pi_pi]
      simpa using Finset.prod_le_prod (s := Finset.univ)
        (f := fun _ : Fin L ↦ (1 / 2 : ℝ≥0∞)) fun _ _ ↦ hbeta_ge
    set s : ℝ := Real.sqrt (1 + η) - Real.sqrt (L : ℝ) / (n : ℝ)
    have hsqrt_le : Real.sqrt (1 + η) ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt hη_gt
    have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + η) := Real.one_le_sqrt.2 (by linarith)
    have hsqrtL_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith [show (2 : ℝ) ≤ L by exact_mod_cast hL])).trans_eq
        (Real.sqrt_sq hL_pos.le)
    have hn8 : (8 : ℝ) * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_large
    have hs_pos : 0 < s := by
      have : Real.sqrt (L : ℝ) / (n : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hn_pos]; nlinarith
      dsimp only [s]; linarith
    let A_S : Set (Fin L → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (fun u ↦ ∑ i : Fin L, fSph (u i)) ⁻¹' S
    set T : Set (EuclideanSpace ℝ (Fin n)) := {y | (n : ℝ) * (L : ℝ) * P * s ^ 2 ≤ ‖y‖ ^ 2}
    have hT_meas : MeasurableSet T := measurableSet_le measurable_const (by fun_prop)
    have hcouple_sub : A_S ×ˢ E_R ⊆ gSum ⁻¹' T := by
      rintro ⟨u, r⟩ ⟨hu, hr⟩
      simp only [mem_preimage, T, S, mem_ofPred_eq, A_S] at hu ⊢
      have hdiff_sum : ‖gSum (u, r) - ∑ i : Fin L, fSph (u i)‖ ≤ ((L : ℝ) / (n : ℝ)) * R := by
        dsimp only [gSum]; rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum (g := fun _ : Fin L ↦ (1 / (n : ℝ)) * R) fun i _ ↦ ?_).trans_eq
            (by simp; ring)
        have hri := hr i (mem_univ i)
        rw [show (R' * r i) • (u i : EuclideanSpace ℝ (Fin n)) - fSph (u i) =
            ((α * r i - 1) * R) • (u i : EuclideanSpace ℝ (Fin n)) by
            dsimp only [fSph, R']; rw [← sub_smul]; congr 1; ring,
          norm_smul, mem_sphere_zero_iff_norm.1 (u i).2, mul_one, Real.norm_eq_abs]
        have hlo : 1 ≤ α * r i := by
          simpa [mul_inv_cancel₀ hα_pos.ne'] using mul_le_mul_of_nonneg_left hri.1 hα_pos.le
        have hhi : α * r i ≤ α := mul_le_of_le_one_right hα_pos.le hri.2
        rw [abs_of_nonneg (mul_nonneg (by linarith) hR_pos.le)]
        exact mul_le_mul_of_nonneg_right (by dsimp only [α] at hhi; linarith) hR_pos.le
      have hnorm_v : Real.sqrt ((n : ℝ) * (L : ℝ) * P) * Real.sqrt (1 + η) ≤
          ‖∑ i : Fin L, fSph (u i)‖ := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hu⟩
      have hLR : ((L : ℝ) / (n : ℝ)) * R =
          Real.sqrt ((n : ℝ) * (L : ℝ) * P) * (Real.sqrt (L : ℝ) / (n : ℝ)) := by
        rw [show Real.sqrt ((n : ℝ) * (L : ℝ) * P) = R * Real.sqrt (L : ℝ) by
            dsimp only [R]; rw [show (n : ℝ) * (L : ℝ) * P = ((n : ℝ) * P) * (L : ℝ) by ring,
              Real.sqrt_mul (mul_nonneg hn_pos.le hP.le)],
          ← mul_div_assoc, mul_assoc R, Real.mul_self_sqrt hL_pos.le]; ring
      have hnorm_g : Real.sqrt ((n : ℝ) * (L : ℝ) * P) * s ≤ ‖gSum (u, r)‖ := by
        have htri := norm_sub_norm_le (∑ i : Fin L, fSph (u i)) (gSum (u, r))
        rw [norm_sub_rev] at htri; dsimp only [s]; nlinarith
      simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * (L : ℝ) * P)] using
        pow_le_pow_left₀ (by positivity) hnorm_g 2
    have hshift_ineq : (n : ℝ) * (1 + η) - 4 * (L : ℝ) ≤ (n : ℝ) * (s / α) ^ 2 := by
      have hsub_le : Real.sqrt (1 + η) - s / α ≤ 2 * Real.sqrt (L : ℝ) / (n : ℝ) := by
        rw [show Real.sqrt (1 + η) - s / α =
            (Real.sqrt (1 + η) + Real.sqrt (L : ℝ)) / ((n : ℝ) * α) by
          dsimp only [s, α]; field_simp [hn_pos.ne', hα_pos.ne']; ring]
        exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hn_pos
            (le_mul_of_one_le_right hn_pos.le hα1))
      have hsq : (Real.sqrt (1 + η) - 2 * Real.sqrt (L : ℝ) / (n : ℝ)) ^ 2 ≤ (s / α) ^ 2 :=
        pow_le_pow_left₀ (by
          have : 2 * Real.sqrt (L : ℝ) / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn_pos]; nlinarith
          linarith) (by linarith) 2
      have hexp : (Real.sqrt (1 + η) - 2 * Real.sqrt (L : ℝ) / (n : ℝ)) ^ 2 =
          (1 + η) - 4 * (Real.sqrt (1 + η) * Real.sqrt (L : ℝ)) / (n : ℝ) +
            (2 * Real.sqrt (L : ℝ) / (n : ℝ)) ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (by linarith)]; ring
      have hcross_div : 4 * (Real.sqrt (1 + η) * Real.sqrt (L : ℝ)) / (n : ℝ) ≤
          4 * (L : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by
          have := (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)).trans_eq
            (Real.mul_self_sqrt hL_pos.le)
          linarith) hn_pos.le
      have h2 := mul_le_mul_of_nonneg_left
        (show (1 + η) - 4 * (L : ℝ) / (n : ℝ) ≤ (s / α) ^ 2 by
          nlinarith [sq_nonneg (2 * Real.sqrt (L : ℝ) / (n : ℝ))]) hn_pos.le
      rwa [mul_sub, show (n : ℝ) * (4 * (L : ℝ) / (n : ℝ)) = 4 * (L : ℝ) by
        field_simp [hn_pos.ne']] at h2
    have hprod_le : (sphereSumMeasure n P L) S * (1 / 2 : ℝ≥0∞) ^ L ≤
        (ballSumMeasure n P' L) T := by
      calc (sphereSumMeasure n P L) S * (1 / 2 : ℝ≥0∞) ^ L
          ≤ μS A_S * μR E_R := by
            rw [hsum_map, Measure.map_apply hsum_fSph hS_meas]; exact mul_le_mul_right hμR_ge _
        _ = (μS.prod μR) (A_S ×ˢ E_R) := (Measure.prod_prod _ _).symm
        _ ≤ (μS.prod μR) (gSum ⁻¹' T) := measure_mono hcouple_sub
        _ = (ballSumMeasure n P' L) T := by rw [hball_map, Measure.map_apply hgSum_meas hT_meas]
    have hball_le : (ballSumMeasure n P' L) T ≤
        ENNReal.ofReal κ_ball * (gaussSumMeasure n P' L) T := by
      simpa only [smul_apply, smul_eq_mul] using
        Measure.le_iff.1 (hκ_ball hP'_pos n hn) T hT_meas
    have hgauss_T : (gaussSumMeasure n P' L) T ≤
        ENNReal.ofReal (Real.exp (2 * (L : ℝ))) * (gaussSumMeasure n P L) S := by
      rw [show T = {y | (L : ℝ) * P' * ((n : ℝ) * (s / α) ^ 2) ≤ ‖y‖ ^ 2} by
            ext y; simp only [T, mem_ofPred_eq]
            rw [show (L : ℝ) * P' * ((n : ℝ) * (s / α) ^ 2) = (n : ℝ) * (L : ℝ) * P * s ^ 2 by
              dsimp only [P']; field_simp [hα_pos.ne']],
        gaussSumMeasure_tail_eq_chiSquared n hP'_pos hL1,
        hS_eq, gaussSumMeasure_tail_eq_chiSquared n hP hL1]
      refine (measure_mono (Ici_subset_Ici.2 hshift_ineq)).trans ?_
      simpa only [show 4 * (L : ℝ) / 2 = 2 * (L : ℝ) by ring] using
        chiSquaredMeasure_Ici_sub_le hn2 (t := (n : ℝ) * (1 + η)) (Δ := 4 * (L : ℝ))
          (by positivity) (by nlinarith [hn8, hη])
    have hcomb : (sphereSumMeasure n P L) S * (1 / 2 : ℝ≥0∞) ^ L ≤
        ENNReal.ofReal (κ_ball * Real.exp (2 * (L : ℝ))) *
          (gaussSumMeasure n P L) S :=
      (hprod_le.trans (hball_le.trans (mul_le_mul_right hgauss_T _))).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul (hκ_ball_pos).le])
    have hmul2 : (1 / 2 : ℝ≥0∞) ^ L * ENNReal.ofReal ((2 : ℝ) ^ L) = 1 := by
      rw [hhalf_ofReal, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]; norm_num
    calc (sphereSumMeasure n P L) S
        = (sphereSumMeasure n P L) S * (1 / 2 : ℝ≥0∞) ^ L * ENNReal.ofReal ((2 : ℝ) ^ L) := by
          rw [mul_assoc, hmul2, mul_one]
      _ ≤ (ENNReal.ofReal (κ_ball * Real.exp (2 * (L : ℝ))) *
            (gaussSumMeasure n P L) S) * ENNReal.ofReal ((2 : ℝ) ^ L) := mul_le_mul_left hcomb _
      _ = ENNReal.ofReal ((2 : ℝ) ^ L * κ_ball * Real.exp (2 * (L : ℝ))) *
            (gaussSumMeasure n P L) S := by
          rw [mul_comm _ (ENNReal.ofReal ((2 : ℝ) ^ L)), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal κ * (gaussSumMeasure n P L) S :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
  · push Not at hn_large
    have hgauss_ge : ENNReal.ofReal c_small ≤ (gaussSumMeasure n P L) S := by
      rw [hS_eq, gaussSumMeasure_tail_eq_chiSquared n hP hL1]
      have hn_lt : (n : ℝ) ≤ 8 * (L : ℝ) := by exact_mod_cast hn_large.le
      have h1 := (chiSquaredMeasure_Ici_ge_one hn (8 * (L : ℝ) ^ 2)).trans
        (measure_mono (Ici_subset_Ici.2 (by nlinarith : (n : ℝ) * (1 + η) ≤ 8 * (L : ℝ) ^ 2)))
      have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
      rwa [← ENNReal.ofReal_toReal (measure_ne_top (chiSquaredMeasure (1 : ℝ)) _)] at h1
    have _ : IsProbabilityMeasure (sphereSumMeasure n P L) := by
      rw [sphereSumMeasure_def]; infer_instance
    calc (sphereSumMeasure n P L) S ≤ 1 := prob_le_one
      _ = ENNReal.ofReal c_small⁻¹ * ENNReal.ofReal c_small := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc_small_pos.le),
            inv_mul_cancel₀ hc_small_pos.ne', ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal κ * (gaussSumMeasure n P L) S :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hgauss_ge

/-! ### Proof 1 of `\label{thm:lb-spherical}` via Normal Approximation -/

/-- Spherical-code average-radius capacity lower bound (`\label{eqn:bound-spherical}`):
`(1 / 2) * (1 - L * N / ((L - 1) * P) - (L - 1)⁻¹ * log (L * (P - N) / P))`. -/
noncomputable def sphericalLowerBound (P N : ℝ) (L : ℕ) : ℝ :=
  (1 / 2) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P) -
    ((L : ℝ) - 1)⁻¹ * Real.log ((L : ℝ) * (P - N) / P))

theorem sphericalLowerBound_def (P N : ℝ) (L : ℕ) :
    sphericalLowerBound P N L =
      (1 / 2) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P) -
        ((L : ℝ) - 1)⁻¹ * Real.log ((L : ℝ) * (P - N) / P)) := by rfl

/-- At the Plotkin point `N = ((L - 1) / L) * P`, `sphericalLowerBound P N L = 0`. -/
theorem sphericalLowerBound_at_plotkin {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    sphericalLowerBound P (((L : ℝ) - 1) / (L : ℝ) * P) L = 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  rw [sphericalLowerBound_def,
    show (L : ℝ) * (((L : ℝ) - 1) / (L : ℝ) * P) / (((L : ℝ) - 1) * P) = 1 by
      field_simp [hL_pos.ne', hLm1_pos.ne', hP.ne'],
    show P - ((L : ℝ) - 1) / (L : ℝ) * P = P / (L : ℝ) by field_simp [hL_pos.ne']; ring,
    show (L : ℝ) * (P / (L : ℝ)) / P = 1 by field_simp [hL_pos.ne', hP.ne'], Real.log_one]
  ring

/-- Proof 1 of `\label{thm:lb-spherical}` via normal approximation and random coding with
expurgation (`\label{sec:spherical-normal-apx}`): for `L ≥ 2`, `P > 0`, `N > 0`, and
`N / P ≤ (L - 1) / L`, `sphericalLowerBound P N L ≤ boundedAvgRadCapacity P N L`. -/
theorem lb_spherical_via_normal_approx {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    ((sphericalLowerBound P N L : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1 : 1 ≤ L := by omega
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  rcases hNP.eq_or_lt with hEq | hlt
  · rw [show N = ((L : ℝ) - 1) / (L : ℝ) * P by linarith [(div_eq_iff hP.ne').1 hEq],
      sphericalLowerBound_at_plotkin hP hL, EReal.coe_zero]
    exact zero_le_boundedAvgRadCapacity hL
  set ρ : ℝ := 1 - (L : ℝ) * N / (((L : ℝ) - 1) * P)
  have hρ_pos : 0 < ρ := by
    rw [show ρ = 1 - (L : ℝ) * N / (((L : ℝ) - 1) * P) from rfl, sub_pos,
      div_lt_one (mul_pos hLm1_pos hP)]
    linarith [(div_lt_div_iff₀ hP hL_pos).1 hlt]
  set η : ℝ := ((L : ℝ) - 1) * ρ
  have hη_pos : 0 < η := mul_pos hLm1_pos hρ_pos
  have h1pη : 1 + η = (L : ℝ) * (P - N) / P := by
    dsimp only [η, ρ]; field_simp [hLm1_pos.ne', hP.ne']; ring
  set E : ℝ := (1 / 2) * (η - Real.log (1 + η))
  have hE_div : E / ((L : ℝ) - 1) = sphericalLowerBound P N L := by
    rw [sphericalLowerBound_def, ← h1pη]; dsimp only [E, η, ρ]; field_simp [hLm1_pos.ne', hP.ne']
  obtain ⟨κ, hκ_pos, hκ_bound⟩ := sphereSumMeasure_tail_le_gaussian hP hL
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) := fun n ↦
    if n = 0 then Measure.dirac 0
    else (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))
  have hprob_μ : ∀ n : ℕ, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp only [μ]; split_ifs with hn0
    · infer_instance
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun
        u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))).aemeasurable).2 inferInstance
  have hsupp : ∀ᶠ n : ℕ in atTop, (μ n) (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [μ, Nat.ne_of_gt (by omega : 0 < n), ↓reduceIte]
    rw [Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet.compl,
      show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) ⁻¹'
          (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = ∅ by
        ext u; simp [mem_sphere_zero_iff_norm.1 u.2, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)],
      measure_empty]
  have htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | avgRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε)) := by
    intro ε hε
    have hsum_lim : Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log κ +
          (n : ℝ)⁻¹ * Real.log ((chiSquaredMeasure (n : ℝ)).real (Ici ((1 + η) * (n : ℝ)))))
        atTop (nhds (-E)) := by
      have hlogκ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log κ) atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log κ)
      simpa only [zero_add, show (-η + Real.log (1 + η)) / 2 = -E by dsimp only [E]; ring] using
        hlogκ.add (ProbabilityTheory.tendsto_log_chiSquaredMeasure_Ici hη_pos)
    filter_upwards [hsum_lim.eventually (gt_mem_nhds (show -E < -E + ε by linarith)),
      eventually_ge_atTop 1] with n hn_lim hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hμ_eq : μ n = (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) := by
      dsimp only [μ]
      rw [ite_eq_right (by omega : n ≠ 0)]
    have hae_norm : ∀ᵐ x : Fin L → EuclideanSpace ℝ (Fin n)
        ∂(Measure.pi fun _ : Fin L ↦ μ n), ∀ i : Fin L, ‖x i‖ = Real.sqrt ((n : ℝ) * P) := by
      have hsingle : ∀ᵐ v : EuclideanSpace ℝ (Fin n) ∂μ n, ‖v‖ = Real.sqrt ((n : ℝ) * P) := by
        rw [hμ_eq]
        refine (ae_map_iff (by fun_prop) (isClosed_eq continuous_norm continuous_const
          |>.measurableSet)).2 (.of_forall fun u ↦ ?_)
        simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.1 u.2]
      exact ae_all_iff.2 fun i ↦
        (measurePreserving_eval (fun _ : Fin L ↦ μ n) i).quasiMeasurePreserving.ae hsingle
    have hset_ae :
        ({x : Fin L → EuclideanSpace ℝ (Fin n) | avgRadSq x ≤ (n : ℝ) * N} : Set _) =ᵐ[
          Measure.pi fun _ : Fin L ↦ μ n]
        {x : Fin L → EuclideanSpace ℝ (Fin n) |
          (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖∑ i : Fin L, x i‖ ^ 2} := by
      filter_upwards [hae_norm] with x hx
      rw [avgRadSq_eq_of_spherical hL1 hP.le hx, centroid_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hL_pos), mul_pow, inv_pow, h1pη,
        show (n : ℝ) * (L : ℝ) * P * ((L : ℝ) * (P - N) / P) =
          (L : ℝ) ^ 2 * ((n : ℝ) * (P - N)) by field_simp [hP.ne']]
      have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
      constructor <;> intro h
      · have h2 := mul_le_mul_of_nonneg_left (show (n : ℝ) * (P - N) ≤
          ((L : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin L, x i‖ ^ 2 by linarith) hLsq.le
        rwa [← mul_assoc ((L : ℝ) ^ 2) ((L : ℝ) ^ 2)⁻¹, mul_inv_cancel₀ hLsq.ne', one_mul] at h2
      · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hLsq.le)
        rw [← mul_assoc ((L : ℝ) ^ 2)⁻¹, inv_mul_cancel₀ hLsq.ne', one_mul] at h1; linarith
    have hprob_eq : (Measure.pi fun _ : Fin L ↦ μ n).real {x | avgRadSq x ≤ (n : ℝ) * N} =
        (sphereSumMeasure n P L).real {y | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖y‖ ^ 2} := by
      rw [Measure.real_def, Measure.real_def, measure_congr hset_ae, sphereSumMeasure_def,
        ← hμ_eq, convolutionPower_eq_map_sum,
        Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          (measurableSet_le measurable_const (by fun_prop))]
      rfl
    have hbound_enn := hκ_bound n hn1 η hη_pos.le
    have hS_eq : {y : EuclideanSpace ℝ (Fin n) | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖y‖ ^ 2} =
        {y | (L : ℝ) * P * ((1 + η) * (n : ℝ)) ≤ ‖y‖ ^ 2} := by
      ext y; simp only [mem_ofPred_eq]; ring_nf
    rw [hS_eq, gaussSumMeasure_tail_eq_chiSquared n hP hL1] at hbound_enn
    have _ := isProbabilityMeasure_chiSquaredMeasure hn_pos.le
    have hbound_real : (sphereSumMeasure n P L).real
          {y | (n : ℝ) * (L : ℝ) * P * (1 + η) ≤ ‖y‖ ^ 2} ≤
        κ * (chiSquaredMeasure (n : ℝ)).real (Ici ((1 + η) * (n : ℝ))) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hbound_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ_pos.le] at h1
      rw [Measure.real_def, Measure.real_def, hS_eq]
      exact h1
    have hchi_pos : 0 < (chiSquaredMeasure (n : ℝ)).real (Ici ((1 + η) * (n : ℝ))) :=
      ENNReal.toReal_pos
        (lt_of_lt_of_le (chiSquaredMeasure_one_Ici_pos _ (by positivity))
          (chiSquaredMeasure_Ici_ge_one hn1 _)).ne' (measure_ne_top _ _)
    rw [hprob_eq]
    refine hbound_real.trans ?_
    rw [← Real.exp_log (mul_pos hκ_pos hchi_pos)]
    refine Real.exp_le_exp.2 ?_
    have hmul := mul_le_mul_of_nonneg_left hn_lim.le hn_pos.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, one_mul,
      ← Real.log_mul hκ_pos.ne' hchi_pos.ne'] at hmul
    linarith
  have hcap := @rand_cod_expurg_boundedAvgRadCapacity P N E hN.le L hL μ hprob_μ hsupp htail_rad
  rwa [hE_div] at hcap

/-! ### Section 12 Remarks (`\label{rk:worse-spherical}`, `\label{eqn:spherical-bad-low-rate}`) -/

/-- Comparison with the improved spherical bound (`\label{rk:worse-spherical}`, item 1;
`\label{eqn:compare-spherical-vs-ee}`): `sphericalLowerBound P N L ≤ sphericalImprovedBound P N L`
for all `L ≥ 2` and `0 < N < P`. -/
theorem sphericalLowerBound_le_improved {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) (hN : 0 < N)
    (hNP : N < P) :
    sphericalLowerBound P N L ≤ sphericalImprovedBound P N L := by
  have hP : 0 < P := lt_trans hN hNP
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  rw [sphericalLowerBound_def, sphericalImprovedBound_def]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (L : ℝ) * N / (((L : ℝ) - 1) * P))
  have h2 : -Real.log ((L : ℝ) * N / (((L : ℝ) - 1) * P)) =
      Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) := by rw [← Real.log_inv, inv_div]
  have h3 : -Real.log ((L : ℝ) * (P - N) / P) = Real.log (P / ((L : ℝ) * (P - N))) := by
    rw [← Real.log_inv, inv_div]
  linarith [show -(((L : ℝ) - 1)⁻¹ * Real.log ((L : ℝ) * (P - N) / P)) =
    ((L : ℝ) - 1)⁻¹ * Real.log (P / ((L : ℝ) * (P - N))) by rw [← h3]; ring]

/-- Large-`L` limit (`\label{rk:worse-spherical}`, item 3): as `L → ∞`,
`sphericalLowerBound P N L → (1 / 2) * (1 - N / P)`. -/
theorem tendsto_sphericalLowerBound_atTop {P N : ℝ} (hN : 0 < N) (hNP : N < P) :
    Tendsto (sphericalLowerBound P N) atTop (nhds ((1 / 2) * (1 - N / P))) := by
  have hP : 0 < P := lt_trans hN hNP
  have hPmN : 0 < P - N := sub_pos.2 hNP
  have hinv_frac : Tendsto (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) - 1)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) - (L : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [inv_div] using (h1.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with L hL
      field_simp [Nat.cast_ne_zero.2 (by omega : L ≠ 0)] :
      Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) / (L : ℝ)) atTop (nhds 1)).inv₀ one_ne_zero
  have hlog_div : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ) / (L : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hterm2b : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1)⁻¹ * Real.log ((P - N) / P)) atTop (nhds 0) :=
    (show Tendsto (fun L : ℕ ↦ ((L : ℝ) + -1)⁻¹ * Real.log ((P - N) / P)) atTop (nhds 0) by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)).mul_const
          (Real.log ((P - N) / P))).congr fun _ ↦ by ring
  refine (show Tendsto (fun L : ℕ ↦ (1 / 2 : ℝ) *
      (1 - ((L : ℝ) / ((L : ℝ) - 1)) * (N / P) -
        (((L : ℝ) / ((L : ℝ) - 1)) * (Real.log (L : ℝ) / (L : ℝ)) +
          ((L : ℝ) - 1)⁻¹ * Real.log ((P - N) / P))))
      atTop (nhds ((1 / 2) * (1 - N / P))) by
    simpa using ((tendsto_const_nhds.sub (hinv_frac.mul_const (N / P))).sub
      ((hinv_frac.mul hlog_div).add hterm2b)).const_mul (1 / 2 : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  rw [sphericalLowerBound_def,
    show (L : ℝ) * N / (((L : ℝ) - 1) * P) = ((L : ℝ) / ((L : ℝ) - 1)) * (N / P) by
      field_simp [hLm1_pos.ne', hP.ne'],
    show (L : ℝ) * (P - N) / P = (L : ℝ) * ((P - N) / P) by ring,
    Real.log_mul hL_pos.ne' (div_pos hPmN hP).ne']
  congr 1; field_simp [hL_pos.ne', hLm1_pos.ne']

/-- Explicit `L = 2` formula (`\label{rk:worse-spherical}`, item 4):
`sphericalLowerBound P N 2 = (1 / 2) * (1 - 2 * N / P - log (2 * (P - N) / P))`. -/
theorem sphericalLowerBound_two (P N : ℝ) :
    sphericalLowerBound P N 2 = (1 / 2) * (1 - 2 * N / P - Real.log (2 * (P - N) / P)) := by
  rw [sphericalLowerBound_def]; norm_num

/-- Zero-noise limit (`\label{rk:worse-spherical}`, item 2; `\label{eqn:spherical-bad-low-rate}`):
as `N → 0⁺`, `sphericalLowerBound P N L` converges to the finite value
`(1 / 2) * (1 - log L / (L - 1))`. -/
theorem tendsto_sphericalLowerBound_zero {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (fun N ↦ sphericalLowerBound P N L) (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2) * (1 - Real.log (L : ℝ) / ((L : ℝ) - 1)))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcont : ContinuousAt (fun N ↦ sphericalLowerBound P N L) 0 := by
    rw [show (fun N ↦ sphericalLowerBound P N L) = fun N ↦
        (1 / 2) * (1 - (L : ℝ) * N / (((L : ℝ) - 1) * P) -
          ((L : ℝ) - 1)⁻¹ * Real.log ((L : ℝ) * (P - N) / P)) by
      funext N; exact sphericalLowerBound_def P N L]
    have harg : (L : ℝ) * (P - 0) / P ≠ 0 := by
      rw [sub_zero, mul_div_cancel_right₀ _ hP.ne']; exact hL_pos.ne'
    exact continuousAt_const.mul ((by fun_prop : ContinuousAt
      (fun N : ℝ ↦ 1 - (L : ℝ) * N / (((L : ℝ) - 1) * P)) 0).sub (continuousAt_const.mul
        (ContinuousAt.comp (g := Real.log) (f := fun N : ℝ ↦ (L : ℝ) * (P - N) / P)
          (Real.continuousAt_log harg) (by fun_prop))))
  rw [← show sphericalLowerBound P 0 L = (1 / 2) * (1 - Real.log (L : ℝ) / ((L : ℝ) - 1)) by
    rw [sphericalLowerBound_def, mul_zero, zero_div, sub_zero, sub_zero,
      mul_div_cancel_right₀ _ hP.ne', inv_mul_eq_div]]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end

end Papers.arxiv_2211_04406
