module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10029.HighDimCoeffs

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Higher-Dimensional Concentration Inequalities and Nyquist Density Bounds (Theorem 2)

Main higher-dimensional reconstruction and concentration results from Sections 2 and 4 of
Husain and Littmann, *Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):

* `summable_norm_HAlpha`, `fourierSeries_inv_fourier_ballKernel`, `tsum_norm_HAlpha`, and
  `d_dim_conv_inv` (Lemma 3): discrete convolution inverse of `ballKernel d α` on
  `PW¹([-lam, lam]^d)` with exact `L¹` operator norm
  `(√d * lam)^(d/2) / (α^(d/2) J_{d/2}(2π √d α lam))`.
* `theorem_2` (Theorem 2): sharp `L¹` concentration bound for `G ∈ PW¹([-lam, lam]^d)` relative to
  Euclidean ball windows `B(x, α)`.
* `highDim_ball_nyquist_recovery` and `highDim_cube_nyquist_recovery`: Nyquist density
  thresholds guaranteeing unique `L¹` recovery for ball and hypercube observation windows.

## Main declarations

* `Papers.«arxiv-2210.10029».summable_norm_HAlpha`,
  `Papers.«arxiv-2210.10029».fourierSeries_inv_fourier_ballKernel`,
  `Papers.«arxiv-2210.10029».tsum_norm_HAlpha`, `Papers.«arxiv-2210.10029».d_dim_conv_inv`
* `Papers.«arxiv-2210.10029».theorem_2`
* `Papers.«arxiv-2210.10029».highDim_ball_nyquist_recovery`,
  `Papers.«arxiv-2210.10029».highDim_cube_nyquist_recovery`

## Source correspondence (`Reconstruction_theorems_v4.tex`)

* Section 2, Theorem 2 (`\label{thm2}`, lines 109–115): `theorem_2`.
* Section 2 (lines 126–134): `highDim_ball_nyquist_recovery`, `highDim_cube_nyquist_recovery`.
* Section 4, Lemma 3 (`\label{d-dim-conv-inv}`, lines 422–444): `d_dim_conv_inv`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Convolution ENNReal FourierTransform Pointwise Real RealInnerProductSpace Topology

namespace Papers.arxiv_2210_10029

/-! ### 1. Fourier Series Expansion on `freqCube d lam` and Lemma 3 (`d_dim_conv_inv`) -/

private def torusBoxLift (d : ℕ) (lam : ℝ) (θ : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦
    2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) (θ j) : ℝ))

private lemma torusBoxLift_mem_freqCube {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (θ : UnitAddTorus (Fin d)) : torusBoxLift d lam θ ∈ freqCube d lam := by
  intro j
  have hm := (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) (θ j)).2
  rw [mem_Ioc] at hm
  change 2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) (θ j) : ℝ) ∈ Icc (-lam) lam
  constructor <;> nlinarith

private lemma continuous_torusBoxLift_norm_sq (d : ℕ) (lam : ℝ) :
    Continuous (fun θ : UnitAddTorus (Fin d) ↦ ‖torusBoxLift d lam θ‖ ^ 2) := by
  have heq : (fun θ : UnitAddTorus (Fin d) ↦ ‖torusBoxLift d lam θ‖ ^ 2) =
      fun θ : UnitAddTorus (Fin d) ↦
        ∑ j : Fin d,
          (2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) (θ j) : ℝ)) ^ 2 := by
    ext θ
    rw [torusBoxLift, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  let g : ℝ → ℝ := fun t ↦ (2 * lam * t) ^ 2
  have hg_per : g (-1 / 2 : ℝ) = g (-1 / 2 + 1) := by
    dsimp [g]
    ring
  have hg_cont : ContinuousOn g (Icc (-1 / 2) (-1 / 2 + 1)) :=
    (by fun_prop : Continuous g).continuousOn
  have h1d_eq : (fun z : UnitAddCircle ↦
      (2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) z : ℝ)) ^ 2) =
      AddCircle.liftIoc 1 (-1 / 2) g := by
    ext z
    rcases Quot.exists_rep z with ⟨t, rfl⟩
    change (2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2)
      (t : UnitAddCircle) : ℝ)) ^ 2 = AddCircle.liftIoc 1 (-1 / 2) g (t : UnitAddCircle)
    rw [QuotientAddGroup.equivIocMod_coe]
    have hmem : toIocMod zero_lt_one (-1 / 2) t ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
      toIocMod_mem_Ioc zero_lt_one (-1 / 2) t
    have hq : ((toIocMod zero_lt_one (-1 / 2) t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      have hdiv : toIocMod zero_lt_one (-1 / 2) t =
          t - toIocDiv zero_lt_one (-1 / 2) t • (1 : ℝ) := rfl
      rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem]
      rw [hdiv, sub_sub_cancel]
      exact ⟨toIocDiv zero_lt_one (-1 / 2) t, by simp⟩
    rw [← hq, AddCircle.liftIoc_coe_apply hmem]
  change Continuous fun θ : UnitAddTorus (Fin d) ↦
    (2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) (θ j) : ℝ)) ^ 2
  rw [show (fun θ : UnitAddTorus (Fin d) ↦
      (2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) (θ j) : ℝ)) ^ 2) =
      fun θ ↦ AddCircle.liftIoc 1 (-1 / 2) g (θ j) from funext fun θ ↦ congrFun h1d_eq (θ j)]
  exact (AddCircle.liftIoc_continuous hg_per hg_cont).comp (continuous_apply j)

private def torusBallInvMap {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1) :
    C(UnitAddTorus (Fin d), ℂ) where
  toFun θ := (ballFourierInvIntegrand d α (torusBoxLift d lam θ) : ℂ)
  continuous_toFun := by
    let p : ℝ := (d : ℝ) / 2
    have hp : -1 < p := by
      have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [p]; linarith
    obtain ⟨G, _, _, _, _, _, hG_eq⟩ := exists_laplace_besselJNormalized_inv hp
    have hformula : (fun θ : UnitAddTorus (Fin d) ↦
          (ballFourierInvIntegrand d α (torusBoxLift d lam θ) : ℂ)) =
        fun θ : UnitAddTorus (Fin d) ↦
          ((((2 * π) ^ p * α ^ d)⁻¹ * (2 ^ p * Real.Gamma (p + 1) /
            Real.besselJNormalized p (4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2)) : ℝ) :
            ℂ) := by
      ext θ
      have hx_lt := norm_mul_le_first_zero hα hlam hsmall (torusBoxLift_mem_freqCube hlam θ)
      have h1 := ballFourierInvIntegrand_eq_laplace hd hα hG_eq hx_lt
      have h2 := hG_eq (2 * π * α * ‖torusBoxLift d lam θ‖)
        (by rw [abs_of_nonneg (by positivity)]; exact hx_lt)
      rw [show (2 * π * α * ‖torusBoxLift d lam θ‖) ^ 2 =
        4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2 by ring] at h2
      have hint_eq :
          (∫ t in Iic (0 : ℝ),
              Real.exp (-4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2 * t) * G t) =
            ∫ t in Iic (0 : ℝ),
              Real.exp (-(4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2) * t) * G t := by
        refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
        ring_nf
      rw [h1, hint_eq, ← h2]
    rw [hformula]
    refine Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.div ?_ fun θ ↦ ?_))
    · have h_an : Continuous (fun r : ℝ ↦ Real.besselJNormalized p r) := by
        have heq : (fun r : ℝ ↦ Real.besselJNormalized p r) =
            fun r : ℝ ↦ (Complex.besselJNormalized (p : ℂ) (r : ℂ)).re := funext fun r ↦
          Real.besselJNormalized_eq_re p r
        rw [heq]
        refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun r ↦ ?_)
        exact (Complex.analyticAt_besselJNormalized (p : ℂ) (r : ℂ)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt
      exact h_an.comp (continuous_const.mul (continuous_torusBoxLift_norm_sq d lam))
    · have hpos := norm_mul_le_first_zero hα hlam hsmall (torusBoxLift_mem_freqCube hlam θ)
      have hsq : (2 * π * α * ‖torusBoxLift d lam θ‖) ^ 2 < (Real.besselJOrderZero p 1) ^ 2 :=
        pow_lt_pow_left₀ hpos (by positivity) (by norm_num)
      have hlt : 4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2 <
          (Real.besselJOrderZero p 1) ^ 2 := by nlinarith
      intro h0
      have hc0 : Complex.besselJNormalized (p : ℂ)
          ((4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2 : ℝ) : ℂ) = 0 := by
        apply Complex.ext
        · simpa [Real.besselJNormalized_eq_re] using h0
        · exact Complex.besselJNormalized_ofReal_im p _
      obtain ⟨k, hk⟩ := (Complex.besselJNormalized_eq_zero_iff hp _).mp hc0
      have hre : 4 * π ^ 2 * α ^ 2 * ‖torusBoxLift d lam θ‖ ^ 2 =
          (Real.besselJOrderZero p (k + 1)) ^ 2 := by
        simpa [sq, ← Complex.ofReal_mul] using congrArg Complex.re hk
      have hmono : (Real.besselJOrderZero p 1) ^ 2 ≤ (Real.besselJOrderZero p (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (Real.besselJOrderZero_pos hp le_rfl).le
          ((Real.strictMono_besselJOrderZero hp).monotone (Nat.succ_pos k)) 2
      linarith

private lemma mFourierCoeff_torusBallInvMap {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusBallInvMap hd hα hlam hsmall) n = HAlpha d α lam n := by
  let e_toLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph
  have hpre_cube : e_toLp ⁻¹' freqCube d lam =
      Set.univ.pi (fun _ : Fin d ↦ Icc (-lam) lam) :=
    toLp_preimage_freqCube d lam
  have hF_emb : (∫ x in freqCube d lam, (ballFourierInvIntegrand d α x : ℂ) *
        (Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫) : ℂ)) =
      ∫ w in e_toLp ⁻¹' freqCube d lam,
        (ballFourierInvIntegrand d α (WithLp.toLp 2 w) : ℂ) *
          (Real.fourierChar
            (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), WithLp.toLp 2 w⟫) : ℂ) :=
    ((PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
      e_toLp.isOpenEmbedding.measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballFourierInvIntegrand d α x : ℂ) *
        (Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫) : ℂ))
      (freqCube d lam)).symm
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n (fun _ ↦ -1 / 2)]
  let S_unit : Set (Fin d → ℝ) := {u : Fin d → ℝ | ∀ i : Fin d, u i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  let S_lam : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Ioc (-lam) lam)
  let c_lam : NNReal := ⟨(2 * lam)⁻¹, by positivity⟩
  have hc_lam_coe : (c_lam : ENNReal) = ENNReal.ofReal ((2 * lam)⁻¹) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have h_pres1 : MeasurePreserving (fun x : ℝ ↦ (2 * lam) * x)
      volume (c_lam • volume) := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (fun x : ℝ ↦ (2 * lam) * x) volume = (c_lam : ENNReal) • volume
    rw [Real.map_volume_mul_left (by positivity), abs_of_pos (by positivity), hc_lam_coe]
  have : SigmaFinite (Measure.map (fun x : ℝ ↦ 2 * lam * x) volume) := by
    rw [h_pres1.map_eq]; infer_instance
  have h_pres : MeasurePreserving (fun u : Fin d → ℝ ↦ fun j : Fin d ↦ (2 * lam) * u j)
      volume (Measure.pi fun _ : Fin d ↦ c_lam • volume) := by
    refine ⟨Measurable.of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j), ?_⟩
    rw [volume_pi, Measure.pi_map_pi (f := fun _ : Fin d ↦ fun x : ℝ ↦ (2 * lam) * x)
      fun _ ↦ (by fun_prop : Measurable fun x : ℝ ↦ (2 * lam) * x).aemeasurable]
    congr 1; funext _; exact h_pres1.map_eq
  have hpre_lam : (fun u : Fin d → ℝ ↦ fun j : Fin d ↦ (2 * lam) * u j) ⁻¹' S_lam = S_unit := by
    ext u
    simp only [S_lam, S_unit, mem_preimage, Set.mem_pi, Set.mem_ofPred_eq, mem_Ioc]
    refine ⟨fun h j ↦ ⟨by nlinarith [(h j (mem_univ j)).1], by nlinarith [(h j (mem_univ j)).2]⟩,
      fun h j _ ↦ ⟨by nlinarith [(h j).1], by nlinarith [(h j).2]⟩⟩
  have h_int_trans := h_pres.setIntegral_preimage_emb
    (Homeomorph.isOpenEmbedding (Homeomorph.piCongrRight fun _ ↦
      Homeomorph.mulLeft₀ (2 * lam) (by positivity))).measurableEmbedding
    (fun w : Fin d → ℝ ↦ (ballFourierInvIntegrand d α (WithLp.toLp 2 w) : ℂ) *
      (Real.fourierChar
        (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), WithLp.toLp 2 w⟫) : ℂ))
    S_lam
  have hpi_smul : (Measure.pi fun _ : Fin d ↦ c_lam • (volume : Measure ℝ)) =
      (c_lam ^ d) • (volume : Measure (Fin d → ℝ)) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [smul_apply]
    rw [volume_pi_pi]
    simp only [ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin]
    push_cast; rfl
  rw [hpre_lam, hpi_smul, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_pow, Complex.real_smul, Complex.ofReal_pow] at h_int_trans
  have h_lhs : (∫ x : Fin d → ℝ in {x | ∀ (i : Fin d), x i ∈ Ioc (-1 / 2) (-1 / 2 + 1)},
      UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) •
        torusBallInvMap hd hα hlam hsmall (fun i ↦ (x i : UnitAddCircle))) =
      ((1 / (2 * (lam : ℂ))) ^ d) * ∫ w : Fin d → ℝ in S_lam,
        (ballFourierInvIntegrand d α (WithLp.toLp 2 w) : ℂ) *
          (Real.fourierChar
            (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), WithLp.toLp 2 w⟫) : ℂ) := by
    change (∫ u : Fin d → ℝ in S_unit,
      UnitAddTorus.mFourier (-n) (fun i ↦ (u i : UnitAddCircle)) •
        torusBallInvMap hd hα hlam hsmall (fun i ↦ (u i : UnitAddCircle))) = _
    have hc_coe : (((c_lam : ℝ) : ℂ)) = 1 / (2 * (lam : ℂ)) := by
      change (((2 * lam)⁻¹ : ℝ) : ℂ) = 1 / (2 * (lam : ℂ))
      push_cast; simp only [one_div]
    rw [hc_coe] at h_int_trans
    rw [← h_int_trans]
    have hS_unit_meas : MeasurableSet S_unit := by
      have hpi : MeasurableSet (Set.univ.pi fun _ : Fin d ↦ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) :=
        MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ioc
      have heq_set : (Set.univ.pi fun _ : Fin d ↦ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) = S_unit := by
        ext u; simp [S_unit]
      rwa [heq_set] at hpi
    refine setIntegral_congr_fun hS_unit_meas fun u (hu : u ∈ S_unit) ↦ ?_
    have hlift : torusBoxLift d lam (fun i ↦ (u i : UnitAddCircle)) =
        WithLp.toLp 2 (fun j ↦ (2 * lam) * u j) := by
      ext j
      change 2 * lam * (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2)
        ((u j : ℝ) : UnitAddCircle) : ℝ) = 2 * lam * u j
      simp only [QuotientAddGroup.equivIocMod_coe, (toIocMod_eq_self zero_lt_one).mpr (hu j)]
    have hchar : UnitAddTorus.mFourier (-n) (fun i ↦ (u i : UnitAddCircle)) =
        (Real.fourierChar
          (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)),
            WithLp.toLp 2 (fun j ↦ (2 * lam) * u j)⟫) : ℂ) := by
      change (∏ j : Fin d, (fourier (-n j) ((u j : ℝ) : UnitAddCircle) : ℂ)) =
        (Real.fourierChar
          (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)),
            WithLp.toLp 2 (fun j ↦ (2 * lam) * u j)⟫) : ℂ)
      simp only [fourier_coe_apply, Real.fourierChar_apply, PiLp.inner_apply,
        Int.cast_neg, RCLike.inner_apply, conj_trivial]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [← Finset.sum_neg_distrib]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hlam.ne']
    simp only [torusBallInvMap, ContinuousMap.coe_mk, smul_eq_mul, hlift, hchar]
    ring
  rw [h_lhs, HAlpha_def, hF_emb, hpre_cube]
  congr 1
  exact setIntegral_congr_set (Measure.ae_eq_set_pi fun _ _ ↦ Ioc_ae_eq_Icc)

private def fejer1D (N : ℕ) (θ : UnitAddCircle) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) θ : ℂ)‖ ^ 2

private lemma continuous_fejer1D (N : ℕ) : Continuous (fejer1D N) := by
  refine continuous_const.mul ((continuous_finsetSum _ fun m _ ↦ ?_).norm.pow 2)
  exact (fourier (m : ℤ)).continuous

private lemma fejer1D_nonneg (N : ℕ) (θ : UnitAddCircle) : 0 ≤ fejer1D N θ := by
  dsimp [fejer1D]; positivity

private lemma fejer1D_eq_sum (N : ℕ) (θ : UnitAddCircle) :
    (fejer1D N θ : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) * (fourier k θ : ℂ) := by
  have hnorm_sq : ((‖∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) θ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) θ : ℂ)) *
        star (∑ l ∈ Finset.range (N + 1), (fourier (l : ℤ) θ : ℂ)) := by
    let z : ℂ := ∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) θ : ℂ)
    change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' z).symm
  have hdouble : (∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) θ : ℂ)) *
        star (∑ l ∈ Finset.range (N + 1), (fourier (l : ℤ) θ : ℂ)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((N : ℝ) + 1 - |(k : ℝ)| : ℝ) : ℂ) * (fourier k θ : ℂ) := by
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hmul_fourier : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (fourier (p.1 : ℤ) θ : ℂ) * star (fourier (p.2 : ℤ) θ : ℂ) =
          (fourier ((p.1 : ℤ) + -(p.2 : ℤ)) θ : ℂ) := fun p _ ↦ by
      change (fourier (p.1 : ℤ) θ : ℂ) * starRingEnd ℂ (fourier (p.2 : ℤ) θ : ℂ) = _
      rw [← fourier_neg, ← fourier_add]
    rw [Finset.sum_congr rfl hmul_fourier]
    have hfiber : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.1 : ℤ) + -(p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hfiber]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hconst :
        (∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) + -(p.2 : ℤ) = k),
          (fourier ((x.1 : ℤ) + -(x.2 : ℤ)) θ : ℂ)) =
        (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) + -(p.2 : ℤ) = k)).card : ℂ) * (fourier k θ : ℂ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst]
    congr 1
    have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) + -(p.2 : ℤ) = k)).card = N + 1 - k.natAbs := by
      rw [← Finset.card_range (N + 1 - k.natAbs)]
      rcases le_or_gt 0 k with hk0 | hk0
      · refine Finset.card_bij (fun p _ ↦ p.2)
          (fun p hp ↦ by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega)
          (fun p₁ hp₁ p₂ hp₂ h_eq ↦ by
            simp only [Finset.mem_filter] at hp₁ hp₂
            ext <;> omega)
          (fun b hb ↦ ⟨(b + k.natAbs, b), by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb ⊢
            omega, rfl⟩)
      · refine Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega)
          (fun p₁ hp₁ p₂ hp₂ h_eq ↦ by
            simp only [Finset.mem_filter] at hp₁ hp₂
            ext <;> omega)
          (fun a ha ↦ ⟨(a, a + k.natAbs), by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
            omega, rfl⟩)
    have hnatAbs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · have h2 : ((k.natAbs : ℕ) : ℝ) = (k : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hk0)
        rw [h2, abs_of_nonneg (Int.cast_nonneg (R := ℝ) hk0)]
      · have h2 : ((k.natAbs : ℕ) : ℝ) = -(k : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) (Int.ofNat_natAbs_of_nonpos hk0.le)
        rw [h2, abs_of_neg (Int.cast_lt_zero (R := ℝ).mpr hk0)]
    have hnatAbsC : ((k.natAbs : ℕ) : ℂ) = ((|(k : ℝ)| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, hnatAbs]
    rw [hcard, Nat.cast_sub (by omega : k.natAbs ≤ N + 1), Nat.cast_add, Nat.cast_one, hnatAbsC]
    push_cast; ring
  have hfejer_def : (fejer1D N θ : ℂ) = (((N : ℝ) + 1)⁻¹ : ℂ) *
      ((‖∑ m ∈ Finset.range (N + 1), (fourier (m : ℤ) θ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [fejer1D]; rw [Complex.ofReal_mul, Complex.ofReal_inv]; push_cast; rfl
  rw [hfejer_def, hnorm_sq, hdouble, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc]; congr 1
  have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (N : ℝ) + 1 ≠ 0)
  push_cast; field_simp [hN1_ne]

/-- **Summability of `‖HAlpha d α lam n‖`**: the Fourier coefficients of `(𝓕 (ballKernel d α))⁻¹`
are absolutely summable on `ℤ^d`. -/
theorem summable_norm_HAlpha {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1) :
    Summable (fun n : Fin d → ℤ ↦ ‖HAlpha d α lam n‖) := by
  let Φ := torusBallInvMap hd hα hlam hsmall
  obtain ⟨M_Φ, hM_Φ⟩ :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ Φ.continuous.continuousOn
  let M : ℝ := max M_Φ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hΦ_bdd : ∀ θ : UnitAddTorus (Fin d), ‖Φ θ‖ ≤ M := fun θ ↦
    (hM_Φ θ (mem_univ θ)).trans (le_max_left _ _)
  let θ₀ : UnitAddTorus (Fin d) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have hm_θ₀ : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourier n θ₀ = (-1 : ℂ) ^ (∑ j : Fin d, n j) := fun n ↦ by
    change ∏ j : Fin d, (fourier (n j) ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) =
      (-1 : ℂ) ^ (∑ j : Fin d, n j)
    have hz : ∀ s : Finset (Fin d),
        ∏ j ∈ s, (fourier (n j) ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) =
          (-1 : ℂ) ^ (∑ j ∈ s, n j) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ih]
        congr 1
        rw [fourier_coe_apply,
          show 2 * π * Complex.I * (n a : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ) =
            (n a : ℂ) * (π * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_pi_mul_I]
    exact hz Finset.univ
  have h_fejer_bound : ∀ N : ℕ,
      (∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)),
        (∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) * ‖HAlpha d α lam n‖) ≤ M := by
    intro N
    let box_N := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
    let fejerD : UnitAddTorus (Fin d) → ℝ := fun θ ↦ ∏ j : Fin d, fejer1D N (θ j)
    have hfejerD_cont : Continuous fejerD :=
      continuous_finsetProd Finset.univ fun j _ ↦ (continuous_fejer1D N).comp (continuous_apply j)
    have hfejer_nn : ∀ θ, 0 ≤ fejerD θ := fun θ ↦
      Finset.prod_nonneg fun j _ ↦ fejer1D_nonneg N (θ j)
    have hfejer_int : ∫ θ : UnitAddTorus (Fin d), fejerD θ = 1 := by
      have h1d : ∫ z : UnitAddCircle, fejer1D N z = 1 := by
        have hvol_unit : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
          simp [AddCircle.volume_eq_smul_haarAddCircle]
        rw [hvol_unit]
        have hsum : ∫ z : UnitAddCircle, (fejer1D N z : ℂ) ∂AddCircle.haarAddCircle = 1 := by
          simp_rw [fejer1D_eq_sum]
          rw [integral_finsetSum (f := fun (k : ℤ) (z : UnitAddCircle) ↦
              ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) * (fourier k z : ℂ)) _ fun k _ ↦
            (continuous_const.mul (fourier k).continuous).integrable_of_hasCompactSupport
              (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)]
          simp_rw [integral_const_mul]
          have horth : ∀ k : ℤ, ∫ z : UnitAddCircle, (fourier k z : ℂ) ∂AddCircle.haarAddCircle =
              if k = 0 then 1 else 0 := fun k ↦ by
            have h0 := orthonormal_iff_ite.mp
              (orthonormal_fourier (T := (1 : ℝ))) 0 k
            rw [ContinuousMap.inner_toLp] at h0
            simp only [fourier_zero, map_one, mul_one, eq_comm (a := (0 : ℤ))] at h0
            exact h0
          simp_rw [horth]
          rw [Finset.sum_eq_single (0 : ℤ)]
          · simp
          · intro k _ hk; simp [hk]
          · intro h0; exact False.elim (h0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hre := congrArg Complex.re hsum
        have hc : (∫ z : UnitAddCircle, (fejer1D N z : ℂ) ∂AddCircle.haarAddCircle).re =
            ∫ z : UnitAddCircle, fejer1D N z ∂AddCircle.haarAddCircle :=
          (Complex.reCLM.integral_comp_comm
            ((Complex.continuous_ofReal.comp
              (continuous_fejer1D N)).integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle)
              (HasCompactSupport.of_compactSpace _))).symm
        rw [hc, Complex.one_re] at hre
        exact hre
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]; simp [h1d]
    have hprod_sum : ∀ θ : UnitAddTorus (Fin d),
        (fejerD (θ₀ - θ) : ℂ) * Φ θ =
          ∑ n ∈ box_N,
            (((∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) : ℝ) : ℂ) *
              ((-1 : ℂ) ^ (∑ j : Fin d, n j)) *
              (UnitAddTorus.mFourier (-n) θ • Φ θ) := fun θ ↦ by
      dsimp [fejerD, box_N]
      rw [Complex.ofReal_prod]
      simp_rw [fejer1D_eq_sum]
      rw [Finset.prod_univ_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← hm_θ₀ n]
      change ((∏ j : Fin d, ((1 - |(n j : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ)) *
          ∏ j : Fin d, (fourier (n j) (θ₀ j - θ j) : ℂ)) * Φ θ =
        (∏ j : Fin d, ((1 - |(n j : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ)) *
          (∏ j : Fin d, (fourier (n j) (θ₀ j) : ℂ)) *
          ((∏ j : Fin d, (fourier (-n j) (θ j) : ℂ)) • Φ θ)
      rw [smul_eq_mul, ← mul_assoc]
      congr 1
      rw [mul_assoc (∏ j : Fin d, ((1 - |(n j : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ))]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (((n j • (θ₀ j - θ j)).toCircle : ℂ)) =
        ((n j • θ₀ j).toCircle : ℂ) * (((-n j) • θ j).toCircle : ℂ)
      rw [sub_eq_add_neg, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, neg_smul,
        smul_neg]
    have hexpand : ∫ θ : UnitAddTorus (Fin d), (fejerD (θ₀ - θ) : ℂ) * Φ θ =
        ((∑ n ∈ box_N,
          (∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) * ‖HAlpha d α lam n‖ : ℝ) : ℂ) := by
      simp_rw [hprod_sum]
      rw [integral_finsetSum (f := fun n θ ↦
          (((∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (∑ j : Fin d, n j)) * (UnitAddTorus.mFourier (-n) θ • Φ θ)) _ fun n _ ↦
        (continuous_const.mul ((UnitAddTorus.mFourier (-n)).continuous.smul
          Φ.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul]
      have hmn : (∫ θ : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-n) θ • Φ θ) =
          HAlpha d α lam n := by
        have hvol_torus : (volume : Measure (UnitAddTorus (Fin d))) =
            Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle := by
          rw [volume_pi]; congr 1; funext; simp [AddCircle.volume_eq_smul_haarAddCircle]
        rw [hvol_torus]
        exact mFourierCoeff_torusBallInvMap hd hα hlam hsmall n
      rw [hmn, HAlpha_sign hd hα hlam hsmall n]
      have hsign_sq : ((-1 : ℂ) ^ (∑ j : Fin d, n j)) * ((-1 : ℂ) ^ (∑ j : Fin d, n j)) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      have hprod_cast :
          (∏ j : Fin d, ((1 : ℂ) - ((|(n j : ℝ)| : ℝ) : ℂ) / ((N : ℂ) + 1))) =
            (((∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) : ℝ) : ℂ) := by
        push_cast; rfl
      have hnorm_nn : ((‖((-1 : ℂ) ^ (∑ j : Fin d, n j)) * (‖HAlpha d α lam n‖ : ℂ)‖ : ℝ) : ℂ) =
          (((‖HAlpha d α lam n‖ : ℝ) : ℂ)) := by
        congr 1
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
      rw [hprod_cast, hnorm_nn, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ _), hsign_sq, one_mul]
    have hsum_nn : 0 ≤ ∑ n ∈ box_N,
        (∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) * ‖HAlpha d α lam n‖ := by
      refine Finset.sum_nonneg fun n hn ↦
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (norm_nonneg _)
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hn j)
      have habs : |(n j : ℝ)| ≤ (N : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
      have hdiv : |(n j : ℝ)| / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    rw [show ∑ n ∈ box_N, (∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) * ‖HAlpha d α lam n‖ =
        ‖∫ θ : UnitAddTorus (Fin d), (fejerD (θ₀ - θ) : ℂ) * Φ θ‖ by
      rw [hexpand, Complex.norm_real, Real.norm_of_nonneg hsum_nn]]
    have hshift_fejer : Continuous fun θ : UnitAddTorus (Fin d) ↦ fejerD (θ₀ - θ) :=
      hfejerD_cont.comp (continuous_sub_left θ₀)
    calc ‖∫ θ : UnitAddTorus (Fin d), (fejerD (θ₀ - θ) : ℂ) * Φ θ‖
        ≤ ∫ θ : UnitAddTorus (Fin d), ‖(fejerD (θ₀ - θ) : ℂ) * Φ θ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ : UnitAddTorus (Fin d), fejerD (θ₀ - θ) * M := by
          refine integral_mono (μ := volume)
            (((Complex.continuous_ofReal.comp hshift_fejer).mul
              Φ.continuous).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((hshift_fejer.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun θ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfejer_nn (θ₀ - θ))]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd θ) (hfejer_nn (θ₀ - θ))
      _ = M * ∫ θ : UnitAddTorus (Fin d), fejerD θ := by
          rw [integral_mul_const, mul_comm]; congr 1
          rw [show (fun θ : UnitAddTorus (Fin d) ↦ fejerD (θ₀ - θ)) =
              fun θ : UnitAddTorus (Fin d) ↦ fejerD (-θ + θ₀) by ext θ; rw [sub_eq_neg_add],
            integral_neg_eq_self (fun θ : UnitAddTorus (Fin d) ↦ fejerD (θ + θ₀)) volume,
            integral_add_right_eq_self fejerD θ₀]
      _ = M := by rw [hfejer_int, mul_one]
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := 2 ^ d * M) fun s ↦ ?_
  let K : ℕ := s.sup fun n ↦ Finset.univ.sup fun j : Fin d ↦ (n j).natAbs
  let N : ℕ := 2 * K + 1
  let box_N := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
  have hs_sub : s ⊆ box_N := fun n hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr <| by
    have hle1 : (n j).natAbs ≤ Finset.univ.sup (fun i : Fin d ↦ (n i).natAbs) :=
      Finset.le_sup (f := fun i : Fin d ↦ (n i).natAbs) (Finset.mem_univ j)
    have hle2 : Finset.univ.sup (fun i : Fin d ↦ (n i).natAbs) ≤ K :=
      Finset.le_sup (f := fun m : Fin d → ℤ ↦ Finset.univ.sup fun i : Fin d ↦ (m i).natAbs) hn
    have hle : (n j).natAbs ≤ K := hle1.trans hle2
    have hle_z : ((n j).natAbs : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr hle
    have habs : |(n j : ℤ)| ≤ (K : ℤ) := by rwa [Int.abs_eq_natAbs]
    have hKN : (K : ℤ) ≤ (N : ℤ) := by dsimp [N]; omega
    exact abs_le.mp (habs.trans hKN)
  have hweight_ge : ∀ n ∈ s, (1 / 2 : ℝ) ^ d ≤
      ∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1)) := fun n hn ↦ by
    rw [show (1 / 2 : ℝ) ^ d = ∏ _j : Fin d, (1 / 2 : ℝ) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
    have hle1 : (n j).natAbs ≤ Finset.univ.sup (fun i : Fin d ↦ (n i).natAbs) :=
      Finset.le_sup (f := fun i : Fin d ↦ (n i).natAbs) (Finset.mem_univ j)
    have hle2 : Finset.univ.sup (fun i : Fin d ↦ (n i).natAbs) ≤ K :=
      Finset.le_sup (f := fun m : Fin d → ℤ ↦ Finset.univ.sup fun i : Fin d ↦ (m i).natAbs) hn
    have hle : (n j).natAbs ≤ K := hle1.trans hle2
    have hle_z : ((n j).natAbs : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr hle
    have habs_z : |(n j : ℤ)| ≤ (K : ℤ) := by rwa [Int.abs_eq_natAbs]
    have hleK' : |(n j : ℝ)| ≤ (K : ℝ) := by exact_mod_cast habs_z
    rw [show (N : ℝ) + 1 = 2 * ((K : ℝ) + 1) by dsimp [N]; push_cast; ring]
    have hdiv : |(n j : ℝ)| / (2 * ((K : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hsum_le : (1 / 2 : ℝ) ^ d * ∑ n ∈ s, ‖HAlpha d α lam n‖ ≤ M := by
    calc (1 / 2 : ℝ) ^ d * ∑ n ∈ s, ‖HAlpha d α lam n‖
        = ∑ n ∈ s, (1 / 2 : ℝ) ^ d * ‖HAlpha d α lam n‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ s, (∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) * ‖HAlpha d α lam n‖ :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hweight_ge n hn) (norm_nonneg _)
      _ ≤ ∑ n ∈ box_N, (∏ j : Fin d, (1 - |(n j : ℝ)| / ((N : ℝ) + 1))) * ‖HAlpha d α lam n‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n hn _ ↦
            mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (norm_nonneg _)
          have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hn j)
          have habs : |(n j : ℝ)| ≤ (N : ℝ) :=
            abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
          have hdiv : |(n j : ℝ)| / ((N : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith)
          linarith
      _ ≤ M := h_fejer_bound N
  calc ∑ n ∈ s, ‖HAlpha d α lam n‖
      = 2 ^ d * ((1 / 2 : ℝ) ^ d * ∑ n ∈ s, ‖HAlpha d α lam n‖) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 ^ d * M := mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Fourier series of `(𝓕 (ballKernel d α))⁻¹` on `[-lam, lam]^d`**: for every
`ξ ∈ freqCube d lam`,
`∑' n, HAlpha d α lam n * e^{2π i ⟨n / (2 lam), ξ⟩} = (𝓕 (ballKernel d α) ξ)⁻¹`. -/
theorem fourierSeries_inv_fourier_ballKernel {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ freqCube d lam) :
    (∑' n : Fin d → ℤ, HAlpha d α lam n *
      Real.fourierChar (⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), ξ⟫)) =
      (𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) ξ)⁻¹ := by
  let Φ := torusBallInvMap hd hα hlam hsmall
  let θ_ξ : UnitAddTorus (Fin d) := fun j : Fin d ↦ ((ξ j / (2 * lam) : ℝ) : UnitAddCircle)
  have hcoeff : ∀ n, UnitAddTorus.mFourierCoeff Φ n = HAlpha d α lam n :=
    mFourierCoeff_torusBallInvMap hd hα hlam hsmall
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff Φ) := by
    refine Summable.of_norm ?_; simp_rw [hcoeff]; exact summable_norm_HAlpha hd hα hlam hsmall
  have hhas := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff θ_ξ
  have hterm : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff Φ n • UnitAddTorus.mFourier n θ_ξ =
        HAlpha d α lam n *
          Real.fourierChar (⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), ξ⟫) :=
    fun n ↦ by
      rw [hcoeff n, smul_eq_mul]; congr 1
      change (∏ j : Fin d, (fourier (n j) ((ξ j / (2 * lam) : ℝ) : UnitAddCircle) : ℂ)) = _
      have hreal : ⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), ξ⟫ =
          ∑ j : Fin d, ((n j : ℝ) / (2 * lam)) * ξ j := by
        simp [PiLp.inner_apply, mul_comm]
      rw [Real.fourierChar_apply, hreal, Finset.mul_sum]
      have harg : ((((2 : ℝ) * π * ∑ j : Fin d, ((n j : ℝ) / (2 * lam)) * ξ j) : ℝ) : ℂ) *
          Complex.I =
          ∑ j : Fin d, (2 * π * ((n j : ℝ) / (2 * lam)) * ξ j : ℂ) * Complex.I := by
        push_cast; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← Finset.mul_sum, harg, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp [hlam.ne']
  have hlift_norm : ‖torusBoxLift d lam θ_ξ‖ = ‖ξ‖ := by
    have hsq : ‖torusBoxLift d lam θ_ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      simp only [torusBoxLift, θ_ξ, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hξ j
      rcases eq_or_lt_of_le hj.1 with hleft | hgt
      · have heq : ξ j / (2 * lam) = -1 / 2 := by rw [← hleft]; field_simp [hlam.ne']
        have hcoe : ((-1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
          have : (1 / 2 : ℝ) = (-1 / 2 : ℝ) + (1 : ℝ) := by norm_num
          rw [this, AddCircle.coe_add_period]
        have hval : (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2)
              ((ξ j / (2 * lam) : ℝ) : UnitAddCircle) : ℝ) = 1 / 2 := by
          have harg_eq :
              ((ξ j / (2 * lam) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
            rw [heq, hcoe]
          rw [congrArg (fun z : UnitAddCircle ↦
            (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) z : ℝ)) harg_eq,
            QuotientAddGroup.equivIocMod_coe]
          exact (toIocMod_eq_self zero_lt_one).mpr ⟨by norm_num, by norm_num⟩
        rw [hval, ← hleft]; ring
      · have hmem : ξ j / (2 * lam) ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
          refine ⟨?_, ?_⟩
          · rw [lt_div_iff₀ (by positivity)]; linarith
          · rw [div_le_iff₀ (by positivity)]; norm_num; linarith [hj.2]
        have hval : (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2)
              ((ξ j / (2 * lam) : ℝ) : UnitAddCircle) : ℝ) = ξ j / (2 * lam) := by
          rw [QuotientAddGroup.equivIocMod_coe, toIocMod_eq_self zero_lt_one]; exact hmem
        rw [hval, show 2 * lam * (ξ j / (2 * lam)) = ξ j by field_simp [hlam.ne']]
    nlinarith [norm_nonneg (torusBoxLift d lam θ_ξ), norm_nonneg ξ]
  have hlift_zero : torusBoxLift d lam θ_ξ = 0 ↔ ξ = 0 := by
    rw [← norm_eq_zero, hlift_norm, norm_eq_zero]
  have hval_eq : Φ θ_ξ = (ballFourierInvIntegrand d α ξ : ℂ) := by
    dsimp [Φ, torusBallInvMap]
    by_cases hξ0 : ξ = 0
    · rw [hξ0, hlift_zero.mpr hξ0, ballFourierInvIntegrand_zero]
    · rw [ballFourierInvIntegrand_of_ne_zero (fun h ↦ hξ0 (hlift_zero.mp h)),
        ballFourierInvIntegrand_of_ne_zero hξ0, hlift_norm]
  simp_rw [hterm] at hhas
  rw [hhas.tsum_eq, hval_eq,
    ballFourierInvIntegrand_eq_fourier_inv hd hα (norm_mul_le_first_zero hα hlam hsmall hξ)]

/-- Exact `ℓ¹` norm of `HAlpha d α lam`:
`∑' n, ‖HAlpha d α lam n‖ = (√d * lam)^(d/2) / (α^(d/2) J_{d/2}(2π √d α lam))`. -/
theorem tsum_norm_HAlpha {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1) :
    (∑' n : Fin d → ℤ, ‖HAlpha d α lam n‖) =
      (√(d : ℝ) * lam) ^ ((d : ℝ) / 2) /
        (α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * √(d : ℝ) * α * lam)) := by
  let ξ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ lam)
  have hξ₀_mem : ξ₀ ∈ freqCube d lam := fun _ ↦ ⟨by linarith, le_rfl⟩
  have hξ₀_norm : ‖ξ₀‖ = √(d : ℝ) * lam := by
    have hsq : ‖ξ₀‖ ^ 2 = (√(d : ℝ) * lam) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      simp [ξ₀, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg ξ₀, mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hlam.le]
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hξ₀_norm
    have : 0 < √(d : ℝ) * lam := by positivity
    linarith
  have hseries := fourierSeries_inv_fourier_ballKernel hd hα hlam hsmall hξ₀_mem
  rw [← ballFourierInvIntegrand_eq_fourier_inv hd hα
    (norm_mul_le_first_zero hα hlam hsmall hξ₀_mem)] at hseries
  have hterm_pos : ∀ n : Fin d → ℤ,
      HAlpha d α lam n *
        Real.fourierChar (⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), ξ₀⟫) =
      (‖HAlpha d α lam n‖ : ℂ) := fun n ↦ by
    have hchar : (Real.fourierChar
        (⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), ξ₀⟫) : ℂ) =
        (-1 : ℂ) ^ (∑ j : Fin d, n j) := by
      rw [Real.fourierChar_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      have harg : ((((2 : ℝ) * π * ∑ j : Fin d, (ξ₀ j) * ((n j : ℝ) / (2 * lam))) : ℝ) : ℂ) *
          Complex.I = ((∑ j : Fin d, n j : ℤ) : ℂ) * (π * Complex.I) := by
        have hsum : (2 : ℝ) * π * ∑ j : Fin d, (ξ₀ j) * ((n j : ℝ) / (2 * lam)) =
            ((∑ j : Fin d, n j : ℤ) : ℝ) * π := by
          simp only [ξ₀, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change 2 * π * (lam * ((n j : ℝ) / (2 * lam))) = (n j : ℝ) * π
          field_simp [hlam.ne']
        rw [hsum, Complex.ofReal_mul, Complex.ofReal_intCast]; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hchar]
    calc HAlpha d α lam n * ((-1 : ℂ) ^ (∑ j : Fin d, n j))
        = (((-1 : ℂ) ^ (∑ j : Fin d, n j)) * (‖HAlpha d α lam n‖ : ℂ)) *
            ((-1 : ℂ) ^ (∑ j : Fin d, n j)) := by
          conv_lhs => rw [HAlpha_sign hd hα hlam hsmall n]
      _ = (((-1 : ℂ) ^ (∑ j : Fin d, n j)) * ((-1 : ℂ) ^ (∑ j : Fin d, n j))) *
            (‖HAlpha d α lam n‖ : ℂ) := by ring
      _ = (‖HAlpha d α lam n‖ : ℂ) := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
            show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
  have hnorm_eq : ∀ n : Fin d → ℤ,
      ((‖((-1 : ℂ) ^ (∑ j : Fin d, n j)) * (‖HAlpha d α lam n‖ : ℂ)‖ : ℝ) : ℂ) =
        (‖HAlpha d α lam n‖ : ℂ) := fun n ↦ by
    congr 1
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hseries' : (∑' n : Fin d → ℤ, (‖HAlpha d α lam n‖ : ℂ)) =
      (ballFourierInvIntegrand d α ξ₀ : ℂ) := by
    simpa only [hterm_pos, hnorm_eq] using hseries
  rw [← Complex.ofReal_tsum] at hseries'
  have hre := congrArg Complex.re hseries'
  rw [Complex.ofReal_re, ballFourierInvIntegrand_of_ne_zero hξ₀_ne, Complex.ofReal_re,
    hξ₀_norm] at hre
  exact hre.trans (by
    rw [show 2 * π * α * (√(d : ℝ) * lam) = 2 * π * √(d : ℝ) * α * lam by ring])

/-- Lattice points `n / (2 * lam)` in `EuclideanSpace ℝ (Fin d)` supporting the discrete inverse
measure `ν_α = ∑_{n ∈ ℤ^d} HAlpha d α lam n • δ_{n / (2 * lam)}`. -/
@[expose] def nuAlphaPoint (d : ℕ) (lam : ℝ) (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam))

private lemma ballKernel_fourier_inv_mul {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ freqCube d lam) :
    (∑' n : Fin d → ℤ, HAlpha d α lam n * (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ)) *
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) ξ = 1 := by
  have hneg_mem : -ξ ∈ freqCube d lam := fun j ↦ by
    have hj := hξ j; simp only [PiLp.neg_apply]; exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
  have hser := fourierSeries_inv_fourier_ballKernel hd hα hlam hsmall hneg_mem
  have hchar_neg : ∀ n : Fin d → ℤ,
      Real.fourierChar (⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), -ξ⟫) =
        (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ) := fun n ↦ by
    change (𝐞 (⟪nuAlphaPoint d lam n, -ξ⟫) : ℂ) = _; rw [inner_neg_right]
  simp_rw [hchar_neg] at hser
  have heven_F : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) (-ξ) =
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq,
      ← integral_neg_eq_self
        (fun x : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪x, -ξ⟫) • (ballKernel d α x : ℂ)) volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hball : ballKernel d α (-x) = ballKernel d α x := by
      rw [ballKernel_def]; simp [Set.indicator]
    rw [hball]; simp [inner_neg_left, inner_neg_right]
  rw [heven_F] at hser
  have hξ_lt := norm_mul_le_first_zero hα hlam hsmall hξ
  have hF_ne : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) ξ ≠ 0 := by
    intro h0
    have h1 := ballFourierInvIntegrand_eq_fourier_inv hd hα hξ_lt
    rw [h0, inv_zero] at h1
    by_cases hξ0 : ξ = 0
    · rw [hξ0, ballFourierInvIntegrand_zero] at h1
      simp only [Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero] at h1
      rcases h1 with (h2 | hG0) | hpi | hα0
      · exact (Real.rpow_pos_of_pos two_pos _).ne' h2
      · exact (Real.Gamma_pos_of_pos (by positivity)).ne' hG0
      · exact (Real.rpow_pos_of_pos (by positivity : 0 < 2 * π) _).ne' hpi
      · exact pow_ne_zero d hα.ne' hα0
    · have hx_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hp : -1 < (d : ℝ) / 2 := by
        have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hJ_pos := Real.besselJ_pos_of_pos_of_lt_first_zero hp (by positivity) hξ_lt
      rw [ballFourierInvIntegrand_of_ne_zero hξ0] at h1
      simp only [Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero] at h1
      rcases h1 with hnorm | hα0 | hJ0
      · exact (Real.rpow_pos_of_pos hx_pos _).ne' hnorm
      · exact (Real.rpow_pos_of_pos hα _).ne' hα0
      · exact hJ_pos.ne' hJ0
  rw [hser, inv_mul_cancel₀ hF_ne]

/-- **Lemma 3** (`Reconstruction_theorems_v4.tex`, Section 4, `\label{d-dim-conv-inv}`):
for `1 ≤ d`, `0 < α`, `0 < lam`, and `2 * π * √d * α * lam < j_{d/2}(1)`, discrete convolution with
`ν_α = ∑_{n ∈ ℤ^d} HAlpha d α lam n • δ_{n / (2 * lam)}` inverts convolution with `ballKernel d α`
on `PW¹([-lam, lam]^d)` and satisfies the sharp `L¹` operator norm bound. -/
theorem d_dim_conv_inv {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsPaleyWienerOne (freqCube d lam) f) :
    discreteConv (HAlpha d α lam) (nuAlphaPoint d lam)
        (f ⋆[mul ℂ ℂ] (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ))) =ᵐ[volume] f ∧
      ∫ x, ‖discreteConv (HAlpha d α lam) (nuAlphaPoint d lam) f x‖ ≤
        ((√(d : ℝ) * lam) ^ ((d : ℝ) / 2) /
          (α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * √(d : ℝ) * α * lam))) *
          ∫ x, ‖f x‖ := by
  have hsum := summable_norm_HAlpha hd hα hlam hsmall
  refine ⟨discreteConv_convolution_ae_eq_self hsum (convex_freqCube d lam)
      (integrable_ballKernel_complex d α)
      (fun ξ hξ ↦ ballKernel_fourier_inv_mul hd hα hlam hsmall (interior_subset hξ)) hf, ?_⟩
  exact (integral_norm_discreteConv_le hsum hf.integrable).trans_eq
    (by rw [tsum_norm_HAlpha hd hα hlam hsmall])

/-! ### 4. Main Higher-Dimensional Concentration Bound (Theorem 2) and Nyquist Density Bounds -/

private lemma ae_eq_discreteConv_convolution {d : ℕ} {lam : ℝ}
    {c : (Fin d → ℤ) → ℂ} (hc : Summable (fun n : Fin d → ℤ ↦ ‖c n‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable (fun x ↦ (g x : ℂ)) volume)
    {G : EuclideanSpace ℝ (Fin d) → ℂ} (hG : IsPaleyWienerOne (freqCube d lam) G)
    (hmul : ∀ ξ ∈ interior (freqCube d lam),
      (∑' n : Fin d → ℤ, c n * (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ)) *
        𝓕 (fun x ↦ (g x : ℂ)) ξ = 1) :
    G =ᵐ[volume] (discreteConv c (nuAlphaPoint d lam) G) ⋆[mul ℂ ℂ] (fun x ↦ (g x : ℂ)) := by
  have hf_int := integrable_discreteConv (p := nuAlphaPoint d lam) hc hG.integrable
  have hfg_int := hf_int.integrable_convolution (mul ℂ ℂ) hg
  have hdiff_int := hfg_int.sub hG.integrable
  have hF_zero : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 ((discreteConv c (nuAlphaPoint d lam) G) ⋆[mul ℂ ℂ] (fun x ↦ (g x : ℂ)) - G) ξ = 0 :=
    fun ξ ↦ by
      rw [hfg_int.fourier_sub hG.integrable, Pi.sub_apply,
        Real.fourier_mul_convolution_eq hf_int hg, fourier_discreteConv hc hG.integrable ξ]
      by_cases hξ : ξ ∈ interior (freqCube d lam)
      · have h1 : (∑' n : Fin d → ℤ, c n * (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ)) *
            𝓕 G ξ * 𝓕 (fun x ↦ (g x : ℂ)) ξ =
          ((∑' n : Fin d → ℤ, c n * (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ)) *
            𝓕 (fun x ↦ (g x : ℂ)) ξ) * 𝓕 G ξ := by ring
        rw [h1, hmul ξ hξ, one_mul, sub_self]
      · have hf0 : 𝓕 G ξ = 0 :=
          ((isPaleyWienerOne_iff_forall_notMem_interior_of_convex (convex_freqCube d lam)).mp
            hG).2 ξ hξ
        rw [hf0]; ring
  exact (hdiff_int.ae_eq_zero_of_fourier_ae_eq_zero (Eventually.of_forall hF_zero)).mono
    fun x hx ↦ (sub_eq_zero.mp hx).symm

/-- **Theorem 2** (`Reconstruction_theorems_v4.tex`, Section 2, `\label{thm2}`):
for `1 ≤ d`, `0 < α`, `0 < lam`, `2 * π * √d * α * lam < j_{d/2}(1)`, a measurable set
`N ⊆ ℝ^d`, and any `G ∈ PW¹([-lam, lam]^d)`,
`∫_{x ∈ N} ‖G x‖ ≤ ((√d * lam)^(d/2) / (α^(d/2) J_{d/2}(2π √d α lam))) *`
`(sup_x |N ∩ B(x, α)|) * ‖G‖₁`. -/
theorem theorem_2 {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : MeasurableSet N)
    {G : EuclideanSpace ℝ (Fin d) → ℂ} (hG : IsPaleyWienerOne (freqCube d lam) G) :
    ∫ x in N, ‖G x‖ ≤
      ((√(d : ℝ) * lam) ^ ((d : ℝ) / 2) /
        (α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * √(d : ℝ) * α * lam))) *
        (⨆ x : EuclideanSpace ℝ (Fin d), volume.real (N ∩ Metric.ball x α)) *
        ∫ x, ‖G x‖ := by
  have hsum := summable_norm_HAlpha hd hα hlam hsmall
  have hconv_ae := ae_eq_discreteConv_convolution hsum (integrable_ballKernel_complex d α) hG
    fun ξ hξ ↦ ballKernel_fourier_inv_mul hd hα hlam hsmall (interior_subset hξ)
  have hconc := concentration_of_convolution_inverse
    (W := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α)
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball hN
    (measurable_ballKernel d α) (support_ballKernel_subset d α) zero_le_one
    (abs_ballKernel_le_one d α)
    (integrable_discreteConv (p := nuAlphaPoint d lam) hsum hG.integrable)
    hG.integrable hconv_ae (d_dim_conv_inv hd hα hlam hsmall hG).2
  have hvadd : ∀ x : EuclideanSpace ℝ (Fin d),
      x +ᵥ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α = Metric.ball x α := fun x ↦ by
    ext y; simp [dist_eq_norm, sub_eq_add_neg]
  simp_rw [hvadd, one_mul] at hconc; exact hconc

/-- **Ball-window Nyquist density recovery** (`Reconstruction_theorems_v4.tex`, Section 2,
lines 126–130): when `2 * π * √d * α * lam < j_{d/2}(1)` and
`nyquistDensity N (Metric.ball 0 α) < Γ(d/2 + 1) J_{d/2}(2π √d α lam) / (2 (π α √d lam)^(d/2))`,
every `F ∈ PW¹([-lam, lam]^d)` is the unique best `L¹`-approximation in `PW¹([-lam, lam]^d)` to
`F + n` for any `n ∈ L¹` supported in `N`. -/
theorem highDim_ball_nyquist_recovery {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : MeasurableSet N)
    (hdens : nyquistDensity N (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α) <
      Real.Gamma ((d : ℝ) / 2 + 1) *
        Real.besselJ ((d : ℝ) / 2) (2 * π * √(d : ℝ) * α * lam) /
        (2 * (π * α * √(d : ℝ) * lam) ^ ((d : ℝ) / 2)))
    {F n Ftilde : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : IsPaleyWienerOne (freqCube d lam) F) (hn : Integrable n volume)
    (hnsupp : ∀ᵐ x ∂volume, x ∉ N → n x = 0)
    (hFtilde : IsPaleyWienerOne (freqCube d lam) Ftilde)
    (hne : ¬ (Ftilde =ᵐ[volume] F)) :
    ∫ x, ‖(F + n - F) x‖ < ∫ x, ‖(F + n - Ftilde) x‖ := by
  let p : ℝ := (d : ℝ) / 2
  have hp_pos : 0 < p := by
    have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [p]; linarith
  have hp : -1 < p := by linarith
  let C_inv : ℝ := (√(d : ℝ) * lam) ^ p /
    (α ^ p * Real.besselJ p (2 * π * √(d : ℝ) * α * lam))
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α
  have hJ_pos : 0 < Real.besselJ p (2 * π * √(d : ℝ) * α * lam) :=
    Real.besselJ_pos_of_pos_of_lt_first_zero hp (by positivity) hsmall
  have hC_nonneg : 0 ≤ C_inv := by dsimp [C_inv]; positivity
  have hK_vol : volume.real K = π ^ p / Real.Gamma (p + 1) * α ^ d := by
    rw [volume_real_ball_zero d hα, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (π ^ ((1 : ℝ) / 2)) d, ← Real.rpow_mul Real.pi_pos.le]
    congr 3; dsimp [p]; ring
  have hK_pos : 0 < volume.real K := by
    rw [hK_vol]; have := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1); positivity
  have hK_fin : volume K ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hprod_eq : C_inv * volume.real K =
      (π * α * √(d : ℝ) * lam) ^ p /
        (Real.Gamma (p + 1) * Real.besselJ p (2 * π * √(d : ℝ) * α * lam)) := by
    rw [hK_vol]; dsimp [C_inv]
    have hα_d : α ^ d = α ^ p * α ^ p := by
      rw [← Real.rpow_natCast α d, ← Real.rpow_add hα]; congr 1; dsimp [p]; ring
    have hpow_prod : (π * α * √(d : ℝ) * lam) ^ p = π ^ p * α ^ p * (√(d : ℝ) * lam) ^ p := by
      rw [show π * α * √(d : ℝ) * lam = (π * α) * (√(d : ℝ) * lam) by ring,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow Real.pi_pos.le hα.le]
    rw [hα_d, hpow_prod]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)).ne', hJ_pos.ne',
      (Real.rpow_pos_of_pos hα p).ne']
  have hCD : C_inv * (nyquistDensity N K * volume.real K) < 1 / 2 := by
    have hpos_den : 0 < Real.Gamma (p + 1) * Real.besselJ p (2 * π * √(d : ℝ) * α * lam) :=
      mul_pos (Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)) hJ_pos
    have hpos_num : 0 < (π * α * √(d : ℝ) * lam) ^ p := Real.rpow_pos_of_pos (by positivity) p
    calc C_inv * (nyquistDensity N K * volume.real K)
        = (C_inv * volume.real K) * nyquistDensity N K := by ring
      _ < (C_inv * volume.real K) *
            (Real.Gamma (p + 1) * Real.besselJ p (2 * π * √(d : ℝ) * α * lam) /
              (2 * (π * α * √(d : ℝ) * lam) ^ p)) := by
          refine mul_lt_mul_of_pos_left hdens ?_; rw [hprod_eq]; positivity
      _ = 1 / 2 := by
          rw [hprod_eq]
          have hJ_ne : Real.besselJ p (2 * π * √(d : ℝ) * α * lam) ≠ 0 := hJ_pos.ne'
          have hG_ne : Real.Gamma (p + 1) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)).ne'
          rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero hG_ne hJ_ne)
            (mul_ne_zero two_ne_zero hpos_num.ne'))]
          ring
  refine logan_recovery_uniqueness hN (fun G hG hG_ne ↦ ?_) hF hn hnsupp hFtilde hne
  refine recovery_of_concentration_bound hCD (fun G' hG' ↦ ?_) G hG hG_ne
  have hvadd : ∀ x : EuclideanSpace ℝ (Fin d), Metric.ball x α = x +ᵥ K := fun x ↦ by
    ext y; simp [K, dist_eq_norm, sub_eq_add_neg]
  have hsup_le : (⨆ x : EuclideanSpace ℝ (Fin d), volume.real (N ∩ Metric.ball x α)) ≤
      nyquistDensity N K * volume.real K := by
    simp_rw [hvadd]
    exact ciSup_le fun x ↦ volume_real_inter_vadd_le_nyquistDensity_mul N hK_pos hK_fin x
  calc ∫ x in N, ‖G' x‖
      ≤ C_inv * (⨆ x : EuclideanSpace ℝ (Fin d), volume.real (N ∩ Metric.ball x α)) *
          ∫ x, ‖G' x‖ := theorem_2 hd hα hlam hsmall hN hG'
    _ ≤ C_inv * (nyquistDensity N K * volume.real K) * ∫ x, ‖G' x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le hC_nonneg)
          (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma summable_and_tsum_prod_pi :
    ∀ (m : ℕ) (f : Fin m → ℤ → ℂ),
      (∀ j : Fin m, Summable (fun k : ℤ ↦ ‖f j k‖)) →
      Summable (fun n : Fin m → ℤ ↦ ‖∏ j : Fin m, f j (n j)‖) ∧
        (∑' n : Fin m → ℤ, ∏ j : Fin m, f j (n j)) = ∏ j : Fin m, ∑' k : ℤ, f j k
  | 0, f, _ => ⟨Summable.of_finite, by simp⟩
  | m + 1, f, hf => by
    obtain ⟨ih_sum, ih_tsum⟩ := summable_and_tsum_prod_pi m (fun j ↦ f j.succ) fun j ↦ hf j.succ
    let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℤ)
    have hprod_split : ∀ p : ℤ × (Fin m → ℤ),
        (∏ j : Fin (m + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]; rfl
    have hnorm_prod : Summable (fun p : ℤ × (Fin m → ℤ) ↦ ‖∏ j : Fin (m + 1), f j (e p j)‖) := by
      simp_rw [hprod_split, norm_mul]
      exact (hf 0).mul_of_nonneg ih_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine ⟨e.summable_iff.mp hnorm_prod, ?_⟩
    rw [← e.tsum_eq]; simp_rw [hprod_split]
    rw [← (hf 0).of_norm.tsum_mul_tsum ih_sum.of_norm
      (hnorm_prod.congr fun p ↦ by rw [hprod_split]).of_norm, ih_tsum,
      (Fin.prod_univ_succ (fun j : Fin (m + 1) ↦ ∑' k : ℤ, f j k)).symm]

private lemma fourierChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (Real.fourierChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (Real.fourierChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

/-- **Hypercube-window Nyquist density recovery** (`Reconstruction_theorems_v4.tex`, Section 2,
lines 131–134): for `0 < lam`, `0 < δ`, and `lam * δ < 1`, if
`nyquistDensity N (freqCube d (δ / 2)) < (1 / 2) * (Real.sin (π * lam * δ) / (π * lam * δ)) ^ d`,
then every `F ∈ PW¹([-lam, lam]^d)` is the unique best `L¹`-approximation in `PW¹([-lam, lam]^d)`
to `F + n` for any `n ∈ L¹` supported in `N`. -/
theorem highDim_cube_nyquist_recovery {d : ℕ} {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hsmall : lam * δ < 1)
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : MeasurableSet N)
    (hdens : nyquistDensity N (freqCube d (δ / 2)) <
      (1 / 2 : ℝ) * (Real.sin (π * lam * δ) / (π * lam * δ)) ^ d)
    {F n Ftilde : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : IsPaleyWienerOne (freqCube d lam) F) (hn : Integrable n volume)
    (hnsupp : ∀ᵐ x ∂volume, x ∉ N → n x = 0)
    (hFtilde : IsPaleyWienerOne (freqCube d lam) Ftilde)
    (hne : ¬ (Ftilde =ᵐ[volume] F)) :
    ∫ x, ‖(F + n - F) x‖ < ∫ x, ‖(F + n - Ftilde) x‖ := by
  let j1 : ℝ := Real.besselJOrderZero (1 / 2) 1
  have hj1_pos : 0 < j1 :=
    Real.besselJOrderZero_pos (by norm_num : (-1 : ℝ) < 1 / 2) le_rfl
  have hpi_le_j1 : π ≤ j1 := by
    have hj₁_zero : Real.besselJ (1 / 2) j1 = 0 :=
      Real.besselJ_besselJOrderZero (by norm_num : (-1 : ℝ) < 1 / 2) le_rfl
    rw [Real.besselJ_one_half hj1_pos] at hj₁_zero
    have hfac_ne : Real.sqrt (2 / (π * j1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos Real.pi_pos hj1_pos))).ne'
    have hsin0 : Real.sin j1 = 0 :=
      (mul_eq_zero.mp hj₁_zero).resolve_left hfac_ne
    by_contra! hlt
    exact (Real.sin_pos_of_pos_of_lt_pi hj1_pos hlt).ne' hsin0
  have hsmall1 : 2 * π * √((1 : ℕ) : ℝ) * (δ / 2) * lam <
      Real.besselJOrderZero (((1 : ℕ) : ℝ) / 2) 1 := by
    rw [show 2 * π * √((1 : ℕ) : ℝ) * (δ / 2) * lam = π * (lam * δ) by simp; ring]
    exact (mul_lt_mul_of_pos_left hsmall Real.pi_pos).trans_le (by simpa [j1] using hpi_le_j1)
  have hsin_pos : 0 < Real.sin (π * lam * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [show π * lam * δ = π * (lam * δ) by ring]
          exact (mul_lt_mul_of_pos_left hsmall Real.pi_pos).trans_eq (mul_one _))
  let c₁ : ℤ → ℂ := fun k ↦ HAlpha 1 (δ / 2) lam (fun _ : Fin 1 ↦ k)
  let cCube : (Fin d → ℤ) → ℂ := fun n ↦ ∏ j : Fin d, c₁ (n j)
  have hc₁_sum : Summable (fun k : ℤ ↦ ‖c₁ k‖) :=
    (Equiv.funUnique (Fin 1) ℤ).symm.summable_iff.mpr
      (summable_norm_HAlpha le_rfl (half_pos hδ) hlam hsmall1)
  have hc₁_tsum : (∑' k : ℤ, ‖c₁ k‖) = π * lam / Real.sin (π * lam * δ) := by
    have h1 := tsum_norm_HAlpha le_rfl (half_pos hδ) hlam hsmall1
    rw [show 2 * π * √((1 : ℕ) : ℝ) * (δ / 2) * lam = π * lam * δ by simp; ring,
      show (((1 : ℕ) : ℝ) / 2) = 1 / 2 by norm_num, Real.besselJ_one_half (by positivity)] at h1
    have hc1_eq : (∑' k : ℤ, ‖c₁ k‖) = ∑' n : Fin 1 → ℤ, ‖HAlpha 1 (δ / 2) lam n‖ :=
      (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq (fun n : Fin 1 → ℤ ↦ ‖HAlpha 1 (δ / 2) lam n‖)
    rw [hc1_eq, h1, Real.sqrt_div zero_le_two,
      show π * (π * lam * δ) = (π * π) * (lam * δ) by ring,
      Real.sqrt_mul (mul_nonneg Real.pi_pos.le Real.pi_pos.le),
      Real.sqrt_mul_self Real.pi_pos.le, Real.sqrt_mul hlam.le,
      show (√((1 : ℕ) : ℝ) * lam) ^ ((1 : ℝ) / 2) = Real.sqrt lam by
        simp [Real.sqrt_eq_rpow],
      show (δ / 2) ^ ((1 : ℝ) / 2) = Real.sqrt (δ / 2) by simp [Real.sqrt_eq_rpow],
      Real.sqrt_div hδ.le]
    have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hlam_ne : Real.sqrt lam ≠ 0 := Real.sqrt_ne_zero'.mpr hlam
    have hδ_ne : Real.sqrt δ ≠ 0 := Real.sqrt_ne_zero'.mpr hδ
    field_simp [h2_ne, hlam_ne, hδ_ne, hsin_pos.ne', Real.pi_ne_zero]
    simp only [Real.sq_sqrt hlam.le]
  obtain ⟨hcCube_sum, hcCube_tsum_c⟩ := summable_and_tsum_prod_pi d (fun _ k ↦ ((‖c₁ k‖ : ℝ) : ℂ))
    fun _ ↦ by simpa [Complex.norm_real] using hc₁_sum
  have hcCube_norm_sum : Summable (fun n : Fin d → ℤ ↦ ‖cCube n‖) :=
    hcCube_sum.congr fun n ↦ by simp [cCube, Complex.norm_real]
  have hcCube_norm_tsum : (∑' n : Fin d → ℤ, ‖cCube n‖) =
      (π * lam / Real.sin (π * lam * δ)) ^ d := by
    have hcCube_tsum_c' : (((∑' n : Fin d → ℤ, ∏ j : Fin d, ‖c₁ (n j)‖) : ℝ) : ℂ) =
        (((π * lam / Real.sin (π * lam * δ)) ^ d : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      simp_rw [Complex.ofReal_prod]
      rw [hcCube_tsum_c, Finset.prod_const, Finset.card_fin, ← Complex.ofReal_tsum, hc₁_tsum,
        Complex.ofReal_pow]
    simpa [cCube] using Complex.ofReal_injective hcCube_tsum_c'
  let g₁ : ℝ → ℝ := (Icc (-δ / 2) (δ / 2)).indicator 1
  let gCube : EuclideanSpace ℝ (Fin d) → ℝ := (freqCube d (δ / 2)).indicator 1
  have h1d_inv : ∀ y ∈ Icc (-lam) lam,
      (∑' k : ℤ, c₁ k * (𝐞 (-((k : ℝ) / (2 * lam) * y)) : ℂ)) *
        𝓕 (fun v : ℝ ↦ (g₁ v : ℂ)) y = 1 := fun y hy ↦ by
    let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ y)
    have hy₁_mem : y₁ ∈ freqCube 1 lam := fun _ ↦ hy
    have hmul1 := ballKernel_fourier_inv_mul le_rfl (half_pos hδ) hlam hsmall1 hy₁_mem
    have hF1_eq : 𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (ballKernel 1 (δ / 2) x : ℂ)) y₁ =
        𝓕 (fun v : ℝ ↦ (g₁ v : ℂ)) y := by
      have h_fu := (volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
        (fun x : Fin 1 → ℝ ↦
          𝐞 (-⟪WithLp.toLp 2 x, y₁⟫) • (ballKernel 1 (δ / 2) (WithLp.toLp 2 x) : ℂ))
      have h_lp := (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 𝐞 (-⟪x, y₁⟫) • (ballKernel 1 (δ / 2) x : ℂ))
      rw [Real.fourier_eq, Real.fourier_eq, ← h_lp]
      trans ∫ x : ℝ,
          𝐞 (-⟪WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x), y₁⟫) •
            (ballKernel 1 (δ / 2)
              (WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x)) : ℂ)
      · exact h_fu.symm
      refine integral_congr_ae ?_
      filter_upwards [Ioo_ae_eq_Icc (a := -δ / 2) (b := δ / 2)] with v hv
      have hnorm_v : ‖WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm v)‖ = |v| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      have hmem : WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm v) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (δ / 2) ↔ v ∈ Ioo (-δ / 2) (δ / 2) := by
        rw [Metric.mem_ball, dist_zero_right, hnorm_v, abs_lt, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith
      have hind : ballKernel 1 (δ / 2)
          (WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm v)) = g₁ v := by
        rw [ballKernel_def]; dsimp [g₁]
        by_cases h1v : v ∈ Ioo (-δ / 2) (δ / 2)
        · rw [Set.indicator_of_mem (hmem.mpr h1v), Set.indicator_of_mem (Ioo_subset_Icc_self h1v)]
          rfl
        · have h2v : v ∉ Icc (-δ / 2) (δ / 2) := fun hm ↦ h1v (hv.mpr hm)
          rw [Set.indicator_of_notMem (mt hmem.mp h1v), Set.indicator_of_notMem h2v]
      have hinner : ⟪WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm v), y₁⟫ =
          ⟪v, y⟫ := by
        simp [y₁, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [hind, hinner]
    rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq
      (fun n : Fin 1 → ℤ ↦
        HAlpha 1 (δ / 2) lam n * (𝐞 (-⟪nuAlphaPoint 1 lam n, y₁⟫) : ℂ))] at hmul1
    have hchar1 : ∀ k : ℤ,
        HAlpha 1 (δ / 2) lam ((Equiv.funUnique (Fin 1) ℤ).symm k) *
          (𝐞 (-⟪nuAlphaPoint 1 lam ((Equiv.funUnique (Fin 1) ℤ).symm k), y₁⟫) : ℂ) =
        c₁ k * (𝐞 (-((k : ℝ) / (2 * lam) * y)) : ℂ) := fun k ↦ by
      have heq : (Equiv.funUnique (Fin 1) ℤ).symm k = fun _ : Fin 1 ↦ k := rfl
      simp [heq, c₁, nuAlphaPoint, y₁, PiLp.inner_apply, mul_comm]
    simp_rw [hchar1] at hmul1; rwa [hF1_eq] at hmul1
  let K : Set (EuclideanSpace ℝ (Fin d)) := freqCube d (δ / 2)
  have hK_meas : MeasurableSet K := measurableSet_freqCube d (δ / 2)
  have hK_bdd : Bornology.IsBounded K := isBounded_closedBall.subset fun x hx ↦
    mem_closedBall_zero_iff.mpr (norm_le_sqrt_mul_of_mem_freqCube (by positivity) hx)
  have hK_vol : volume.real K = δ ^ d := by
    rw [Measure.real,
      ← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hK_meas.nullMeasurableSet,
      toLp_preimage_freqCube, volume_pi_pi]
    simp [Real.volume_Icc, ENNReal.toReal_ofReal hδ.le]
  have hK_pos : 0 < volume.real K := by rw [hK_vol]; positivity
  have hK_fin : volume K ≠ ⊤ := hK_bdd.measure_lt_top.ne
  have hgCube_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (gCube x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp
      ((integrableOn_const (hs := hK_fin) (hC := by simp)).integrable_indicator hK_meas)
  have hinv_cube : ∀ ξ ∈ interior (freqCube d lam),
      (∑' n : Fin d → ℤ, cCube n * (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ)) *
        𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (gCube x : ℂ)) ξ = 1 := fun ξ hξ ↦ by
    have hξ_mem : ξ ∈ freqCube d lam := interior_subset hξ
    obtain ⟨_, htsum_char⟩ := summable_and_tsum_prod_pi d
      (fun j k ↦ c₁ k * (𝐞 (-((k : ℝ) / (2 * lam) * ξ j)) : ℂ))
      fun j ↦ hc₁_sum.congr fun k ↦ by rw [norm_mul, Circle.norm_coe, mul_one]
    have hprod_char : ∀ n : Fin d → ℤ,
        cCube n * (𝐞 (-⟪nuAlphaPoint d lam n, ξ⟫) : ℂ) =
          ∏ j : Fin d, (c₁ (n j) * (𝐞 (-((n j : ℝ) / (2 * lam) * ξ j)) : ℂ)) := fun n ↦ by
      dsimp [cCube, nuAlphaPoint]
      rw [Finset.prod_mul_distrib]
      congr 1
      have hsum : ∑ j : Fin d, -((n j : ℝ) / (2 * lam) * ξ j) =
          -⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), ξ⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hsum, fourierChar_sum]
    simp_rw [hprod_char]; rw [htsum_char]
    have hF_prod : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (gCube x : ℂ)) ξ =
        ∏ j : Fin d, 𝓕 (fun v : ℝ ↦ (g₁ v : ℂ)) (ξ j) := by
      rw [Real.fourier_eq, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
      have hfun : (fun u : Fin d → ℝ ↦
          𝐞 (-⟪WithLp.toLp 2 u, ξ⟫) • (gCube (WithLp.toLp 2 u) : ℂ)) =
          fun u : Fin d → ℝ ↦ ∏ j : Fin d, (𝐞 (-(u j * ξ j)) • (g₁ (u j) : ℂ)) := by
        ext u
        have hind : (gCube (WithLp.toLp 2 u) : ℂ) = ∏ j : Fin d, (g₁ (u j) : ℂ) := by
          by_cases hu : ∀ j : Fin d, u j ∈ Icc (-δ / 2) (δ / 2)
          · have huK : WithLp.toLp 2 u ∈ K := fun j ↦ by
              simpa [neg_div] using hu j
            dsimp [gCube, g₁]
            rw [Set.indicator_of_mem huK]
            simp [hu]
          · have huK : WithLp.toLp 2 u ∉ K := fun hK' ↦ hu fun j ↦ by
              simpa [neg_div] using hK' j
            push Not at hu; obtain ⟨j₀, hj₀⟩ := hu
            have hprod0 : (∏ j : Fin d, (g₁ (u j) : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g₁, hj₀])
            dsimp [gCube]
            rw [Set.indicator_of_notMem huK, hprod0, Complex.ofReal_zero]
        rw [hind]
        change (𝐞 (-⟪WithLp.toLp 2 u, ξ⟫) : ℂ) * _ =
          ∏ j : Fin d, ((𝐞 (-(u j * ξ j)) : ℂ) * (g₁ (u j) : ℂ))
        rw [Finset.prod_mul_distrib]
        congr 1
        have hsum : ∑ j : Fin d, -(u j * ξ j) = -⟪WithLp.toLp 2 u, ξ⟫ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [← hsum, fourierChar_sum]
      rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (fun j v ↦ 𝐞 (-(v * ξ j)) • (g₁ v : ℂ))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Real.fourier_eq]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp [RCLike.inner_apply, mul_comm]
    rw [hF_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ h1d_inv (ξ j) (hξ_mem j)
  let C_inv : ℝ := (π * lam / Real.sin (π * lam * δ)) ^ d
  have hC_nonneg : 0 ≤ C_inv := by dsimp [C_inv]; positivity
  have hCD : C_inv * (nyquistDensity N K * volume.real K) < 1 / 2 := by
    have hprod_eq : C_inv * volume.real K = (π * lam * δ / Real.sin (π * lam * δ)) ^ d := by
      dsimp [C_inv]; rw [hK_vol, ← mul_pow]; congr 1; ring
    calc C_inv * (nyquistDensity N K * volume.real K)
        = (C_inv * volume.real K) * nyquistDensity N K := by ring
      _ < (π * lam * δ / Real.sin (π * lam * δ)) ^ d *
            ((1 / 2 : ℝ) * (Real.sin (π * lam * δ) / (π * lam * δ)) ^ d) := by
          rw [hprod_eq]; exact mul_lt_mul_of_pos_left hdens (by positivity)
      _ = 1 / 2 := by
          rw [mul_left_comm, ← mul_pow]
          have h1 : (π * lam * δ / Real.sin (π * lam * δ)) *
              (Real.sin (π * lam * δ) / (π * lam * δ)) = 1 := by
            field_simp [hsin_pos.ne', (by positivity : π * lam * δ ≠ 0)]
          rw [h1, one_pow, mul_one]
  refine logan_recovery_uniqueness hN (fun G hG hG_ne ↦ ?_) hF hn hnsupp hFtilde hne
  refine recovery_of_concentration_bound hCD (fun G' hG' ↦ ?_) G hG hG_ne
  let f' : EuclideanSpace ℝ (Fin d) → ℂ := discreteConv cCube (nuAlphaPoint d lam) G'
  have hconv_ae := ae_eq_discreteConv_convolution hcCube_norm_sum hgCube_int hG' hinv_cube
  have hf'_bound : ∫ x, ‖f' x‖ ≤ C_inv * ∫ x, ‖G' x‖ :=
    (integral_norm_discreteConv_le hcCube_norm_sum hG'.integrable).trans_eq
      (by rw [hcCube_norm_tsum])
  have hconc := concentration_of_convolution_inverse hK_meas hK_bdd hN
    (measurable_const.indicator hK_meas) support_indicator_subset zero_le_one
    (fun x ↦ by
      change |(K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)| ≤ 1
      by_cases hx : x ∈ K <;> simp [hx])
    (integrable_discreteConv hcCube_norm_sum hG'.integrable) hG'.integrable hconv_ae hf'_bound
  have hsup_le : (⨆ y : EuclideanSpace ℝ (Fin d), volume.real (N ∩ (y +ᵥ K))) ≤
      nyquistDensity N K * volume.real K :=
    ciSup_le fun y ↦ volume_real_inter_vadd_le_nyquistDensity_mul N hK_pos hK_fin y
  calc ∫ x in N, ‖G' x‖
      ≤ 1 * C_inv * (⨆ y : EuclideanSpace ℝ (Fin d), volume.real (N ∩ (y +ᵥ K))) *
          ∫ x, ‖G' x‖ := hconc
    _ ≤ C_inv * (nyquistDensity N K * volume.real K) * ∫ x, ‖G' x‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le hC_nonneg)
          (integral_nonneg fun _ ↦ norm_nonneg _)

end Papers.arxiv_2210_10029

end
