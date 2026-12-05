module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.MartingaleNormality
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Multivariate Asymptotic Normality of the OLS Estimator under Real Limit Spectrum

This module establishes the first part of Theorem 2.4 (`\label{Thm_Norm}`, real-spectrum case) of
Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly
unstable processes* (`arXiv:2211.03385v2`): when `(H₁)`, `(H₂₁)`, and `(H₃)` hold and all
eigenvalues of the limit companion matrix `A` are real, the standardized fluctuation
`√n V_n^{-1/2} P_nᵀ (\widehat{θ}_n - θ_n)` converges in distribution to `𝒩_p(0, H₀⁻¹)`.

## Main declarations

* `arOlsNormVecReal`, `tendstoInDistribution_ols_realSpectrum`: standardized real-spectrum OLS
  fluctuation vector and its multivariate Gaussian limit `𝒩_p(0, H₀⁻¹)` (Theorem 2.4,
  `\label{Thm_Norm}`).

## Source correspondence

* Section 2.2 (Theorem 2.4, `\label{Thm_Norm}`): `arOlsNormVecReal`,
  `tendstoInDistribution_ols_realSpectrum`.
* Section 3.4 (`\label{Sec_ProofNorm}`): proof via
  `tendstoInDistribution_arRenormMartVec_realSpectrum`, `tendsto_measureReal_arRenormGramReal`,
  and continuous Slutsky transfer.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

section MultivariateOLSNormality

/-- Standardized real-spectrum OLS fluctuation vector
`√n V_n^{-1/2} P_nᵀ (\widehat{θ}_n - θ_n)` (Theorem 2.4, `\label{Thm_Norm}`). -/
noncomputable def arOlsNormVecReal {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i : Fin p ↦
    Real.sqrt (n : ℝ) *
      (((arRateDiagSqrtInv (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
        (arEigenMatrix (arEigenBranch θSeq lam n))ᵀ).mulVec
        (fun j : Fin p ↦ ((arOlsEst θSeq Φ₀ ε n ω j - θSeq n j : ℝ) : ℂ)) i).re

private lemma measurable_arOlsNormVecReal {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {θSeq : ℕ → Fin p → ℝ} {lam : Fin p → ℂ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) (n : ℕ) :
    Measurable (arOlsNormVecReal θSeq lam Φ₀ ε n) := by
  have hols := measurable_arOlsEst (θSeq := θSeq) hNoise n
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  dsimp only [arOlsNormVecReal]
  refine Measurable.const_mul ?_ _
  simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul ?_ _
  exact ((measurable_pi_apply j).comp hols).sub measurable_const

/-- **Multivariate OLS asymptotic normality under real limit eigenvalues** (Theorem 2.4,
`\label{Thm_Norm}`): when `(H₁)`, `(H₂₁)`, `(H₃)`, and `IsNearlyUnstableNoise` hold and all
eigenvalues of `A` are real, `√n V_n^{-1/2} P_nᵀ (\widehat{θ}_n - θ_n)` converges in distribution
to `𝒩_p(0, H₀⁻¹)`. -/
theorem tendstoInDistribution_ols_realSpectrum {p : ℕ} [NeZero p] {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (him : ∀ j : Fin p, (lam j).im = 0)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 (arPrecisionStdReal lam)⁻¹) P') :
    TendstoInDistribution (arOlsNormVecReal θSeq lam Φ₀ ε) atTop Z (fun _ ↦ P) P' := by
  have hH3' := isHypH3_iff.mp hH3
  have hH0_pos : (arPrecisionStdReal lam).PosDef := posDef_arPrecisionStdReal hH1 hH21 him
  have hH_pos : (arPrecisionReal lam σSq).PosDef :=
    posDef_arPrecisionReal hH1 hH21 him hNoise.σSq_pos
  have hS_pos : (σSq • arPrecisionReal lam σSq).PosDef :=
    posDef_smul_arPrecisionReal hH1 hH21 him hNoise.σSq_pos
  let P_mart : Measure (EuclideanSpace ℝ (Fin p)) :=
    multivariateGaussian 0 (σSq • arPrecisionReal lam σSq)
  have hmart_clt : TendstoInDistribution (arRenormMartVec θSeq lam Φ₀ ε) atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P) P_mart :=
    tendstoInDistribution_arRenormMartVec_realSpectrum hH1 hH21 hH3 him hNoise
      ⟨aemeasurable_id, Measure.map_id⟩
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin p × Fin p) :=
    fun n ω ↦ WithLp.toLp 2 (arRenormGramReal θSeq lam Φ₀ ε n n ω).vec
  let y₀ : EuclideanSpace ℝ (Fin p × Fin p) := WithLp.toLp 2 (arPrecisionReal lam σSq).vec
  have hY_meas : ∀ n, Measurable (Y n) := by
    intro n
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p × Fin p ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun ij ↦ ?_)
    have hY_ij : (fun ω ↦ Y n ω ij) = fun ω ↦ (arRenormGramReal θSeq lam Φ₀ ε n n ω).vec ij := rfl
    rw [hY_ij]
    dsimp only [Matrix.vec]
    simp_rw [arRenormGramReal_def, arRenormGramComplex_def, Matrix.map_apply]
    refine Measurable.comp Complex.measurable_re ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun a _ ↦ Measurable.mul_const ?_ _
    refine Finset.measurable_sum _ fun b _ ↦ Measurable.const_mul ?_ _
    refine Complex.measurable_ofReal.comp ?_
    simp only [varEmpCovHorizon_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
    refine Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ ?_) _
    have hstate : Measurable (fun ω ↦ varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω) :=
      ((hNoise.stronglyMeasurable_varStateArray _ n k).mono ((arFiltration Φ₀ ε n).le k)).measurable
    exact ((measurable_pi_apply b).comp hstate).mul ((measurable_pi_apply a).comp hstate)
  have hnorm_vec_r : ∀ M : Matrix (Fin p) (Fin p) ℝ, ‖WithLp.toLp 2 M.vec‖ = ‖M‖ := by
    intro M
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Matrix.vec, Real.rpow_two, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hY_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n ↦ P.real {ω | ε' ≤ dist (Y n ω) y₀}) atTop (𝓝 0) := by
    intro ε' hε'
    have h1 := tendsto_measureReal_arRenormGramReal hH1 hH21 hH3 hNoise hε'
    refine h1.congr fun n ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, dist_eq_norm, Y, y₀, ← WithLp.toLp_sub, ← Matrix.vec_sub,
      hnorm_vec_r]
  let d₀ : ℝ := (arPrecisionReal lam σSq).det
  have hd₀_pos : 0 < d₀ := hH_pos.det_pos
  let g : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p × Fin p) →
      EuclideanSpace ℝ (Fin p) :=
    fun xy ↦ WithLp.toLp 2
      (((max (d₀ / 2) (unvec xy.2.ofLp).det)⁻¹ • (unvec xy.2.ofLp).adjugate).mulVec xy.1.ofLp)
  have hunvec_cont : Continuous (fun y : EuclideanSpace ℝ (Fin p × Fin p) ↦ unvec y.ofLp) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hji : Continuous (fun y : EuclideanSpace ℝ (Fin p × Fin p) ↦ y.ofLp (j, i)) :=
      (continuous_apply (j, i)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin p × Fin p ↦ ℝ))
    simpa [unvec_apply] using hji
  have hg_cont : Continuous g := by
    have hdet_cont : Continuous (fun y : EuclideanSpace ℝ (Fin p × Fin p) ↦
        (unvec y.ofLp).det) :=
      (Continuous.matrix_det continuous_id).comp hunvec_cont
    have hadj_cont : Continuous (fun y : EuclideanSpace ℝ (Fin p × Fin p) ↦
        (unvec y.ofLp).adjugate) :=
      (Continuous.matrix_adjugate continuous_id).comp hunvec_cont
    have hclamp_cont : Continuous (fun y : EuclideanSpace ℝ (Fin p × Fin p) ↦
        (max (d₀ / 2) (unvec y.ofLp).det)⁻¹) :=
      (continuous_const.max hdet_cont).inv₀ fun y ↦
        (lt_of_lt_of_le (half_pos hd₀_pos) (le_max_left _ _)).ne'
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    have hij_cont : ∀ j : Fin p, Continuous (fun xy : EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin p × Fin p) ↦
          (max (d₀ / 2) (unvec xy.2.ofLp).det)⁻¹ * (unvec xy.2.ofLp).adjugate i j) :=
      fun j ↦ (hclamp_cont.comp continuous_snd).mul
        (((continuous_apply j).comp ((continuous_apply i).comp hadj_cont)).comp continuous_snd)
    have xj_cont : ∀ j : Fin p, Continuous (fun xy : EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin p × Fin p) ↦ xy.1.ofLp j) :=
      fun j ↦ (continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp continuous_fst)
    fun_prop
  have hg_y0 : ∀ z : EuclideanSpace ℝ (Fin p),
      g (z, y₀) = WithLp.toLp 2 ((arPrecisionReal lam σSq)⁻¹.mulVec z.ofLp) := by
    intro z
    have hunvec_y0 : unvec y₀.ofLp = arPrecisionReal lam σSq := unvec_vec _
    dsimp only [g]
    rw [hunvec_y0, max_eq_right (by linarith), Matrix.inv_def, Ring.inverse_eq_inv']
  have hg_clt : TendstoInDistribution (fun n ω ↦ g (arRenormMartVec θSeq lam Φ₀ ε n ω, Y n ω))
      atTop (fun z ↦ g (z, y₀)) (fun _ ↦ P) P_mart :=
    hmart_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge (W := Y) hg_cont
      (fun n ↦ (hY_meas n).aemeasurable) (fun _ hε' ↦ hY_lim hε')
  obtain ⟨δ, hδ_pos, hδ_det⟩ := Metric.continuousAt_iff.mp
    ((Continuous.matrix_det continuous_id).comp hunvec_cont).continuousAt
    (d₀ / 2) (half_pos hd₀_pos)
  obtain ⟨n₀, hn₀, _, _, _, _, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  obtain ⟨n₁, hn₁, hR_real⟩ := real_transform_of_im_eq_zero hH1 him
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      P.real {ω | arOlsNormVecReal θSeq lam Φ₀ ε n ω ≠
        g (arRenormMartVec θSeq lam Φ₀ ε n ω, Y n ω)} ≤
      P.real {ω | ¬ IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)} +
        P.real {ω | δ ≤ dist (Y n ω) y₀} := by
    filter_upwards [eventually_gt_atTop (max n₀ n₁), eventually_ge_atTop 1] with n hn hn1
    have hsub_union :
        {ω | arOlsNormVecReal θSeq lam Φ₀ ε n ω ≠
          g (arRenormMartVec θSeq lam Φ₀ ε n ω, Y n ω)} ⊆
        {ω | ¬ IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)} ∪
          {ω | δ ≤ dist (Y n ω) y₀} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_cases hSig : IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)
      · right
        by_contra hlt_dist
        push Not at hlt_dist
        apply hω
        have hn_gt0 : n₀ < n := (le_max_left n₀ n₁).trans_lt hn
        have hn_gt1 : n₁ < n := (le_max_right n₀ n₁).trans_lt hn
        obtain ⟨hinj, hbounds, _, _, _, _, _, _⟩ := hdiag_all n hn_gt0
        obtain ⟨_, hR_eq⟩ := hR_real n hn_gt1
        have hr_pos : 0 < 1 - realSpectralRadius (arCompanion (θSeq n)) :=
          sub_pos.mpr (hH3'.2.1 n hn1)
        have hP_unit : IsUnit (arEigenMatrix (arEigenBranch θSeq lam n)) :=
          isUnit_arEigenMatrix hinj (fun j ↦ norm_pos_iff.mp (hbounds j).1)
        have hols_c := arOlsEst_sub_eq_of_isUnit θSeq lam Φ₀ ε hr_pos hP_unit hSig hn1
        let Vhalf_c : Matrix (Fin p) (Fin p) ℂ :=
          (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal
        let Vinv_c : Matrix (Fin p) (Fin p) ℂ :=
          (arRateDiagSqrtInv (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal
        let Pn : Matrix (Fin p) (Fin p) ℂ := arEigenMatrix (arEigenBranch θSeq lam n)
        let Sig_n : Matrix (Fin p) (Fin p) ℂ := arRenormGramComplex θSeq lam Φ₀ ε n n ω
        let Sig_r : Matrix (Fin p) (Fin p) ℝ := arRenormGramReal θSeq lam Φ₀ ε n n ω
        have hR_coe : Vhalf_c * Pn⁻¹ = ((Vhalf_c * Pn⁻¹).map Complex.re).map Complex.ofReal := hR_eq
        have hSig_coe : Sig_n = Sig_r.map Complex.ofReal := by
          ext i j
          simp only [Sig_n, Sig_r, arRenormGramReal_def, arRenormGramComplex_def, Matrix.map_apply]
          have him_entry : ((Vhalf_c * Pn⁻¹ *
              (((n : ℝ)⁻¹ • varEmpCovHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n n ω).map
                Complex.ofReal) * (Vhalf_c * Pn⁻¹)ᵀ) i j).im = 0 := by
            rw [hR_coe]
            simp [Matrix.mul_apply, Matrix.transpose_apply, Complex.im_sum, Complex.mul_im]
          apply Complex.ext
          · simp
          · simpa using him_entry
        have hSigr_unit : IsUnit Sig_r := by
          rw [Matrix.isUnit_iff_isUnit_det] at hSig ⊢
          rw [isUnit_iff_ne_zero] at hSig ⊢
          intro hdet0; apply hSig
          have hcoe : (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom := rfl
          change Sig_n.det = 0
          rw [hSig_coe, hcoe, ← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det,
            hdet0, map_zero]
        have hSiginv_coe : Sig_n⁻¹ = (Sig_r⁻¹).map Complex.ofReal := by
          refine Matrix.inv_eq_left_inv ?_
          rw [hSig_coe]
          have hmul := Matrix.nonsing_inv_mul Sig_r ((Matrix.isUnit_iff_isUnit_det _).mp hSigr_unit)
          ext i j
          have hij := congrArg Complex.ofReal (congrFun (congrFun hmul i) j)
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.ofReal_sum,
            Complex.ofReal_mul] at hij ⊢
          split_ifs at hij ⊢ <;> simpa using hij
        have hVinv_h : Vinv_c * Vhalf_c = 1 := by
          have h1 : arRateDiagSqrtInv (1 - realSpectralRadius (arCompanion (θSeq n))) *
              arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n))) =
              (1 : Matrix (Fin p) (Fin p) ℝ) :=
            arRateDiagSqrtInv_mul_self (p := p) hr_pos
          have hcoe : (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom := rfl
          have hmap_eq : Vinv_c * Vhalf_c =
              (arRateDiagSqrtInv (1 - realSpectralRadius (arCompanion (θSeq n))) *
                arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map
                Complex.ofRealHom := by
            ext i j
            simp only [Vinv_c, Vhalf_c, hcoe, Matrix.mul_apply, Matrix.map_apply]
            rw [map_sum]
            simp only [map_mul]
          rw [hmap_eq, h1]
          exact Matrix.map_one (n := Fin p) Complex.ofRealHom
            (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)
        have hPt_unit : IsUnit Pnᵀ := by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
          exact (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
        have hcancel : (Vinv_c * Pnᵀ) * (Pnᵀ⁻¹ * Vhalf_c) = 1 := by
          calc (Vinv_c * Pnᵀ) * (Pnᵀ⁻¹ * Vhalf_c)
              = Vinv_c * (Pnᵀ * Pnᵀ⁻¹) * Vhalf_c := by simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPt_unit),
                  Matrix.mul_one, hVinv_h]
        have h_ols_vec :
            (Vinv_c * Pnᵀ).mulVec
              (fun j : Fin p ↦ ((arOlsEst θSeq Φ₀ ε n ω j - θSeq n j : ℝ) : ℂ)) =
            Sig_n⁻¹.mulVec ((Vhalf_c * Pn⁻¹).mulVec
              ((((n : ℝ)⁻¹ • varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map
                Complex.ofReal).mulVec (Pi.single 0 1))) := by
          rw [hols_c, Matrix.mulVec_mulVec]
          change ((Vinv_c * Pnᵀ) * (Pnᵀ⁻¹ * Vhalf_c * Sig_n⁻¹)).mulVec _ = _
          rw [← Matrix.mul_assoc (Vinv_c * Pnᵀ), hcancel, Matrix.one_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hdet_ge : d₀ / 2 ≤ Sig_r.det := by
          have hball := hδ_det hlt_dist
          dsimp only [Function.comp_apply, id_eq] at hball
          rw [Real.dist_eq, abs_lt] at hball
          have hy0_det : (unvec y₀.ofLp).det = d₀ := by simp [y₀, d₀, unvec_vec]
          have hY_det : (unvec (Y n ω).ofLp).det = Sig_r.det := by simp [Y, Sig_r, unvec_vec]
          linarith
        ext i
        rw [arOlsNormVecReal, arRenormMartVec_def]
        dsimp only [g, Y]
        rw [unvec_vec, max_eq_right hdet_ge, ← Ring.inverse_eq_inv', ← Matrix.inv_def]
        have hi_re := congrArg Complex.re (congrFun h_ols_vec i)
        dsimp only [Vinv_c, Pn] at hi_re
        rw [hi_re, hSiginv_coe]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          Ring.inverse_eq_inv']
        have hsqrt_eq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
              = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
                  rw [Real.mul_self_sqrt hn_pos.le]
            _ = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) * (Real.sqrt (n : ℝ))⁻¹ := by
                  rw [mul_inv, ← mul_assoc]
            _ = (Real.sqrt (n : ℝ))⁻¹ := by
                  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
        rw [← hsqrt_eq]
        ring
      · left; exact hSig
    exact (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
  have hdist_zero : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n ↦ P.real {ω | ε' ≤
        dist (arOlsNormVecReal θSeq lam Φ₀ ε n ω)
          (g (arRenormMartVec θSeq lam Φ₀ ε n ω, Y n ω))}) atTop (𝓝 0) := by
    intro ε' hε'
    have hsum0 : Tendsto (fun n ↦
        P.real {ω | ¬ IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)} +
          P.real {ω | δ ≤ dist (Y n ω) y₀}) atTop (𝓝 0) := by
      simpa using (tendsto_measureReal_not_isUnit_arRenormGramComplex hH1 hH21 hH3 hNoise).add
        (hY_lim hδ_pos)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum0
    filter_upwards [hev_eq] with n hn
    refine (measureReal_mono fun ω hω ↦ ?_).trans hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro heq
    rw [heq, dist_self] at hω
    linarith
  have h_to_g : TendstoInDistribution (arOlsNormVecReal θSeq lam Φ₀ ε) atTop
      (fun z ↦ g (z, y₀)) (fun _ ↦ P) P_mart :=
    tendstoInDistribution_of_tendsto_measure_dist_ge
      (X := fun n ω ↦ g (arRenormMartVec θSeq lam Φ₀ ε n ω, Y n ω)) hg_clt
      (fun n ↦ (measurable_arOlsNormVecReal hNoise n).aemeasurable)
      (fun _ hε' ↦ hdist_zero hε')
  have hH0inv_pos : (arPrecisionStdReal lam)⁻¹.PosDef := hH0_pos.inv
  have hlaw_g : HasLaw (fun z ↦ g (z, y₀))
      (multivariateGaussian 0 (arPrecisionStdReal lam)⁻¹) P_mart := by
    have hg_meas : Measurable (fun z ↦ g (z, y₀)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ ↦
          Measurable.const_mul ((measurable_pi_apply j).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).measurable) _)
    have htendsto_const :
        TendstoInDistribution (fun (_ : ℕ) (z : EuclideanSpace ℝ (Fin p)) ↦ g (z, y₀))
          atTop Z (fun _ : ℕ ↦ P_mart) P' := by
      rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff
        hH0inv_pos.posSemidef (fun _ ↦ hg_meas.aemeasurable) hZ]
      intro u
      let w : EuclideanSpace ℝ (Fin p) :=
        WithLp.toLp 2 ((arPrecisionReal lam σSq)⁻¹.mulVec u.ofLp)
      have hinner_g : ∀ z : EuclideanSpace ℝ (Fin p), ⟪g (z, y₀), u⟫ = ⟪z, w⟫ := by
        intro z
        have hsymm : (arPrecisionReal lam σSq)⁻¹ᵀ = (arPrecisionReal lam σSq)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact congrArg (·⁻¹) hH_pos.isHermitian.eq
        simp only [hg_y0, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : (arPrecisionReal lam σSq)⁻¹ j i = (arPrecisionReal lam σSq)⁻¹ i j :=
          congrFun (congrFun hsymm i) j
        rw [hji]; ring
      have hvar_eq :
          (⟨u.ofLp ⬝ᵥ (arPrecisionStdReal lam)⁻¹.mulVec u.ofLp,
            hH0inv_pos.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
          ⟨w.ofLp ⬝ᵥ (σSq • arPrecisionReal lam σSq).mulVec w.ofLp,
            hS_pos.posSemidef.dotProduct_mulVec_nonneg w.ofLp⟩ := by
        apply NNReal.coe_injective
        change u.ofLp ⬝ᵥ (arPrecisionStdReal lam)⁻¹.mulVec u.ofLp =
          w.ofLp ⬝ᵥ (σSq • arPrecisionReal lam σSq).mulVec w.ofLp
        dsimp only [w]
        rw [WithLp.ofLp_toLp]
        have hHinv_eq : (arPrecisionReal lam σSq)⁻¹ = σSq⁻¹ • (arPrecisionStdReal lam)⁻¹ := by
          refine Matrix.inv_eq_left_inv ?_
          rw [arPrecisionReal_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            inv_mul_cancel₀ hNoise.σSq_pos.ne', one_smul]
          exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH0_pos.det_pos.ne')
        rw [hHinv_eq, arPrecisionReal_def]
        simp only [Matrix.smul_mulVec, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [hNoise.σSq_pos.ne']
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH0_pos.det_pos.ne'),
          Matrix.one_mulVec, dotProduct_comm]
      have hlaw_u := ProbabilityTheory.hasLaw_inner_right_multivariateGaussian
        hS_pos.posSemidef
        ⟨aemeasurable_id (μ := P_mart), Measure.map_id⟩ w
      rw [inner_zero_left] at hlaw_u
      have hlaw_u' : HasLaw (fun ω' : EuclideanSpace ℝ (Fin p) ↦ ⟪ω', w⟫)
          (gaussianReal ⟪0, u⟫ ⟨u.ofLp ⬝ᵥ (arPrecisionStdReal lam)⁻¹.mulVec u.ofLp,
            hH0inv_pos.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩) P_mart := by
        rw [inner_zero_left, hvar_eq]
        exact hlaw_u
      have hcongr_fn : (fun z ↦ ⟪g (z, y₀), u⟫) = fun z ↦ ⟪z, w⟫ := funext hinner_g
      rw [hcongr_fn]
      exact ⟨fun _ ↦ hlaw_u'.aemeasurable, aemeasurable_id,
        tendsto_const_nhds.congr (fun _ ↦ by
          congr 1; exact Measure.map_id.trans hlaw_u'.map_eq.symm)⟩
    let pm₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
      ⟨P_mart.map (fun z ↦ g (z, y₀)), inferInstance⟩
    let pm₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
      ⟨P'.map Z, inferInstance⟩
    have hpm : pm₁ = pm₂ :=
      (tendsto_nhds_unique htendsto_const.tendsto (tendsto_const_nhds (x := pm₁))).symm
    exact ⟨hg_meas.aemeasurable, (congrArg Subtype.val hpm).trans hZ.map_eq⟩
  exact ⟨h_to_g.forall_aemeasurable, hZ.aemeasurable,
    h_to_g.tendsto.trans (by
      have hpm_eq : (⟨P_mart.map (fun z ↦ g (z, y₀)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
          (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) :=
        Subtype.ext (hlaw_g.map_eq.trans hZ.map_eq.symm)
      exact hpm_eq ▸ le_rfl)⟩

end MultivariateOLSNormality

end Papers.arxiv_2211_03385
