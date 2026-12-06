module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.BinaryDetection
public import PaperLib.InformationTheory.Renyi.Salicru

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.Renyi.DataProcessing
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian Bhattacharyya Distance and Detection Risk Bounds

This module formalizes the closed-form multivariate Gaussian Bhattacharyya distance $\phi$,
canonical `InformationTheory.bhattacharyyaDist` bridge, MAP detection risk bounds
$\hat{J}_d = \sqrt{p_h p_f}\, e^{-\phi}$ (for both unit-bounded and general nonnegative
diagonal-zero
mode losses), input-design equivalences, and linear data-processing monotonicity used for active
fault detection in inverter-based power grids (`arXiv:2209.06760v1`).

## Main declarations

* `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi`,
  `Papers.arxiv_2209_06760.gaussianBhattacharyyaBound`: closed-form multivariate Gaussian
  Bhattacharyya distance $\phi$ and upper bound $\hat{J}_d = \sqrt{p_h p_f}\, e^{-\phi}$.
* `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_nonneg`,
  `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_eq_zero_iff`,
  `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_pos_of_ne`,
  `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_symm`: nonnegativity, definiteness
  characterization ($\phi = 0 \iff m_h = m_f \wedge \Sigma_h = \Sigma_f$), and symmetry of $\phi$.
* `Papers.arxiv_2209_06760.hellingerAffinity_multivariateGaussian`,
  `Papers.arxiv_2209_06760.bhattacharyyaDist_multivariateGaussian`,
  `Papers.arxiv_2209_06760.toReal_bhattacharyyaDist_multivariateGaussian`: exact identities
  $H_{1/2}(\mathcal{N}(m_h, \Sigma_h) \Vert \mathcal{N}(m_f, \Sigma_f)) = e^{-\phi}$ and
  $D_B(\mathcal{N}(m_h, \Sigma_h) \Vert \mathcal{N}(m_f, \Sigma_f)) = \phi$.
* `Papers.arxiv_2209_06760.detectionObjective_map_multivariateGaussian_eq_integral_posterior`,
  `Papers.arxiv_2209_06760.detectionObjective_map_multivariateGaussian_le`,
  `Papers.arxiv_2209_06760.detectionObjective_map_multivariateGaussian_le_mul`: posterior
  conditional-error representation and MAP detection risk bounds
  $J_d \le \sqrt{p_h p_f}\, e^{-\phi}$ (for unit-bounded losses) and
  $J_d \le \max(\ell(1,0), \ell(0,1))\sqrt{p_h p_f}\, e^{-\phi}$ (for general nonnegative
  diagonal-zero losses).
* `Papers.arxiv_2209_06760.gaussianBhattacharyyaBound_le_gaussianBhattacharyyaBound_iff`,
  `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_le_gaussianBhattacharyyaPhi_same_cov_iff`:
  order-reversing equivalence between minimizing $\hat{J}_d$ and maximizing $\phi$ (and maximizing
  Mahalanobis mean separation when mode covariances are fixed).
* `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_map_le`,
  `Papers.arxiv_2209_06760.gaussianBhattacharyyaPhi_submatrix_le`: data-processing monotonicity of
  the Gaussian Bhattacharyya distance under linear maps and coordinate marginalizations.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2209_06760

/-! ### 1. Closed-Form Multivariate Gaussian Bhattacharyya Distance and Bound -/

section MultivariateGaussianBhattacharyya

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form Bhattacharyya distance $\phi$ between multivariate Gaussian distributions with
means `mh, mf : EuclideanSpace ℝ ι` and covariances `Sh, Sf : Matrix ι ι ℝ`:
$$\phi = \frac{1}{4}(m_h - m_f)^\top (\Sigma_h + \Sigma_f)^{-1} (m_h - m_f)
  + \frac{1}{2}\ln\left(\frac{\det(\frac{1}{2}(\Sigma_h + \Sigma_f))}{\sqrt{\det \Sigma_h
  \det \Sigma_f}}\right).$$ -/
noncomputable def gaussianBhattacharyyaPhi
    (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) : ℝ :=
  (1 / 4 : ℝ) * dotProduct (mh.ofLp - mf.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh.ofLp - mf.ofLp)) +
    (1 / 2 : ℝ) * Real.log (((1 / 2 : ℝ) • (Sh + Sf)).det / Real.sqrt (Sh.det * Sf.det))

/-- Definitional unfolding of `gaussianBhattacharyyaPhi`. -/
theorem gaussianBhattacharyyaPhi_def
    (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) :
    gaussianBhattacharyyaPhi mh mf Sh Sf =
      (1 / 4 : ℝ) * dotProduct (mh.ofLp - mf.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh.ofLp - mf.ofLp)) +
        (1 / 2 : ℝ) * Real.log (((1 / 2 : ℝ) • (Sh + Sf)).det / Real.sqrt (Sh.det * Sf.det)) := by
  rfl

private lemma inner_toEuclideanLin_eq_dotProduct
    (B : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin v⟫ = dotProduct u.ofLp (B *ᵥ v.ofLp) := by
  have hB : (B.toEuclideanLin v).ofLp = B *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change dotProduct (B.toEuclideanLin v).ofLp u.ofLp = _
  rw [hB, dotProduct_comm]

/-- Euclidean inner-product representation of `gaussianBhattacharyyaPhi`. -/
theorem gaussianBhattacharyyaPhi_eq_inner
    (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) :
    gaussianBhattacharyyaPhi mh mf Sh Sf =
      (1 / 4 : ℝ) * ⟪mh - mf, (Sh + Sf)⁻¹.toEuclideanLin (mh - mf)⟫ +
        (1 / 2 : ℝ) * Real.log (((1 / 2 : ℝ) • (Sh + Sf)).det / Real.sqrt (Sh.det * Sf.det)) := by
  rw [gaussianBhattacharyyaPhi_def, inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_sub]

/-- Closed-form multivariate Gaussian Bhattacharyya risk upper bound
$\hat{J}_d = \sqrt{p_h p_f}\, e^{-\phi}$. -/
noncomputable def gaussianBhattacharyyaBound
    (ph pf : ℝ) (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (ph * pf) * Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf)

/-- Definitional unfolding of `gaussianBhattacharyyaBound`. -/
theorem gaussianBhattacharyyaBound_def
    (ph pf : ℝ) (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) :
    gaussianBhattacharyyaBound ph pf mh mf Sh Sf =
      Real.sqrt (ph * pf) * Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf) := by
  rfl

/-- `gaussianBhattacharyyaBound` is always nonnegative. -/
theorem gaussianBhattacharyyaBound_nonneg (ph pf : ℝ)
    (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) :
    0 ≤ gaussianBhattacharyyaBound ph pf mh mf Sh Sf := by
  rw [gaussianBhattacharyyaBound_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

private lemma log_det_avg_div_sqrt_nonneg {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    0 ≤ Real.log (((1 / 2 : ℝ) • (Sh + Sf)).det / Real.sqrt (Sh.det * Sf.det)) := by
  have havg_pd : ((1 / 2 : ℝ) • (Sh + Sf)).PosDef :=
    (hSh.add hSf).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hprod_pos : 0 < Sh.det * Sf.det := mul_pos hSh.det_pos hSf.det_pos
  have hsqrt_pos : 0 < Real.sqrt (Sh.det * Sf.det) := Real.sqrt_pos.mpr hprod_pos
  have hconc := Matrix.log_det_convex_combination_ge hSh hSf
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [← smul_add] at hconc
  rw [Real.log_div havg_pd.det_pos.ne' hsqrt_pos.ne', Real.log_sqrt hprod_pos.le,
    Real.log_mul hSh.det_pos.ne' hSf.det_pos.ne']
  linarith

private lemma log_det_avg_div_sqrt_pos_of_ne {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) (hne : Sh ≠ Sf) :
    0 < Real.log (((1 / 2 : ℝ) • (Sh + Sf)).det / Real.sqrt (Sh.det * Sf.det)) := by
  have havg_pd : ((1 / 2 : ℝ) • (Sh + Sf)).PosDef :=
    (hSh.add hSf).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hprod_pos : 0 < Sh.det * Sf.det := mul_pos hSh.det_pos hSf.det_pos
  have hsqrt_pos : 0 < Real.sqrt (Sh.det * Sf.det) := Real.sqrt_pos.mpr hprod_pos
  have hconc := Matrix.log_det_convex_combination_gt hSh hSf hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [← smul_add] at hconc
  rw [Real.log_div havg_pd.det_pos.ne' hsqrt_pos.ne', Real.log_sqrt hprod_pos.le,
    Real.log_mul hSh.det_pos.ne' hSf.det_pos.ne']
  linarith

/-- Nonnegativity of `gaussianBhattacharyyaPhi` for positive-definite covariance matrices. -/
theorem gaussianBhattacharyyaPhi_nonneg (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    0 ≤ gaussianBhattacharyyaPhi mh mf Sh Sf := by
  rw [gaussianBhattacharyyaPhi_def]
  have hquad : 0 ≤ dotProduct (mh.ofLp - mf.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh.ofLp - mf.ofLp)) :=
    (hSh.add hSf).inv.posSemidef.dotProduct_mulVec_nonneg (mh.ofLp - mf.ofLp)
  have hlog := log_det_avg_div_sqrt_nonneg hSh hSf
  linarith

/-- For positive-definite covariance matrices `Sh` and `Sf`, `gaussianBhattacharyyaPhi` vanishes
if and only if both means and covariances coincide (`mh = mf ∧ Sh = Sf`). -/
theorem gaussianBhattacharyyaPhi_eq_zero_iff {mh mf : EuclideanSpace ℝ ι} {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    gaussianBhattacharyyaPhi mh mf Sh Sf = 0 ↔ mh = mf ∧ Sh = Sf := by
  constructor
  · intro h0
    rw [gaussianBhattacharyyaPhi_def] at h0
    have hquad_nn : 0 ≤ dotProduct (mh.ofLp - mf.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh.ofLp - mf.ofLp)) :=
      (hSh.add hSf).inv.posSemidef.dotProduct_mulVec_nonneg (mh.ofLp - mf.ofLp)
    have hlog_nn := log_det_avg_div_sqrt_nonneg hSh hSf
    refine ⟨?_, ?_⟩
    · by_contra hm_ne
      have hv_ne : mh.ofLp - mf.ofLp ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hm_ne (WithLp.ofLp_injective 2 h)
      have hquad_pos : 0 < dotProduct (mh.ofLp - mf.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh.ofLp - mf.ofLp)) :=
        (hSh.add hSf).inv.dotProduct_mulVec_pos hv_ne
      linarith
    · by_contra hS_ne
      have hlog_pos := log_det_avg_div_sqrt_pos_of_ne hSh hSf hS_ne
      linarith
  · rintro ⟨rfl, rfl⟩
    rw [gaussianBhattacharyyaPhi_def, sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      zero_add, show (1 / 2 : ℝ) • (Sh + Sh) = Sh by rw [← two_smul ℝ Sh, smul_smul]; norm_num,
      Real.sqrt_mul_self hSh.det_pos.le, div_self hSh.det_pos.ne', Real.log_one, mul_zero]

/-- Strict positivity of `gaussianBhattacharyyaPhi` whenever the two positive-definite Gaussian
laws differ in mean or covariance. -/
theorem gaussianBhattacharyyaPhi_pos_of_ne {mh mf : EuclideanSpace ℝ ι} {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) (hne : mh ≠ mf ∨ Sh ≠ Sf) :
    0 < gaussianBhattacharyyaPhi mh mf Sh Sf := by
  refine lt_of_le_of_ne (gaussianBhattacharyyaPhi_nonneg mh mf hSh hSf) fun h0 ↦ ?_
  obtain ⟨hm, hS⟩ := (gaussianBhattacharyyaPhi_eq_zero_iff hSh hSf).mp h0.symm
  exact hne.elim (fun h ↦ h hm) (fun h ↦ h hS)

/-- Symmetry of `gaussianBhattacharyyaPhi` under swapping `(mh, Sh)` and `(mf, Sf)`. -/
theorem gaussianBhattacharyyaPhi_symm (mh mf : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) :
    gaussianBhattacharyyaPhi mh mf Sh Sf = gaussianBhattacharyyaPhi mf mh Sf Sh := by
  rw [gaussianBhattacharyyaPhi_def, gaussianBhattacharyyaPhi_def]
  have hsub : mf.ofLp - mh.ofLp = -(mh.ofLp - mf.ofLp) := (neg_sub _ _).symm
  rw [hsub, add_comm Sf Sh, mul_comm Sf.det Sh.det, Matrix.mulVec_neg, neg_dotProduct_neg]

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  have hAT : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]

omit [DecidableEq ι] in
private lemma dotProduct_sub_mulVec_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    dotProduct (u - v) (A *ᵥ (u - v)) =
      dotProduct u (A *ᵥ u) - 2 * dotProduct u (A *ᵥ v) + dotProduct v (A *ᵥ v) := by
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hA v u]
  ring

private lemma gaussian_product_quadratic_identity {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) (δ z : ι → ℝ) :
    dotProduct (z - δ) (Sh⁻¹ *ᵥ (z - δ)) + dotProduct z (Sf⁻¹ *ᵥ z) =
      dotProduct (z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ)
          ((Sh⁻¹ + Sf⁻¹) *ᵥ (z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ)) +
        dotProduct δ ((Sh + Sf)⁻¹ *ᵥ δ) := by
  have hSh_unit : IsUnit Sh.det := isUnit_iff_ne_zero.mpr hSh.det_pos.ne'
  have hSf_unit : IsUnit Sf.det := isUnit_iff_ne_zero.mpr hSf.det_pos.ne'
  have hsum_unit : IsUnit (Sh + Sf).det := isUnit_iff_ne_zero.mpr (hSh.add hSf).det_pos.ne'
  have hfactor : Sh * (Sh⁻¹ + Sf⁻¹) * Sf = Sh + Sf := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv Sh hSh_unit, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Sf hSf_unit,
      Matrix.mul_one, add_comm Sf Sh]
  set c := (Sf * (Sh + Sf)⁻¹) *ᵥ δ
  have hc_mul : (Sh⁻¹ + Sf⁻¹) *ᵥ c = Sh⁻¹ *ᵥ δ := by
    have hmat : (Sh⁻¹ + Sf⁻¹) * (Sf * (Sh + Sf)⁻¹) = Sh⁻¹ := by
      calc (Sh⁻¹ + Sf⁻¹) * (Sf * (Sh + Sf)⁻¹)
          = (Sh⁻¹ * Sh) * (Sh⁻¹ + Sf⁻¹) * Sf * (Sh + Sf)⁻¹ := by
            rw [Matrix.nonsing_inv_mul Sh hSh_unit, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = Sh⁻¹ * (Sh * (Sh⁻¹ + Sf⁻¹) * Sf) * (Sh + Sf)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = Sh⁻¹ * ((Sh + Sf) * (Sh + Sf)⁻¹) := by
            rw [hfactor]; simp only [Matrix.mul_assoc]
        _ = Sh⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Sh + Sf) hsum_unit, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hmat]
  have hconst : dotProduct c ((Sh⁻¹ + Sf⁻¹) *ᵥ c) + dotProduct δ ((Sh + Sf)⁻¹ *ᵥ δ) =
      dotProduct δ (Sh⁻¹ *ᵥ δ) := by
    rw [hc_mul, dotProduct_mulVec_symm hSh.inv.isHermitian c δ, ← dotProduct_add]
    congr 1
    have hmat2 : Sh⁻¹ * (Sf * (Sh + Sf)⁻¹) + (Sh + Sf)⁻¹ = Sh⁻¹ := by
      calc Sh⁻¹ * (Sf * (Sh + Sf)⁻¹) + (Sh + Sf)⁻¹
          = (Sh⁻¹ * Sf + Sh⁻¹ * Sh) * (Sh + Sf)⁻¹ := by
            rw [Matrix.nonsing_inv_mul Sh hSh_unit, Matrix.add_mul, Matrix.one_mul,
              Matrix.mul_assoc]
        _ = Sh⁻¹ * ((Sh + Sf) * (Sh + Sf)⁻¹) := by
            rw [← Matrix.mul_add, add_comm Sf Sh, Matrix.mul_assoc]
        _ = Sh⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Sh + Sf) hsum_unit, Matrix.mul_one]
    calc Sh⁻¹ *ᵥ c + (Sh + Sf)⁻¹ *ᵥ δ
        = (Sh⁻¹ * (Sf * (Sh + Sf)⁻¹)) *ᵥ δ + (Sh + Sf)⁻¹ *ᵥ δ := by
          rw [Matrix.mulVec_mulVec]
      _ = (Sh⁻¹ * (Sf * (Sh + Sf)⁻¹) + (Sh + Sf)⁻¹) *ᵥ δ := (Matrix.add_mulVec _ _ δ).symm
      _ = Sh⁻¹ *ᵥ δ := by rw [hmat2]
  rw [dotProduct_sub_mulVec_sub hSh.inv.isHermitian z δ,
    dotProduct_sub_mulVec_sub (hSh.inv.add hSf.inv).isHermitian z c,
    Matrix.add_mulVec Sh⁻¹ Sf⁻¹ z, dotProduct_add, ← hconst, hc_mul]
  ring

private lemma rpow_neg_half_eq_inv_sqrt {d : ℝ} (hd : 0 < d) :
    d ^ (-(1 : ℝ) / 2) = (Real.sqrt d)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le]
  congr 1
  ring

/-- **Closed-form Hellinger affinity of nondegenerate multivariate Gaussians**:
$$H_{1/2}(\mathcal{N}(m_h, \Sigma_h) \Vert \mathcal{N}(m_f, \Sigma_f))
  = \exp(-\phi(m_h, m_f, \Sigma_h, \Sigma_f)).$$ -/
theorem hellingerAffinity_multivariateGaussian
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    InformationTheory.hellingerAffinity
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf) =
      Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf) := by
  have hac_h := InformationTheory.multivariateGaussian_absolutelyContinuous_volume mh hSh
  have hac_f := InformationTheory.multivariateGaussian_absolutelyContinuous_volume mf hSf
  have haff : InformationTheory.hellingerAffinity
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf) =
      ∫ x, Real.sqrt (multivariateGaussianPDFReal mh Sh x *
        multivariateGaussianPDFReal mf Sf x) ∂volume := by
    rw [InformationTheory.hellingerAffinity_eq_integral_of_ac hac_h hac_f]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_multivariateGaussian hSh mh,
      rnDeriv_multivariateGaussian hSf mf] with x hxh hxf
    rw [hxh, hxf, toReal_multivariateGaussianPDF, toReal_multivariateGaussianPDF]
  set M : Matrix ι ι ℝ := (1 / 2 : ℝ) • (Sh⁻¹ + Sf⁻¹)
  have hM : M.PosDef := (hSh.inv.add hSf.inv).smul (by norm_num : (0 : ℝ) < 1 / 2)
  set S : Matrix ι ι ℝ := M⁻¹
  have hS : S.PosDef := hM.inv
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hS_inv : S⁻¹ = M := Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv M hM_unit)
  have hSh_unit : IsUnit Sh.det := isUnit_iff_ne_zero.mpr hSh.det_pos.ne'
  have hSf_unit : IsUnit Sf.det := isUnit_iff_ne_zero.mpr hSf.det_pos.ne'
  set Aavg : Matrix ι ι ℝ := (1 / 2 : ℝ) • (Sh + Sf)
  have hAavg : Aavg.PosDef := (hSh.add hSf).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hShMSf : Sh * M * Sf = Aavg := by
    have hfactor : Sh * (Sh⁻¹ + Sf⁻¹) * Sf = Sh + Sf := by
      rw [Matrix.mul_add, Matrix.mul_nonsing_inv Sh hSh_unit, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Sf hSf_unit,
        Matrix.mul_one, add_comm Sf Sh]
    calc Sh * M * Sf = (1 / 2 : ℝ) • (Sh * (Sh⁻¹ + Sf⁻¹) * Sf) := by
          simp only [M, Matrix.mul_smul, Matrix.smul_mul]
      _ = Aavg := by rw [hfactor]
  have hMS_det : M.det * S.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv M hM_unit, Matrix.det_one]
  have hS_det : S.det = Sh.det * Sf.det / Aavg.det := by
    have hdet_avg : Aavg.det = Sh.det * M.det * Sf.det := by
      rw [← hShMSf, Matrix.det_mul, Matrix.det_mul]
    rw [eq_div_iff hAavg.det_pos.ne', hdet_avg]
    calc S.det * (Sh.det * M.det * Sf.det) = (M.det * S.det) * (Sh.det * Sf.det) := by ring
      _ = Sh.det * Sf.det := by rw [hMS_det, one_mul]
  set δ : ι → ℝ := mh.ofLp - mf.ofLp
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 ((Sf * (Sh + Sf)⁻¹) *ᵥ δ)
  have hprefactor :
      Real.sqrt ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Sh.det ^ (-(1 : ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Sf.det ^ (-(1 : ℝ) / 2))) =
        Real.exp (-((1 / 2 : ℝ) * Real.log (Aavg.det / Real.sqrt (Sh.det * Sf.det)))) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := by
    set K : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
    have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) _
    set u : ℝ := Sh.det * Sf.det
    have hu_pos : 0 < u := mul_pos hSh.det_pos hSf.det_pos
    have hsqrt_u_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hv_pos : 0 < Aavg.det := hAavg.det_pos
    have hlhs_det : Sh.det ^ (-(1 : ℝ) / 2) * Sf.det ^ (-(1 : ℝ) / 2) = (Real.sqrt u)⁻¹ := by
      rw [rpow_neg_half_eq_inv_sqrt hSh.det_pos, rpow_neg_half_eq_inv_sqrt hSf.det_pos,
        ← mul_inv, ← Real.sqrt_mul hSh.det_pos.le]
    have hexp_log : Real.exp (-((1 / 2 : ℝ) * Real.log (Aavg.det / Real.sqrt u))) =
        Real.sqrt (Real.sqrt u / Aavg.det) := by
      have hdiv_pos : 0 < Real.sqrt u / Aavg.det := div_pos hsqrt_u_pos hv_pos
      conv_rhs => rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv_pos]
      rw [Real.log_div hsqrt_u_pos.ne' hv_pos.ne', Real.log_div hv_pos.ne' hsqrt_u_pos.ne']
      congr 1; ring
    have hS_pow : S.det ^ (-(1 : ℝ) / 2) = Real.sqrt (Aavg.det / u) := by
      rw [rpow_neg_half_eq_inv_sqrt hS.det_pos, ← Real.sqrt_inv, hS_det, inv_div]
    calc Real.sqrt (K * Sh.det ^ (-(1 : ℝ) / 2) * (K * Sf.det ^ (-(1 : ℝ) / 2)))
        = Real.sqrt (K ^ 2 * (Sh.det ^ (-(1 : ℝ) / 2) * Sf.det ^ (-(1 : ℝ) / 2))) := by ring_nf
      _ = K * Real.sqrt ((Real.sqrt u)⁻¹) := by
          rw [hlhs_det, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_pos.le]
      _ = Real.sqrt (Real.sqrt u / Aavg.det) * (K * Real.sqrt (Aavg.det / u)) := by
          rw [mul_left_comm, ← Real.sqrt_mul (div_nonneg hsqrt_u_pos.le hv_pos.le)]
          congr 2
          have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          field_simp [hv_pos.ne', hu_pos.ne', hsqrt_u_pos.ne']
          exact hsq_u.symm
      _ = Real.exp (-((1 / 2 : ℝ) * Real.log (Aavg.det / Real.sqrt u))) *
            (K * S.det ^ (-(1 : ℝ) / 2)) := by
          rw [hexp_log, hS_pow]
  have hpointwise : ∀ x : EuclideanSpace ℝ ι,
      Real.sqrt (multivariateGaussianPDFReal mh Sh x * multivariateGaussianPDFReal mf Sf x) =
        Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf) *
          multivariateGaussianPDFReal (mf + c) S x := fun x ↦ by
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def]
    dsimp only
    set P1 := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Sh.det ^ (-(1 : ℝ) / 2)
    set P2 := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Sf.det ^ (-(1 : ℝ) / 2)
    have hP12_nn : 0 ≤ P1 * P2 := by
      dsimp only [P1, P2]
      have h1 : 0 < Sh.det := hSh.det_pos
      have h2 : 0 < Sf.det := hSf.det_pos
      positivity
    set Eh := -⟪x - mh, Sh⁻¹.toEuclideanLin (x - mh)⟫ / 2
    set Ef := -⟪x - mf, Sf⁻¹.toEuclideanLin (x - mf)⟫ / 2
    have hprod_eq : P1 * Real.exp Eh * (P2 * Real.exp Ef) =
        (P1 * P2) * Real.exp (Eh + Ef) := by
      rw [Real.exp_add]; ring
    have hsqrt_exp : Real.sqrt (Real.exp (Eh + Ef)) = Real.exp ((Eh + Ef) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hexp_eq : (Eh + Ef) / 2 =
        -((1 / 4 : ℝ) * dotProduct δ ((Sh + Sf)⁻¹ *ᵥ δ)) +
          (-⟪x - (mf + c), S⁻¹.toEuclideanLin (x - (mf + c))⟫ / 2) := by
      dsimp only [Eh, Ef]
      rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        inner_toEuclideanLin_eq_dotProduct, hS_inv]
      set z : ι → ℝ := x.ofLp - mf.ofLp
      have hxmh : (x - mh).ofLp = z - δ := by
        simp only [z, δ, WithLp.ofLp_sub]; abel
      have hxmf : (x - mf).ofLp = z := rfl
      have hxmfc : (x - (mf + c)).ofLp = z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ := by
        simp only [z, c, WithLp.ofLp_sub, WithLp.ofLp_add]; abel
      rw [hxmh, hxmf, hxmfc]
      have hM_mul : dotProduct (z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ)
          (M *ᵥ (z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ)) =
          (1 / 2 : ℝ) * dotProduct (z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ)
            ((Sh⁻¹ + Sf⁻¹) *ᵥ (z - (Sf * (Sh + Sf)⁻¹) *ᵥ δ)) := by
        simp only [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hM_mul]
      linarith [gaussian_product_quadratic_identity hSh hSf δ z]
    rw [hprod_eq, Real.sqrt_mul hP12_nn, hsqrt_exp, hprefactor, hexp_eq,
      gaussianBhattacharyyaPhi_def]
    change (Real.exp (-((1 / 2 : ℝ) * Real.log (Aavg.det / Real.sqrt (Sh.det * Sf.det)))) * _) *
        Real.exp (-((1 / 4 : ℝ) * dotProduct δ ((Sh + Sf)⁻¹ *ᵥ δ)) + _) =
      Real.exp (-((1 / 4 : ℝ) * dotProduct δ ((Sh + Sf)⁻¹ *ᵥ δ) +
        (1 / 2 : ℝ) * Real.log (Aavg.det / Real.sqrt (Sh.det * Sf.det)))) * (_ * _)
    rw [neg_add, Real.exp_add, Real.exp_add]
    ring
  have hint_one : ∫ x, multivariateGaussianPDFReal (mf + c) S x ∂volume = 1 := by
    have hprob : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂multivariateGaussian (mf + c) S = 1 := by
      simp
    rw [multivariateGaussian_eq_withDensity hS (mf + c),
      integral_withDensity_eq_integral_toReal_smul
        (measurable_multivariateGaussianPDF (mf + c) S)
        (ae_of_all _ (multivariateGaussianPDF_lt_top (mf + c) S))] at hprob
    simpa only [toReal_multivariateGaussianPDF, smul_eq_mul, mul_one] using hprob
  rw [haff, integral_congr_ae (.of_forall hpointwise), integral_const_mul, hint_one, mul_one]

/-- **Canonical `InformationTheory.bhattacharyyaDist` bridge for nondegenerate multivariate
Gaussians**: $D_B(\mathcal{N}(m_h, \Sigma_h) \Vert \mathcal{N}(m_f, \Sigma_f)) =
\mathrm{ofReal}(\phi(m_h, m_f, \Sigma_h, \Sigma_f))$. -/
theorem bhattacharyyaDist_multivariateGaussian
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    InformationTheory.bhattacharyyaDist
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf) =
      ENNReal.ofReal (gaussianBhattacharyyaPhi mh mf Sh Sf) := by
  have hpos : 0 < Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf) := Real.exp_pos _
  have hne : ENNReal.ofReal (Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hpos
  rw [InformationTheory.bhattacharyyaDist_def,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    hellingerAffinity_multivariateGaussian mh mf hSh hSf,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ENNReal.toReal_ofReal hpos.le,
    Real.log_exp, neg_neg]

/-- Real-valued `InformationTheory.bhattacharyyaDist` identity for nondegenerate multivariate
Gaussians: $(D_B(\mathcal{N}(m_h, \Sigma_h) \Vert \mathcal{N}(m_f, \Sigma_f))).\mathrm{toReal} =
\phi(m_h, m_f, \Sigma_h, \Sigma_f)$. -/
theorem toReal_bhattacharyyaDist_multivariateGaussian
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    (InformationTheory.bhattacharyyaDist
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)).toReal =
      gaussianBhattacharyyaPhi mh mf Sh Sf := by
  rw [bhattacharyyaDist_multivariateGaussian mh mf hSh hSf,
    ENNReal.toReal_ofReal (gaussianBhattacharyyaPhi_nonneg mh mf hSh hSf)]

/-- Posterior conditional-error representation of the zero-one MAP detection risk for
nondegenerate multivariate Gaussian mode laws under normalized priors `ph + pf = 1`. -/
theorem detectionObjective_map_multivariateGaussian_eq_integral_posterior
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    detectionObjective ph pf
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)
        zeroOneModeLoss
        (mapModeDetector ph pf
          (multivariateGaussianPDFReal mh Sh) (multivariateGaussianPDFReal mf Sf)) =
      ∫ y, (ph * multivariateGaussianPDFReal mh Sh y +
          pf * multivariateGaussianPDFReal mf Sf y) *
        (1 - bayesModePosterior ph pf
          (multivariateGaussianPDFReal mh Sh) (multivariateGaussianPDFReal mf Sf)
          (mapModeDetector ph pf
            (multivariateGaussianPDFReal mh Sh) (multivariateGaussianPDFReal mf Sf) y) y)
        ∂volume := by
  set fh := multivariateGaussianPDFReal mh Sh
  set ff := multivariateGaussianPDFReal mf Sf
  have hμh : multivariateGaussian mh Sh =
      volume.withDensity (fun y ↦ ENNReal.ofReal (fh y)) := by
    rw [multivariateGaussian_eq_withDensity hSh mh, multivariateGaussianPDF_def]
  have hμf : multivariateGaussian mf Sf =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ff y)) := by
    rw [multivariateGaussian_eq_withDensity hSf mf, multivariateGaussianPDF_def]
  rw [detectionObjective_mapModeDetector_eq_integral_min hph hpf
    (measurable_multivariateGaussianPDFReal mh Sh)
    (measurable_multivariateGaussianPDFReal mf Sf)
    (multivariateGaussianPDFReal_nonneg mh Sh)
    (multivariateGaussianPDFReal_nonneg mf Sf) hμh hμf]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hpos : 0 < ph * fh y + pf * ff y := by
    have hfh : 0 < fh y := multivariateGaussianPDFReal_pos hSh.det_pos mh y
    have hff : 0 < ff y := multivariateGaussianPDFReal_pos hSf.det_pos mf y
    rcases hph.eq_or_lt with rfl | hph_pos
    · have hpf1 : pf = 1 := by linarith
      subst hpf1; positivity
    · exact add_pos_of_pos_of_nonneg (mul_pos hph_pos hfh) (mul_nonneg hpf hff.le)
  rw [bayesModePosterior_of_pos _ hpos]
  by_cases h : pf * ff y ≤ ph * fh y
  · rw [mapModeDetector_eq_true_iff.mpr h, min_eq_right h]
    simp only [↓reduceIte]
    field_simp [hpos.ne']
    ring
  · have hlt : ph * fh y < pf * ff y := not_le.mp h
    rw [mapModeDetector_eq_false_iff.mpr hlt, min_eq_left hlt.le]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [hpos.ne']
    ring

/-- **Multivariate Gaussian MAP Bhattacharyya risk bound**: for prior probabilities `ph, pf ≥ 0`
with `ph + pf = 1`, positive-definite covariances `Sh, Sf`, and any unit-bounded mode loss `loss`,
the expected loss of the MAP detector is bounded above by
`gaussianBhattacharyyaBound ph pf mh mf Sh Sf = √(ph * pf) * exp (-φ)`. -/
theorem detectionObjective_map_multivariateGaussian_le
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef)
    {loss : Bool → Bool → ℝ} (hLoss : IsUnitBoundedModeLoss loss) :
    detectionObjective ph pf
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)
        loss
        (mapModeDetector ph pf
          (multivariateGaussianPDFReal mh Sh) (multivariateGaussianPDFReal mf Sf)) ≤
      gaussianBhattacharyyaBound ph pf mh mf Sh Sf := by
  set fh := multivariateGaussianPDFReal mh Sh
  set ff := multivariateGaussianPDFReal mf Sf
  have hκ : Measurable (mapModeDetector ph pf fh ff) :=
    measurable_mapModeDetector ph pf
      (measurable_multivariateGaussianPDFReal mh Sh)
      (measurable_multivariateGaussianPDFReal mf Sf)
  have hint_loss : ∀ (L : Bool → Bool → ℝ) (b : Bool)
      {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ],
      Integrable (fun y ↦ L b (mapModeDetector ph pf fh ff y)) μ := fun L b μ _ ↦ by
    refine Integrable.of_bound
      ((measurable_of_finite fun p : Bool × Bool ↦ L p.1 p.2).comp
        (measurable_const.prodMk hκ)).aestronglyMeasurable
      (max ‖L b true‖ ‖L b false‖) (.of_forall fun y ↦ ?_)
    cases mapModeDetector ph pf fh ff y <;> simp
  have hle_pt : ∀ (b : Bool) (y : EuclideanSpace ℝ ι),
      loss b (mapModeDetector ph pf fh ff y) ≤
        zeroOneModeLoss b (mapModeDetector ph pf fh ff y) := fun b y ↦ by
    rw [isUnitBoundedModeLoss_iff] at hLoss
    by_cases h : mapModeDetector ph pf fh ff y = b
    · rw [h, zeroOneModeLoss_self, hLoss.1]
    · rw [zeroOneModeLoss_of_ne h]; exact (hLoss.2 b _).2
  have hle_zeroOne :
      detectionObjective ph pf (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)
          loss (mapModeDetector ph pf fh ff) ≤
        detectionObjective ph pf (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)
          zeroOneModeLoss (mapModeDetector ph pf fh ff) := by
    rw [detectionObjective_eq_add_integral hph hpf _ _ loss hκ,
      detectionObjective_eq_add_integral hph hpf _ _ zeroOneModeLoss hκ]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (integral_mono (hint_loss loss true) (hint_loss zeroOneModeLoss true) (hle_pt true)) hph)
      (mul_le_mul_of_nonneg_left
        (integral_mono (hint_loss loss false) (hint_loss zeroOneModeLoss false) (hle_pt false))
        hpf)
  have hμh : multivariateGaussian mh Sh =
      volume.withDensity (fun y ↦ ENNReal.ofReal (fh y)) := by
    rw [multivariateGaussian_eq_withDensity hSh mh, multivariateGaussianPDF_def]
  have hμf : multivariateGaussian mf Sf =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ff y)) := by
    rw [multivariateGaussian_eq_withDensity hSf mf, multivariateGaussianPDF_def]
  have hpost := detectionObjective_map_multivariateGaussian_eq_integral_posterior
    hph hpf hsum mh mf hSh hSf
  have hbound := detectionObjective_mapModeDetector_le_hellingerAffinity hph hpf
    (measurable_multivariateGaussianPDFReal mh Sh)
    (measurable_multivariateGaussianPDFReal mf Sf)
    (multivariateGaussianPDFReal_nonneg mh Sh)
    (multivariateGaussianPDFReal_nonneg mf Sf) hμh hμf
    isUnitBoundedModeLoss_zeroOneModeLoss
  rw [hellingerAffinity_multivariateGaussian mh mf hSh hSf, ← gaussianBhattacharyyaBound_def,
    hpost] at hbound
  exact hle_zeroOne.trans (hpost.trans_le hbound)

/-- **General scaled multivariate Gaussian MAP Bhattacharyya risk bound**: for any nonnegative mode
loss `loss : Bool → Bool → ℝ` vanishing on the diagonal (`∀ b, loss b b = 0`), the expected MAP
detection risk is bounded above by
`max (loss true false) (loss false true) * √(ph * pf) * exp (-φ)`. -/
theorem detectionObjective_map_multivariateGaussian_le_mul
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef)
    {loss : Bool → Bool → ℝ} (hDiag : ∀ b, loss b b = 0)
    (hNonneg : ∀ b₁ b₂, 0 ≤ loss b₁ b₂) :
    detectionObjective ph pf
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)
        loss
        (mapModeDetector ph pf
          (multivariateGaussianPDFReal mh Sh) (multivariateGaussianPDFReal mf Sf)) ≤
      max (loss true false) (loss false true) *
        gaussianBhattacharyyaBound ph pf mh mf Sh Sf := by
  have hμh : multivariateGaussian mh Sh =
      volume.withDensity (fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal mh Sh y)) := by
    rw [multivariateGaussian_eq_withDensity hSh mh, multivariateGaussianPDF_def]
  have hμf : multivariateGaussian mf Sf =
      volume.withDensity (fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal mf Sf y)) := by
    rw [multivariateGaussian_eq_withDensity hSf mf, multivariateGaussianPDF_def]
  have hbound := detectionObjective_mapModeDetector_le_mul_hellingerAffinity hph hpf
    (measurable_multivariateGaussianPDFReal mh Sh)
    (measurable_multivariateGaussianPDFReal mf Sf)
    (multivariateGaussianPDFReal_nonneg mh Sh)
    (multivariateGaussianPDFReal_nonneg mf Sf) hμh hμf hDiag hNonneg
  rw [hellingerAffinity_multivariateGaussian mh mf hSh hSf, mul_assoc,
    ← gaussianBhattacharyyaBound_def] at hbound
  exact hbound

end MultivariateGaussianBhattacharyya

/-! ### 2. Monotonicity, Input-Design Equivalences, and Linear Data Processing -/

section MonotonicityAndDataProcessing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-definite covariances, `gaussianBhattacharyyaBound ph pf mh mf Sh Sf` never exceeds
`√(ph * pf)`. -/
theorem gaussianBhattacharyyaBound_le_sqrt_mul (ph pf : ℝ)
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef) :
    gaussianBhattacharyyaBound ph pf mh mf Sh Sf ≤ Real.sqrt (ph * pf) := by
  rw [gaussianBhattacharyyaBound_def]
  have hexp_le : Real.exp (-gaussianBhattacharyyaPhi mh mf Sh Sf) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gaussianBhattacharyyaPhi_nonneg mh mf hSh hSf))
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp_le

/-- Order-reversing monotonicity of `gaussianBhattacharyyaBound` with respect to
`gaussianBhattacharyyaPhi`. -/
theorem gaussianBhattacharyyaBound_antitone (ph pf : ℝ)
    {mh₁ mf₁ mh₂ mf₂ : EuclideanSpace ℝ ι} {Sh₁ Sf₁ Sh₂ Sf₂ : Matrix ι ι ℝ}
    (hphi : gaussianBhattacharyyaPhi mh₂ mf₂ Sh₂ Sf₂ ≤
      gaussianBhattacharyyaPhi mh₁ mf₁ Sh₁ Sf₁) :
    gaussianBhattacharyyaBound ph pf mh₁ mf₁ Sh₁ Sf₁ ≤
      gaussianBhattacharyyaBound ph pf mh₂ mf₂ Sh₂ Sf₂ := by
  rw [gaussianBhattacharyyaBound_def, gaussianBhattacharyyaBound_def]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hphi)) (Real.sqrt_nonneg _)

/-- For strictly positive prior weights `0 < ph` and `0 < pf`, minimizing
`gaussianBhattacharyyaBound` is equivalent to maximizing `gaussianBhattacharyyaPhi`. -/
theorem gaussianBhattacharyyaBound_le_gaussianBhattacharyyaBound_iff
    {ph pf : ℝ} (hph : 0 < ph) (hpf : 0 < pf)
    (mh₁ mf₁ mh₂ mf₂ : EuclideanSpace ℝ ι) (Sh₁ Sf₁ Sh₂ Sf₂ : Matrix ι ι ℝ) :
    gaussianBhattacharyyaBound ph pf mh₁ mf₁ Sh₁ Sf₁ ≤
      gaussianBhattacharyyaBound ph pf mh₂ mf₂ Sh₂ Sf₂ ↔
    gaussianBhattacharyyaPhi mh₂ mf₂ Sh₂ Sf₂ ≤
      gaussianBhattacharyyaPhi mh₁ mf₁ Sh₁ Sf₁ := by
  rw [gaussianBhattacharyyaBound_def, gaussianBhattacharyyaBound_def,
    mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (mul_pos hph hpf)), Real.exp_le_exp, neg_le_neg_iff]

/-- Strict order-reversing equivalence between `gaussianBhattacharyyaBound` and
`gaussianBhattacharyyaPhi` for strictly positive priors `0 < ph` and `0 < pf`. -/
theorem gaussianBhattacharyyaBound_lt_gaussianBhattacharyyaBound_iff
    {ph pf : ℝ} (hph : 0 < ph) (hpf : 0 < pf)
    (mh₁ mf₁ mh₂ mf₂ : EuclideanSpace ℝ ι) (Sh₁ Sf₁ Sh₂ Sf₂ : Matrix ι ι ℝ) :
    gaussianBhattacharyyaBound ph pf mh₁ mf₁ Sh₁ Sf₁ <
      gaussianBhattacharyyaBound ph pf mh₂ mf₂ Sh₂ Sf₂ ↔
    gaussianBhattacharyyaPhi mh₂ mf₂ Sh₂ Sf₂ <
      gaussianBhattacharyyaPhi mh₁ mf₁ Sh₁ Sf₁ := by
  rw [gaussianBhattacharyyaBound_def, gaussianBhattacharyyaBound_def,
    mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (mul_pos hph hpf)), Real.exp_lt_exp, neg_lt_neg_iff]

/-- When the mode covariances `Sh, Sf` are fixed (as in open-loop additive-input design), ordering
`gaussianBhattacharyyaPhi` is equivalent to ordering the Mahalanobis mean-separation quadratic form
$(m_h - m_f)^\top (\Sigma_h + \Sigma_f)^{-1} (m_h - m_f)$. -/
theorem gaussianBhattacharyyaPhi_le_gaussianBhattacharyyaPhi_same_cov_iff
    (mh₁ mf₁ mh₂ mf₂ : EuclideanSpace ℝ ι) (Sh Sf : Matrix ι ι ℝ) :
    gaussianBhattacharyyaPhi mh₁ mf₁ Sh Sf ≤ gaussianBhattacharyyaPhi mh₂ mf₂ Sh Sf ↔
      dotProduct (mh₁.ofLp - mf₁.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh₁.ofLp - mf₁.ofLp)) ≤
        dotProduct (mh₂.ofLp - mf₂.ofLp) ((Sh + Sf)⁻¹ *ᵥ (mh₂.ofLp - mf₂.ofLp)) := by
  rw [gaussianBhattacharyyaPhi_def, gaussianBhattacharyyaPhi_def]
  constructor <;> intro h <;> linarith

private lemma gaussianBhattacharyyaPhi_le_of_map {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef)
    (mh' mf' : EuclideanSpace ℝ κ) {Sh' Sf' : Matrix κ κ ℝ}
    (hSh' : Sh'.PosDef) (hSf' : Sf'.PosDef)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hg : Measurable g)
    (hmaph : (multivariateGaussian mh Sh).map g = multivariateGaussian mh' Sh')
    (hmapf : (multivariateGaussian mf Sf).map g = multivariateGaussian mf' Sf') :
    gaussianBhattacharyyaPhi mh' mf' Sh' Sf' ≤ gaussianBhattacharyyaPhi mh mf Sh Sf := by
  have hdp := InformationTheory.hellingerIntegral_le_map
    (μ := multivariateGaussian mh Sh) (ν := multivariateGaussian mf Sf)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hg
  rw [hmaph, hmapf, ← InformationTheory.ehellingerAffinity_def,
    ← InformationTheory.ehellingerAffinity_def,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    hellingerAffinity_multivariateGaussian mh mf hSh hSf,
    hellingerAffinity_multivariateGaussian mh' mf' hSh' hSf',
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff] at hdp
  exact hdp

/-- **Data-processing monotonicity of `gaussianBhattacharyyaPhi` under linear maps**: for any
rectangular matrix `L : Matrix κ ι ℝ` such that `(L * Sh * Lᵀ).PosDef` and `(L * Sf * Lᵀ).PosDef`,
pushing forward along `L.toEuclideanLin` cannot increase the Gaussian Bhattacharyya distance. -/
theorem gaussianBhattacharyyaPhi_map_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef)
    {L : Matrix κ ι ℝ} (hLSh : (L * Sh * Lᵀ).PosDef) (hLSf : (L * Sf * Lᵀ).PosDef) :
    gaussianBhattacharyyaPhi (L.toEuclideanLin mh) (L.toEuclideanLin mf)
      (L * Sh * Lᵀ) (L * Sf * Lᵀ) ≤ gaussianBhattacharyyaPhi mh mf Sh Sf := by
  have hg : Measurable (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x) :=
    L.toEuclideanLin.toContinuousLinearMap.measurable
  have hmaph : (multivariateGaussian mh Sh).map (fun x ↦ L.toEuclideanLin x) =
      multivariateGaussian (L.toEuclideanLin mh) (L * Sh * Lᵀ) := by
    simpa only [add_zero] using map_affine_multivariateGaussian mh hSh.posSemidef L 0
  have hmapf : (multivariateGaussian mf Sf).map (fun x ↦ L.toEuclideanLin x) =
      multivariateGaussian (L.toEuclideanLin mf) (L * Sf * Lᵀ) := by
    simpa only [add_zero] using map_affine_multivariateGaussian mf hSf.posSemidef L 0
  exact gaussianBhattacharyyaPhi_le_of_map mh mf hSh hSf
    (L.toEuclideanLin mh) (L.toEuclideanLin mf) hLSh hLSf hg hmaph hmapf

/-- **Submatrix marginalization monotonicity of `gaussianBhattacharyyaPhi`**: restricting means and
covariances along any injective index map `f : κ → ι` cannot increase the Gaussian Bhattacharyya
distance. -/
theorem gaussianBhattacharyyaPhi_submatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mh mf : EuclideanSpace ℝ ι) {Sh Sf : Matrix ι ι ℝ}
    (hSh : Sh.PosDef) (hSf : Sf.PosDef)
    {f : κ → ι} (hf : Function.Injective f) :
    gaussianBhattacharyyaPhi
      (WithLp.toLp 2 fun k ↦ mh (f k)) (WithLp.toLp 2 fun k ↦ mf (f k))
      (Sh.submatrix f f) (Sf.submatrix f f) ≤ gaussianBhattacharyyaPhi mh mf Sh Sf := by
  have hg : Measurable (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun k ↦ x (f k)) := by
    fun_prop
  exact gaussianBhattacharyyaPhi_le_of_map mh mf hSh hSf
    (WithLp.toLp 2 fun k ↦ mh (f k)) (WithLp.toLp 2 fun k ↦ mf (f k))
    (hSh.submatrix hf) (hSf.submatrix hf) hg
    (map_comp_multivariateGaussian mh hSh.posSemidef f)
    (map_comp_multivariateGaussian mf hSf.posSemidef f)

end MonotonicityAndDataProcessing

/-! ### 3. Concrete Two-Dimensional Gaussian Sanity Benchmark -/

section ConcreteBenchmark

/-- Concrete two-dimensional (`Fin 2`) multivariate Gaussian MAP detection benchmark under equal
priors `ph = pf = 1 / 2` and distinct means, verifying strict risk contraction below the
uninformative prior bound `1 / 2`. -/
theorem exists_fin_two_gaussianBhattacharyyaBound_lt_half :
    ∃ (mh mf : EuclideanSpace ℝ (Fin 2)) (Sh Sf : Matrix (Fin 2) (Fin 2) ℝ),
      Sh.PosDef ∧ Sf.PosDef ∧
      detectionObjective (1 / 2) (1 / 2)
        (multivariateGaussian mh Sh) (multivariateGaussian mf Sf)
        zeroOneModeLoss
        (mapModeDetector (1 / 2) (1 / 2)
          (multivariateGaussianPDFReal mh Sh) (multivariateGaussianPDFReal mf Sf)) ≤
        gaussianBhattacharyyaBound (1 / 2) (1 / 2) mh mf Sh Sf ∧
      gaussianBhattacharyyaBound (1 / 2) (1 / 2) mh mf Sh Sf < 1 / 2 := by
  let mh : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let mf : EuclideanSpace ℝ (Fin 2) := 0
  have hne : mh ≠ mf := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [mh, mf] at h0
  have hpd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨mh, mf, 1, 1, hpd, hpd, ?_, ?_⟩
  · exact detectionObjective_map_multivariateGaussian_le
      (by norm_num) (by norm_num) (by norm_num) mh mf hpd hpd
      isUnitBoundedModeLoss_zeroOneModeLoss
  · have hphi_pos : 0 < gaussianBhattacharyyaPhi mh mf 1 1 :=
      gaussianBhattacharyyaPhi_pos_of_ne hpd hpd (Or.inl hne)
    have hexp_lt : Real.exp (-gaussianBhattacharyyaPhi mh mf 1 1) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hphi_pos)
    have hsqrt_half : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
      rw [← sq, Real.sqrt_sq (by norm_num)]
    rw [gaussianBhattacharyyaBound_def, hsqrt_half]
    linarith

end ConcreteBenchmark

attribute [nolint defsWithUnderscore]
  gaussianBhattacharyyaPhi gaussianBhattacharyyaBound

end Papers.arxiv_2209_06760
