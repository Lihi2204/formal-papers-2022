module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00292.NoiseBounds

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GordonEscape
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Restricted Eigenvalue Property for Correlated Random Gaussian Designs

Formalizes the uniform restricted eigenvalue (RE) lower bound for random Gaussian designs with
correlated `N(0, covMat)` rows and its quadratic corollary
for the augmented design `\tilde{X}` from `arXiv:2211.00292v2`.

## Source correspondence
- `arXiv:2211.00292v2`, Section 2.1 `\label{lem:re}` and Appendix A `\label{lem:re-app}`:
  `reConst1`, `reConst2`, `reConst1_pos`, `reConst2_pos`, `probReal_restricted_eigenvalue_proj`,
  `probReal_restricted_eigenvalue`, `IsGaussianDesignModel.probReal_restricted_eigenvalue`.
- `arXiv:2211.00292v2`, Appendix A `\label{cor:re}`: `probReal_restricted_eigenvalue_sq_proj`,
  `probReal_augDesign_restricted_eigenvalue_proj`, `probReal_augDesign_restricted_eigenvalue`,
  `IsGaussianDesignModel.probReal_augDesign_restricted_eigenvalue`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Universal Constants & Dyadic Peeling Series -/

/-- Universal prefactor constant `c₁ = 200` in the Gaussian RE probability bound. -/
def reConst1 : ℝ := 200
/-- Universal exponent constant `c₂ = 1 / 64` in the Gaussian RE probability bound. -/
def reConst2 : ℝ := 1 / 64
/-- Definitional equation for `reConst1`. -/
theorem reConst1_def : reConst1 = 200 := by unfold reConst1; rfl
/-- Definitional equation for `reConst2`. -/
theorem reConst2_def : reConst2 = 1 / 64 := by unfold reConst2; rfl
/-- Strict positivity `0 < reConst1`. -/
theorem reConst1_pos : 0 < reConst1 := by unfold reConst1; norm_num
/-- Strict positivity `0 < reConst2`. -/
theorem reConst2_pos : 0 < reConst2 := by unfold reConst2; norm_num

private abbrev Euc (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev RMat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ
private abbrev stdGMat (n p : ℕ) := TauCeti.Probability.stdGaussianMatrix n p
private abbrev qScale {p : ℕ} (n : ℕ) (covMat Q : RMat p p) : ℝ :=
  √(gammaMax covMat * (Q.rank : ℝ) / (n : ℝ))
private abbrev gScale {m p : ℕ} (n : ℕ) (covMat Q : RMat p p) (Γ : RMat m p) : ℝ :=
  projInvScalingFactor Γ Q * √(gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
private abbrev qQuad {p : ℕ} (n : ℕ) (covMat Q : RMat p p) : ℝ :=
  72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ))
private abbrev gQuad {m p : ℕ} (n : ℕ) (covMat Q : RMat p p) (Γ : RMat m p) : ℝ :=
  576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
private lemma four_mul_succ_le_two_pow_succ_sq (i : ℕ) :
    4 * ((i : ℝ) + 1) ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 := by
  induction i with
  | zero => norm_num
  | succ k ih =>
    rw [show ((2 : ℝ) ^ (k + 2)) ^ 2 = 4 * ((2 : ℝ) ^ (k + 1)) ^ 2 by ring,
      Nat.cast_add, Nat.cast_one]; nlinarith
private lemma exists_dyadic_shell {μ x : ℝ} (hμ : 0 < μ) (hx : μ ≤ x) :
    ∃ i : ℕ, (2 : ℝ) ^ i * μ ≤ x ∧ x < (2 : ℝ) ^ (i + 1) * μ := by
  classical
  have hex : ∃ k : ℕ, x < (2 : ℝ) ^ (k + 1) * μ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x / μ) one_lt_two
    exact ⟨k, (div_lt_iff₀ hμ).mp (hk.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ k)))⟩
  let i := Nat.find hex; refine ⟨i, ?_, Nat.find_spec hex⟩
  rcases eq_zero_or_pos i with hi0 | hipos; · rw [hi0]; simpa using hx
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hipos)
  have hmin := Nat.find_min hex (hj ▸ Nat.lt_succ_self j); rw [hj]; exact not_lt.mp hmin
private def peelingTerm (n i j : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) / 18 * ((2 : ℝ) ^ (i + 1) * (3 / 16) + (2 : ℝ) ^ (j + 1) * (3 / 16)) ^ 2)
private lemma peelingTerm_le_geom (n i j : ℕ) :
    peelingTerm n i j ≤ (Real.exp (-(n : ℝ) / 128) * Real.exp (-(n : ℝ) / 128) ^ i) *
      (Real.exp (-(n : ℝ) / 128) * Real.exp (-(n : ℝ) / 128) ^ j) := by
  let q : ℝ := Real.exp (-(n : ℝ) / 128); let a : ℝ := (2 : ℝ) ^ (i + 1)
  let b : ℝ := (2 : ℝ) ^ (j + 1)
  have hi := four_mul_succ_le_two_pow_succ_sq i; have hj := four_mul_succ_le_two_pow_succ_sq j
  have hcross : 0 ≤ 2 * a * b := by dsimp only [a, b]; positivity
  have hsq : (9 / 64 : ℝ) * (((i : ℝ) + 1) + ((j : ℝ) + 1)) ≤
      (a * (3 / 16) + b * (3 / 16)) ^ 2 := by
    rw [show (a * (3 / 16 : ℝ) + b * (3 / 16)) ^ 2 = (9 / 256) * (a ^ 2 + b ^ 2 + 2 * a * b) by
      ring]; dsimp only [a, b] at hcross ⊢; nlinarith
  have hexp_le : -(n : ℝ) / 18 * (a * (3 / 16) + b * (3 / 16)) ^ 2 ≤
      -(n : ℝ) / 128 * ((i + 1 : ℕ) + (j + 1 : ℕ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (n : ℝ) / 18 by positivity)
    push_cast; linarith
  have hpow_q (k : ℕ) : Real.exp (-(n : ℝ) / 128 * (k + 1 : ℕ)) = q * q ^ k := by
    rw [show -(n : ℝ) / 128 * (k + 1 : ℕ) = (k + 1 : ℕ) * (-(n : ℝ) / 128) by ring,
      Real.exp_nat_mul, pow_succ']
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (by
    rw [show -(n : ℝ) / 128 * ((i + 1 : ℕ) + (j + 1 : ℕ)) =
      -(n : ℝ) / 128 * (i + 1 : ℕ) + -(n : ℝ) / 128 * (j + 1 : ℕ) by ring,
      Real.exp_add, hpow_q i, hpow_q j])
private lemma summable_peelingTerm {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : ℕ, Summable (peelingTerm n i)) ∧ Summable (fun i : ℕ ↦ ∑' j : ℕ, peelingTerm n i j) := by
  let q : ℝ := Real.exp (-(n : ℝ) / 128); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith : -(n : ℝ) / 128 < 0))).mul_left q
  have hrow (i : ℕ) : Summable (peelingTerm n i) := Summable.of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) (peelingTerm_le_geom n i) (hgeom.mul_left (q * q ^ i))
  refine ⟨hrow, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (fun i ↦ ?_) (hgeom.mul_right (∑' j : ℕ, q * q ^ j))⟩
  rw [← tsum_mul_left]; exact (hrow i).tsum_le_tsum (peelingTerm_le_geom n i) (hgeom.mul_left _)
private lemma peeling_tsum_le_reConst {n : ℕ} (hn : 10 ≤ n) :
    (∑' i : ℕ, ∑' j : ℕ, peelingTerm n i j) ≤ reConst1 * Real.exp (-(n : ℝ) * reConst2) := by
  let q : ℝ := Real.exp (-(n : ℝ) / 128); have hn_pos : (0 : ℝ) < n := by positivity
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le; have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    linarith)
  have hgeom := (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left q
  have hgeom_sum : (∑' i : ℕ, q * q ^ i) = q * (1 - q)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
  obtain ⟨hrow_sum, hout_sum⟩ := summable_peelingTerm (n := n) (by omega)
  have hrow_le (i : ℕ) : (∑' j : ℕ, peelingTerm n i j) ≤ (q * q ^ i) * (q * (1 - q)⁻¹) :=
    ((hrow_sum i).tsum_le_tsum (peelingTerm_le_geom n i) (hgeom.mul_left _)).trans_eq (by
      rw [tsum_mul_left, hgeom_sum])
  have htot_le : (∑' i : ℕ, ∑' j : ℕ, peelingTerm n i j) ≤ (q * (1 - q)⁻¹) ^ 2 :=
    (hout_sum.tsum_le_tsum hrow_le (hgeom.mul_right _)).trans_eq
      (by rw [tsum_mul_right, hgeom_sum, sq])
  have hq_ub : q ≤ 64 / 69 := by
    have hn_real : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : q ≤ Real.exp (-(5 / 64 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (69 / 64 : ℝ) ≤ Real.exp (5 / 64 : ℝ) := by linarith [Real.add_one_le_exp (5 / 64)]
    rw [Real.exp_neg] at h1; exact h1.trans ((inv_anti₀ (by norm_num) h2).trans_eq (by norm_num))
  have hinv_le : ((1 - q)⁻¹) ^ 2 ≤ reConst1 := (pow_le_pow_left₀
    (inv_nonneg.mpr (sub_nonneg.mpr hq_lt1.le)) ((inv_anti₀ (by norm_num)
      (show (5 / 69 : ℝ) ≤ 1 - q by linarith)).trans_eq (by norm_num : (5 / 69 : ℝ)⁻¹ = 69 / 5))
    2).trans (by unfold reConst1; norm_num)
  have hq2 : q ^ 2 = Real.exp (-(n : ℝ) * reConst2) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; unfold reConst2; congr 1; ring
  exact (htot_le.trans_eq (by ring : (q * (1 - q)⁻¹) ^ 2 = ((1 - q)⁻¹) ^ 2 * q ^ 2)).trans
    (by rw [hq2]; exact mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le)
/-! ### 2. Shell Expectation & Concentration on `stdGaussianMatrix` -/
private lemma integrable_norm_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) := by
  have h := TauCeti.Probability.integrable_pow_chiMeasure (Module.finrank ℝ E) 1 1
  simp only [pow_one, ← TauCeti.Probability.stdGaussian_map_norm E] at h
  exact (integrable_map_measure aestronglyMeasurable_id measurable_norm.aemeasurable).mp h
private lemma integrable_norm_clm_stdGaussian {p q : ℕ} (T : Euc p →L[ℝ] Euc q) :
    Integrable (fun h : Euc p ↦ ‖T h‖) (stdGaussian (Euc p)) :=
  ((integrable_norm_stdGaussian _).const_mul ‖T‖).mono'
    (continuous_norm.comp T.continuous).aestronglyMeasurable (ae_of_all _ fun h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact T.le_opNorm h)
private lemma integrable_of_lipschitzWith_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g) : Integrable g (stdGaussian E) :=
  ((integrable_const |g 0|).add ((integrable_norm_stdGaussian E).const_mul (K : ℝ))).mono'
    hg.continuous.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have hd := hg.dist_le_mul z 0; rw [Real.dist_eq, dist_zero_right] at hd
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (g z) (g 0)])
private lemma hasLaw_toEuclideanLin_stdGaussian {p : ℕ} (A : RMat p p) :
    HasLaw (fun h : Euc p ↦ A.toEuclideanLin h)
      (multivariateGaussian 0 (A * Aᵀ)) (stdGaussian (Euc p)) := by
  refine ⟨A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.aemeasurable, ?_⟩
  rw [show (fun h ↦ A.toEuclideanLin h) = fun h ↦ A.toEuclideanLin h + 0 by funext; simp,
    ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one A 0]; simp
private lemma integral_norm_proj_cfcSqrt_stdGaussian_le {p : ℕ} {covMat Q : RMat p p}
    (hCov : covMat.PosSemidef) (hQs : Q.IsSymm) (hQi : Q * Q = Q) :
    ∫ h, ‖Q.toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin h)‖ ∂stdGaussian (Euc p) ≤
      √(gammaMax covMat * (Q.rank : ℝ)) := by
  let μG := stdGaussian (Euc p); let S := CFC.sqrt covMat
  have h0 : (0 : RMat p p) ≤ covMat := Matrix.nonneg_iff_posSemidef.mpr hCov
  have hS_sym : Sᵀ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covMat)).isHermitian.eq
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hCov
  let XVec : Euc p → Euc p := (Q * S).toEuclideanLin
  let YVec : Euc p → Euc p := (√(gammaMax covMat) • Q).toEuclideanLin
  have hX_law : HasLaw XVec (multivariateGaussian 0 (Q * covMat * Q)) μG := by
    have hcov : (Q * S) * (Q * S)ᵀ = Q * covMat * Q := by
      rw [Matrix.transpose_mul, hS_sym, hQs.eq, show Q * S * (S * Q) = Q * (S * S) * Q by
        simp [Matrix.mul_assoc], CFC.sqrt_mul_sqrt_self covMat h0]
    dsimp only [XVec, μG]; rw [← hcov]; exact hasLaw_toEuclideanLin_stdGaussian (Q * S)
  have hY_law : HasLaw YVec (multivariateGaussian 0 (gammaMax covMat • Q)) μG := by
    have hcov : (√(gammaMax covMat) • Q) * (√(gammaMax covMat) • Q)ᵀ = gammaMax covMat • Q := by
      simp [Matrix.transpose_smul, hQs.eq, smul_smul, Real.mul_self_sqrt hgm_nn, hQi]
    dsimp only [YVec, μG]; rw [← hcov]; exact hasLaw_toEuclideanLin_stdGaussian _
  have hQcovQ_psd : (Q * covMat * Q).PosSemidef := by
    simpa [hQs.eq] using hCov.conjTranspose_mul_mul_same Q
  have hq_conv : ConvexOn ℝ Set.univ (norm : Euc p → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)⟩
  have hX_pt (h : Euc p) : ‖Q.toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin h)‖ = ‖XVec h‖ := by
    dsimp only [XVec, S]; congr 1; ext k; simp [Matrix.toLpLin_apply]
  rw [integral_congr_ae (ae_of_all _ hX_pt)]
  calc ∫ h, ‖XVec h‖ ∂μG
      ≤ ∫ h, ‖YVec h‖ ∂μG := integral_le_of_convex_even_multivariateGaussian hQcovQ_psd
          (posSemidef_gammaMax_smul_proj_sub hCov.isHermitian hQs hQi) hX_law hY_law
          continuous_norm hq_conv norm_neg (integrable_norm_clm_stdGaussian
            (Q * S).toEuclideanLin.toContinuousLinearMap) (integrable_norm_clm_stdGaussian
            (√(gammaMax covMat) • Q).toEuclideanLin.toContinuousLinearMap)
    _ = √(gammaMax covMat) * ∫ h, ‖Q.toEuclideanLin h‖ ∂μG := by
          simp_rw [show ∀ h, ‖YVec h‖ = √(gammaMax covMat) * ‖Q.toEuclideanLin h‖ from fun h ↦ by
            simp [YVec, map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)],
            integral_const_mul]
    _ ≤ √(gammaMax covMat) * √(Q.rank : ℝ) := mul_le_mul_of_nonneg_left
          (integral_norm_proj_stdGaussian_le_sqrt_rank hQs hQi) (Real.sqrt_nonneg _)
    _ = √(gammaMax covMat * (Q.rank : ℝ)) := (Real.sqrt_mul hgm_nn (Q.rank : ℝ)).symm
private def shellSet {m p : ℕ} (covMat : RMat p p) (Γ : RMat m p) (r s : ℝ) : Set (Euc p) :=
  {v | ‖(CFC.sqrt covMat).toEuclideanLin v‖ = 1 ∧
    EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤ r ∧ ‖v‖ ≤ s}
private lemma norm_matOf_toEuclideanLin_le {n p : ℕ} (z : EuclideanSpace ℝ (Fin n × Fin p))
    {u : Euc p} (hu : ‖u‖ = 1) : ‖(Matrix.of fun i j ↦ z (i, j)).toEuclideanLin u‖ ≤ ‖z‖ := by
  have hu_sq : ∑ j : Fin p, u j ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]).trans h.symm
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  simpa only [hu_sq, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin p ↦ z (i, j)) (fun j : Fin p ↦ u j)
private lemma measureReal_shell_bad_le {n m p : ℕ} (hn : 10 ≤ n) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2)
    {covMat Q : RMat p p} {Γ : RMat m p} (hCov : covMat.PosSemidef) (hQs : Q.IsSymm)
    (hQi : Q * Q = Q) (hQker : (1 - Q) * kerProj Γ = 0) {r s τ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hτ : (3 / 2 : ℝ) * ((1 / 4 : ℝ) + s * qScale n covMat Q +
      2 * √2 * r * gScale n covMat Q Γ) ≤ τ) :
    (stdGMat n p).real {G : RMat n p | ∃ v ∈ shellSet covMat Γ r s,
      τ ≤ 1 - ‖G.toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin v)‖ / √(n : ℝ)} ≤
        Real.exp (-(n : ℝ) / 18 * τ ^ 2) := by
  let V := shellSet covMat Γ r s; by_cases hV : V.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hV
    have : Nonempty ↥V := ⟨⟨v₀, hv₀⟩⟩
    let S := CFC.sqrt covMat; let μH := stdGaussian (Euc p)
    let f : Euc p → Euc p := S.toEuclideanLin
    have hf_unit : ∀ v ∈ V, ‖f v‖ = 1 := fun _ hv ↦ hv.1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let SV : Set (Euc p) := f '' V
    have hSV_ne : SV.Nonempty := ⟨f v₀, v₀, hv₀, rfl⟩
    have hSV_sph : SV ⊆ Metric.sphere (0 : Euc p) 1 := by
      rintro _ ⟨v, hv, rfl⟩; simpa [Metric.mem_sphere] using hf_unit v hv
    have hGordon := ProbabilityTheory.integral_sInf_norm_stdGaussianMatrix_ge (M := n)
      hSV_ne hSV_sph
    have hg_lb : (3 / 4 : ℝ) * √(n : ℝ) ≤ ∫ g : Euc n, ‖g‖ ∂stdGaussian _ := by
      have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (3 / 4 : ℝ) * √(n : ℝ) ≤ (n : ℝ) / √((n : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : √(n : ℝ) * √((n : ℝ) + 1) ≤ (4 / 3 : ℝ) * (n : ℝ) := by
          rw [← Real.sqrt_mul hn_pos.le, Real.sqrt_le_iff]
          exact ⟨by positivity, by nlinarith⟩
        linarith
      exact h2.trans (ProbabilityTheory.integral_norm_stdGaussian_fin_ge n)
    have hS_sym : Sᵀ = S :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covMat)).isHermitian.eq
    have hwidth_pt (h : Euc p) : (⨆ v : V, ⟪h, f v.1⟫_ℝ) ≤
        s * ‖Q.toEuclideanLin (S.toEuclideanLin h)‖ +
          r * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin (S.toEuclideanLin h))) :=
      ciSup_le fun v ↦ by
        rw [show ⟪h, f v.1⟫_ℝ = ⟪S.toEuclideanLin h, v.1⟫_ℝ by
          dsimp only [f]; rw [real_inner_comm, inner_toEuclideanLin_left, hS_sym, real_inner_comm]]
        refine (inner_le_proj_norm_add_pinv_linfty_mul_l1 hQs hQker
          (S.toEuclideanLin h) v.1).trans ?_
        linarith [mul_le_mul_of_nonneg_left v.2.2.2
          (norm_nonneg (Q.toEuclideanLin (S.toEuclideanLin h))),
          mul_le_mul_of_nonneg_left v.2.2.1 (linftyNorm_nonneg
            ((Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin (S.toEuclideanLin h))))]
    have hsupH_int : Integrable (fun h : Euc p ↦ ⨆ v : V, ⟪h, f v.1⟫_ℝ) μH :=
      integrable_of_lipschitzWith_stdGaussian _ (LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ by
        have hbdd (a : Euc p) : BddAbove (Set.range fun v : V ↦ ⟪a, f v.1⟫_ℝ) := ⟨‖a‖, by
          rintro _ ⟨v, rfl⟩
          exact (real_inner_le_norm a (f v.1)).trans_eq (by rw [hf_unit v.1 v.2, mul_one])⟩
        have hstep (a b : Euc p) : (⨆ v : V, ⟪a, f v.1⟫_ℝ) - (⨆ v : V, ⟪b, f v.1⟫_ℝ) ≤ ‖a - b‖ := by
          rw [sub_le_iff_le_add]; refine ciSup_le fun v ↦ ?_
          have hid : ⟪a, f v.1⟫_ℝ = ⟪b, f v.1⟫_ℝ + ⟪a - b, f v.1⟫_ℝ := by rw [inner_sub_left]; ring
          linarith [le_ciSup (hbdd b) v,
            (real_inner_le_norm (a - b) (f v.1)).trans_eq (by rw [hf_unit v.1 v.2, mul_one])]
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
        exact ⟨hstep h₁ h₂, (hstep h₂ h₁).trans_eq (norm_sub_rev h₂ h₁)⟩)
    have hQ_int : Integrable (fun h ↦ ‖Q.toEuclideanLin (S.toEuclideanLin h)‖) μH := by
      rw [show (fun h ↦ ‖Q.toEuclideanLin (S.toEuclideanLin h)‖) =
        fun h ↦ ‖(Q * S).toEuclideanLin.toContinuousLinearMap h‖ by
          funext h; congr 1; ext k; simp [Matrix.toLpLin_apply]]
      exact integrable_norm_clm_stdGaussian _
    have hL_int : Integrable (fun h ↦ linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
        ((1 - Q).toEuclideanLin (S.toEuclideanLin h)))) μH := by
      let T := ((Γ.pinv)ᵀ * (1 - Q) * S).toEuclideanLin.toContinuousLinearMap
      have hT_eq (h : Euc p) :
          T h = (Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin (S.toEuclideanLin h)) := by
        ext j; simp [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      refine (integrable_norm_clm_stdGaussian T).mono' ((continuous_linftyNorm.comp T.continuous
        ).congr fun h ↦ congrArg linftyNorm (hT_eq h)).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (linftyNorm_nonneg _), ← hT_eq h]
      exact linftyNorm_le_norm (T h)
    have hgm_nn := gammaMax_nonneg_of_posSemidef hCov
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp; · omega
      exact Real.log_nonneg (by exact_mod_cast hp)
    let cQ := √(gammaMax covMat * (Q.rank : ℝ))
    let cΓ := 2 * √2 * projInvScalingFactor Γ Q * √(gammaMax covMat * Real.log (p : ℝ))
    have hwidth_le : ∫ h, (⨆ v : V, ⟪h, f v.1⟫_ℝ) ∂μH ≤ s * cQ + r * cΓ := by
      have hint_mono := integral_mono hsupH_int
        ((hQ_int.const_mul s).add (hL_int.const_mul r)) hwidth_pt
      dsimp only [Pi.add_apply] at hint_mono; rw [integral_add (hQ_int.const_mul s)
        (hL_int.const_mul r), integral_const_mul, integral_const_mul] at hint_mono
      refine hint_mono.trans ((add_le_add (mul_le_mul_of_nonneg_left
        (integral_norm_proj_cfcSqrt_stdGaussian_le hCov hQs hQi) hs)
        (mul_le_mul_of_nonneg_left (integral_linftyNorm_pinv_sub_proj_le hm hmp Γ hCov hQs) hr)
        ).trans_eq ?_)
      dsimp only [cQ, cΓ]; congr 1
      rw [show r * (2 * √2 * √(gammaMax covMat) * projInvScalingFactor Γ Q * √(Real.log (p : ℝ))) =
          2 * √2 * r * projInvScalingFactor Γ Q * (√(gammaMax covMat) * √(Real.log (p : ℝ)))
          by ring, ← Real.sqrt_mul hgm_nn]; ring
    let E_mat := EuclideanSpace ℝ (Fin n × Fin p)
    let matOf : E_mat → RMat n p := fun z ↦ Matrix.of fun i j ↦ z (i, j)
    let toEuc : RMat n p → E_mat := fun G ↦ WithLp.toLp 2 fun q ↦ G q.1 q.2
    let M_fn : E_mat → ℝ := fun z ↦ ⨆ v : V, (1 - ‖(matOf z).toEuclideanLin (f v.1)‖ / √(n : ℝ))
    have hM_bdd (z : E_mat) : BddAbove (Set.range fun v : V ↦
        1 - ‖(matOf z).toEuclideanLin (f v.1)‖ / √(n : ℝ)) := ⟨1, by
      rintro _ ⟨v, rfl⟩
      linarith [div_nonneg (norm_nonneg ((matOf z).toEuclideanLin (f v.1))) hsqn_pos.le]⟩
    let K : ℝ≥0 := ((√(n : ℝ))⁻¹).toNNReal
    have hK_coe : (K : ℝ) = (√(n : ℝ))⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hsqn_pos.le)
    have hM_lip : LipschitzWith K M_fn := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      have hstep (a b : E_mat) : M_fn a - M_fn b ≤ (K : ℝ) * ‖a - b‖ := by
        rw [sub_le_iff_le_add]; refine ciSup_le fun v ↦ ?_
        have hdiff_mat : (matOf b).toEuclideanLin (f v.1) - (matOf a).toEuclideanLin (f v.1) =
            (matOf (b - a)).toEuclideanLin (f v.1) := by
          rw [show matOf (b - a) = matOf b - matOf a by ext i j; rfl, map_sub, LinearMap.sub_apply]
        have hnorm_le :
            ‖(matOf b).toEuclideanLin (f v.1)‖ - ‖(matOf a).toEuclideanLin (f v.1)‖ ≤ ‖a - b‖ :=
          (norm_sub_norm_le _ _).trans <| hdiff_mat ▸
            (norm_matOf_toEuclideanLin_le (b - a) (hf_unit v.1 v.2)).trans_eq (norm_sub_rev b a)
        have hdiv : (1 - ‖(matOf a).toEuclideanLin (f v.1)‖ / √(n : ℝ)) -
            (1 - ‖(matOf b).toEuclideanLin (f v.1)‖ / √(n : ℝ)) ≤ (K : ℝ) * ‖a - b‖ := by
          rw [hK_coe, inv_mul_eq_div, sub_sub_sub_cancel_left, ← sub_div]
          exact div_le_div_of_nonneg_right hnorm_le hsqn_pos.le
        linarith [le_ciSup (hM_bdd b) v]
      rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
      exact ⟨hstep z₁ z₂, (hstep z₂ z₁).trans_eq (by rw [norm_sub_rev])⟩
    have hmp_euc := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n p
    have hM_comp (G : RMat n p) :
        M_fn (toEuc G) = 1 + (√(n : ℝ))⁻¹ * (⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) := by
      have hmat : matOf (toEuc G) = G := by ext i j; rfl
      have hbddG : BddAbove (Set.range fun v : V ↦ -‖G.toEuclideanLin (f v.1)‖) :=
        ⟨0, by rintro _ ⟨v, rfl⟩; linarith [norm_nonneg (G.toEuclideanLin (f v.1))]⟩
      have hlin (v : V) : 1 - ‖G.toEuclideanLin (f v.1)‖ / √(n : ℝ) =
          1 + (√(n : ℝ))⁻¹ * (-‖G.toEuclideanLin (f v.1)‖) := by ring
      dsimp only [M_fn]; rw [hmat]; refine le_antisymm (ciSup_le fun v ↦ ?_) ?_
      · linarith [mul_le_mul_of_nonneg_left (le_ciSup hbddG v) (inv_nonneg.mpr hsqn_pos.le), hlin v]
      · rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, ← le_div_iff₀' (inv_pos.mpr hsqn_pos)]
        refine ciSup_le fun v ↦ ?_; have hle := le_ciSup (hM_bdd (toEuc G)) v
        rw [hmat] at hle; rw [le_div_iff₀' (inv_pos.mpr hsqn_pos)]; linarith [hlin v]
    have hΦ_int : Integrable (fun G ↦ ⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) (stdGMat n p) := by
      have hcomp_int := (hmp_euc.integrable_comp hM_lip.continuous.aestronglyMeasurable).mpr
        (integrable_of_lipschitzWith_stdGaussian E_mat hM_lip)
      rw [show (fun G ↦ ⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) =
        fun G ↦ √(n : ℝ) * ((M_fn ∘ toEuc) G - 1) by
          funext G; dsimp only [Function.comp_apply]
          rw [hM_comp G]; field_simp [hsqn_pos.ne']; ring]
      exact (hcomp_int.sub (integrable_const 1)).const_mul _
    have hM_mean_eq : ∫ z, M_fn z ∂stdGaussian E_mat =
        1 + (√(n : ℝ))⁻¹ * ∫ G, (⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) ∂(stdGMat n p) := by
      rw [← hmp_euc.map_eq, integral_map hmp_euc.measurable.aemeasurable
        hM_lip.continuous.aestronglyMeasurable, integral_congr_ae (ae_of_all _ hM_comp),
        integral_add (integrable_const 1) (hΦ_int.const_mul _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul]
    have hmean_le : ∫ z, M_fn z ∂stdGaussian E_mat ≤ (2 / 3 : ℝ) * τ := by
      have hwidth_eq : ProbabilityTheory.gaussianWidthSet SV =
          ∫ h, (⨆ v : V, ⟪h, f v.1⟫_ℝ) ∂μH := by
        rw [ProbabilityTheory.gaussianWidthSet_def]
        exact integral_congr_ae (ae_of_all _ fun h ↦ by
          dsimp only
          rw [show (fun u ↦ ⟪h, u⟫_ℝ) '' SV = Set.range fun v : V ↦ ⟪h, f v.1⟫_ℝ by
            ext y; simp [SV], sSup_range])
      have hneg_eq (G : RMat n p) : (⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) =
          -sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' SV) := by
        have hbddG : BddAbove (Set.range fun v : V ↦ -‖G.toEuclideanLin (f v.1)‖) :=
          ⟨0, by rintro _ ⟨w, rfl⟩; linarith [norm_nonneg (G.toEuclideanLin (f w.1))]⟩
        exact le_antisymm (ciSup_le fun v ↦ neg_le_neg (csInf_le
          ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨f v.1, ⟨v.1, v.2, rfl⟩, rfl⟩))
          (neg_le.mp (le_csInf ⟨_, f v₀, ⟨v₀, hv₀, rfl⟩, rfl⟩ (by
            rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            exact neg_le.mp (le_ciSup hbddG (⟨v, hv⟩ : V)))))
      have hG_int_eq : ∫ G, (⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) ∂(stdGMat n p) =
          -∫ G, sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' SV) ∂(stdGMat n p) := by
        simp_rw [hneg_eq, integral_neg]
      have hG_ub : ∫ G, (⨆ v : V, -‖G.toEuclideanLin (f v.1)‖) ∂(stdGMat n p) ≤
          -(3 / 4 : ℝ) * √(n : ℝ) + s * cQ + r * cΓ := by
        dsimp only [stdGMat] at hGordon hG_int_eq ⊢; linarith
      have hmul := mul_le_mul_of_nonneg_left hG_ub (inv_nonneg.mpr hsqn_pos.le)
      have hdiv (x : ℝ) (hx : 0 ≤ x) : (√(n : ℝ))⁻¹ * √x = √(x / (n : ℝ)) := by
        rw [inv_mul_eq_div, Real.sqrt_div hx]
      have hcQ_div : (√(n : ℝ))⁻¹ * cQ = qScale n covMat Q := hdiv _ (by positivity)
      have hcΓ_div : r * ((√(n : ℝ))⁻¹ * cΓ) = 2 * √2 * r * gScale n covMat Q Γ := by
        dsimp only [cΓ, gScale]; rw [← hdiv _ (by positivity)]; ring
      rw [show (√(n : ℝ))⁻¹ * (-(3 / 4 : ℝ) * √(n : ℝ) + s * cQ + r * cΓ) =
          -(3 / 4 : ℝ) * ((√(n : ℝ))⁻¹ * √(n : ℝ)) + s * ((√(n : ℝ))⁻¹ * cQ) +
            r * ((√(n : ℝ))⁻¹ * cΓ) by ring, inv_mul_cancel₀ hsqn_pos.ne', hcQ_div, hcΓ_div] at hmul
      linarith
    have hτ_pos : 0 < τ := by
      have hρ_nn := projInvScalingFactor_nonneg Γ Q
      linarith [show 0 ≤ s * qScale n covMat Q by positivity,
        show 0 ≤ 2 * √2 * r * gScale n covMat Q Γ by positivity]
    let S_z : Set E_mat := {z | (1 / 3 : ℝ) * τ ≤ M_fn z - ∫ y, M_fn y ∂stdGaussian E_mat}
    have hS_z_meas : MeasurableSet S_z :=
      (isClosed_le continuous_const (hM_lip.continuous.sub continuous_const)).measurableSet
    have hsub : {G : RMat n p | ∃ v ∈ V, τ ≤ 1 - ‖G.toEuclideanLin (f v)‖ / √(n : ℝ)} ⊆
        toEuc ⁻¹' S_z := fun G ⟨v, hv, hle⟩ ↦ by
      simp only [Set.mem_preimage, S_z, Set.mem_ofPred_eq]
      linarith [hle.trans (le_ciSup (hM_bdd (toEuc G)) ⟨v, hv⟩)]
    calc (stdGMat n p).real {G | ∃ v ∈ V, τ ≤ 1 - ‖G.toEuclideanLin (f v)‖ / √(n : ℝ)}
        ≤ (stdGMat n p).real (toEuc ⁻¹' S_z) := measureReal_mono hsub (measure_ne_top _ _)
      _ = (stdGaussian E_mat).real S_z := by
          rw [← hmp_euc.map_eq, map_measureReal_apply hmp_euc.measurable hS_z_meas]
      _ ≤ Real.exp (-((1 / 3 : ℝ) * τ) ^ 2 / (2 * (K : ℝ) ^ 2)) :=
          ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
            hM_lip (by positivity)
      _ = Real.exp (-(n : ℝ) / 18 * τ ^ 2) := by
          congr 1; rw [hK_coe, inv_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; ring
  · rw [show {G : RMat n p | ∃ v ∈ V,
        τ ≤ 1 - ‖G.toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin v)‖ / √(n : ℝ)} = ∅ by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun v hv ↦ False.elim (hV ⟨v, hv⟩), measureReal_empty]; exact (Real.exp_pos _).le

/-! ### 3. Perturbed Peeling & Restricted Eigenvalue Theorem -/

private lemma isClosed_forall_norm_div_ge {n p : ℕ} (lhs : Euc p → ℝ) (w : Euc p → Euc p) :
    IsClosed {M : RMat n p | ∀ v, lhs v ≤ ‖M.toEuclideanLin (w v)‖ / √(n : ℝ)} := by
  rw [show {M : RMat n p | ∀ v, lhs v ≤ ‖M.toEuclideanLin (w v)‖ / √(n : ℝ)} =
    ⋂ v, {M | lhs v ≤ ‖M.toEuclideanLin (w v)‖ / √(n : ℝ)} by ext M; simp]
  refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
  have heq : (fun M : RMat n p ↦ M.toEuclideanLin (w v)) =
      fun M ↦ WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin p, M i j * (w v).ofLp j := by
    funext M; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Continuous.div_const (continuous_norm.comp (by rw [heq]; fun_prop)) _
private lemma measure_perturbed_re_good_ge {n m p : ℕ} (hn : 10 ≤ n) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2)
    {covMat Q : RMat p p} {Γ : RMat m p} (hCov : covMat.PosSemidef) (hQs : Q.IsSymm)
    (hQi : Q * Q = Q) (hQker : (1 - Q) * kerProj Γ = 0) {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα_ge : (3 / 2 : ℝ) * qScale n covMat Q ≤ α) (hβ_ge : 3 * √2 * gScale n covMat Q Γ ≤ β) :
    1 - ENNReal.ofReal (reConst1 * Real.exp (-(n : ℝ) * reConst2)) ≤ (stdGMat n p)
      {G : RMat n p | ∀ v : Euc p, (1 / 4 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ -
        2 * α * ‖v‖ - 2 * β * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
          ‖G.toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin v)‖ / √(n : ℝ)} := by
  let S := CFC.sqrt covMat; let μ : ℝ := 3 / 16; have hμ_pos : 0 < μ := by norm_num
  let g₁ : ℝ → ℝ := fun t ↦ μ + α * t; let g₂ : ℝ → ℝ := fun t ↦ μ + β * t
  let s_idx (i : ℕ) : ℝ := ((2 : ℝ) ^ (i + 1) * μ - μ) / α
  let r_idx (j : ℕ) : ℝ := ((2 : ℝ) ^ (j + 1) * μ - μ) / β
  let B_shell (i j : ℕ) : Set (RMat n p) :=
    {G | ∃ v ∈ shellSet covMat Γ (r_idx j) (s_idx i), (2 : ℝ) ^ (i + 1) * μ +
      (2 : ℝ) ^ (j + 1) * μ ≤ 1 - ‖G.toEuclideanLin (S.toEuclideanLin v)‖ / √(n : ℝ)}
  let S_good : Set (RMat n p) := {G | ∀ v : Euc p,
    (1 / 4 : ℝ) * ‖S.toEuclideanLin v‖ - 2 * α * ‖v‖ -
      2 * β * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
      ‖G.toEuclideanLin (S.toEuclideanLin v)‖ / √(n : ℝ)}
  have hS_good_closed : IsClosed S_good := isClosed_forall_norm_div_ge _ _
  have hcompl_sub : S_goodᶜ ⊆ ⋃ i : ℕ, ⋃ j : ℕ, B_shell i j := by
    intro G hG; simp only [S_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨v₀, hv₀⟩ := hG; have hSv₀_pos : 0 < ‖S.toEuclideanLin v₀‖ := by
      by_contra hle0
      have h0 : ‖S.toEuclideanLin v₀‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
      have hG0 : 0 ≤ ‖G.toEuclideanLin (S.toEuclideanLin v₀)‖ / √(n : ℝ) := by positivity
      rw [h0] at hv₀
      nlinarith [norm_nonneg v₀, EuclideanSpace.l1Norm_nonneg (Γ.toEuclideanLin v₀)]
    let c := ‖S.toEuclideanLin v₀‖; let u := c⁻¹ • v₀
    have hSu : ‖S.toEuclideanLin u‖ = 1 := by
      dsimp only [u]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hSv₀_pos,
        inv_mul_cancel₀ hSv₀_pos.ne']
    have hu_viol : 2 * (g₁ ‖u‖ + g₂ (EuclideanSpace.l1Norm (Γ.toEuclideanLin u))) ≤
        1 - ‖G.toEuclideanLin (S.toEuclideanLin u)‖ / √(n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hv₀ (inv_pos.mpr hSv₀_pos)
      have hc0 : |c⁻¹| = c⁻¹ := abs_of_pos (inv_pos.mpr hSv₀_pos)
      have h1 : c⁻¹ * ((1 / 4 : ℝ) * c - 2 * α * ‖v₀‖ -
          2 * β * EuclideanSpace.l1Norm (Γ.toEuclideanLin v₀)) =
          (1 / 4 : ℝ) - 2 * α * (c⁻¹ * ‖v₀‖) -
            2 * β * (c⁻¹ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v₀)) := by
        dsimp only [c]; field_simp [hSv₀_pos.ne']
      rw [h1] at hmul; simp only [u, g₁, g₂, μ, map_smul, norm_smul,
        EuclideanSpace.l1Norm_smul, Real.norm_eq_abs, hc0, mul_div_assoc] at hmul ⊢; linarith
    obtain ⟨i, hi_lo, hi_hi⟩ := exists_dyadic_shell hμ_pos
      (show μ ≤ g₁ ‖u‖ by dsimp only [g₁]; nlinarith [norm_nonneg u])
    obtain ⟨j, hj_lo, hj_hi⟩ := exists_dyadic_shell hμ_pos
      (show μ ≤ g₂ (EuclideanSpace.l1Norm (Γ.toEuclideanLin u)) by
        dsimp only [g₂]; nlinarith [EuclideanSpace.l1Norm_nonneg (Γ.toEuclideanLin u)])
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, u, ⟨hSu, ?_, ?_⟩, ?_⟩⟩
    · dsimp only [r_idx]; rw [le_div_iff₀ hβ_pos]; dsimp only [g₂] at hj_hi; linarith
    · dsimp only [s_idx]; rw [le_div_iff₀ hα_pos]; dsimp only [g₁] at hi_hi; linarith
    · exact ((by rw [pow_succ', pow_succ']; ring : (2 : ℝ) ^ (i + 1) * μ + (2 : ℝ) ^ (j + 1) * μ =
        2 * ((2 : ℝ) ^ i * μ + (2 : ℝ) ^ j * μ)).le.trans
        (mul_le_mul_of_nonneg_left (add_le_add hi_lo hj_lo) zero_le_two)).trans hu_viol
  have hshell_meas (i j : ℕ) : stdGMat n p (B_shell i j) ≤ ENNReal.ofReal (peelingTerm n i j) := by
    have hs_nn : 0 ≤ s_idx i := div_nonneg
      (by dsimp only [μ]; linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := i + 1)]) hα_pos.le
    have hr_nn : 0 ≤ r_idx j := div_nonneg
      (by dsimp only [μ]; linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := j + 1)]) hβ_pos.le
    have hg1_eq : μ + α * s_idx i = (2 : ℝ) ^ (i + 1) * μ := by
      dsimp only [s_idx]; rw [mul_div_cancel₀ _ hα_pos.ne']; ring
    have hg2_eq : μ + β * r_idx j = (2 : ℝ) ^ (j + 1) * μ := by
      dsimp only [r_idx]; rw [mul_div_cancel₀ _ hβ_pos.ne']; ring
    have hτ_cond : (3 / 2 : ℝ) * ((1 / 4 : ℝ) + s_idx i * qScale n covMat Q +
          2 * √2 * r_idx j * gScale n covMat Q Γ) ≤
        (2 : ℝ) ^ (i + 1) * μ + (2 : ℝ) ^ (j + 1) * μ := by
      have h1 := mul_le_mul_of_nonneg_left hα_ge hs_nn
      have h2 := mul_le_mul_of_nonneg_left hβ_ge hr_nn; dsimp only [μ] at hg1_eq hg2_eq ⊢; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ (B_shell i j))]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_shell_bad_le hn hm hmp hCov hQs hQi hQker hr_nn hs_nn hτ_cond)
  obtain ⟨hrow_sum, hout_sum⟩ := summable_peelingTerm (n := n) (by omega)
  have hbad_le : stdGMat n p S_goodᶜ ≤
      ENNReal.ofReal (reConst1 * Real.exp (-(n : ℝ) * reConst2)) := calc
    stdGMat n p S_goodᶜ ≤ ∑' i : ℕ, ∑' j : ℕ, stdGMat n p (B_shell i j) :=
        (measure_mono hcompl_sub).trans ((measure_iUnion_le _).trans
          (tsum_le_tsum fun _ ↦ measure_iUnion_le _))
    _ ≤ ∑' i : ℕ, ∑' j : ℕ, ENNReal.ofReal (peelingTerm n i j) :=
        tsum_le_tsum fun i ↦ tsum_le_tsum fun j ↦ hshell_meas i j
    _ = ∑' i : ℕ, ENNReal.ofReal (∑' j : ℕ, peelingTerm n i j) := tsum_congr fun i ↦
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by unfold peelingTerm; positivity)
          (hrow_sum i)).symm
    _ = ENNReal.ofReal (∑' i : ℕ, ∑' j : ℕ, peelingTerm n i j) := (ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ tsum_nonneg fun _ ↦ by unfold peelingTerm; positivity) hout_sum).symm
    _ ≤ ENNReal.ofReal (reConst1 * Real.exp (-(n : ℝ) * reConst2)) :=
        ENNReal.ofReal_le_ofReal (peeling_tsum_le_reConst hn)
  have hcompl_eq : stdGMat n p S_good = 1 - stdGMat n p S_goodᶜ := by
    have h := measure_compl hS_good_closed.measurableSet.compl (measure_ne_top (stdGMat n p) _)
    rwa [compl_compl, measure_univ] at h
  rw [hcompl_eq]; exact tsub_le_tsub_left hbad_le 1
private lemma le_of_forall_sub_div_succ_le {a b c : ℝ} (h : ∀ k : ℕ, a - b / ((k : ℝ) + 1) ≤ c) :
    a ≤ c := by
  by_contra hlt; have hd : 0 < a - c := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (a - c))
  linarith [h k, (div_lt_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mpr
    (by linarith [hd, (div_lt_iff₀ hd).mp hk] : b < (a - c) * ((k : ℝ) + 1))]
/-- **Restricted eigenvalue property for correlated Gaussian design (general `Q`).** -/
theorem probReal_restricted_eigenvalue_proj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {covMat Q : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) (hCov : covMat.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P)
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (hQker : (1 - Q) * kerProj Γ = 0)
    (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      (1 / 4 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ -
        3 * Real.sqrt (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ -
        6 * Real.sqrt 2 * projInvScalingFactor Γ Q *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
        ‖(X ω).toEuclideanLin v‖ / Real.sqrt (n : ℝ)} := by
  let S := CFC.sqrt covMat; let α₀ : ℝ := (3 / 2 : ℝ) * qScale n covMat Q
  let β₀ : ℝ := 3 * √2 * gScale n covMat Q Γ
  let lhs (v : Euc p) : ℝ := (1 / 4 : ℝ) * ‖S.toEuclideanLin v‖ - 3 * qScale n covMat Q * ‖v‖ -
    6 * √2 * gScale n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v)
  have hlhs_eq (v : Euc p) : lhs v = (1 / 4 : ℝ) * ‖S.toEuclideanLin v‖ - 2 * α₀ * ‖v‖ -
      2 * β₀ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) := by dsimp only [lhs, α₀, β₀]; ring
  let S_k (k : ℕ) : Set (RMat n p) := {G | ∀ v : Euc p,
    (1 / 4 : ℝ) * ‖S.toEuclideanLin v‖ - 2 * (α₀ + 1 / ((k : ℝ) + 1)) * ‖v‖ -
      2 * (β₀ + 1 / ((k : ℝ) + 1)) * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
      ‖G.toEuclideanLin (S.toEuclideanLin v)‖ / √(n : ℝ)}
  have hSk_closed (k : ℕ) : IsClosed (S_k k) := isClosed_forall_norm_div_ge _ _
  have hSk_anti : Antitone S_k := fun k₁ k₂ hk G hG v ↦ by
    have hinv := one_div_le_one_div_of_le (show (0 : ℝ) < (k₁ : ℝ) + 1 by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1)
    nlinarith [hG v, norm_nonneg v, EuclideanSpace.l1Norm_nonneg (Γ.toEuclideanLin v)]
  let S_lim : Set (RMat n p) :=
    {G | ∀ v, lhs v ≤ ‖G.toEuclideanLin (S.toEuclideanLin v)‖ / √(n : ℝ)}
  have hS_lim_eq : S_lim = ⋂ k : ℕ, S_k k := by
    ext G; simp only [S_lim, S_k, Set.mem_ofPred_eq, Set.mem_iInter, hlhs_eq]
    refine ⟨fun h k v ↦ ?_, fun h v ↦ le_of_forall_sub_div_succ_le
      (b := 2 * (‖v‖ + EuclideanSpace.l1Norm (Γ.toEuclideanLin v))) fun k ↦ ?_⟩
    · nlinarith [h v, norm_nonneg v, EuclideanSpace.l1Norm_nonneg (Γ.toEuclideanLin v),
        show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
    · linarith [h k v, show 2 * (‖v‖ + EuclideanSpace.l1Norm (Γ.toEuclideanLin v)) /
          ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) * ‖v‖ +
          2 * (1 / ((k : ℝ) + 1)) * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) by ring]
  let lb : ℝ≥0∞ := 1 - ENNReal.ofReal (reConst1 * Real.exp (-(n : ℝ) * reConst2))
  have hSk_lb (k : ℕ) : lb ≤ stdGMat n p (S_k k) := by
    have hα_nn : 0 ≤ α₀ := by dsimp only [α₀]; positivity
    have hβ_nn : 0 ≤ β₀ := by
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := by
        rcases Nat.eq_zero_or_pos p with rfl | hp; · omega
        exact Real.log_nonneg (by exact_mod_cast hp)
      have hgm_nn := gammaMax_nonneg_of_posSemidef hCov
      have hρ_nn := projInvScalingFactor_nonneg Γ Q; dsimp only [β₀]; positivity
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact measure_perturbed_re_good_ge hn hm hmp hCov hQs hQi hQker
      (add_pos_of_nonneg_of_pos hα_nn hk_pos) (add_pos_of_nonneg_of_pos hβ_nn hk_pos)
      (le_add_of_nonneg_right hk_pos.le) (le_add_of_nonneg_right hk_pos.le)
  have htend := MeasureTheory.tendsto_measure_iInter_atTop
    (fun k ↦ (hSk_closed k).measurableSet.nullMeasurableSet) hSk_anti
    ⟨0, measure_ne_top (stdGMat n p) _⟩
  have hlim_lb : lb ≤ stdGMat n p S_lim :=
    hS_lim_eq ▸ ge_of_tendsto htend (Filter.Eventually.of_forall hSk_lb)
  let T_good : Set (RMat n p) := {M | ∀ v, lhs v ≤ ‖M.toEuclideanLin v‖ / √(n : ℝ)}
  have hT_closed : IsClosed T_good := isClosed_forall_norm_div_ge _ id
  have hmap_S : (stdGMat n p).map (fun G : RMat n p ↦ G * S) =
      TauCeti.Probability.matrixNormalMeasure 0 1 covMat := by
    have h0 : (0 : RMat p p) ≤ covMat := Matrix.nonneg_iff_posSemidef.mpr hCov
    have hS_sym : Sᵀ = S :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covMat)).isHermitian.eq
    dsimp only [stdGMat]; rw [show (fun G : RMat n p ↦ G * S) =
        fun G ↦ (1 : RMat n n) * G * S + 0 by funext G; simp,
      TauCeti.Probability.stdGaussianMatrix_def,
      TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0
        Matrix.PosSemidef.one Matrix.PosSemidef.one 1 S 0]
    simp [hS_sym, S, CFC.sqrt_mul_sqrt_self covMat h0]
  have hpre_eq : (fun G : RMat n p ↦ G * S) ⁻¹' T_good = S_lim := by
    ext G; exact forall_congr' fun v ↦ by
      rw [show (G * S).toEuclideanLin v = G.toEuclideanLin (S.toEuclideanLin v) by
        ext i; simp [Matrix.toLpLin_apply]]
  have hP_meas : P (X ⁻¹' T_good) = stdGMat n p S_lim := by
    have hmG : Measurable fun G : RMat n p ↦ G * S := by fun_prop
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hT_closed.measurableSet, hX.map_eq,
      ← hmap_S, Measure.map_apply hmG hT_closed.measurableSet, hpre_eq]
  have hP_lb : lb ≤ P (X ⁻¹' T_good) := hP_meas ▸ hlim_lb
  rcases le_or_gt (reConst1 * Real.exp (-(n : ℝ) * reConst2)) 1 with hle1 | hgt1
  · have hreal := ENNReal.toReal_mono (by rw [hP_meas]; exact measure_ne_top _ _) hP_lb
    have hlb : lb.toReal = 1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) := by
      dsimp only [lb]; rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hle1)
        ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_ofReal (mul_nonneg reConst1_pos.le (Real.exp_pos _).le)]
    rw [hlb] at hreal; exact hreal.trans_eq (congrArg P.real (by
      ext ω; exact forall_congr' fun v ↦ by dsimp only [lhs, S, qScale, gScale]; ring_nf))
  · exact (show 1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ 0 by linarith).trans
      MeasureTheory.measureReal_nonneg
/-- **Restricted eigenvalue property for random Gaussian design.** -/
theorem probReal_restricted_eigenvalue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) (hCov : covMat.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P)
    (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      (1 / 4 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ -
        3 * Real.sqrt (gammaMax covMat * (kerDim Γ : ℝ) / (n : ℝ)) * ‖v‖ -
        6 * Real.sqrt 2 * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
        ‖(X ω).toEuclideanLin v‖ / Real.sqrt (n : ℝ)} := by
  simpa only [rank_kerProj_eq_kerDim, projInvScalingFactor_kerProj] using
    probReal_restricted_eigenvalue_proj Γ hCov hX (isSymm_kerProj Γ) (kerProj_mul_self Γ)
      (one_sub_kerProj_mul_kerProj Γ) hm hmp hn
/-- **`IsGaussianDesignModel` specialization of `probReal_restricted_eigenvalue`.** -/
theorem IsGaussianDesignModel.probReal_restricted_eigenvalue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {βStar : EuclideanSpace ℝ (Fin p)}
    {covMat : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      (1 / 4 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ -
        3 * Real.sqrt (gammaMax covMat * (kerDim Γ : ℝ) / (n : ℝ)) * ‖v‖ -
        6 * Real.sqrt 2 * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
        ‖(X ω).toEuclideanLin v‖ / Real.sqrt (n : ℝ)} :=
  Papers.arxiv_2211_00292.probReal_restricted_eigenvalue Γ hModel.posSemidef_cov
    hModel.hasLaw_design hm hmp hn
/-! ### 4. Quadratic & Augmented-Design Restricted Eigenvalue Corollary -/

private lemma sq_ge_of_ge_max_sub {a b c δ : ℝ} (ha : 0 ≤ a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : max (a - b) 0 ≤ c) : (1 - δ) ^ 2 * a ^ 2 - b ^ 2 / δ ^ 2 ≤ c ^ 2 := by
  have hc0 : 0 ≤ c := le_trans (le_max_right _ _) hc
  have hcab : a - b ≤ c := le_trans (le_max_left _ _) hc
  rcases le_or_gt (a * δ) b with hbig | hsmall
  · have ha_le : a ^ 2 ≤ b ^ 2 / δ ^ 2 := (le_div_iff₀ (pow_pos hδ0 2)).mpr
      (by simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg ha hδ0.le) hbig 2)
    linarith [sq_nonneg c, mul_le_of_le_one_left (sq_nonneg a) (show (1 - δ) ^ 2 ≤ 1 by nlinarith)]
  · have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) ha) (show (1 - δ) * a ≤ c by linarith) 2
    rw [mul_pow] at hsq; linarith [div_nonneg (sq_nonneg b) (sq_nonneg δ)]
private lemma deterministic_augDesign_re_of_linear {n m p : ℕ} (hn : 1 ≤ n)
    {covMat Q : RMat p p} {Γ : RMat m p} {M : RMat n p} (hCov : covMat.PosSemidef)
    {lam2 : ℝ} (hlam2 : 0 ≤ lam2) {v : Euc p}
    (hlin : (1 / 4 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ - 3 * qScale n covMat Q * ‖v‖ -
      6 * √2 * gScale n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ≤
        ‖M.toEuclideanLin v‖ / √(n : ℝ)) :
    ((1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 - qQuad n covMat Q * ‖v‖ ^ 2 -
      gQuad n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖M.toEuclideanLin v‖ ^ 2 / (n : ℝ)) ∧
    (⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
      qQuad n covMat Q * ‖v‖ ^ 2 -
      gQuad n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖(augDesign M Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := (1 / 4 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖
  let u₁ : ℝ := 3 * qScale n covMat Q * ‖v‖
  let u₂ : ℝ := 6 * √2 * gScale n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v)
  let c : ℝ := ‖M.toEuclideanLin v‖ / √(n : ℝ)
  have hsq := sq_ge_of_ge_max_sub (a := a) (b := u₁ + u₂) (c := c) (δ := 1 / 2)
    (by dsimp only [a]; positivity) (by norm_num) (by norm_num)
    (max_le (by change a - (u₁ + u₂) ≤ c; dsimp only [a, u₁, u₂, c]; linarith)
      (by dsimp only [c]; positivity))
  have hc_sq : c ^ 2 = ‖M.toEuclideanLin v‖ ^ 2 / (n : ℝ) := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt hn_pos.le]
  have ha_sq : (1 - (1 / 2 : ℝ)) ^ 2 * a ^ 2 =
      (1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 := by dsimp only [a]; ring
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hCov
  have hu1_sq : 8 * u₁ ^ 2 = qQuad n covMat Q * ‖v‖ ^ 2 := by
    dsimp only [u₁, qScale, qQuad]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hu2_sq :
      8 * u₂ ^ 2 ≤ gQuad n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 := by
    dsimp only [u₂, gScale, gQuad]; rcases le_or_gt 0 (Real.log (p : ℝ)) with hlog_nn | hlog_neg
    · exact le_of_eq (by rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt (by positivity)]; ring)
    · have hp0 : p = 0 := by
        by_contra hp_ne
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast Nat.pos_of_ne_zero hp_ne)]
      subst hp0; simp [Subsingleton.elim v 0]
  have hb_ub : (u₁ + u₂) ^ 2 / (1 / 2 : ℝ) ^ 2 ≤ 8 * u₁ ^ 2 + 8 * u₂ ^ 2 := by
    linarith [sq_nonneg (u₁ - u₂), show 8 * u₁ ^ 2 + 8 * u₂ ^ 2 -
      (u₁ + u₂) ^ 2 / (1 / 2 : ℝ) ^ 2 = 4 * (u₁ - u₂) ^ 2 by ring]
  have hpart1 : (1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 -
      qQuad n covMat Q * ‖v‖ ^ 2 -
      gQuad n covMat Q Γ * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖M.toEuclideanLin v‖ ^ 2 / (n : ℝ) := by rw [hc_sq, ha_sq] at hsq; linarith
  refine ⟨hpart1, ?_⟩
  have haug : ‖(augDesign M Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ) =
      ‖M.toEuclideanLin v‖ ^ 2 / (n : ℝ) + lam2 * ‖Γ.toEuclideanLin v‖ ^ 2 := by
    rw [norm_sq_augDesign_toEuclideanLin M Γ hlam2 v]; field_simp [hn_pos.ne']
  have hmul : (Γᵀ * Γ).toEuclideanLin v = Γᵀ.toEuclideanLin (Γ.toEuclideanLin v) := by
    ext k; simp [Matrix.toLpLin_apply]
  have hquad : ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ =
      (1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 +
        lam2 * ‖Γ.toEuclideanLin v‖ ^ 2 := by
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
      ← norm_cfcSqrt_toEuclideanLin_sq hCov v, hmul, ← inner_toEuclideanLin_left,
      real_inner_self_eq_norm_sq]
  rw [haug, hquad]; linarith
private lemma isProbabilityMeasure_of_hasLaw_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} {X : Ω → RMat n p} {covMat : RMat p p}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P) :
    IsProbabilityMeasure P := ⟨by
  have h := Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ
  rw [Set.preimage_univ, hX.map_eq, measure_univ] at h; exact h.symm⟩
/-- **Quadratic unaugmented restricted eigenvalue bound (general symmetric idempotent `Q`).** -/
theorem probReal_restricted_eigenvalue_sq_proj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {covMat Q : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) (hCov : covMat.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P)
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (hQker : (1 - Q) * kerProj Γ = 0)
    (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      (1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 -
        72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖(X ω).toEuclideanLin v‖ ^ 2 / (n : ℝ)} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_matrixNormal hX
  exact (probReal_restricted_eigenvalue_proj Γ hCov hX hQs hQi hQker hm hmp hn).trans
    (measureReal_mono (fun _ hω v ↦ (deterministic_augDesign_re_of_linear (by omega) hCov le_rfl
      (by dsimp only [qScale, gScale]; rw [← mul_assoc (6 * √2)]; exact hω v)).1)
      (measure_ne_top P _))
/-- **Augmented-design restricted eigenvalue corollary (general `Q`).** -/
theorem probReal_augDesign_restricted_eigenvalue_proj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {covMat Q : Matrix (Fin p) (Fin p) ℝ} (Γ : Matrix (Fin m) (Fin p) ℝ) (hCov : covMat.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P)
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (hQker : (1 - Q) * kerProj Γ = 0)
    {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
        72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
            ‖(augDesign (X ω) Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_matrixNormal hX
  exact (probReal_restricted_eigenvalue_proj Γ hCov hX hQs hQi hQker hm hmp hn).trans
    (measureReal_mono (fun _ hω v ↦ (deterministic_augDesign_re_of_linear (by omega) hCov hlam2
      (by dsimp only [qScale, gScale]; rw [← mul_assoc (6 * √2)]; exact hω v)).2)
      (measure_ne_top P _))
/-- **Augmented-design restricted eigenvalue corollary.** -/
theorem probReal_augDesign_restricted_eigenvalue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) (hCov : covMat.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P)
    {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
        72 * (gammaMax covMat * (kerDim Γ : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * invScalingFactor Γ ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
            ‖(augDesign (X ω) Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)} := by
  simpa only [rank_kerProj_eq_kerDim, projInvScalingFactor_kerProj] using
    probReal_augDesign_restricted_eigenvalue_proj Γ hCov hX (isSymm_kerProj Γ)
      (kerProj_mul_self Γ) (one_sub_kerProj_mul_kerProj Γ) hlam2 hm hmp hn
/-- **`IsGaussianDesignModel` specialization of `probReal_augDesign_restricted_eigenvalue`.** -/
theorem IsGaussianDesignModel.probReal_augDesign_restricted_eigenvalue {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {βStar : EuclideanSpace ℝ (Fin p)}
    {covMat : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n) :
    1 - reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
        72 * (gammaMax covMat * (kerDim Γ : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * invScalingFactor Γ ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
            ‖(augDesign (X ω) Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)} :=
  Papers.arxiv_2211_00292.probReal_augDesign_restricted_eigenvalue Γ hModel.posSemidef_cov
    hModel.hasLaw_design hlam2 hm hmp hn

end Papers.arxiv_2211_00292
end
