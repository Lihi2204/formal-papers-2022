module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Fasano, Giovanni Rebaudo, Niccolò
   Anceschi, "Bayesian Inference for the Multinomial Probit Model under Gaussian Prior
   Distribution", arXiv:2206.00720 (v1), https://arxiv.org/abs/2206.00720. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Papers.arxiv_2206_00720.SunPosterior
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Section 3 (Part 1): Dual Hierarchical Model & PFM-B Variational Approximation

This module formalizes Section 3 (`main.tex:318–357, 390–391`) of Fasano, Rebaudo, and Anceschi
(`arXiv:2206.00720v1`):
1. Dual hierarchical model (`\label{eq6}`, Equations `(6a)`–`(6c)`), open vs. closed positive
   orthant equivalence (`isOpen_posOrthant`, `measurableSet_posOrthant`,
   `posOrthant_ae_eq_nonnegOrthant`), Equation `(6c)` likelihood equivalence
   (`dualLatentCondMeasure_posOrthant_eq_mnpLikelihood`,
   `dualLatentCondMeasure_indicator_eq_mnpLikelihood`), per-unit independence
   (`dualLatentCondPDFReal_eq_prod`), and exact marginal posterior equivalence to Theorem 1's SUN
   posterior (`integral_dualJointPosteriorPDFReal_eq_sunPDFReal`,
   `dualJointPosteriorMeasure_snd_eq_sunMeasure`) as well as marginalization over
   $\boldsymbol{\beta}$ to $\mathrm{TN}_{n(L-1)}(\boldsymbol{0}, \boldsymbol{\Lambda} + \nu^2
   \bar{\mathbf{X}} \bar{\mathbf{X}}^\intercal; [0, \infty)^{n(L-1)})$
   (`integral_dualJointPosteriorPDFReal_beta_eq_marginal`, `dualJointPosteriorMeasure_fst_eq`).
2. Positive definiteness of $\mathbf{V}$ (`condBetaCov_posDef`), Woodbury inversion identity
   (`woodbury_mnpMarginalCov_inv`), completion of the square
   (`dual_quadratic_form_completion_of_square`), determinant identity
   (`dual_det_prior_mul_stackedCovMatrix`), Gaussian joint posterior factorization
   (`dual_gaussian_density_factorization`,
   `dualJointPosteriorPDFReal_eq_optimalCondBeta_mul_marginal`), and the genuine dual joint
   posterior measure (`dualJointPosteriorMeasure`, `dualJointPosteriorMeasure_eq_compProd`,
   `isProbabilityMeasure_dualJointPosteriorMeasure`).
3. PFM-B variational family (`IsPFMBDensity`), conditional Gaussian Markov kernel
   (`optimalCondBetaKernel`), measure-theoretic and density-level KL divergence chain rules
   (`pfmb_klDiv_chain_rule`, `pfmb_klDiv_chain_rule_dualJointPosterior`, `kl_chain_rule_pfmb`),
   Gibbs' inequality (`densityKLReal_nonneg`), and global KL optimality and uniqueness of
   $q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$ (`pfmb_optimalCondBeta_klDiv_le`,
   `pfmb_optimalCondBeta_klDiv_le_dualJointPosterior`, `pfmb_optimalCondBeta_klDiv_eq_iff`,
   `pfmb_optimalCondBeta_klDiv_eq_iff_dualJointPosterior`, `pfmb_densityKL_optimalCondBeta_le`).
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability InformationTheory
open scoped Matrix ENNReal RealInnerProductSpace

variable {n m p : ℕ}

/-! ### 1. Dual Hierarchical Model (Equations `(6a)`–`(6c)`) & Marginalization -/
/-- The open positive orthant (`main.tex:321, 327`). -/
def posOrthant (κ : Type*) : Set (EuclideanSpace ℝ κ) := {z | ∀ k, 0 < z k}
theorem posOrthant_def (κ : Type*) : posOrthant κ = {z | ∀ k, 0 < z k} := by rfl
@[simp] theorem mem_posOrthant_iff {κ : Type*} (z : EuclideanSpace ℝ κ) :
    z ∈ posOrthant κ ↔ ∀ k, 0 < z k := by rfl
theorem posOrthant_subset_nonnegOrthant (κ : Type*) : posOrthant κ ⊆ nonnegOrthant κ := by
  intro z hz; rw [mem_nonnegOrthant_iff]; exact fun k ↦ le_of_lt (hz k)
theorem isOpen_posOrthant {κ : Type*} [Finite κ] : IsOpen (posOrthant κ) := by
  cases nonempty_fintype κ
  rw [posOrthant_def]
  simpa only [Set.ofPred_forall] using
    isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k)
theorem measurableSet_posOrthant {κ : Type*} [Finite κ] : MeasurableSet (posOrthant κ) :=
  isOpen_posOrthant.measurableSet
/-- The open and closed positive orthants agree Lebesgue-almost everywhere (`main.tex:321, 327`). -/
theorem posOrthant_ae_eq_nonnegOrthant {κ : Type*} [Fintype κ] :
    (posOrthant κ : Set (EuclideanSpace ℝ κ)) =ᵐ[volume] nonnegOrthant κ := by
  have hpos : posOrthant κ = Neg.neg ⁻¹' orthantIio (0 : EuclideanSpace ℝ κ) := by
    ext z
    simp only [mem_posOrthant_iff, Set.mem_preimage, mem_orthantIio_iff, PiLp.neg_apply,
      PiLp.zero_apply, neg_lt_zero]
  have hnonneg : nonnegOrthant κ = Neg.neg ⁻¹' orthantIic (0 : EuclideanSpace ℝ κ) := by
    ext z
    simp only [mem_nonnegOrthant_iff, Set.mem_preimage, mem_orthantIic_iff, PiLp.neg_apply,
      PiLp.zero_apply, neg_nonpos]
  rw [hpos, hnonneg]
  exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.preimage_ae_eq
    (orthantIio_ae_eq_orthantIic 0)
theorem isClosed_nonnegOrthant {κ : Type*} : IsClosed (nonnegOrthant κ) := by
  rw [nonnegOrthant_def]
  simpa only [Set.ofPred_forall] using
    isClosed_iInter fun k ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ k)
theorem measurableSet_nonnegOrthant {κ : Type*} [Finite κ] : MeasurableSet (nonnegOrthant κ) := by
  cases nonempty_fintype κ
  exact isClosed_nonnegOrthant.measurableSet
theorem isClosed_orthantIic {κ : Type*} (u : EuclideanSpace ℝ κ) : IsClosed (orthantIic u) := by
  rw [orthantIic_def]
  simpa only [Set.ofPred_forall] using
    isClosed_iInter fun k ↦ isClosed_le (PiLp.continuous_apply 2 _ k) continuous_const

section DualCond
variable (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
  (β : EuclideanSpace ℝ (Fin m × Fin p))
/-- Joint conditional latent density (`main.tex:321, 326`). -/
noncomputable def dualLatentCondPDFReal (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  multivariateGaussianPDFReal (mnpJointMean X y β) (stackedCovMatrix S y) z
theorem dualLatentCondPDFReal_def : dualLatentCondPDFReal S X y β =
      multivariateGaussianPDFReal (mnpJointMean X y β) (stackedCovMatrix S y) := by rfl
@[simp] theorem dualLatentCondPDFReal_apply (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualLatentCondPDFReal S X y β z =
      multivariateGaussianPDFReal (mnpJointMean X y β) (stackedCovMatrix S y) z := by rfl
theorem dualLatentCondPDFReal_nonneg (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    0 ≤ dualLatentCondPDFReal S X y β z :=
  multivariateGaussianPDFReal_nonneg (mnpJointMean X y β) (stackedCovMatrix S y) z
/-- Joint conditional latent Gaussian measure (`main.tex:321, 326`). -/
noncomputable def dualLatentCondMeasure : Measure (EuclideanSpace ℝ (Fin m × Fin n)) :=
  multivariateGaussian (mnpJointMean X y β) (stackedCovMatrix S y)
theorem dualLatentCondMeasure_def : dualLatentCondMeasure S X y β =
      multivariateGaussian (mnpJointMean X y β) (stackedCovMatrix S y) := by rfl
/-- Per-unit conditional latent density (`main.tex:326`). -/
noncomputable def dualUnitLatentCondPDFReal (i : Fin n) (z_i : EuclideanSpace ℝ (Fin m)) : ℝ :=
  multivariateGaussianPDFReal
    (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp)) (obsBlockCov S (y i)) z_i
theorem dualUnitLatentCondPDFReal_def (i : Fin n) : dualUnitLatentCondPDFReal S X y β i =
      multivariateGaussianPDFReal
        (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp)) (obsBlockCov S (y i)) := by rfl
@[simp] theorem dualUnitLatentCondPDFReal_apply (i : Fin n) (z_i : EuclideanSpace ℝ (Fin m)) :
    dualUnitLatentCondPDFReal S X y β i z_i = multivariateGaussianPDFReal
        (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp)) (obsBlockCov S (y i)) z_i := by rfl
theorem dualUnitLatentCondPDFReal_nonneg (i : Fin n) (z_i : EuclideanSpace ℝ (Fin m)) :
    0 ≤ dualUnitLatentCondPDFReal S X y β i z_i :=
  multivariateGaussianPDFReal_nonneg _ (obsBlockCov S (y i)) z_i
/-- Per-unit conditional latent Gaussian measure (`main.tex:326`). -/
noncomputable def dualUnitLatentCondMeasure (i : Fin n) : Measure (EuclideanSpace ℝ (Fin m)) :=
  multivariateGaussian
    (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp)) (obsBlockCov S (y i))
theorem dualUnitLatentCondMeasure_def (i : Fin n) : dualUnitLatentCondMeasure S X y β i =
      multivariateGaussian
        (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp)) (obsBlockCov S (y i)) := by rfl

end DualCond
theorem dualLatentCondPDFReal_pos {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    0 < dualLatentCondPDFReal S X y β z :=
  multivariateGaussianPDFReal_pos (stackedCovMatrix_posDef hS y).det_pos (mnpJointMean X y β) z
theorem dualUnitLatentCondPDFReal_pos {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (i : Fin n) (z_i : EuclideanSpace ℝ (Fin m)) :
    0 < dualUnitLatentCondPDFReal S X y β i z_i :=
  multivariateGaussianPDFReal_pos (obsBlockCov_posDef hS (y i)).det_pos _ z_i
/-- Stacked componentwise indicator observation (`main.tex:327–331`). -/
noncomputable def dualIndicatorObs (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    Fin m × Fin n → ℝ := fun ri ↦ if 0 < z ri then 1 else 0
theorem dualIndicatorObs_def (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualIndicatorObs z = fun ri ↦ if 0 < z ri then 1 else 0 := by rfl
@[simp] theorem dualIndicatorObs_apply (z : EuclideanSpace ℝ (Fin m × Fin n)) (ri : Fin m × Fin n) :
    dualIndicatorObs z ri = if 0 < z ri then 1 else 0 := by rfl
/-- Observing $\bar{\mathbf{y}} = (1, \ldots, 1)^\intercal$ in Equation `(6c)`
(`main.tex:327–332`). -/
theorem dualIndicatorObs_eq_one_iff (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualIndicatorObs z = (fun _ ↦ (1 : ℝ)) ↔ z ∈ posOrthant (Fin m × Fin n) := by
  constructor
  · intro h ri
    have hri := congrFun h ri; simp only [dualIndicatorObs_apply] at hri
    by_contra hle; simp only [hle, ↓reduceIte] at hri; norm_num at hri
  · intro hz; ext ri; simp [hz ri]
/-- Per-unit componentwise indicator observation (`main.tex:327–331`). -/
noncomputable def dualUnitIndicatorObs (z_i : EuclideanSpace ℝ (Fin m)) : Fin m → ℝ :=
  fun r ↦ if 0 < z_i r then 1 else 0
theorem dualUnitIndicatorObs_def (z_i : EuclideanSpace ℝ (Fin m)) :
    dualUnitIndicatorObs z_i = fun r ↦ if 0 < z_i r then 1 else 0 := by rfl
@[simp] theorem dualUnitIndicatorObs_apply (z_i : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    dualUnitIndicatorObs z_i r = if 0 < z_i r then 1 else 0 := by rfl
theorem dualUnitIndicatorObs_eq_one_iff (z_i : EuclideanSpace ℝ (Fin m)) :
    dualUnitIndicatorObs z_i = (fun _ ↦ (1 : ℝ)) ↔ z_i ∈ posOrthant (Fin m) := by
  constructor
  · intro h r
    have hr := congrFun h r; simp only [dualUnitIndicatorObs_apply] at hr
    by_contra hle; simp only [hle, ↓reduceIte] at hr; norm_num at hr
  · intro hz; ext r; simp [hz r]
/-- Unnormalized joint density of $(\boldsymbol{\beta}, \bar{\mathbf{z}})$ given
$(\bar{\mathbf{y}}, \bar{\mathbf{X}})$ (`main.tex:321–332`). -/
noncomputable def dualJointUnnormPDFReal (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  (nonnegOrthant (Fin m × Fin n)).indicator
    (fun z' ↦ mnpPriorPDFReal m p ν β * dualLatentCondPDFReal S X y β z') z
theorem dualJointUnnormPDFReal_def (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : dualJointUnnormPDFReal ν S X y β =
      (nonnegOrthant (Fin m × Fin n)).indicator
        (fun z' ↦ mnpPriorPDFReal m p ν β * dualLatentCondPDFReal S X y β z') := by rfl
@[simp] theorem dualJointUnnormPDFReal_apply (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualJointUnnormPDFReal ν S X y β z = (nonnegOrthant (Fin m × Fin n)).indicator
        (fun z' ↦ mnpPriorPDFReal m p ν β * dualLatentCondPDFReal S X y β z') z := by rfl
theorem dualJointUnnormPDFReal_nonneg (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    0 ≤ dualJointUnnormPDFReal ν S X y β z := by
  rw [dualJointUnnormPDFReal_apply]
  refine Set.indicator_nonneg (fun z' _ ↦ ?_) z
  rw [mnpPriorPDFReal_apply]
  exact mul_nonneg (multivariateGaussianPDFReal_nonneg 0 (mnpPriorCov m p ν) β)
    (dualLatentCondPDFReal_nonneg S X y β z')
private theorem sub_mem_nonnegOrthant_iff_mem_orthantIic {ι : Type*}
    (μ u : EuclideanSpace ℝ ι) : μ - u ∈ nonnegOrthant ι ↔ u ∈ orthantIic μ := by
  simp only [mem_nonnegOrthant_iff, mem_orthantIic_iff, PiLp.sub_apply, sub_nonneg]
private theorem multivariateGaussianPDFReal_sub_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ W (μ - u) = multivariateGaussianPDFReal 0 W u := by
  have hsub : (μ - u) - μ = -(u - 0) := by abel
  simp only [multivariateGaussianPDFReal_def, hsub, map_neg, inner_neg_left, inner_neg_right,
    neg_neg]
/-- Integrating $\phi_h(\mathbf{z} - \boldsymbol{\mu}; \mathbf{W})$ (`main.tex:321, 332`). -/
theorem integral_nonnegOrthant_multivariateGaussianPDFReal_eq_mvNormalZeroCDF
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) :
    ∫ z in nonnegOrthant ι, multivariateGaussianPDFReal μ W z = mvNormalZeroCDF W μ := by
  rw [mvNormalZeroCDF_def, ← integral_indicator measurableSet_nonnegOrthant,
    ← integral_indicator (measurableSet_orthantIic μ), ← integral_sub_left_eq_self
      (fun z ↦ (nonnegOrthant ι).indicator (multivariateGaussianPDFReal μ W) z) volume μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ orthantIic μ
  · have hμu := (sub_mem_nonnegOrthant_iff_mem_orthantIic μ u).mpr hu
    rw [Set.indicator_of_mem hμu, Set.indicator_of_mem hu, multivariateGaussianPDFReal_sub_self]
  · have hμu := mt (sub_mem_nonnegOrthant_iff_mem_orthantIic μ u).mp hu
    rw [Set.indicator_of_notMem hμu, Set.indicator_of_notMem hu]
/-- Marginalizing $p(\bar{\mathbf{z}} \mid \boldsymbol{\beta}, \bar{\mathbf{X}})$ over
$[0, \infty)^{n(L-1)}$ (`main.tex:321, 332`). -/
theorem integral_nonnegOrthant_dualLatentCondPDFReal (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    ∫ z in nonnegOrthant (Fin m × Fin n), dualLatentCondPDFReal S X y β z =
      mvNormalZeroCDF (stackedCovMatrix S y) (mnpJointMean X y β) :=
  integral_nonnegOrthant_multivariateGaussianPDFReal_eq_mvNormalZeroCDF
    (mnpJointMean X y β) (stackedCovMatrix S y)
/-- Equation `(6c)` likelihood equivalence (`main.tex:321, 327`):
$\Pr[\bar{\mathbf{z}} > \boldsymbol{0} \mid \boldsymbol{\beta}, \bar{\mathbf{X}}] =
p(\mathbf{y} \mid \boldsymbol{\beta}, \mathbf{X})$. -/
theorem dualLatentCondMeasure_posOrthant_eq_mnpLikelihood
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    (dualLatentCondMeasure S X y β).real (posOrthant (Fin m × Fin n)) =
      mnpLikelihood S X y β := by
  rw [dualLatentCondMeasure_def,
    multivariateGaussian_eq_withDensity (stackedCovMatrix_posDef hS y) (mnpJointMean X y β),
    Measure.real_def, withDensity_apply _ measurableSet_posOrthant,
    multivariateGaussianPDF_def, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦
        multivariateGaussianPDFReal_nonneg (mnpJointMean X y β) (stackedCovMatrix S y) z)
      (measurable_multivariateGaussianPDFReal
        (mnpJointMean X y β) (stackedCovMatrix S y)).aestronglyMeasurable,
    setIntegral_congr_set posOrthant_ae_eq_nonnegOrthant,
    ← dualLatentCondPDFReal_def, integral_nonnegOrthant_dualLatentCondPDFReal,
    mnpLikelihood_eq_mvNormalZeroCDF hS X y β]
/-- Observing $\bar{\mathbf{y}} = (1, \ldots, 1)^\intercal$ under Equation `(6c)` has probability
equal to the MNP likelihood (`main.tex:321, 327–331`). -/
theorem dualLatentCondMeasure_indicator_eq_mnpLikelihood
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    (dualLatentCondMeasure S X y β).real {z | dualIndicatorObs z = fun _ ↦ 1} =
      mnpLikelihood S X y β := by
  have hset : {z : EuclideanSpace ℝ (Fin m × Fin n) | dualIndicatorObs z = fun _ ↦ 1} =
      posOrthant (Fin m × Fin n) := by
    ext z; exact dualIndicatorObs_eq_one_iff z
  rw [hset]
  exact dualLatentCondMeasure_posOrthant_eq_mnpLikelihood hS X y β
/-- Marginalizing $\bar{\mathbf{z}}$ out of `dualJointUnnormPDFReal` (`main.tex:321–332`). -/
theorem integral_dualJointUnnormPDFReal (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : ∫ z, dualJointUnnormPDFReal ν S X y β z =
      mnpPriorPDFReal m p ν β * mvNormalZeroCDF (stackedCovMatrix S y) (mnpJointMean X y β) := by
  simp only [dualJointUnnormPDFReal_apply]
  rw [integral_indicator measurableSet_nonnegOrthant, integral_const_mul,
    integral_nonnegOrthant_dualLatentCondPDFReal]

/-! ### 2. Positive Definiteness of $\mathbf{V}$, Woodbury Identity & Completion of the Square -/
/-- Inverse of the isotropic prior covariance matrix (`main.tex:339`). -/
theorem mnpPriorCov_inv {ν : ℝ} (hν : ν ≠ 0) :
    (mnpPriorCov m p ν)⁻¹ = (ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) := by
  rw [mnpPriorCov_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hν), one_smul]
/-- Positive definiteness of $\mathbf{V}^{-1}$ (`main.tex:339`). -/
theorem condBetaCov_inv_posDef {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (((ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) +
      (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ *
        stackedDesignMatrix X y)).PosDef := by
  have h1 : ((ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (inv_pos.mpr (sq_pos_of_ne_zero hν))
  exact h1.add_conjTranspose_mul_posSemidef_mul
    (stackedCovMatrix_posDef hS y).inv.posSemidef (stackedDesignMatrix X y)
/-- Positive definiteness of $\mathbf{V} = \mathrm{condBetaCov}\ \nu\ S\ X\ y$ (`main.tex:339`). -/
theorem condBetaCov_posDef {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (condBetaCov ν S X y).PosDef := by
  rw [condBetaCov_def]; exact (condBetaCov_inv_posDef hν hS X y).inv
/-- Exact inverse of $\mathbf{V} = \mathrm{condBetaCov}\ \nu\ S\ X\ y$ (`main.tex:339`). -/
theorem condBetaCov_inv {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) : (condBetaCov ν S X y)⁻¹ =
      (ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) +
        (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y := by
  rw [condBetaCov_def, Matrix.nonsing_inv_nonsing_inv]
  exact (isUnit_iff_isUnit_det _).mp (condBetaCov_inv_posDef hν hS X y).isUnit
private theorem mnpMarginalCov_eq_add_mul_priorCov_mul (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) : mnpMarginalCov ν S X y =
      stackedCovMatrix S y +
        stackedDesignMatrix X y * mnpPriorCov m p ν * (stackedDesignMatrix X y)ᵀ := by
  rw [mnpMarginalCov_def, mnpPriorCov_def, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, add_comm]
private theorem mnpMarginalCov_posDef_of_ne_zero {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (mnpMarginalCov ν S X y).PosDef := by
  rw [mnpMarginalCov_eq_add_mul_priorCov_mul]
  exact (stackedCovMatrix_posDef hS y).add_mul_posSemidef_mul_conjTranspose
    (mnpPriorCov_posDef hν).posSemidef (stackedDesignMatrix X y)
/-- **Woodbury Matrix Identity for the MNP Marginal Covariance** (`main.tex:391`). -/
theorem woodbury_mnpMarginalCov_inv {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (mnpMarginalCov ν S X y)⁻¹ = (stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y := by
  have hW := (stackedCovMatrix_posDef hS y).woodbury_inv_eq_sub'
    (mnpPriorCov_posDef hν) (stackedDesignMatrix X y)
  change (stackedCovMatrix S y +
      stackedDesignMatrix X y * mnpPriorCov m p ν * (stackedDesignMatrix X y)ᵀ)⁻¹ =
    (stackedCovMatrix S y)⁻¹ - (stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y *
        ((mnpPriorCov m p ν)⁻¹ + (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ *
            stackedDesignMatrix X y)⁻¹ *
        (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ at hW
  rw [← mnpMarginalCov_eq_add_mul_priorCov_mul, mnpPriorCov_inv hν, ← condBetaCov_def,
    ← woodburyHMatrix_def] at hW
  exact hW
/-- **Gaussian Determinant Identity** (`main.tex:342, 390`). -/
theorem dual_det_prior_mul_stackedCovMatrix {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (mnpPriorCov m p ν).det * (stackedCovMatrix S y).det =
      (condBetaCov ν S X y).det * (mnpMarginalCov ν S X y).det := by
  have hdet := Matrix.det_add_mul_mul_eq_mul_det
    (A₁ := stackedCovMatrix S y) (A₂ := stackedDesignMatrix X y)
    (A₃ := mnpPriorCov m p ν) (A₄ := (stackedDesignMatrix X y)ᵀ)
    (stackedCovMatrix_posDef hS y).isUnit (mnpPriorCov_posDef hν).isUnit
  rw [← mnpMarginalCov_eq_add_mul_priorCov_mul, mnpPriorCov_inv hν,
    ← condBetaCov_inv hν hS X y] at hdet
  have hV : (condBetaCov ν S X y).det * ((condBetaCov ν S X y)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (condBetaCov_posDef hν hS X y).isUnit), Matrix.det_one]
  calc (mnpPriorCov m p ν).det * (stackedCovMatrix S y).det
      = ((stackedCovMatrix S y).det * (mnpPriorCov m p ν).det) *
          ((condBetaCov ν S X y).det * ((condBetaCov ν S X y)⁻¹).det) := by rw [hV]; ring
    _ = (condBetaCov ν S X y).det * ((stackedCovMatrix S y).det * (mnpPriorCov m p ν).det *
            ((condBetaCov ν S X y)⁻¹).det) := by ring
    _ = (condBetaCov ν S X y).det * (mnpMarginalCov ν S X y).det := by rw [← hdet]
private theorem inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
private theorem dotProduct_mulVec_eq_dotProduct_transpose_mulVec
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
/-- Prior quadratic form (`main.tex:244, 339`). -/
theorem inner_mnpPriorCov_inv_eq_inv_sq_mul_norm_sq {ν : ℝ} (hν : ν ≠ 0)
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    ⟪β, (mnpPriorCov m p ν)⁻¹.toEuclideanLin β⟫ = (ν ^ 2)⁻¹ * ‖β‖ ^ 2 := by
  rw [mnpPriorCov_inv hν, Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
/-- **Completion-of-the-Square Quadratic Form Identity** (`main.tex:342, 390`). -/
theorem dual_quadratic_form_completion_of_square {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    ⟪β, (mnpPriorCov m p ν)⁻¹.toEuclideanLin β⟫ + ⟪z - mnpJointMean X y β,
          (stackedCovMatrix S y)⁻¹.toEuclideanLin (z - mnpJointMean X y β)⟫ =
      ⟪β - condBetaMean ν S X y z,
          (condBetaCov ν S X y)⁻¹.toEuclideanLin (β - condBetaMean ν S X y z)⟫ +
        ⟪z, (mnpMarginalCov ν S X y)⁻¹.toEuclideanLin z⟫ := by
  simp only [inner_toEuclideanLin_eq_dotProduct]
  have hmean : (z - mnpJointMean X y β).ofLp =
      z.ofLp - stackedDesignMatrix X y *ᵥ β.ofLp := by rw [mnpJointMean_def]; rfl
  have hcond : (β - condBetaMean ν S X y z).ofLp =
      β.ofLp - (condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ *
        (stackedCovMatrix S y)⁻¹) *ᵥ z.ofLp := by rw [condBetaMean_def]; rfl
  rw [hmean, hcond, woodbury_mnpMarginalCov_inv hν hS X y]
  let b := β.ofLp; let z₀ := z.ofLp; let U := stackedDesignMatrix X y
  let Pinv := (stackedCovMatrix S y)⁻¹; let Qinv := (mnpPriorCov m p ν)⁻¹
  let V := condBetaCov ν S X y
  have hPinvT : Pinvᵀ = Pinv := (stackedCovMatrix_posDef hS y).inv.isHermitian.eq
  have hVT : Vᵀ = V := (condBetaCov_posDef hν hS X y).isHermitian.eq
  have hVinvT : (V⁻¹)ᵀ = V⁻¹ := (condBetaCov_posDef hν hS X y).inv.isHermitian.eq
  have hVinv_eq : V⁻¹ = Qinv + Uᵀ * Pinv * U := by
    rw [condBetaCov_inv hν hS X y, ← mnpPriorCov_inv hν]
  have hVinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V
      ((isUnit_iff_isUnit_det V).mp (condBetaCov_posDef hν hS X y).isUnit)
  have hVm : V⁻¹ *ᵥ ((V * Uᵀ * Pinv) *ᵥ z₀) = (Uᵀ * Pinv) *ᵥ z₀ := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hVinvV, Matrix.one_mul]
  have h1 : (U *ᵥ b) ⬝ᵥ (Pinv *ᵥ z₀) = b ⬝ᵥ ((Uᵀ * Pinv) *ᵥ z₀) := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_dotProduct_transpose_mulVec U (Pinv *ᵥ z₀) b,
      mulVec_mulVec]
  have h2 : z₀ ⬝ᵥ (Pinv *ᵥ (U *ᵥ b)) = b ⬝ᵥ ((Uᵀ * Pinv) *ᵥ z₀) := by
    rw [dotProduct_mulVec_eq_dotProduct_transpose_mulVec Pinv z₀ (U *ᵥ b), hPinvT, h1]
  have h3 : (U *ᵥ b) ⬝ᵥ (Pinv *ᵥ (U *ᵥ b)) = b ⬝ᵥ ((Uᵀ * Pinv * U) *ᵥ b) := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_dotProduct_transpose_mulVec U (Pinv *ᵥ (U *ᵥ b)) b,
      mulVec_mulVec, mulVec_mulVec]
  have h4 : b ⬝ᵥ (Qinv *ᵥ b) + b ⬝ᵥ ((Uᵀ * Pinv * U) *ᵥ b) = b ⬝ᵥ (V⁻¹ *ᵥ b) := by
    rw [← dotProduct_add, ← add_mulVec, ← hVinv_eq]
  have h5 : ((V * Uᵀ * Pinv) *ᵥ z₀) ⬝ᵥ (V⁻¹ *ᵥ b) = b ⬝ᵥ ((Uᵀ * Pinv) *ᵥ z₀) := by
    rw [dotProduct_mulVec_eq_dotProduct_transpose_mulVec, hVinvT, hVm]
  have h6 : ((V * Uᵀ * Pinv) *ᵥ z₀) ⬝ᵥ ((Uᵀ * Pinv) *ᵥ z₀) =
      z₀ ⬝ᵥ ((woodburyHMatrix ν S X y) *ᵥ z₀) := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_dotProduct_transpose_mulVec]
    simp only [woodburyHMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPinvT, hVT, mulVec_mulVec, Matrix.mul_assoc]; rfl
  change b ⬝ᵥ (Qinv *ᵥ b) + (z₀ - U *ᵥ b) ⬝ᵥ (Pinv *ᵥ (z₀ - U *ᵥ b)) =
    (b - (V * Uᵀ * Pinv) *ᵥ z₀) ⬝ᵥ (V⁻¹ *ᵥ (b - (V * Uᵀ * Pinv) *ᵥ z₀)) +
      z₀ ⬝ᵥ ((Pinv - woodburyHMatrix ν S X y) *ᵥ z₀)
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, sub_mulVec]
  rw [hVm, h1, h2, h3, h5, h6]; linarith
/-- **Exact Gaussian Joint Density Factorization** (`\label{eq7}`, `main.tex:342, 390`). -/
theorem dual_gaussian_density_factorization {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    mnpPriorPDFReal m p ν β * dualLatentCondPDFReal S X y β z =
      multivariateGaussianPDFReal (condBetaMean ν S X y z) (condBetaCov ν S X y) β *
        multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z := by
  rw [mnpPriorPDFReal_apply, dualLatentCondPDFReal_apply]
  simp only [multivariateGaussianPDFReal_def, sub_zero]
  have hdet_rpow :
      (mnpPriorCov m p ν).det ^ (-(1 : ℝ) / 2) * (stackedCovMatrix S y).det ^ (-(1 : ℝ) / 2) =
        (condBetaCov ν S X y).det ^ (-(1 : ℝ) / 2) *
          (mnpMarginalCov ν S X y).det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (le_of_lt (mnpPriorCov_posDef hν).det_pos)
          (le_of_lt (stackedCovMatrix_posDef hS y).det_pos),
      dual_det_prior_mul_stackedCovMatrix hν hS X y,
      Real.mul_rpow (le_of_lt (condBetaCov_posDef hν hS X y).det_pos)
        (le_of_lt (mnpMarginalCov_posDef_of_ne_zero hν hS X y).det_pos)]
  have hexp : Real.exp (-⟪β, (mnpPriorCov m p ν)⁻¹.toEuclideanLin β⟫ / 2) *
          Real.exp (-⟪z - mnpJointMean X y β,
            (stackedCovMatrix S y)⁻¹.toEuclideanLin (z - mnpJointMean X y β)⟫ / 2) =
        Real.exp (-⟪β - condBetaMean ν S X y z,
            (condBetaCov ν S X y)⁻¹.toEuclideanLin (β - condBetaMean ν S X y z)⟫ / 2) *
          Real.exp (-⟪z, (mnpMarginalCov ν S X y)⁻¹.toEuclideanLin z⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hq := dual_quadratic_form_completion_of_square hν hS X y β z; linarith
  calc ((2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin p) : ℝ) / 2) *
          (mnpPriorCov m p ν).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪β, (mnpPriorCov m p ν)⁻¹.toEuclideanLin β⟫ / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2) *
          (stackedCovMatrix S y).det ^ (-(1 : ℝ) / 2) * Real.exp (-⟪z - mnpJointMean X y β,
            (stackedCovMatrix S y)⁻¹.toEuclideanLin (z - mnpJointMean X y β)⟫ / 2))
      = ((2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin p) : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2)) *
        ((mnpPriorCov m p ν).det ^ (-(1 : ℝ) / 2) * (stackedCovMatrix S y).det ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-⟪β, (mnpPriorCov m p ν)⁻¹.toEuclideanLin β⟫ / 2) *
          Real.exp (-⟪z - mnpJointMean X y β,
            (stackedCovMatrix S y)⁻¹.toEuclideanLin (z - mnpJointMean X y β)⟫ / 2)) := by ring
    _ = _ := by rw [hdet_rpow, hexp]; ring

section DualPosterior
variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
/-- Optimal conditional Gaussian density (`main.tex:342, 383`). -/
noncomputable def optimalCondBetaPDFReal (z : EuclideanSpace ℝ (Fin m × Fin n))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : ℝ :=
  multivariateGaussianPDFReal (condBetaMean ν S X y z) (condBetaCov ν S X y) β
theorem optimalCondBetaPDFReal_def (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    optimalCondBetaPDFReal ν S X y z =
      multivariateGaussianPDFReal (condBetaMean ν S X y z) (condBetaCov ν S X y) := by rfl
@[simp] theorem optimalCondBetaPDFReal_apply (z : EuclideanSpace ℝ (Fin m × Fin n))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : optimalCondBetaPDFReal ν S X y z β =
      multivariateGaussianPDFReal (condBetaMean ν S X y z) (condBetaCov ν S X y) β := by rfl
theorem optimalCondBetaPDFReal_nonneg (z : EuclideanSpace ℝ (Fin m × Fin n))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : 0 ≤ optimalCondBetaPDFReal ν S X y z β :=
  multivariateGaussianPDFReal_nonneg (condBetaMean ν S X y z) (condBetaCov ν S X y) β
/-- Optimal conditional Gaussian measure (`main.tex:342`). -/
noncomputable def optimalCondBetaMeasure (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    Measure (EuclideanSpace ℝ (Fin m × Fin p)) :=
  multivariateGaussian (condBetaMean ν S X y z) (condBetaCov ν S X y)
theorem optimalCondBetaMeasure_def (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    optimalCondBetaMeasure ν S X y z =
      multivariateGaussian (condBetaMean ν S X y z) (condBetaCov ν S X y) := by rfl
/-- Marginal posterior density (`main.tex:390`). -/
noncomputable def dualMarginalZPosteriorPDFReal (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  truncatedNormalPDFReal 0 (mnpMarginalCov ν S X y) (nonnegOrthant (Fin m × Fin n)) z
theorem dualMarginalZPosteriorPDFReal_def : dualMarginalZPosteriorPDFReal ν S X y =
      truncatedNormalPDFReal 0 (mnpMarginalCov ν S X y) (nonnegOrthant (Fin m × Fin n)) := by rfl
@[simp] theorem dualMarginalZPosteriorPDFReal_apply (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualMarginalZPosteriorPDFReal ν S X y z =
      truncatedNormalPDFReal 0 (mnpMarginalCov ν S X y) (nonnegOrthant (Fin m × Fin n)) z := by rfl
/-- Marginal posterior measure (`main.tex:390`). -/
noncomputable def dualMarginalZPosteriorMeasure : Measure (EuclideanSpace ℝ (Fin m × Fin n)) :=
  truncatedNormalMeasure 0 (mnpMarginalCov ν S X y) (nonnegOrthant (Fin m × Fin n))
theorem dualMarginalZPosteriorMeasure_def : dualMarginalZPosteriorMeasure ν S X y =
      truncatedNormalMeasure 0 (mnpMarginalCov ν S X y) (nonnegOrthant (Fin m × Fin n)) := by rfl
/-- Normalized joint posterior density (`main.tex:332–345, 390`). -/
noncomputable def dualJointPosteriorPDFReal (β : EuclideanSpace ℝ (Fin m × Fin p))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ := dualJointUnnormPDFReal ν S X y β z /
    ∫ z' in nonnegOrthant (Fin m × Fin n),
      multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z'
theorem dualJointPosteriorPDFReal_def (β : EuclideanSpace ℝ (Fin m × Fin p))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) : dualJointPosteriorPDFReal ν S X y β z =
      dualJointUnnormPDFReal ν S X y β z / ∫ z' in nonnegOrthant (Fin m × Fin n),
          multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z' := by rfl
/-- Joint dual posterior measure on $(\bar{\mathbf{z}}, \boldsymbol{\beta})$
(`main.tex:332–346`). -/
noncomputable def dualJointPosteriorMeasure :
    Measure (EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p)) :=
  volume.withDensity fun q ↦ ENNReal.ofReal (dualJointPosteriorPDFReal ν S X y q.2 q.1)
theorem dualJointPosteriorMeasure_def : dualJointPosteriorMeasure ν S X y =
    volume.withDensity fun q ↦ ENNReal.ofReal (dualJointPosteriorPDFReal ν S X y q.2 q.1) := by rfl

end DualPosterior
theorem optimalCondBetaPDFReal_pos {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    0 < optimalCondBetaPDFReal ν S X y z β :=
  multivariateGaussianPDFReal_pos (condBetaCov_posDef hν hS X y).det_pos
    (condBetaMean ν S X y z) β
/-- When $\nu \neq 0$ and $\boldsymbol{\Sigma}$ is positive definite, `optimalCondBetaMeasure` has
density `optimalCondBetaPDFReal` (`main.tex:342`). -/
theorem optimalCondBetaMeasure_eq_withDensity {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) : optimalCondBetaMeasure ν S X y z =
      volume.withDensity fun β ↦ ENNReal.ofReal (optimalCondBetaPDFReal ν S X y z β) := by
  rw [optimalCondBetaMeasure_def,
    multivariateGaussian_eq_withDensity (condBetaCov_posDef hν hS X y),
    multivariateGaussianPDF_def]; rfl
/-- Unnormalized dual joint density factorization (`main.tex:342, 390`). -/
theorem dualJointUnnormPDFReal_eq_optimalCondBeta_mul_marginal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualJointUnnormPDFReal ν S X y β z = optimalCondBetaPDFReal ν S X y z β *
        (nonnegOrthant (Fin m × Fin n)).indicator
          (multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y)) z := by
  rw [dualJointUnnormPDFReal_apply, optimalCondBetaPDFReal_apply]
  by_cases hz : z ∈ nonnegOrthant (Fin m × Fin n)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
      dual_gaussian_density_factorization hν hS X y β z]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
/-- **Exact Dual Posterior Factorization** (`\label{eq7}`, `main.tex:338–345, 390`). -/
theorem dualJointPosteriorPDFReal_eq_optimalCondBeta_mul_marginal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualJointPosteriorPDFReal ν S X y β z =
      optimalCondBetaPDFReal ν S X y z β * dualMarginalZPosteriorPDFReal ν S X y z := by
  rw [dualJointPosteriorPDFReal_def,
    dualJointUnnormPDFReal_eq_optimalCondBeta_mul_marginal hν hS X y β z,
    dualMarginalZPosteriorPDFReal_apply, truncatedNormalPDFReal_def]
  by_cases hz : z ∈ nonnegOrthant (Fin m × Fin n)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_div_assoc]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero, zero_div]

/-! ### 3. PFM-B Variational Family, KL Chain Rule & Equation `(7)` -/
/-- Joint variational density (`main.tex:336`). -/
noncomputable def pfmbJointPDFReal
    (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  qCond z β * ∏ i : Fin n, qUnit i (WithLp.toLp 2 fun r ↦ z (r, i))
theorem pfmbJointPDFReal_def
    (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    pfmbJointPDFReal qCond qUnit β z =
      qCond z β * ∏ i : Fin n, qUnit i (WithLp.toLp 2 fun r ↦ z (r, i)) := by rfl
@[simp] theorem pfmbJointPDFReal_apply
    (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    pfmbJointPDFReal qCond qUnit β z =
      qCond z β * ∏ i : Fin n, qUnit i (WithLp.toLp 2 fun r ↦ z (r, i)) := by rfl
/-- Partially-factorized blocked mean-field variational family predicate (`main.tex:336`). -/
def IsPFMBDensity
    (q : EuclideanSpace ℝ (Fin m × Fin p) → EuclideanSpace ℝ (Fin m × Fin n) → ℝ) : Prop :=
  ∃ (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ),
    ∀ β z, q β z = pfmbJointPDFReal qCond qUnit β z
theorem IsPFMBDensity_def
    (q : EuclideanSpace ℝ (Fin m × Fin p) → EuclideanSpace ℝ (Fin m × Fin n) → ℝ) :
    IsPFMBDensity q =
      ∃ (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
        (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ),
        ∀ β z, q β z = pfmbJointPDFReal qCond qUnit β z := by rfl
@[simp] theorem isPFMBDensity_iff
    (q : EuclideanSpace ℝ (Fin m × Fin p) → EuclideanSpace ℝ (Fin m × Fin n) → ℝ) :
    IsPFMBDensity q ↔
      ∃ (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
        (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ),
        ∀ β z, q β z = qCond z β * ∏ i : Fin n, qUnit i (WithLp.toLp 2 fun r ↦ z (r, i)) := by rfl
theorem isPFMBDensity_pfmbJointPDFReal
    (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsPFMBDensity (pfmbJointPDFReal qCond qUnit) := ⟨qCond, qUnit, fun _ _ ↦ rfl⟩
/-- Real density Kullback–Leibler divergence functional (`main.tex:334`). -/
noncomputable def densityKLReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q p : α → ℝ) : ℝ := ∫ x, q x * Real.log (q x / p x) ∂μ
theorem densityKLReal_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (q p : α → ℝ) :
    densityKLReal μ q p = ∫ x, q x * Real.log (q x / p x) ∂μ := by rfl
@[simp] theorem densityKLReal_self {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : α → ℝ) :
    densityKLReal μ q q = 0 := by
  rw [densityKLReal_def]
  have hzero : (fun x ↦ q x * Real.log (q x / q x)) = fun _ ↦ 0 := by
    ext x; by_cases hx : q x = 0 <;> simp [hx]
  rw [hzero, integral_zero]
/-- **Pointwise Log-Ratio Additive Decomposition for the KL Chain Rule** (`main.tex:338`). -/
theorem kl_pointwise_log_ratio_chain_rule {qCond qMarg pCond pMarg : ℝ}
    (hqCond : qCond ≠ 0) (hpCond : pCond ≠ 0) (habs : qMarg ≠ 0 → pMarg ≠ 0) :
    (qCond * qMarg) * Real.log ((qCond * qMarg) / (pCond * pMarg)) =
      qCond * (qMarg * Real.log (qMarg / pMarg)) +
        qMarg * (qCond * Real.log (qCond / pCond)) := by
  by_cases hqMarg : qMarg = 0
  · simp [hqMarg]
  · rw [mul_div_mul_comm qCond qMarg pCond pMarg,
      Real.log_mul (div_ne_zero hqCond hpCond) (div_ne_zero hqMarg (habs hqMarg))]; ring
/-- Inner conditional integral step of the KL divergence chain rule (`main.tex:338`). -/
theorem kl_conditional_integral_step {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (qCond pCond : α → ℝ) (qMarg pMarg : ℝ)
    (hqCond_nz : ∀ β, qCond β ≠ 0) (hpCond_nz : ∀ β, pCond β ≠ 0)
    (habs : qMarg ≠ 0 → pMarg ≠ 0)
    (hqCond_int : Integrable qCond μ) (hqCond_norm : ∫ β, qCond β ∂μ = 1)
    (hkl_int : Integrable (fun β ↦ qCond β * Real.log (qCond β / pCond β)) μ) :
    ∫ β, (qCond β * qMarg) * Real.log ((qCond β * qMarg) / (pCond β * pMarg)) ∂μ =
      qMarg * Real.log (qMarg / pMarg) + qMarg * densityKLReal μ qCond pCond := by
  have hcongr : (fun β ↦ (qCond β * qMarg) * Real.log ((qCond β * qMarg) / (pCond β * pMarg))) =
        fun β ↦ qCond β * (qMarg * Real.log (qMarg / pMarg)) +
          qMarg * (qCond β * Real.log (qCond β / pCond β)) := by
    ext β; exact kl_pointwise_log_ratio_chain_rule (hqCond_nz β) (hpCond_nz β) habs
  rw [hcongr, integral_add (hqCond_int.mul_const _) (hkl_int.const_mul _),
    integral_mul_const, hqCond_norm, one_mul, integral_const_mul, densityKLReal_def]
/-- **Chain Rule for the Kullback–Leibler Divergence** (`main.tex:338`). -/
theorem kl_chain_rule_pfmb {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ_β : Measure α) (μ_z : Measure γ) (qCond pCond : γ → α → ℝ) (qMarg pMarg : γ → ℝ)
    (hqCond_nz : ∀ z β, qCond z β ≠ 0) (hpCond_nz : ∀ z β, pCond z β ≠ 0)
    (habs : ∀ z, qMarg z ≠ 0 → pMarg z ≠ 0)
    (hqCond_int : ∀ z, Integrable (qCond z) μ_β) (hqCond_norm : ∀ z, ∫ β, qCond z β ∂μ_β = 1)
    (hkl_cond_int : ∀ z, Integrable (fun β ↦ qCond z β * Real.log (qCond z β / pCond z β)) μ_β)
    (hkl_marg_int : Integrable (fun z ↦ qMarg z * Real.log (qMarg z / pMarg z)) μ_z)
    (hkl_exp_int : Integrable (fun z ↦ qMarg z * densityKLReal μ_β (qCond z) (pCond z)) μ_z) :
    ∫ z, (∫ β, (qCond z β * qMarg z) *
        Real.log ((qCond z β * qMarg z) / (pCond z β * pMarg z)) ∂μ_β) ∂μ_z =
      densityKLReal μ_z qMarg pMarg +
        ∫ z, qMarg z * densityKLReal μ_β (qCond z) (pCond z) ∂μ_z := by
  have hinner : (fun z ↦ ∫ β, (qCond z β * qMarg z) *
          Real.log ((qCond z β * qMarg z) / (pCond z β * pMarg z)) ∂μ_β) =
        fun z ↦ qMarg z * Real.log (qMarg z / pMarg z) +
          qMarg z * densityKLReal μ_β (qCond z) (pCond z) := by
    ext z
    exact kl_conditional_integral_step μ_β (qCond z) (pCond z) (qMarg z) (pMarg z)
      (hqCond_nz z) (hpCond_nz z) (habs z)
      (hqCond_int z) (hqCond_norm z) (hkl_cond_int z)
  rw [hinner, integral_add hkl_marg_int hkl_exp_int, ← densityKLReal_def]
/-- **Equation `(7)` Measure-Theoretic Optimality of
$q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$** (`\label{eq7}`, `main.tex:339–345`). -/
theorem optimalCondBeta_klDiv_eq_zero_iff {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n))
    (μCond : Measure (EuclideanSpace ℝ (Fin m × Fin p))) [IsFiniteMeasure μCond] :
    klDiv μCond (optimalCondBetaMeasure ν S X y z) = 0 ↔
      μCond = volume.withDensity fun β ↦ ENNReal.ofReal (optimalCondBetaPDFReal ν S X y z β) := by
  rw [optimalCondBetaMeasure_def, klDiv_eq_zero_iff,
    ← optimalCondBetaMeasure_def, optimalCondBetaMeasure_eq_withDensity hν hS X y z]
/-- Specializing `optimalCondBeta_klDiv_eq_zero_iff` to a density
$q(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$ (`\label{eq7}`, `main.tex:339–345`). -/
theorem optimalCondBeta_withDensity_klDiv_eq_zero_iff
    (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n))
    (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    [IsFiniteMeasure (volume.withDensity fun β ↦ ENNReal.ofReal (qCond z β))] :
    klDiv (volume.withDensity fun β ↦ ENNReal.ofReal (qCond z β))
        (optimalCondBetaMeasure ν S X y z) = 0 ↔
      (volume.withDensity fun β ↦ ENNReal.ofReal (qCond z β)) =
        optimalCondBetaMeasure ν S X y z := by
  rw [optimalCondBetaMeasure_def, klDiv_eq_zero_iff]
/-- The optimal conditional Gaussian density integrates to $1$ (`main.tex:342`). -/
theorem integral_optimalCondBetaPDFReal_eq_one {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    ∫ β, optimalCondBetaPDFReal ν S X y z β = 1 := by
  have hV : (condBetaCov ν S X y).PosDef := condBetaCov_posDef hν hS X y
  calc
    ∫ β, optimalCondBetaPDFReal ν S X y z β
      = (multivariateGaussian (condBetaMean ν S X y z) (condBetaCov ν S X y)).real
          Set.univ := by
        rw [multivariateGaussian_eq_withDensity hV (condBetaMean ν S X y z), Measure.real_def,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          optimalCondBetaPDFReal_def,
          integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun β ↦
              multivariateGaussianPDFReal_nonneg (condBetaMean ν S X y z) (condBetaCov ν S X y) β)
            (measurable_multivariateGaussianPDFReal
              (condBetaMean ν S X y z) (condBetaCov ν S X y)).aestronglyMeasurable,
          multivariateGaussianPDF_def]
    _ = 1 := by simp [Measure.real_def]
/-- **PFM-B KL Divergence Reduction under Optimal $q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$**
(`main.tex:338–346`). -/
theorem pfmb_kl_reduction_under_optimalCondBeta {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qMarg : EuclideanSpace ℝ (Fin m × Fin n) → ℝ) :
    ∫ z, (∫ β, (optimalCondBetaPDFReal ν S X y z β * qMarg z) *
        Real.log ((optimalCondBetaPDFReal ν S X y z β * qMarg z) /
          (optimalCondBetaPDFReal ν S X y z β * dualMarginalZPosteriorPDFReal ν S X y z))) =
      densityKLReal volume qMarg (dualMarginalZPosteriorPDFReal ν S X y) := by
  rw [densityKLReal_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hcongr : (fun β ↦ (optimalCondBetaPDFReal ν S X y z β * qMarg z) *
      Real.log ((optimalCondBetaPDFReal ν S X y z β * qMarg z) /
        (optimalCondBetaPDFReal ν S X y z β * dualMarginalZPosteriorPDFReal ν S X y z))) =
      fun β ↦ optimalCondBetaPDFReal ν S X y z β *
        (qMarg z * Real.log (qMarg z / dualMarginalZPosteriorPDFReal ν S X y z)) := by
    ext β
    have hnz : optimalCondBetaPDFReal ν S X y z β ≠ 0 :=
      (optimalCondBetaPDFReal_pos hν hS X y z β).ne'
    rw [mul_div_mul_left _ _ hnz, mul_assoc]
  rw [hcongr, integral_mul_const, integral_optimalCondBetaPDFReal_eq_one hν hS X y z, one_mul]

/-- Per-unit conditional independence factorization of Equation `(6b)` (`main.tex:326`):
$p(\bar{\mathbf{z}} \mid \boldsymbol{\beta}, \bar{\mathbf{X}}) = \prod_{i=1}^n
\phi_{L-1}(\bar{\mathbf{z}}_i - \bar{\mathbf{X}}_{[i]}\boldsymbol{\beta};
\boldsymbol{\Lambda}_{[ii]})$. -/
theorem dualLatentCondPDFReal_eq_prod {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    dualLatentCondPDFReal S X y β z =
      ∏ i : Fin n, dualUnitLatentCondPDFReal S X y β i (WithLp.toLp 2 fun r ↦ z (r, i)) := by
  have hshift : dualLatentCondPDFReal S X y β z =
      multivariateGaussianPDFReal 0 (stackedCovMatrix S y) (z - mnpJointMean X y β) := by
    simp [dualLatentCondPDFReal_apply, multivariateGaussianPDFReal_def]
  rw [hshift, multivariateGaussianPDFReal_stackedCovMatrix_eq_prod hS y (z - mnpJointMean X y β)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heq : (WithLp.toLp 2 fun r ↦ (z - mnpJointMean X y β) (r, i)) =
      (WithLp.toLp 2 fun r ↦ z (r, i)) -
        WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp) := by
    ext r; simp [mnpJointMean_apply]
  rw [heq, dualUnitLatentCondPDFReal_apply]
  simp [multivariateGaussianPDFReal_def]

/-- **Exact Marginal Posterior Equivalence (`main.tex:332`)**: integrating out $\bar{\mathbf{z}}$
from the dual joint posterior $p(\boldsymbol{\beta}, \bar{\mathbf{z}} \mid \bar{\mathbf{y}},
\bar{\mathbf{X}})$ recovers the exact SUN posterior $p(\boldsymbol{\beta} \mid \mathbf{y},
\mathbf{X})$ of Theorem 1. -/
theorem integral_dualJointPosteriorPDFReal_eq_sunPDFReal {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    ∫ z, dualJointPosteriorPDFReal ν S X y β z =
      sunPDFReal 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0 (postGammaMatrix ν S X y) β := by
  simp_rw [dualJointPosteriorPDFReal_def]
  rw [integral_div, integral_dualJointUnnormPDFReal,
    integral_nonnegOrthant_multivariateGaussianPDFReal_eq_mvNormalZeroCDF,
    ← mnpLikelihood_eq_mvNormalZeroCDF hS X y β, theorem_1_sunPosteriorPDFReal hν hS X y β]

/-- **Marginalization over $\boldsymbol{\beta}$ (`main.tex:390`)**: integrating out
$\boldsymbol{\beta}$ in Equation `(6b)` yields $\bar{\mathbf{z}} \mid \bar{\mathbf{X}} \sim
\mathrm{N}_{n(L-1)}(\boldsymbol{0}, \boldsymbol{\Lambda} + \nu^2 \bar{\mathbf{X}}
\bar{\mathbf{X}}^\intercal)$. -/
theorem integral_dualJointUnnorm_beta_eq_marginal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    ∫ β, mnpPriorPDFReal m p ν β * dualLatentCondPDFReal S X y β z =
      multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z := by
  simp_rw [dual_gaussian_density_factorization hν hS X y]
  rw [integral_mul_const,
    integral_multivariateGaussianPDFReal_eq_one _ (condBetaCov_posDef hν hS X y), one_mul]

/-- Marginalizing $\boldsymbol{\beta}$ out of the dual joint posterior yields the truncated normal
marginal $p(\bar{\mathbf{z}} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}}) =
\mathrm{TN}_{n(L-1)}(\boldsymbol{0}, \boldsymbol{\Lambda} + \nu^2 \bar{\mathbf{X}}
\bar{\mathbf{X}}^\intercal; [0, \infty)^{n(L-1)})$ (`main.tex:390`). -/
theorem integral_dualJointPosteriorPDFReal_beta_eq_marginal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    ∫ β, dualJointPosteriorPDFReal ν S X y β z = dualMarginalZPosteriorPDFReal ν S X y z := by
  simp_rw [dualJointPosteriorPDFReal_eq_optimalCondBeta_mul_marginal hν hS X y]
  rw [integral_mul_const,
    show ∫ β, optimalCondBetaPDFReal ν S X y z β = 1 from
      integral_multivariateGaussianPDFReal_eq_one _ (condBetaCov_posDef hν hS X y),
    one_mul]

/-- The marginal posterior measure $p(\bar{\mathbf{z}} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}})$
is a probability measure (`main.tex:390`). -/
theorem isProbabilityMeasure_dualMarginalZPosteriorMeasure (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    IsProbabilityMeasure (dualMarginalZPosteriorMeasure ν S X y) := by
  rw [dualMarginalZPosteriorMeasure_def]
  exact isProbabilityMeasure_truncatedNormalMeasure_nonnegOrthant 0 (mnpMarginalCov_posDef ν hS X y)

/-- The conditional Gaussian Markov kernel $z \mapsto \mathrm{N}_{p(L-1)}(\mathbf{V}
\bar{\mathbf{X}}^\intercal \boldsymbol{\Lambda}^{-1} \bar{\mathbf{z}}, \mathbf{V})$ of Equation
`(7)` (`main.tex:342`). -/
noncomputable def optimalCondBetaKernel (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)) :=
  Kernel.mk (optimalCondBetaMeasure ν S X y) (by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hlin : Measurable (condBetaMean ν S X y) := by
      let A := (condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ *
        (stackedCovMatrix S y)⁻¹).toEuclideanLin.toContinuousLinearMap
      have heq : condBetaMean ν S X y = A := by ext z cj; rw [condBetaMean_def]; rfl
      rw [heq]; exact A.continuous.measurable
    have hmeas := TauCeti.Probability.measurable_multivariateGaussian_prodMk_left_apply
      (X := Unit) (Y := EuclideanSpace ℝ (Fin m × Fin n))
      (m := condBetaMean ν S X y) (S := fun _ ↦ condBetaCov ν S X y) (g := fun _ ↦ ())
      hlin measurable_const measurable_const (A := Set.univ ×ˢ s) (MeasurableSet.univ.prod hs)
    simpa [optimalCondBetaMeasure_def] using hmeas)

@[simp]
theorem optimalCondBetaKernel_apply (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    optimalCondBetaKernel ν S X y z = optimalCondBetaMeasure ν S X y z := by rfl

theorem isMarkovKernel_optimalCondBetaKernel (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
  ⟨fun z ↦ by rw [optimalCondBetaKernel_apply, optimalCondBetaMeasure_def]; infer_instance⟩

/-- **Exact Measure-Theoretic KL Divergence Chain Rule for PFM-B (`main.tex:338`)**:
$\mathrm{KL}[q(\bar{\mathbf{z}}, \boldsymbol{\beta}) \,\|\, p(\bar{\mathbf{z}},
\boldsymbol{\beta} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}})] = \mathrm{KL}[q(\bar{\mathbf{z}})
\,\|\, p(\bar{\mathbf{z}} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}})] +
\mathbb{E}_{q(\bar{\mathbf{z}})}\{\mathrm{KL}[q(\boldsymbol{\beta} \mid \bar{\mathbf{z}}) \,\|\,
p(\boldsymbol{\beta} \mid \bar{\mathbf{z}}, \bar{\mathbf{y}}, \bar{\mathbf{X}})]\}$. -/
theorem pfmb_klDiv_chain_rule (ν : ℝ) {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz]
    (qCond : Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)))
    [IsMarkovKernel qCond] :
    klDiv (qz ⊗ₘ qCond)
        (dualMarginalZPosteriorMeasure ν S X y ⊗ₘ optimalCondBetaKernel ν S X y) =
      klDiv qz (dualMarginalZPosteriorMeasure ν S X y) +
        ∫⁻ z, klDiv (qCond z) (optimalCondBetaMeasure ν S X y z) ∂qz := by
  have : IsProbabilityMeasure (dualMarginalZPosteriorMeasure ν S X y) :=
    isProbabilityMeasure_dualMarginalZPosteriorMeasure ν hS X y
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  simpa only [optimalCondBetaKernel_apply] using
    TauCeti.klDiv_compProd_eq_add_lintegral (μ := qz)
      (ν := dualMarginalZPosteriorMeasure ν S X y) (κ := qCond)
      (η := optimalCondBetaKernel ν S X y)

/-- **Global KL Optimality of $q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$ (Equation `(7)`,
`main.tex:339–346`)**: for any fixed $q(\bar{\mathbf{z}})$ and any conditional Markov kernel
$q(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$, the PFM-B KL divergence is minimized at
$q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}}) = p(\boldsymbol{\beta} \mid \bar{\mathbf{z}},
\bar{\mathbf{y}}, \bar{\mathbf{X}})$. -/
theorem pfmb_optimalCondBeta_klDiv_le (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz]
    (qCond : Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)))
    [IsMarkovKernel qCond] :
    klDiv (qz ⊗ₘ optimalCondBetaKernel ν S X y)
        (dualMarginalZPosteriorMeasure ν S X y ⊗ₘ optimalCondBetaKernel ν S X y) ≤
      klDiv (qz ⊗ₘ qCond)
        (dualMarginalZPosteriorMeasure ν S X y ⊗ₘ optimalCondBetaKernel ν S X y) := by
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  rw [pfmb_klDiv_chain_rule ν hS X y qz (optimalCondBetaKernel ν S X y),
    pfmb_klDiv_chain_rule ν hS X y qz qCond]
  have h0 : ∀ z, klDiv (optimalCondBetaKernel ν S X y z)
      (optimalCondBetaMeasure ν S X y z) = 0 := fun z ↦ by
    rw [optimalCondBetaKernel_apply, optimalCondBetaMeasure_def]
    exact klDiv_self _
  simp_rw [h0]
  rw [lintegral_zero, add_zero]
  exact le_self_add

/-- **Uniqueness of the Optimal Conditional Factor $q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$
(`main.tex:339–346`)**: when $\mathrm{KL}[q(\bar{\mathbf{z}}) \,\|\, p(\bar{\mathbf{z}} \mid
\bar{\mathbf{y}}, \bar{\mathbf{X}})] < \infty$, the joint KL attains its minimum iff
$q(\boldsymbol{\beta} \mid \bar{\mathbf{z}}) = q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$
for $q(\bar{\mathbf{z}})$-almost every $\bar{\mathbf{z}}$. -/
theorem pfmb_optimalCondBeta_klDiv_eq_iff (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz]
    (hfin : klDiv qz (dualMarginalZPosteriorMeasure ν S X y) ≠ ∞)
    (qCond : Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)))
    [IsMarkovKernel qCond] :
    klDiv (qz ⊗ₘ qCond)
        (dualMarginalZPosteriorMeasure ν S X y ⊗ₘ optimalCondBetaKernel ν S X y) =
      klDiv qz (dualMarginalZPosteriorMeasure ν S X y) ↔
      ∀ᵐ z ∂qz, qCond z = optimalCondBetaMeasure ν S X y z := by
  have : IsProbabilityMeasure (dualMarginalZPosteriorMeasure ν S X y) :=
    isProbabilityMeasure_dualMarginalZPosteriorMeasure ν hS X y
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  simpa only [optimalCondBetaKernel_apply] using
    TauCeti.klDiv_compProd_eq_klDiv_iff (μ := qz)
      (ν := dualMarginalZPosteriorMeasure ν S X y) (κ := qCond)
      (η := optimalCondBetaKernel ν S X y) hfin

/-- **Gibbs' Inequality for `densityKLReal`**: for probability densities $q, p$ with $q \ll p$,
$\mathrm{KL}(q \,\|\, p) \ge 0$. -/
theorem densityKLReal_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (q p : α → ℝ)
    (hq_nn : ∀ x, 0 ≤ q x) (hp_nn : ∀ x, 0 ≤ p x) (habs : ∀ x, q x ≠ 0 → p x ≠ 0)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hkl_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    0 ≤ densityKLReal μ q p := by
  rw [densityKLReal_def]
  have hpt : ∀ x, q x - p x ≤ q x * Real.log (q x / p x) := by
    intro x
    by_cases hqx : q x = 0
    · simp [hqx, hp_nn x]
    · have hqpos : 0 < q x := lt_of_le_of_ne (hq_nn x) (Ne.symm hqx)
      have hppos : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm (habs x hqx))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hppos hqpos)
      have hneg : -(Real.log (p x / q x)) = Real.log (q x / p x) := by
        rw [← Real.log_inv, inv_div]
      have hmul : q x * (1 - p x / q x) ≤ q x * Real.log (q x / p x) := by
        refine mul_le_mul_of_nonneg_left ?_ hqpos.le
        linarith
      have hsimpl : q x * (1 - p x / q x) = q x - p x := by field_simp [hqpos.ne']
      linarith
  have hle := integral_mono (hq_int.sub hp_int) hkl_int hpt
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hq_int hp_int, hq_one, hp_one, sub_self] at hle
  exact hle

/-- **Density-Level Global Optimality of $q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$**
(`main.tex:338–346`): for any valid conditional density
$q(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$ and marginal $q(\bar{\mathbf{z}}) \ge 0$, the joint
KL divergence is bounded below by $\mathrm{KL}[q(\bar{\mathbf{z}}) \,\|\, p(\bar{\mathbf{z}} \mid
\bar{\mathbf{y}}, \bar{\mathbf{X}})]$, with equality attained at `optimalCondBetaPDFReal`. -/
theorem pfmb_densityKL_optimalCondBeta_le {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qCond : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin p) → ℝ)
    (qMarg : EuclideanSpace ℝ (Fin m × Fin n) → ℝ)
    (hqMarg_nn : ∀ z, 0 ≤ qMarg z)
    (hqCond_pos : ∀ z β, 0 < qCond z β)
    (habs : ∀ z, qMarg z ≠ 0 → dualMarginalZPosteriorPDFReal ν S X y z ≠ 0)
    (hqCond_int : ∀ z, Integrable (qCond z) volume)
    (hqCond_norm : ∀ z, ∫ β, qCond z β = 1)
    (hkl_cond_int : ∀ z, Integrable (fun β ↦ qCond z β *
      Real.log (qCond z β / optimalCondBetaPDFReal ν S X y z β)) volume)
    (hkl_marg_int : Integrable (fun z ↦ qMarg z *
      Real.log (qMarg z / dualMarginalZPosteriorPDFReal ν S X y z)) volume)
    (hkl_exp_int : Integrable (fun z ↦ qMarg z *
      densityKLReal volume (qCond z) (optimalCondBetaPDFReal ν S X y z)) volume) :
    densityKLReal volume qMarg (dualMarginalZPosteriorPDFReal ν S X y) ≤
      ∫ z, (∫ β, (qCond z β * qMarg z) *
        Real.log ((qCond z β * qMarg z) / dualJointPosteriorPDFReal ν S X y β z)) := by
  have hrew : (∫ z, (∫ β, (qCond z β * qMarg z) *
        Real.log ((qCond z β * qMarg z) / dualJointPosteriorPDFReal ν S X y β z))) =
      densityKLReal volume qMarg (dualMarginalZPosteriorPDFReal ν S X y) +
        ∫ z, qMarg z * densityKLReal volume (qCond z) (optimalCondBetaPDFReal ν S X y z) := by
    simp_rw [dualJointPosteriorPDFReal_eq_optimalCondBeta_mul_marginal hν hS X y]
    exact kl_chain_rule_pfmb volume volume qCond (optimalCondBetaPDFReal ν S X y) qMarg
      (dualMarginalZPosteriorPDFReal ν S X y)
      (fun z β ↦ (hqCond_pos z β).ne') (fun z β ↦ (optimalCondBetaPDFReal_pos hν hS X y z β).ne')
      habs hqCond_int hqCond_norm hkl_cond_int hkl_marg_int hkl_exp_int
  rw [hrew]
  have hexp_nn : 0 ≤ ∫ z, qMarg z *
      densityKLReal volume (qCond z) (optimalCondBetaPDFReal ν S X y z) := by
    refine integral_nonneg fun z ↦ mul_nonneg (hqMarg_nn z) ?_
    exact densityKLReal_nonneg volume (qCond z) (optimalCondBetaPDFReal ν S X y z)
      (fun β ↦ (hqCond_pos z β).le) (fun β ↦ optimalCondBetaPDFReal_nonneg ν S X y z β)
      (fun β _ ↦ (optimalCondBetaPDFReal_pos hν hS X y z β).ne')
      (hqCond_int z) (integrable_multivariateGaussianPDFReal _ (condBetaCov_posDef hν hS X y))
      (hqCond_norm z) (integral_optimalCondBetaPDFReal_eq_one hν hS X y z) (hkl_cond_int z)
  linarith

/-! ### 4. Genuine Dual Joint Posterior Measure & PFM-B Variational Equivalence -/

private theorem measurable_dualMarginalZPosteriorPDFReal (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Measurable (dualMarginalZPosteriorPDFReal ν S X y) := by
  have hfun : dualMarginalZPosteriorPDFReal ν S X y =
      (nonnegOrthant (Fin m × Fin n)).indicator
        (fun z ↦ multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z /
          ∫ z' in nonnegOrthant (Fin m × Fin n),
            multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z') := by
    ext z; rw [dualMarginalZPosteriorPDFReal_apply, truncatedNormalPDFReal_def]
  rw [hfun]
  exact ((measurable_multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y)).div_const _).indicator
    measurableSet_nonnegOrthant

private theorem dualMarginalZPosteriorPDFReal_nonneg (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    0 ≤ dualMarginalZPosteriorPDFReal ν S X y z := by
  rw [dualMarginalZPosteriorPDFReal_apply, truncatedNormalPDFReal_def]
  have hZ : 0 < ∫ z' in nonnegOrthant (Fin m × Fin n),
      multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z' :=
    setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos 0 (mnpMarginalCov_posDef ν hS X y)
  exact Set.indicator_nonneg (fun x _ ↦
    div_nonneg (multivariateGaussianPDFReal_nonneg 0 (mnpMarginalCov ν S X y) x) hZ.le) z

private theorem measurable_optimalCondBetaPDFReal_prod (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Measurable fun q : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
      optimalCondBetaPDFReal ν S X y q.1 q.2 := by
  let A : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin p) :=
    (condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ *
      (stackedCovMatrix S y)⁻¹).toEuclideanLin.toContinuousLinearMap
  let B : EuclideanSpace ℝ (Fin m × Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin p) :=
    (condBetaCov ν S X y)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hA : ∀ z, condBetaMean ν S X y z = A z := fun z ↦ by
    ext cj; rw [condBetaMean_def]; rfl
  have hcont : Continuous fun q :
      EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
      optimalCondBetaPDFReal ν S X y q.1 q.2 := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
        optimalCondBetaPDFReal ν S X y q.1 q.2) = fun q ↦
        (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin p) : ℝ) / 2) *
          (condBetaCov ν S X y).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪q.2 - A q.1, B (q.2 - A q.1)⟫ / 2) := by
      ext q
      rw [optimalCondBetaPDFReal_apply, multivariateGaussianPDFReal_def, hA q.1]
      rfl
    rw [hfun]
    have hdiff : Continuous fun q :
        EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦ q.2 - A q.1 :=
      continuous_snd.sub (A.continuous.comp continuous_fst)
    exact continuous_const.mul
      (Real.continuous_exp.comp (((hdiff.inner (B.continuous.comp hdiff)).neg).div_const 2))
  exact hcont.measurable

private theorem measurable_dualJointPosteriorPDFReal_prod {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Measurable fun q : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
      dualJointPosteriorPDFReal ν S X y q.2 q.1 := by
  have hfun : (fun q : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
      dualJointPosteriorPDFReal ν S X y q.2 q.1) = fun q ↦
      optimalCondBetaPDFReal ν S X y q.1 q.2 * dualMarginalZPosteriorPDFReal ν S X y q.1 := by
    ext q; exact dualJointPosteriorPDFReal_eq_optimalCondBeta_mul_marginal hν hS X y q.2 q.1
  rw [hfun]
  exact (measurable_optimalCondBetaPDFReal_prod ν S X y).mul
    ((measurable_dualMarginalZPosteriorPDFReal ν S X y).comp measurable_fst)

/-- **Measure-Theoretic Factorization of the Dual Joint Posterior (`main.tex:332–346`)**:
$p(\bar{\mathbf{z}}, \boldsymbol{\beta} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}}) =
p(\bar{\mathbf{z}} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}}) \otimes
p(\boldsymbol{\beta} \mid \bar{\mathbf{z}}, \bar{\mathbf{y}}, \bar{\mathbf{X}})$. -/
theorem dualJointPosteriorMeasure_eq_compProd {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    dualJointPosteriorMeasure ν S X y =
      dualMarginalZPosteriorMeasure ν S X y ⊗ₘ optimalCondBetaKernel ν S X y := by
  have : IsProbabilityMeasure (dualMarginalZPosteriorMeasure ν S X y) :=
    isProbabilityMeasure_dualMarginalZPosteriorMeasure ν hS X y
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  ext s hs
  rw [dualJointPosteriorMeasure_def, withDensity_apply _ hs,
    Measure.compProd_apply hs, dualMarginalZPosteriorMeasure_def, truncatedNormalMeasure_def]
  have hf_meas : Measurable fun z ↦
      ENNReal.ofReal (dualMarginalZPosteriorPDFReal ν S X y z) :=
    (measurable_dualMarginalZPosteriorPDFReal ν S X y).ennreal_ofReal
  have hg_meas : Measurable fun z ↦
      optimalCondBetaKernel ν S X y z (Prod.mk z ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [show (fun z ↦ ENNReal.ofReal (truncatedNormalPDFReal 0 (mnpMarginalCov ν S X y)
      (nonnegOrthant (Fin m × Fin n)) z)) =
      fun z ↦ ENNReal.ofReal (dualMarginalZPosteriorPDFReal ν S X y z) from rfl,
    lintegral_withDensity_eq_lintegral_mul volume hf_meas hg_meas]
  have hprod_meas : Measurable fun q :
      EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
      s.indicator (fun q ↦ ENNReal.ofReal (dualJointPosteriorPDFReal ν S X y q.2 q.1)) q :=
    ((measurable_dualJointPosteriorPDFReal_prod hν hS X y).ennreal_ofReal).indicator hs
  rw [← lintegral_indicator hs, Measure.volume_eq_prod,
    lintegral_prod _ hprod_meas.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [optimalCondBetaKernel_apply, optimalCondBetaMeasure_eq_withDensity hν hS X y z,
    withDensity_apply _ (hs.preimage (measurable_prodMk_left)),
    ← lintegral_indicator (hs.preimage (measurable_prodMk_left)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun β ↦ ?_
  by_cases hmem : (z, β) ∈ s
  · have hpre : β ∈ Prod.mk z ⁻¹' s := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpre,
      dualJointPosteriorPDFReal_eq_optimalCondBeta_mul_marginal hν hS X y β z,
      mul_comm (optimalCondBetaPDFReal ν S X y z β),
      ENNReal.ofReal_mul (dualMarginalZPosteriorPDFReal_nonneg ν hS X y z)]
  · have hpre : β ∉ Prod.mk z ⁻¹' s := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hpre, mul_zero]

/-- The dual joint posterior measure is a probability measure (`main.tex:332–346`). -/
theorem isProbabilityMeasure_dualJointPosteriorMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    IsProbabilityMeasure (dualJointPosteriorMeasure ν S X y) := by
  rw [dualJointPosteriorMeasure_eq_compProd hν hS X y]
  have : IsProbabilityMeasure (dualMarginalZPosteriorMeasure ν S X y) :=
    isProbabilityMeasure_dualMarginalZPosteriorMeasure ν hS X y
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  infer_instance

/-- First marginal of the dual joint posterior measure is the truncated normal marginal
$p(\bar{\mathbf{z}} \mid \bar{\mathbf{y}}, \bar{\mathbf{X}})$ (`main.tex:390`). -/
theorem dualJointPosteriorMeasure_fst_eq {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (dualJointPosteriorMeasure ν S X y).fst = dualMarginalZPosteriorMeasure ν S X y := by
  rw [dualJointPosteriorMeasure_eq_compProd hν hS X y]
  have : IsProbabilityMeasure (dualMarginalZPosteriorMeasure ν S X y) :=
    isProbabilityMeasure_dualMarginalZPosteriorMeasure ν hS X y
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  exact Measure.fst_compProd _ _

/-- **Measure-Theoretic Marginal Equivalence to the SUN Posterior (`main.tex:332`)**:
the $\boldsymbol{\beta}$-marginal of `dualJointPosteriorMeasure` equals Theorem 1's SUN posterior
measure. -/
theorem dualJointPosteriorMeasure_snd_eq_sunMeasure {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (dualJointPosteriorMeasure ν S X y).snd =
      sunMeasure 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0 (postGammaMatrix ν S X y) := by
  ext t ht
  rw [Measure.snd_apply ht, dualJointPosteriorMeasure_def,
    withDensity_apply _ (ht.preimage measurable_snd),
    sunMeasure_def, withDensity_apply _ ht,
    ← lintegral_indicator (ht.preimage measurable_snd), ← lintegral_indicator ht,
    Measure.volume_eq_prod]
  have hprod_meas : Measurable fun q :
      EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) ↦
      (Prod.snd ⁻¹' t).indicator
        (fun q ↦ ENNReal.ofReal (dualJointPosteriorPDFReal ν S X y q.2 q.1)) q :=
    ((measurable_dualJointPosteriorPDFReal_prod hν.ne' hS X y).ennreal_ofReal).indicator
      (ht.preimage measurable_snd)
  rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
  refine lintegral_congr fun β ↦ ?_
  by_cases hβ : β ∈ t
  · have hmem : ∀ z : EuclideanSpace ℝ (Fin m × Fin n), (z, β) ∈ Prod.snd ⁻¹' t := fun _ ↦ hβ
    simp_rw [Set.indicator_of_mem (hmem _), Set.indicator_of_mem hβ]
    have hZ : 0 < ∫ z' in nonnegOrthant (Fin m × Fin n),
        multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z' :=
      setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos 0 (mnpMarginalCov_posDef ν hS X y)
    have hint : Integrable (fun z ↦ dualJointPosteriorPDFReal ν S X y β z) volume := by
      have hfun : (fun z ↦ dualJointPosteriorPDFReal ν S X y β z) =
          fun z ↦ (nonnegOrthant (Fin m × Fin n)).indicator
            (fun z' ↦ mnpPriorPDFReal m p ν β * dualLatentCondPDFReal S X y β z') z /
            ∫ z' in nonnegOrthant (Fin m × Fin n),
              multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) z' := by
        ext z; rw [dualJointPosteriorPDFReal_def, dualJointUnnormPDFReal_apply]
      rw [hfun]
      exact (((integrable_multivariateGaussianPDFReal (mnpJointMean X y β)
        (stackedCovMatrix_posDef hS y)).const_mul _).indicator
        measurableSet_nonnegOrthant).div_const _
    have hnn : ∀ z, 0 ≤ dualJointPosteriorPDFReal ν S X y β z := fun z ↦ by
      rw [dualJointPosteriorPDFReal_def]
      exact div_nonneg (dualJointUnnormPDFReal_nonneg ν S X y β z) hZ.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      integral_dualJointPosteriorPDFReal_eq_sunPDFReal hν hS X y β]
  · have hnot : ∀ z : EuclideanSpace ℝ (Fin m × Fin n), (z, β) ∉ Prod.snd ⁻¹' t := fun _ ↦ hβ
    simp_rw [Set.indicator_of_notMem (hnot _), Set.indicator_of_notMem hβ]
    exact lintegral_zero

/-- **Measure-Theoretic KL Chain Rule against `dualJointPosteriorMeasure` (`main.tex:338`)**. -/
theorem pfmb_klDiv_chain_rule_dualJointPosterior {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz]
    (qCond : Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)))
    [IsMarkovKernel qCond] :
    klDiv (qz ⊗ₘ qCond) (dualJointPosteriorMeasure ν S X y) =
      klDiv qz (dualMarginalZPosteriorMeasure ν S X y) +
        ∫⁻ z, klDiv (qCond z) (optimalCondBetaMeasure ν S X y z) ∂qz := by
  rw [dualJointPosteriorMeasure_eq_compProd hν hS X y]
  exact pfmb_klDiv_chain_rule ν hS X y qz qCond

/-- **Global KL Optimality against `dualJointPosteriorMeasure` (`main.tex:339–346`)**. -/
theorem pfmb_optimalCondBeta_klDiv_le_dualJointPosterior {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz]
    (qCond : Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)))
    [IsMarkovKernel qCond] :
    klDiv (qz ⊗ₘ optimalCondBetaKernel ν S X y) (dualJointPosteriorMeasure ν S X y) ≤
      klDiv (qz ⊗ₘ qCond) (dualJointPosteriorMeasure ν S X y) := by
  rw [dualJointPosteriorMeasure_eq_compProd hν hS X y]
  exact pfmb_optimalCondBeta_klDiv_le ν hS X y qz qCond

/-- **Uniqueness of the Optimal Conditional Factor against `dualJointPosteriorMeasure`
(`main.tex:339–346`)**. -/
theorem pfmb_optimalCondBeta_klDiv_eq_iff_dualJointPosterior {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz]
    (hfin : klDiv qz (dualMarginalZPosteriorMeasure ν S X y) ≠ ∞)
    (qCond : Kernel (EuclideanSpace ℝ (Fin m × Fin n)) (EuclideanSpace ℝ (Fin m × Fin p)))
    [IsMarkovKernel qCond] :
    klDiv (qz ⊗ₘ qCond) (dualJointPosteriorMeasure ν S X y) =
      klDiv qz (dualMarginalZPosteriorMeasure ν S X y) ↔
      ∀ᵐ z ∂qz, qCond z = optimalCondBetaMeasure ν S X y z := by
  rw [dualJointPosteriorMeasure_eq_compProd hν hS X y]
  exact pfmb_optimalCondBeta_klDiv_eq_iff ν hS X y qz hfin qCond

end Papers.arxiv_2206_00720
