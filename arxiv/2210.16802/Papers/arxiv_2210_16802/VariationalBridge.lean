module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16802.Variational

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Kernel.Composition.Swap

/-!
# Least-Favorable Tilting and Joint-to-Marginal Reduction

This module formalizes the least-favorable exponentially tilted law (Lemma 1) and the
joint-to-marginal reduction and saddle-point lifting of Shenglun Yi and Mattia Zorzi, *Robust
fixed-lag smoothing under model
perturbations* (`arXiv:2210.16802v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.lemma1_optimality`,
  `Papers.arxiv_2210_16802.lemma1_existsUnique_multiplier`,
  `Papers.arxiv_2210_16802.not_ae_const_smoothingLoss_gaussian`,
  `Papers.arxiv_2210_16802.lemma1_gaussian_prior`: optimality, multiplier existence/uniqueness,
  and Gaussian-prior non-constancy for the least-favorable tilted joint law.
* `Papers.arxiv_2210_16802.snd_tilted_comp_snd`,
  `Papers.arxiv_2210_16802.klDiv_tilted_comp_snd_eq`,
  `Papers.arxiv_2210_16802.snd_mem_marginalAmbiguitySet`,
  `Papers.arxiv_2210_16802.exists_lift_mem_jointAmbiguitySet`,
  `Papers.arxiv_2210_16802.admissibleEstimators_eq_marginalAdmissibleEstimators`,
  `Papers.arxiv_2210_16802.marginalAmbiguitySet_lift_saddle`: marginalization of tilted laws,
  KL preservation, backward-kernel lifting, equivalence of admissible estimator classes, and
  joint-to-marginal saddle-point lifting.

## Source correspondence

* `\label{lemma1}` and `\label{phi_0}` (`Final-FI-D-21-01970.tex:271-285`):
  `lemma1_optimality`, `lemma1_existsUnique_multiplier`, `not_ae_const_smoothingLoss_gaussian`,
  `lemma1_gaussian_prior`.
* `\label{tildef0}` and `\label{tildeE2}` (`Final-FI-D-21-01970.tex:368-376`, `433-456`):
  `snd_tilted_comp_snd`, `klDiv_tilted_comp_snd_eq`, `snd_mem_marginalAmbiguitySet`,
  `exists_lift_mem_jointAmbiguitySet`, `admissibleEstimators_eq_marginalAdmissibleEstimators`,
  `marginalAmbiguitySet_lift_saddle`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_16802

/-! ### 1. Least-Favorable Exponentially Tilted Law -/

/-- Optimality and uniqueness of the least-favorable tilted law: for an admissible estimator
`g ∈ admissibleEstimators M L μPrior c` and multiplier `lam > 0` meeting the KL boundary
constraint `D(μ_λ ‖ μ₀) = c`, the exponentially tilted joint distribution
`μ_λ = μ₀.tilted (smoothingLoss g · / lam)` is the unique maximizer of `jointObjective · g` over
`jointAmbiguitySet M L μPrior c`. -/
theorem lemma1_optimality {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) [IsProbabilityMeasure μPrior]
    {c : ℝ} {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)}
    (hg : g ∈ admissibleEstimators M L μPrior c) {lam : ℝ} (hlam : 0 < lam)
    (h_exp : Integrable (fun p ↦ Real.exp (smoothingLoss g p.2 / lam))
      (μPrior ⊗ₘ nominalTransitionKernel M L))
    (h_int : Integrable (fun p ↦ smoothingLoss g p.2)
      ((μPrior ⊗ₘ nominalTransitionKernel M L).tilted (fun p ↦ smoothingLoss g p.2 / lam)))
    (h_kl : (klDiv
      ((μPrior ⊗ₘ nominalTransitionKernel M L).tilted (fun p ↦ smoothingLoss g p.2 / lam))
      (μPrior ⊗ₘ nominalTransitionKernel M L)).toReal = c) :
    let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
    let μ_star := μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)
    μ_star ∈ jointAmbiguitySet M L μPrior c ∧
      (∀ μ ∈ jointAmbiguitySet M L μPrior c, jointObjective μ g ≤ jointObjective μ_star g) ∧
      (∀ μ ∈ jointAmbiguitySet M L μPrior c,
        jointObjective μ g = jointObjective μ_star g ↔ μ = μ_star) := by
  have hg_int := (mem_admissibleEstimators_iff.mp hg).2
  have hopt := tilted_maximizes_of_klDiv_eq hlam h_exp h_int h_kl
  rw [jointAmbiguitySet_def]
  simp_rw [jointObjective_def]
  refine ⟨hopt.1, fun μ hμ ↦ hopt.2 μ hμ (hg_int μ (by rwa [jointAmbiguitySet_def])),
    fun μ hμ ↦ eq_tilted_of_maximizes h_exp h_int h_kl hμ
      (hg_int μ (by rwa [jointAmbiguitySet_def]))⟩

/-- Existence and uniqueness of the Lagrange multiplier `lam > 0` for small positive KL radii:
for an admissible estimator `g ∈ admissibleEstimators M L μPrior c₀` (`c₀ > 0`) whose smoothing
loss is not almost everywhere constant under `μ₀ = μPrior ⊗ₘ nominalTransitionKernel M L`, there
exists `c_max > 0` such that for every `c ∈ (0, c_max)` there is a unique multiplier `lam > 0`
whose exponentially tilted measure satisfies `klDiv = ENNReal.ofReal c` and uniquely maximizes
`jointObjective · g` over `jointAmbiguitySet M L μPrior c`. -/
theorem lemma1_existsUnique_multiplier {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) [IsProbabilityMeasure μPrior]
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)}
    (hg : g ∈ admissibleEstimators M L μPrior c₀)
    (hnc : ¬ ∃ a : ℝ, (fun p ↦ smoothingLoss g p.2) =ᵐ[μPrior ⊗ₘ nominalTransitionKernel M L]
      fun _ ↦ a) :
    let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
    ∃ c_max > 0, ∀ c ∈ Set.Ioo 0 c_max,
      ∃! lam : ℝ, 0 < lam ∧
        Integrable (fun p ↦ Real.exp (smoothingLoss g p.2 / lam)) μ₀ ∧
        Integrable (fun p ↦ smoothingLoss g p.2)
          (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) ∧
        klDiv (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) μ₀ = ENNReal.ofReal c ∧
        μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam) ∈ jointAmbiguitySet M L μPrior c ∧
        (∀ μ ∈ jointAmbiguitySet M L μPrior c,
          jointObjective μ g ≤
            jointObjective (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) g) ∧
        (∀ μ ∈ jointAmbiguitySet M L μPrior c,
          jointObjective μ g =
            jointObjective (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) g ↔
              μ = μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) := by
  let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
  let f : EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m) → ℝ :=
    fun p ↦ smoothingLoss g p.2
  rcases mem_admissibleEstimators_iff.mp hg with ⟨hg_meas, hg_int⟩
  have hf_meas : Measurable f := (measurable_smoothingLoss hg_meas).comp measurable_snd
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ smoothingLoss_nonneg g p.2
  have hball : ∀ μ ∈ klBall μ₀ c₀, Integrable f μ := fun μ hμ ↦
    hg_int μ (by rwa [jointAmbiguitySet_def])
  rcases exists_integrable_exp_div_of_forall_klBall_integrable hf_meas hf_nonneg hc₀ hball with
    ⟨lam₀, hlam₀, h_exp₀⟩
  have h2_gt : lam₀ < 2 * lam₀ := by linarith
  have h_exp2 := integrable_exp_div_of_gt hf_meas hf_nonneg hlam₀ h2_gt.le h_exp₀
  have hf_tilt2 := integrable_self_tilted_of_gt hf_meas hf_nonneg hlam₀ h2_gt h_exp₀
  have hc2_pos : 0 < tiltedKl μ₀ f (2 * lam₀) :=
    tiltedKl_pos hnc (by linarith) h_exp2 hf_tilt2
  refine ⟨min c₀ (tiltedKl μ₀ f (2 * lam₀)), lt_min hc₀ hc2_pos, fun c hc ↦ ?_⟩
  have hc_lt_c₀ : c < c₀ := lt_of_lt_of_le hc.2 (min_le_left _ _)
  have hc_Ioo : c ∈ Set.Ioo 0 (tiltedKl μ₀ f (2 * lam₀)) :=
    ⟨hc.1, lt_of_lt_of_le hc.2 (min_le_right _ _)⟩
  have hg_c : g ∈ admissibleEstimators M L μPrior c := by
    rw [mem_admissibleEstimators_iff]
    refine ⟨hg_meas, fun μ hμ ↦ ?_⟩
    rcases mem_jointAmbiguitySet_iff.mp hμ with ⟨hμ_prob, hμ_le⟩
    exact hg_int μ (mem_jointAmbiguitySet_iff.mpr
      ⟨hμ_prob, hμ_le.trans (ENNReal.ofReal_le_ofReal hc_lt_c₀.le)⟩)
  rcases existsUnique_tiltedKl_eq hf_meas hf_nonneg hnc hlam₀ h_exp₀ hc_Ioo with
    ⟨lam, ⟨hlam_pos, h_exp, hf_tilt, hkl_eq⟩, huniq⟩
  have htoReal : (klDiv (μ₀.tilted (fun p ↦ f p / lam)) μ₀).toReal = c := by
    rw [hkl_eq, ENNReal.toReal_ofReal hc.1.le]
  have hopt := lemma1_optimality M L μPrior hg_c hlam_pos h_exp hf_tilt htoReal
  refine ⟨lam, ⟨hlam_pos, h_exp, hf_tilt, hkl_eq, hopt.1, hopt.2.1, hopt.2.2⟩, ?_⟩
  rintro lam' ⟨h1, h2, h3, h4, _, _, _⟩
  exact huniq lam' ⟨h1, h2, h3, h4⟩

/-- Under a nondegenerate Gaussian prior `multivariateGaussian ξHat V` (`V.PosDef`) and `n ≠ 0`,
the smoothing loss `smoothingLoss g p.2` of any measurable estimator `g` is never almost
everywhere constant. -/
theorem not_ae_const_smoothingLoss_gaussian {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} (hg : Measurable g) :
    ¬ ∃ a : ℝ, (fun p ↦ smoothingLoss g p.2) =ᵐ[multivariateGaussian ξHat V ⊗ₘ
      nominalTransitionKernel M L] fun _ ↦ a := by
  rintro ⟨a, ha⟩
  let μ₀ := multivariateGaussian ξHat V ⊗ₘ nominalTransitionKernel M L
  have hloss_meas : Measurable (smoothingLoss g) := measurable_smoothingLoss hg
  have ha_snd : smoothingLoss g =ᵐ[μ₀.snd] fun _ ↦ a := by
    rw [Filter.EventuallyEq, ae_iff]
    change μ₀.snd {z | smoothingLoss g z = a}ᶜ = 0
    rw [Measure.snd_apply (measurableSet_eq_fun hloss_meas measurable_const).compl]
    exact ae_iff.mp ha
  rw [show μ₀.snd = multivariateGaussian (jointMean M L ξHat) (jointCov M L V) from
    snd_compProd_nominalTransitionKernel M L ξHat hV.posSemidef] at ha_snd
  let μstd : Measure (EuclideanSpace ℝ (JointIdx L n m)) := multivariateGaussian 0 1
  have h_ac_std : μstd ≪ multivariateGaussian (jointMean M L ξHat) (jointCov M L V) :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian
      0 (jointMean M L ξHat) Matrix.PosDef.one (posDef_jointCov M L hV)
  have ha_std : smoothingLoss g =ᵐ[μstd] fun _ ↦ a := h_ac_std.ae_eq ha_snd
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := AugIdx L n) (κ := Fin m)
  let μ₁ : Measure (EuclideanSpace ℝ (AugIdx L n)) := multivariateGaussian 0 1
  let μ₂ : Measure (EuclideanSpace ℝ (Fin m)) := multivariateGaussian 0 1
  have hprod : μstd.map e = μ₁.prod μ₂ := by
    have hzero :
        (1 : Matrix (JointIdx L n m) (JointIdx L n m) ℝ).submatrix Sum.inl Sum.inr = 0 := by
      ext i j; simp
    have hind : IndepFun (fun z ↦ (e z).1) (fun z ↦ (e z).2) μstd :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0
        Matrix.PosSemidef.one).mpr hzero
    have hlaw := (indepFun_iff_map_prod_eq_prod_map_map
      e.continuous.measurable.fst.aemeasurable
      e.continuous.measurable.snd.aemeasurable).mp hind
    have hfst : μstd.map (fun z ↦ (e z).1) = μ₁ := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (JointIdx L n m)) Matrix.PosSemidef.one
        (Sum.inl : AugIdx L n → JointIdx L n m)
      have h1 : (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦
          WithLp.toLp 2 fun k ↦ z (Sum.inl k)) = fun z ↦ (e z).1 := rfl
      have h2 : WithLp.toLp 2 (fun k : AugIdx L n ↦
          (0 : EuclideanSpace ℝ (JointIdx L n m)) (Sum.inl k)) = 0 := rfl
      have h3 : (1 : Matrix (JointIdx L n m) (JointIdx L n m) ℝ).submatrix Sum.inl Sum.inl = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [h1, h2, h3] at hm
      exact hm
    have hsnd : μstd.map (fun z ↦ (e z).2) = μ₂ := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (JointIdx L n m)) Matrix.PosSemidef.one
        (Sum.inr : Fin m → JointIdx L n m)
      have h1 : (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦
          WithLp.toLp 2 fun k ↦ z (Sum.inr k)) = fun z ↦ (e z).2 := rfl
      have h2 : WithLp.toLp 2 (fun k : Fin m ↦
          (0 : EuclideanSpace ℝ (JointIdx L n m)) (Sum.inr k)) = 0 := rfl
      have h3 : (1 : Matrix (JointIdx L n m) (JointIdx L n m) ℝ).submatrix Sum.inr Sum.inr = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [h1, h2, h3] at hm
      exact hm
    rw [hfst, hsnd] at hlaw
    exact hlaw
  let lossProd : EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ 2⁻¹ * ‖(augH L n).toEuclideanLin (p.1 - g p.2)‖ ^ 2
  have hlossProd_meas : Measurable lossProd := by
    have hH : Measurable (augH L n).toEuclideanLin :=
      (augH L n).toEuclideanLin.continuous_of_finiteDimensional.measurable
    exact ((hH.comp (measurable_fst.sub (hg.comp measurable_snd))).norm.pow_const 2).const_mul 2⁻¹
  have ha_std' : (fun z ↦ lossProd (e z)) =ᵐ[μstd] fun _ ↦ a := by
    filter_upwards [ha_std] with z hz
    have heq : lossProd (e z) = smoothingLoss g z := by
      rw [smoothingLoss_def]
    exact heq.trans hz
  have ha_prod : lossProd =ᵐ[μ₁.prod μ₂] fun _ ↦ a := by
    rw [← hprod, Filter.EventuallyEq, ae_iff]
    change (μstd.map e) {p | lossProd p = a}ᶜ = 0
    rw [Measure.map_apply e.continuous.measurable
      (measurableSet_eq_fun hlossProd_meas measurable_const).compl]
    exact ae_iff.mp ha_std'
  have ha_swap : ∀ᵐ y ∂μ₂, ∀ᵐ ξ ∂μ₁, lossProd (ξ, y) = a :=
    (Measure.ae_ae_comm (p := fun ξ y ↦ lossProd (ξ, y) = a)
      (measurableSet_eq_fun hlossProd_meas measurable_const)).mp
      (Measure.ae_ae_of_ae_prod ha_prod)
  rcases ha_swap.exists with ⟨y₀, hy₀⟩
  have hvol_ac : (volume : Measure (EuclideanSpace ℝ (AugIdx L n))) ≪ μ₁ :=
    volume_absolutelyContinuous_multivariateGaussian 0 Matrix.PosDef.one
  have hy₀_vol : (fun ξ ↦ lossProd (ξ, y₀)) =ᵐ[volume] fun _ ↦ a := hvol_ac.ae_eq hy₀
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (AugIdx L n) ↦ lossProd (ξ, y₀)) := by
    have hH : Continuous (augH L n).toEuclideanLin :=
      (augH L n).toEuclideanLin.continuous_of_finiteDimensional
    have hsub : Continuous (fun ξ : EuclideanSpace ℝ (AugIdx L n) ↦ ξ - g y₀) :=
      continuous_id.sub continuous_const
    exact (((hH.comp hsub).norm.pow 2).const_mul 2⁻¹)
  have hpt : ∀ ξ : EuclideanSpace ℝ (AugIdx L n), lossProd (ξ, y₀) = a :=
    congrFun ((hcont.ae_eq_iff_eq (μ := volume) continuous_const).mp hy₀_vol)
  have ha0 : a = 0 := by
    have h := hpt (g y₀)
    simp only [lossProd, sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at h
    exact h.symm
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let v : EuclideanSpace ℝ (AugIdx L n) := EuclideanSpace.single (Fin.last L, i₀) 1
  have hv_apply : ((augH L n).toEuclideanLin v) i₀ = 1 := by
    have hmul : ((augH L n).toEuclideanLin v).ofLp =
        Matrix.mulVec (augH L n) v.ofLp := rfl
    change ((augH L n).toEuclideanLin v).ofLp i₀ = 1
    rw [hmul, augH_mulVec, blockVec_apply]
    simp [v]
  have hv_norm : 1 ≤ ‖(augH L n).toEuclideanLin v‖ := by
    calc (1 : ℝ) = ‖((augH L n).toEuclideanLin v) i₀‖ := by rw [hv_apply, norm_one]
      _ ≤ ‖(augH L n).toEuclideanLin v‖ := PiLp.norm_apply_le _ i₀
  have hpos := hpt (g y₀ + v)
  simp only [lossProd, add_sub_cancel_left, ha0] at hpos
  nlinarith

/-- Gaussian prior specialization of least-favorable tilting: for `n ≠ 0` and a positive-definite
Gaussian prior `multivariateGaussian ξHat V`, the non-constancy condition holds automatically and
multiplier existence/uniqueness applies to every admissible estimator
`g ∈ admissibleEstimators M L (multivariateGaussian ξHat V) c₀` (`c₀ > 0`). -/
theorem lemma1_gaussian_prior {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)}
    (hg : g ∈ admissibleEstimators M L (multivariateGaussian ξHat V) c₀) :
    let μ₀ := multivariateGaussian ξHat V ⊗ₘ nominalTransitionKernel M L
    ∃ c_max > 0, ∀ c ∈ Set.Ioo 0 c_max,
      ∃! lam : ℝ, 0 < lam ∧
        Integrable (fun p ↦ Real.exp (smoothingLoss g p.2 / lam)) μ₀ ∧
        Integrable (fun p ↦ smoothingLoss g p.2)
          (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) ∧
        klDiv (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) μ₀ = ENNReal.ofReal c ∧
        μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam) ∈
          jointAmbiguitySet M L (multivariateGaussian ξHat V) c ∧
        (∀ μ ∈ jointAmbiguitySet M L (multivariateGaussian ξHat V) c,
          jointObjective μ g ≤
            jointObjective (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) g) ∧
        (∀ μ ∈ jointAmbiguitySet M L (multivariateGaussian ξHat V) c,
          jointObjective μ g =
            jointObjective (μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) g ↔
              μ = μ₀.tilted (fun p ↦ smoothingLoss g p.2 / lam)) :=
  lemma1_existsUnique_multiplier M L (multivariateGaussian ξHat V) hc₀ hg
    (not_ae_const_smoothingLoss_gaussian M L ξHat hV (mem_admissibleEstimators_iff.mp hg).1)

/-! ### 2. Joint-to-Marginal Reduction and Saddle-Point Lifting -/

/-- Tilting a product-space measure by a function depending only on the second coordinate commutes
with taking the second marginal. -/
theorem snd_tilted_comp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) {h : β → ℝ} (hh : Measurable h) :
    (μ.tilted (fun p ↦ h p.2)).snd = μ.snd.tilted h := by
  have hint_eq : ∫ p, Real.exp (h p.2) ∂μ = ∫ b, Real.exp (h b) ∂μ.snd :=
    (integral_map measurable_snd.aemeasurable
      (Real.measurable_exp.comp hh).aestronglyMeasurable).symm
  ext s hs
  rw [Measure.snd_apply hs, tilted_apply' _ _ (measurable_snd hs), tilted_apply' _ _ hs, hint_eq]
  have hmeas : Measurable (fun b ↦
      ENNReal.ofReal (Real.exp (h b) / ∫ y, Real.exp (h y) ∂μ.snd)) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp hh).div_const _)
  exact (setLIntegral_map hs hmeas measurable_snd).symm

/-- Tilting a product-space probability measure by a function depending only on the second
coordinate preserves KL divergence with respect to the base measure. -/
theorem klDiv_tilted_comp_snd_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] {h : β → ℝ} (hh : Measurable h)
    (h_exp : Integrable (fun b ↦ Real.exp (h b)) μ.snd)
    (h_int : Integrable h (μ.snd.tilted h)) :
    klDiv (μ.tilted (fun p ↦ h p.2)) μ = klDiv (μ.snd.tilted h) μ.snd := by
  have h_exp_joint : Integrable (fun p ↦ Real.exp (h p.2)) μ :=
    (integrable_map_measure (Real.measurable_exp.comp hh).aestronglyMeasurable
      measurable_snd.aemeasurable).mp h_exp
  have h_int_joint : Integrable (fun p ↦ h p.2) (μ.tilted (fun p ↦ h p.2)) := by
    rw [← snd_tilted_comp_snd μ hh] at h_int
    exact (integrable_map_measure hh.aestronglyMeasurable measurable_snd.aemeasurable).mp h_int
  have h_exp1 : Integrable (fun p ↦ Real.exp (h p.2 / 1)) μ := by simpa using h_exp_joint
  have h_int1 : Integrable (fun p ↦ h p.2) (μ.tilted (fun p ↦ h p.2 / 1)) := by
    simpa using h_int_joint
  have h_exp2 : Integrable (fun b ↦ Real.exp (h b / 1)) μ.snd := by simpa using h_exp
  have h_int2 : Integrable h (μ.snd.tilted (fun b ↦ h b / 1)) := by simpa using h_int
  have hne1 : klDiv (μ.tilted (fun p ↦ h p.2)) μ ≠ ⊤ := by
    simpa using klDiv_tilted_self_ne_top h_exp1 h_int1
  have hne2 : klDiv (μ.snd.tilted h) μ.snd ≠ ⊤ := by
    simpa using klDiv_tilted_self_ne_top h_exp2 h_int2
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
  congr 1
  have h1 : (klDiv (μ.tilted (fun p ↦ h p.2)) μ).toReal =
      ∫ p, h p.2 ∂(μ.tilted (fun p ↦ h p.2)) - Real.log (∫ p, Real.exp (h p.2) ∂μ) := by
    simpa using toReal_klDiv_tilted_self_eq h_exp1 h_int1
  have h2 : (klDiv (μ.snd.tilted h) μ.snd).toReal =
      ∫ b, h b ∂(μ.snd.tilted h) - Real.log (∫ b, Real.exp (h b) ∂μ.snd) := by
    simpa using toReal_klDiv_tilted_self_eq h_exp2 h_int2
  rw [h1, h2]
  have hint_h : ∫ p, h p.2 ∂(μ.tilted (fun p ↦ h p.2)) = ∫ b, h b ∂(μ.snd.tilted h) := by
    rw [← snd_tilted_comp_snd μ hh, Measure.snd]
    exact (integral_map measurable_snd.aemeasurable hh.aestronglyMeasurable).symm
  have hint_exp : ∫ p, Real.exp (h p.2) ∂μ = ∫ b, Real.exp (h b) ∂μ.snd :=
    (integral_map measurable_snd.aemeasurable
      (Real.measurable_exp.comp hh).aestronglyMeasurable).symm
  rw [hint_h, hint_exp]

/-- Data processing for the ambiguity sets: the `z_t`-marginal of any joint measure in
`jointAmbiguitySet M L μPrior c` belongs to `marginalAmbiguitySet M L μPrior c`. -/
theorem snd_mem_marginalAmbiguitySet {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))} [IsProbabilityMeasure μPrior] {c : ℝ}
    {μ : Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m))}
    (hμ : μ ∈ jointAmbiguitySet M L μPrior c) :
    μ.snd ∈ marginalAmbiguitySet M L μPrior c := by
  rcases mem_jointAmbiguitySet_iff.mp hμ with ⟨hμ_prob, hμ_le⟩
  rw [mem_marginalAmbiguitySet_iff]
  refine ⟨Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable |>.mpr hμ_prob, ?_⟩
  exact (klDiv_map_le μ (μPrior ⊗ₘ nominalTransitionKernel M L) measurable_snd).trans hμ_le

private lemma klDiv_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν measurable_swap) ?_
  have h := klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap
  simpa [Measure.map_map measurable_swap measurable_swap] using h

/-- Every marginal measure `ν ∈ marginalAmbiguitySet M L μPrior c` lifts via the backward
conditional kernel of the nominal joint measure to a joint measure
`μ ∈ jointAmbiguitySet M L μPrior c` with `μ.snd = ν`. -/
theorem exists_lift_mem_jointAmbiguitySet {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))} [IsProbabilityMeasure μPrior] {c : ℝ}
    {ν : Measure (EuclideanSpace ℝ (JointIdx L n m))}
    (hν : ν ∈ marginalAmbiguitySet M L μPrior c) :
    ∃ μ ∈ jointAmbiguitySet M L μPrior c, μ.snd = ν := by
  rcases mem_marginalAmbiguitySet_iff.mp hν with ⟨hν_prob, hν_le⟩
  let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
  let κ := (μ₀.map Prod.swap).condKernel
  let μ := ν.swapCompProd κ
  have hμ₀_dis : μ₀.snd.swapCompProd κ = μ₀ := Measure.swapCompProd_snd_condKernel μ₀
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [show μ = (ν ⊗ₘ κ).map Prod.swap from Measure.swapCompProd_def ν κ]
    exact Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable |>.mpr inferInstance
  have hμ_kl : klDiv μ μ₀ ≤ ENNReal.ofReal c := by
    calc klDiv μ μ₀ = klDiv (ν.swapCompProd κ) (μ₀.snd.swapCompProd κ) := by rw [hμ₀_dis]
      _ = klDiv ((ν ⊗ₘ κ).map Prod.swap) ((μ₀.snd ⊗ₘ κ).map Prod.swap) := by
          rw [Measure.swapCompProd_def, Measure.swapCompProd_def]
      _ = klDiv (ν ⊗ₘ κ) (μ₀.snd ⊗ₘ κ) := klDiv_map_swap (ν ⊗ₘ κ) (μ₀.snd ⊗ₘ κ)
      _ = klDiv ν μ₀.snd + ∫⁻ z, klDiv (κ z) (κ z) ∂ν :=
          TauCeti.klDiv_compProd_eq_add_lintegral
      _ = klDiv ν μ₀.snd := by simp [klDiv_self]
      _ ≤ ENNReal.ofReal c := hν_le
  exact ⟨μ, mem_jointAmbiguitySet_iff.mpr ⟨hμ_prob, hμ_kl⟩, Measure.snd_swapCompProd ν κ⟩

/-- The joint and marginal admissible estimator classes coincide. -/
theorem admissibleEstimators_eq_marginalAdmissibleEstimators {n m : ℕ} (M : StateSpaceModel n m)
    (L : ℕ) (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) [IsProbabilityMeasure μPrior]
    (c : ℝ) :
    admissibleEstimators M L μPrior c = marginalAdmissibleEstimators M L μPrior c := by
  ext g
  simp only [mem_admissibleEstimators_iff, mem_marginalAdmissibleEstimators_iff]
  constructor
  · rintro ⟨hg, hint⟩
    refine ⟨hg, fun ν hν ↦ ?_⟩
    rcases exists_lift_mem_jointAmbiguitySet M L hν with ⟨μ, hμ, rfl⟩
    exact (integrable_map_measure (measurable_smoothingLoss hg).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr (hint μ hμ)
  · rintro ⟨hg, hint⟩
    refine ⟨hg, fun μ hμ ↦ ?_⟩
    exact (integrable_map_measure (measurable_smoothingLoss hg).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (hint μ.snd (snd_mem_marginalAmbiguitySet M L hμ))

/-- Joint-to-marginal saddle-point lifting: any saddle point `(g₀, ν₀)` on
`(marginalAdmissibleEstimators, marginalAmbiguitySet)` whose least-favorable marginal `ν₀` is an
exponential tilt of `(μPrior ⊗ₘ nominalTransitionKernel M L).snd` at KL boundary `c` lifts to a
saddle point `(g₀, μ_star)` on `(admissibleEstimators, jointAmbiguitySet)` with the same marginal
`ν₀` and the same KL divergence `c`. -/
theorem marginalAmbiguitySet_lift_saddle {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) [IsProbabilityMeasure μPrior] {c : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} {lam : ℝ}
    (hg₀ : g₀ ∈ marginalAdmissibleEstimators M L μPrior c)
    (h_exp : Integrable (fun z ↦ Real.exp (smoothingLoss g₀ z / lam))
      (μPrior ⊗ₘ nominalTransitionKernel M L).snd)
    (h_kl : klDiv
      ((μPrior ⊗ₘ nominalTransitionKernel M L).snd.tilted (fun z ↦ smoothingLoss g₀ z / lam))
      (μPrior ⊗ₘ nominalTransitionKernel M L).snd = ENNReal.ofReal c)
    (h_max : ∀ ν ∈ marginalAmbiguitySet M L μPrior c,
      marginalObjective ν g₀ ≤
        marginalObjective
          ((μPrior ⊗ₘ nominalTransitionKernel M L).snd.tilted
            (fun z ↦ smoothingLoss g₀ z / lam)) g₀)
    (h_min : ∀ g ∈ marginalAdmissibleEstimators M L μPrior c,
      marginalObjective
        ((μPrior ⊗ₘ nominalTransitionKernel M L).snd.tilted
          (fun z ↦ smoothingLoss g₀ z / lam)) g₀ ≤
        marginalObjective
          ((μPrior ⊗ₘ nominalTransitionKernel M L).snd.tilted
            (fun z ↦ smoothingLoss g₀ z / lam)) g) :
    let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
    let ν₀ := μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam)
    let μ_star := μ₀.tilted (fun p ↦ smoothingLoss g₀ p.2 / lam)
    g₀ ∈ admissibleEstimators M L μPrior c ∧
      μ_star ∈ jointAmbiguitySet M L μPrior c ∧
      μ_star.snd = ν₀ ∧
      klDiv μ_star μ₀ = ENNReal.ofReal c ∧
      (∀ μ ∈ jointAmbiguitySet M L μPrior c, jointObjective μ g₀ ≤ jointObjective μ_star g₀) ∧
      (∀ g ∈ admissibleEstimators M L μPrior c,
        jointObjective μ_star g₀ ≤ jointObjective μ_star g) := by
  let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
  let ν₀ := μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam)
  let μ_star := μ₀.tilted (fun p ↦ smoothingLoss g₀ p.2 / lam)
  rcases mem_marginalAdmissibleEstimators_iff.mp hg₀ with ⟨hg₀_meas, hg₀_int⟩
  have hh_meas : Measurable (fun z ↦ smoothingLoss g₀ z / lam) :=
    (measurable_smoothingLoss hg₀_meas).div_const lam
  have hν₀_prob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_tilted h_exp
  have hν₀_mem : ν₀ ∈ marginalAmbiguitySet M L μPrior c :=
    mem_marginalAmbiguitySet_iff.mpr ⟨hν₀_prob, h_kl.le⟩
  have hν₀_int : Integrable (fun z ↦ smoothingLoss g₀ z / lam) ν₀ :=
    (hg₀_int ν₀ hν₀_mem).div_const lam
  have h_exp_joint : Integrable (fun p ↦ Real.exp (smoothingLoss g₀ p.2 / lam)) μ₀ :=
    (integrable_map_measure (Real.measurable_exp.comp hh_meas).aestronglyMeasurable
      measurable_snd.aemeasurable).mp h_exp
  have hμ_star_prob : IsProbabilityMeasure μ_star := isProbabilityMeasure_tilted h_exp_joint
  have h_snd_eq : μ_star.snd = ν₀ :=
    snd_tilted_comp_snd μ₀ (h := fun z ↦ smoothingLoss g₀ z / lam) hh_meas
  have h_kl_eq : klDiv μ_star μ₀ = ENNReal.ofReal c := by
    rw [klDiv_tilted_comp_snd_eq μ₀ (h := fun z ↦ smoothingLoss g₀ z / lam) hh_meas h_exp hν₀_int,
      h_kl]
  have heq_G := admissibleEstimators_eq_marginalAdmissibleEstimators M L μPrior c
  have hg₀_adm : g₀ ∈ admissibleEstimators M L μPrior c := by
    rw [heq_G]; exact hg₀
  refine ⟨hg₀_adm, mem_jointAmbiguitySet_iff.mpr ⟨hμ_star_prob, h_kl_eq.le⟩,
    h_snd_eq, h_kl_eq, ?_, ?_⟩
  · intro μ hμ
    rw [jointObjective_eq_marginalObjective_snd μ hg₀_meas,
      jointObjective_eq_marginalObjective_snd μ_star hg₀_meas, h_snd_eq]
    exact h_max μ.snd (snd_mem_marginalAmbiguitySet M L hμ)
  · intro g hg
    have hg_meas := (mem_admissibleEstimators_iff.mp hg).1
    have hg_marg : g ∈ marginalAdmissibleEstimators M L μPrior c := by
      rw [← heq_G]; exact hg
    rw [jointObjective_eq_marginalObjective_snd μ_star hg₀_meas,
      jointObjective_eq_marginalObjective_snd μ_star hg_meas, h_snd_eq]
    exact h_min g hg_marg

end Papers.arxiv_2210_16802
