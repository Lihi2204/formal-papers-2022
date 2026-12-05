module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00200.MultiSourceFusion

import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 3.2: Incremental Efficiency Gain from Additional External Studies (Remark 1)

Formalization of Remark 1 (`\label{remark:multi-source}`, `EFusion.tex` lines 523–532;
`Supp-EFusion.tex` lines 1010–1030) of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao,
*"Semiparametric Efficient Fusion of Individual Data and Summary Statistics"*
(`arXiv:2210.00200v7`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `augStudyIndex`, `augSigmaEquiv`, `augExternalCov`, `augSampleRatio`, `augInfluence`:
  augmentation of an $S$-study collection indexed by `𝒮` with an $(S+1)$-th study via `Option 𝒮`.
* `gaussianNoiseCoord`, `liftInternalL2`, `liftGaussianNoiseL2`, `noisyInfluenceL2`,
  `noisyProjectionResidual`, `multiSourceProjResidual`: genuine product-space $L^2$ construction
  on $P_0 \otimes N(0, \Sigma_{[S]})$ defining the residual $e_{S+1}$ of projecting
  $\eta_{\mathrm{e}, S+1}$ onto $\mathrm{span}(\eta_{\mathrm{e}, [S]} + \epsilon_{[S]})$.

## Main results

* `l2InnerMatrix_phi_multiSourceProjResidual`, `l2CovMatrix_multiSourceProjResidual`:
  exact covariance identities for $E(\phi_{\mathrm{e}} e_{S+1}^\T)$ and $E(e_{S+1} e_{S+1}^\T)$.
* `l2CovMatrix_noisyProjectionResidual_eq_multiSourceEfficiencyBound`,
  `l2CovMatrix_noisyProjectionResidual_aug_eq_multiSourceEfficiencyBound`:
  residual-covariance interpretations of $B_{[S]}$ and $B_{[S+1]}$ (`Supp-EFusion.tex` line 1023).
* `multiSourceEfficiencyBound_sub_aug_eq`, `posSemidef_multiSourceEfficiencyBound_sub_aug`,
  `multiSourceEfficiencyBound_eq_aug_iff`: exact incremental efficiency-gain identity
  (Remark 1, `\eqref{efficiency bound reduction}`), Loewner monotonicity, and zero-gain criterion.
* `exists_multiSourceGain_nonvacuity_witness`: explicit non-degenerate witness on `Bool`
  ($S = 1 \to S + 1 = 2$) with strictly positive definite gain $B_{[1]} - B_{[2]} \succ 0$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. Augmenting an $S$-Study Collection with an $(S+1)$-th Study (`Option 𝒮`) -/

section AugmentedMultiSource

universe u
variable {𝒮 : Type*} {J : 𝒮 → Type u} {J_new : Type u}

/-- Augmented per-study coordinate index family on `Option 𝒮`: `J s` on `some s`, `J_new` on
`none`. -/
@[expose] def augStudyIndex (J : 𝒮 → Type u) (J_new : Type u) : Option 𝒮 → Type u
  | some s => J s
  | none => J_new

/-- `Fintype` instance on each fiber of `augStudyIndex`. -/
instance instFintypeAugStudyIndex [hJ : ∀ s, Fintype (J s)] [hnew : Fintype J_new] :
    (o : Option 𝒮) → Fintype (augStudyIndex J J_new o)
  | some s => hJ s
  | none => hnew

/-- `DecidableEq` instance on each fiber of `augStudyIndex`. -/
instance instDecidableEqAugStudyIndex [hJ : ∀ s, DecidableEq (J s)] [hnew : DecidableEq J_new] :
    (o : Option 𝒮) → DecidableEq (augStudyIndex J J_new o)
  | some s => hJ s
  | none => hnew

/-- Canonical equivalence splitting `Σ o : Option 𝒮, augStudyIndex J J_new o` into existing study
coordinates `Σ s : 𝒮, J s` and new study coordinates `J_new`. -/
def augSigmaEquiv (J : 𝒮 → Type u) (J_new : Type u) :
    (Σ o : Option 𝒮, augStudyIndex J J_new o) ≃ (Σ s : 𝒮, J s) ⊕ J_new where
  toFun | ⟨some s, j⟩ => Sum.inl ⟨s, j⟩ | ⟨none, j⟩ => Sum.inr j
  invFun | Sum.inl ⟨s, j⟩ => ⟨some s, j⟩ | Sum.inr j => ⟨none, j⟩
  left_inv | ⟨some _, _⟩ => rfl | ⟨none, _⟩ => rfl
  right_inv | Sum.inl ⟨_, _⟩ => rfl | Sum.inr _ => rfl

/-- Evaluation of `augSigmaEquiv` on an existing study coordinate. -/
@[simp] theorem augSigmaEquiv_some (s : 𝒮) (j : J s) :
    augSigmaEquiv J J_new ⟨some s, j⟩ = Sum.inl ⟨s, j⟩ := by rfl

/-- Evaluation of `augSigmaEquiv` on a new study coordinate. -/
@[simp] theorem augSigmaEquiv_none (j : J_new) :
    augSigmaEquiv J J_new ⟨none, j⟩ = Sum.inr j := by rfl

/-- Inverse evaluation of `augSigmaEquiv` on `Sum.inl`. -/
@[simp] theorem augSigmaEquiv_symm_inl (p : Σ s : 𝒮, J s) :
    (augSigmaEquiv J J_new).symm (Sum.inl p) = ⟨some p.1, p.2⟩ := by rfl

/-- Inverse evaluation of `augSigmaEquiv` on `Sum.inr`. -/
@[simp] theorem augSigmaEquiv_symm_inr (j : J_new) :
    (augSigmaEquiv J J_new).symm (Sum.inr j) = ⟨none, j⟩ := by rfl

/-- Augmented per-study external covariance family on `Option 𝒮`. -/
def augExternalCov (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (S_new : Matrix J_new J_new ℝ) :
    (o : Option 𝒮) → Matrix (augStudyIndex J J_new o) (augStudyIndex J J_new o) ℝ
  | some s => S_ext s
  | none => S_new

/-- Evaluation of `augExternalCov` on `some s`. -/
@[simp] theorem augExternalCov_some (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ)
    (S_new : Matrix J_new J_new ℝ) (s : 𝒮) : augExternalCov S_ext S_new (some s) = S_ext s := by
  rfl

/-- Evaluation of `augExternalCov` on `none`. -/
@[simp] theorem augExternalCov_none (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ)
    (S_new : Matrix J_new J_new ℝ) : augExternalCov S_ext S_new none = S_new := by rfl

/-- Positive semidefiniteness propagates to `augExternalCov`. -/
theorem posSemidef_augExternalCov_forall {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ}
    {S_new : Matrix J_new J_new ℝ} (hS : ∀ s, (S_ext s).PosSemidef) (hS_new : S_new.PosSemidef) :
    ∀ o, (augExternalCov S_ext S_new o).PosSemidef
  | some s => hS s
  | none => hS_new

/-- Augmented per-study sample-size ratio family on `Option 𝒮`. -/
def augSampleRatio (ρ : 𝒮 → ℝ) (ρ_new : ℝ) : Option 𝒮 → ℝ
  | some s => ρ s
  | none => ρ_new

/-- Evaluation of `augSampleRatio` on `some s`. -/
@[simp] theorem augSampleRatio_some (ρ : 𝒮 → ℝ) (ρ_new : ℝ) (s : 𝒮) :
    augSampleRatio ρ ρ_new (some s) = ρ s := by rfl

/-- Evaluation of `augSampleRatio` on `none`. -/
@[simp] theorem augSampleRatio_none (ρ : 𝒮 → ℝ) (ρ_new : ℝ) :
    augSampleRatio ρ ρ_new none = ρ_new := by rfl

/-- Positivity propagates to `augSampleRatio`. -/
theorem augSampleRatio_pos_forall {ρ : 𝒮 → ℝ} {ρ_new : ℝ} (hρ : ∀ s, 0 < ρ s) (hρ_new : 0 < ρ_new) :
    ∀ o, 0 < augSampleRatio ρ ρ_new o
  | some s => hρ s
  | none => hρ_new

/-- Augmented internal efficient influence function family $\eta_{\mathrm{e}, [S+1]}$ stacking
$\eta_{\mathrm{e}, [S]}$ on `some s` and $\eta_{\mathrm{e}, S+1}$ on `none`. -/
def augInfluence {𝒵 : Type*} [MeasurableSpace 𝒵] {P₀ : Measure 𝒵}
    (η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀) (η_new : J_new → Lp ℝ 2 P₀) :
    (Σ o : Option 𝒮, augStudyIndex J J_new o) → Lp ℝ 2 P₀
  | ⟨some s, j⟩ => η_S ⟨s, j⟩
  | ⟨none, j⟩ => η_new j

/-- Evaluation of `augInfluence` on `some s`. -/
@[simp] theorem augInfluence_some {𝒵 : Type*} [MeasurableSpace 𝒵] {P₀ : Measure 𝒵}
    (η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀) (η_new : J_new → Lp ℝ 2 P₀) (s : 𝒮) (j : J s) :
    augInfluence η_S η_new ⟨some s, j⟩ = η_S ⟨s, j⟩ := by rfl

/-- Evaluation of `augInfluence` on `none`. -/
@[simp] theorem augInfluence_none {𝒵 : Type*} [MeasurableSpace 𝒵] {P₀ : Measure 𝒵}
    (η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀) (η_new : J_new → Lp ℝ 2 P₀) (j : J_new) :
    augInfluence η_S η_new ⟨none, j⟩ = η_new j := by rfl

end AugmentedMultiSource

/-! ### 2. Product-Space Gaussian Noise and Genuine $L^2$-Projection Residual -/

section ProductSpaceProjection

variable {𝒵 I K : Type*} [MeasurableSpace 𝒵] [Fintype K] [DecidableEq K]

private lemma memLp_eval_multivariateGaussian (S_noise : Matrix K K ℝ) (k : K) :
    MemLp (fun x : EuclideanSpace ℝ K ↦ x.ofLp k) 2 (multivariateGaussian 0 S_noise) := by
  by_cases hS : S_noise.PosSemidef
  · exact (memLp_id_gaussianReal (μ := (0 : EuclideanSpace ℝ K).ofLp k)
      (v := (S_noise k k).toNNReal) 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hS)
  · rw [multivariateGaussian_of_not_posSemidef 0 hS]; exact memLp_dirac (by simp)

/-- Coordinate random variable $\epsilon_k \in L^2(N(0, \Sigma))$ of a centered Gaussian vector
$\epsilon \sim N(0, \Sigma)$. -/
noncomputable def gaussianNoiseCoord (S_noise : Matrix K K ℝ) (k : K) :
    Lp ℝ 2 (multivariateGaussian 0 S_noise) :=
  (memLp_eval_multivariateGaussian S_noise k).toLp _

/-- Almost-everywhere evaluation of `gaussianNoiseCoord`. -/
theorem gaussianNoiseCoord_ae_eq (S_noise : Matrix K K ℝ) (k : K) :
    gaussianNoiseCoord S_noise k =ᵐ[multivariateGaussian 0 S_noise]
      fun x : EuclideanSpace ℝ K ↦ x.ofLp k :=
  (memLp_eval_multivariateGaussian S_noise k).coeFn_toLp

/-- Centeredness of `gaussianNoiseCoord`: $E(\epsilon_k) = 0$. -/
theorem integral_gaussianNoiseCoord (S_noise : Matrix K K ℝ) (k : K) :
    ∫ x, gaussianNoiseCoord S_noise k x ∂multivariateGaussian 0 S_noise = 0 := by
  rw [integral_congr_ae (gaussianNoiseCoord_ae_eq S_noise k)]
  simpa only [PiLp.zero_apply] using
    TauCeti.Probability.integral_eval_multivariateGaussian 0 S_noise k

/-- Covariance identity $E(\epsilon \epsilon^\T) = \Sigma$ for $\epsilon \sim N(0, \Sigma)$
when $\Sigma \succeq 0$. -/
theorem l2CovMatrix_gaussianNoiseCoord {S_noise : Matrix K K ℝ} (hS : S_noise.PosSemidef) :
    l2CovMatrix (multivariateGaussian 0 S_noise) (gaussianNoiseCoord S_noise) = S_noise := by
  ext k₁ k₂; rw [l2CovMatrix_apply, L2.inner_def]
  have hae : (fun x ↦ ⟪gaussianNoiseCoord S_noise k₁ x, gaussianNoiseCoord S_noise k₂ x⟫_ℝ) =ᵐ[
      multivariateGaussian 0 S_noise] fun x ↦ x.ofLp k₁ * x.ofLp k₂ := by
    filter_upwards [gaussianNoiseCoord_ae_eq S_noise k₁, gaussianNoiseCoord_ae_eq S_noise k₂] with
      x hx₁ hx₂
    simp only [hx₁, hx₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  have hcov := covariance_eq_sub (memLp_eval_multivariateGaussian S_noise k₁)
    (memLp_eval_multivariateGaussian S_noise k₂)
  rw [covariance_eval_multivariateGaussian hS k₁ k₂] at hcov
  have hm (k : K) : ∫ x, x.ofLp k ∂multivariateGaussian 0 S_noise = 0 := by
    simpa only [PiLp.zero_apply] using
      TauCeti.Probability.integral_eval_multivariateGaussian 0 S_noise k
  simp only [Pi.mul_apply, hm, mul_zero, sub_zero] at hcov; exact hcov.symm

/-- Isometric embedding $L^2(P_0) \hookrightarrow L^2(P_0 \otimes N(0, \Sigma))$ lifting $f(Z)$ to
$(Z, \epsilon) \mapsto f(Z)$. -/
noncomputable def liftInternalL2 (P₀ : Measure 𝒵) (S_noise : Matrix K K ℝ) :
    Lp ℝ 2 P₀ →ₗᵢ[ℝ] Lp ℝ 2 (P₀.prod (multivariateGaussian 0 S_noise)) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

/-- Almost-everywhere evaluation of `liftInternalL2`. -/
theorem liftInternalL2_ae_eq (P₀ : Measure 𝒵) (S_noise : Matrix K K ℝ) (f : Lp ℝ 2 P₀) :
    liftInternalL2 P₀ S_noise f =ᵐ[P₀.prod (multivariateGaussian 0 S_noise)] fun z ↦ f z.1 :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_fst

/-- `liftInternalL2` preserves $L^2$ inner products. -/
theorem inner_liftInternalL2 (P₀ : Measure 𝒵) (S_noise : Matrix K K ℝ) (f g : Lp ℝ 2 P₀) :
    ⟪liftInternalL2 P₀ S_noise f, liftInternalL2 P₀ S_noise g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (liftInternalL2 P₀ S_noise).inner_map_map f g

/-- Lifted external Gaussian noise coordinate $(Z, \epsilon) \mapsto \epsilon_k$ in
$L^2(P_0 \otimes N(0, \Sigma))$. -/
noncomputable def liftGaussianNoiseL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (k : K) : Lp ℝ 2 (P₀.prod (multivariateGaussian 0 S_noise)) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.snd measurePreserving_snd (gaussianNoiseCoord S_noise k)

/-- Almost-everywhere evaluation of `liftGaussianNoiseL2`. -/
theorem liftGaussianNoiseL2_ae_eq (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (k : K) :
    liftGaussianNoiseL2 P₀ S_noise k =ᵐ[P₀.prod (multivariateGaussian 0 S_noise)]
      fun z ↦ gaussianNoiseCoord S_noise k z.2 :=
  Lp.coeFn_compMeasurePreserving (gaussianNoiseCoord S_noise k) measurePreserving_snd

/-- Independence orthogonality $E(f(Z)\,\epsilon_k) = 0$ on $P_0 \otimes N(0, \Sigma)$. -/
theorem inner_liftInternalL2_liftGaussianNoiseL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (f : Lp ℝ 2 P₀) (k : K) :
    ⟪liftInternalL2 P₀ S_noise f, liftGaussianNoiseL2 P₀ S_noise k⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun z : 𝒵 × EuclideanSpace ℝ K ↦
      ⟪liftInternalL2 P₀ S_noise f z, liftGaussianNoiseL2 P₀ S_noise k z⟫_ℝ) =ᵐ[
      P₀.prod (multivariateGaussian 0 S_noise)]
      fun z ↦ f z.1 * gaussianNoiseCoord S_noise k z.2 := by
    filter_upwards [liftInternalL2_ae_eq P₀ S_noise f, liftGaussianNoiseL2_ae_eq P₀ S_noise k]
      with z hz₁ hz₂
    simp only [hz₁, hz₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_prod_mul, integral_gaussianNoiseCoord, mul_zero]

/-- Covariance of lifted Gaussian noise equals $\Sigma$ when $\Sigma \succeq 0$. -/
theorem l2CovMatrix_liftGaussianNoiseL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_noise : Matrix K K ℝ} (hS : S_noise.PosSemidef) :
    l2CovMatrix (P₀.prod (multivariateGaussian 0 S_noise)) (liftGaussianNoiseL2 P₀ S_noise) =
      S_noise := by
  refine Eq.trans ?_ (l2CovMatrix_gaussianNoiseCoord hS)
  ext k₁ k₂
  exact (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Prod.snd
    (measurePreserving_snd (μ := P₀) (ν := multivariateGaussian 0 S_noise))).inner_map_map
    (gaussianNoiseCoord S_noise k₁) (gaussianNoiseCoord S_noise k₂)

/-- Noisy influence vector $\eta(Z) + \epsilon$ on $P_0 \otimes N(0, \Sigma)$. -/
noncomputable def noisyInfluenceL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (η : K → Lp ℝ 2 P₀) :
    K → Lp ℝ 2 (P₀.prod (multivariateGaussian 0 S_noise)) :=
  fun k ↦ liftInternalL2 P₀ S_noise (η k) + liftGaussianNoiseL2 P₀ S_noise k

/-- Cross-covariance $E(u (\eta + \epsilon)^\T) = E(u \eta^\T)$. -/
theorem l2InnerMatrix_liftInternalL2_noisyInfluenceL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (u : I → Lp ℝ 2 P₀) (η : K → Lp ℝ 2 P₀) :
    l2InnerMatrix (P₀.prod (multivariateGaussian 0 S_noise))
      (liftInternalL2 P₀ S_noise ∘ u) (noisyInfluenceL2 P₀ S_noise η) = l2InnerMatrix P₀ u η := by
  ext i k
  simp only [l2InnerMatrix_apply, Function.comp_apply, noisyInfluenceL2, inner_add_right,
    inner_liftInternalL2, inner_liftInternalL2_liftGaussianNoiseL2, add_zero]

/-- Covariance identity $E((\eta + \epsilon)(\eta + \epsilon)^\T) = \Sigma + E(\eta \eta^\T)$. -/
theorem l2CovMatrix_noisyInfluenceL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_noise : Matrix K K ℝ} (hS : S_noise.PosSemidef) (η : K → Lp ℝ 2 P₀) :
    l2CovMatrix (P₀.prod (multivariateGaussian 0 S_noise)) (noisyInfluenceL2 P₀ S_noise η) =
      S_noise + l2CovMatrix P₀ η := by
  have hadd : noisyInfluenceL2 P₀ S_noise η =
      (fun k ↦ liftInternalL2 P₀ S_noise (η k)) + liftGaussianNoiseL2 P₀ S_noise := rfl
  have hcovL : l2CovMatrix (P₀.prod (multivariateGaussian 0 S_noise))
      (fun k ↦ liftInternalL2 P₀ S_noise (η k)) = l2CovMatrix P₀ η := by
    ext k₁ k₂; exact inner_liftInternalL2 P₀ S_noise (η k₁) (η k₂)
  rw [hadd, l2CovMatrix_add_of_inner_eq_zero _ fun k₁ k₂ ↦
      inner_liftInternalL2_liftGaussianNoiseL2 P₀ S_noise (η k₁) k₂,
    hcovL, l2CovMatrix_liftGaussianNoiseL2 P₀ hS, add_comm]

/-- Orthogonal projection residual of $u \in L^2(P_0)^I$ onto $\mathrm{span}(\eta + \epsilon)$ in
$L^2(P_0 \otimes N(0, \Sigma))$:
$u - E(u\eta^\T)\{\Sigma + E(\eta\eta^\T)\}^{-1}(\eta + \epsilon)$. -/
noncomputable def noisyProjectionResidual (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (u : I → Lp ℝ 2 P₀) (η : K → Lp ℝ 2 P₀) :
    I → Lp ℝ 2 (P₀.prod (multivariateGaussian 0 S_noise)) :=
  fun i ↦ liftInternalL2 P₀ S_noise (u i) -
    ∑ k : K, (l2InnerMatrix P₀ u η * (S_noise + l2CovMatrix P₀ η)⁻¹) i k •
      noisyInfluenceL2 P₀ S_noise η k

/-- Coordinate expansion of `noisyProjectionResidual`. -/
theorem noisyProjectionResidual_apply (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) (u : I → Lp ℝ 2 P₀) (η : K → Lp ℝ 2 P₀) (i : I) :
    noisyProjectionResidual P₀ S_noise u η i = liftInternalL2 P₀ S_noise (u i) -
      ∑ k : K, (l2InnerMatrix P₀ u η * (S_noise + l2CovMatrix P₀ η)⁻¹) i k •
        noisyInfluenceL2 P₀ S_noise η k := by rfl

/-- Identification of `noisyProjectionResidual` with `knownBetaInfluence` on
$P_0 \otimes N(0, \Sigma)$ whenever $\Sigma \succeq 0$. -/
theorem noisyProjectionResidual_eq_knownBetaInfluence (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_noise : Matrix K K ℝ} (hS : S_noise.PosSemidef) (u : I → Lp ℝ 2 P₀) (η : K → Lp ℝ 2 P₀) :
    noisyProjectionResidual P₀ S_noise u η =
      knownBetaInfluence (P₀.prod (multivariateGaussian 0 S_noise))
        (liftInternalL2 P₀ S_noise ∘ u) (noisyInfluenceL2 P₀ S_noise η) := by
  ext i : 1
  simp only [noisyProjectionResidual_apply, knownBetaInfluence_apply, knownBetaGainMatrix_def,
    l2InnerMatrix_liftInternalL2_noisyInfluenceL2, l2CovMatrix_noisyInfluenceL2 P₀ hS,
    Function.comp_apply]

/-- Hilbert-space projection characterization of `noisyProjectionResidual`: $u - r$ lies in
$\mathrm{span}(\eta + \epsilon)$ and $r \perp \mathrm{span}(\eta + \epsilon)$. -/
theorem noisyProjectionResidual_isOrthogonalProjection (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_noise : Matrix K K ℝ} (hS : S_noise.PosSemidef) (u : I → Lp ℝ 2 P₀) {η : K → Lp ℝ 2 P₀}
    (hD : (S_noise + l2CovMatrix P₀ η).PosDef) (i : I) :
    liftInternalL2 P₀ S_noise (u i) - noisyProjectionResidual P₀ S_noise u η i ∈
        Submodule.span ℝ (Set.range (noisyInfluenceL2 P₀ S_noise η)) ∧
      ∀ v ∈ Submodule.span ℝ (Set.range (noisyInfluenceL2 P₀ S_noise η)),
        ⟪noisyProjectionResidual P₀ S_noise u η i, v⟫_ℝ = 0 := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [noisyProjectionResidual_apply, sub_sub_cancel]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have horth := l2InnerMatrix_knownBetaInfluence_right (liftInternalL2 P₀ S_noise ∘ u)
      ((l2CovMatrix_noisyInfluenceL2 P₀ hS η).symm ▸ hD)
    rw [← noisyProjectionResidual_eq_knownBetaInfluence P₀ hS u η] at horth
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv
    rintro _ ⟨k, rfl⟩
    simpa only [l2InnerMatrix_apply, Matrix.zero_apply] using congrFun (congrFun horth i) k

/-- Cross-covariance formula between $u$ and the projection residual of $w$ onto
$\mathrm{span}(\eta + \epsilon)$ on $P_0 \otimes N(0, \Sigma)$. -/
theorem l2InnerMatrix_liftInternalL2_noisyProjectionResidual {I₁ I₂ : Type*} (P₀ : Measure 𝒵)
    [IsProbabilityMeasure P₀] {S_noise : Matrix K K ℝ} (u : I₁ → Lp ℝ 2 P₀) (w : I₂ → Lp ℝ 2 P₀)
    {η : K → Lp ℝ 2 P₀} (hD : (S_noise + l2CovMatrix P₀ η).PosDef) :
    l2InnerMatrix (P₀.prod (multivariateGaussian 0 S_noise))
      (liftInternalL2 P₀ S_noise ∘ u) (noisyProjectionResidual P₀ S_noise w η) =
      l2InnerMatrix P₀ u w -
        l2InnerMatrix P₀ u η * (S_noise + l2CovMatrix P₀ η)⁻¹ * l2InnerMatrix P₀ η w := by
  set D := S_noise + l2CovMatrix P₀ η
  have hDs : (D⁻¹)ᵀ = D⁻¹ := Matrix.isHermitian_iff_isSymm.mp hD.posSemidef.inv.isHermitian
  ext i j
  rw [l2InnerMatrix_apply, Function.comp_apply, noisyProjectionResidual_apply, inner_sub_right,
    inner_liftInternalL2, inner_sum, Matrix.sub_apply, l2InnerMatrix_apply]
  congr 1
  have hterm (k : K) :
      ⟪liftInternalL2 P₀ S_noise (u i),
        (l2InnerMatrix P₀ w η * D⁻¹) j k • noisyInfluenceL2 P₀ S_noise η k⟫_ℝ =
        l2InnerMatrix P₀ u η i k * (D⁻¹ * l2InnerMatrix P₀ η w) k j := by
    rw [inner_smul_right]
    have h1 : ⟪liftInternalL2 P₀ S_noise (u i), noisyInfluenceL2 P₀ S_noise η k⟫_ℝ =
        l2InnerMatrix P₀ u η i k := by
      simpa only [l2InnerMatrix_apply, Function.comp_apply] using
        congrFun (congrFun (l2InnerMatrix_liftInternalL2_noisyInfluenceL2 P₀ S_noise u η) i) k
    have h2 : (l2InnerMatrix P₀ w η * D⁻¹) j k = (D⁻¹ * l2InnerMatrix P₀ η w) k j := by
      have ht : (l2InnerMatrix P₀ w η * D⁻¹)ᵀ = D⁻¹ * l2InnerMatrix P₀ η w := by
        rw [Matrix.transpose_mul, hDs, l2InnerMatrix_transpose]
      exact congrFun (congrFun ht k) j
    rw [h1, h2, mul_comm]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Matrix.mul_assoc, Matrix.mul_apply]

/-- Covariance matrix of `noisyProjectionResidual` equals the Schur complement
$E(w w^\T) - E(w \eta^\T)\{\Sigma + E(\eta\eta^\T)\}^{-1} E(w \eta^\T)^\T$. -/
theorem l2CovMatrix_noisyProjectionResidual (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_noise : Matrix K K ℝ} (hS : S_noise.PosSemidef) (w : I → Lp ℝ 2 P₀) {η : K → Lp ℝ 2 P₀}
    (hD : (S_noise + l2CovMatrix P₀ η).PosDef) :
    l2CovMatrix (P₀.prod (multivariateGaussian 0 S_noise))
      (noisyProjectionResidual P₀ S_noise w η) =
      l2CovMatrix P₀ w -
        l2InnerMatrix P₀ w η * (S_noise + l2CovMatrix P₀ η)⁻¹ * (l2InnerMatrix P₀ w η)ᵀ := by
  have hcov : l2CovMatrix (P₀.prod (multivariateGaussian 0 S_noise))
      (noisyProjectionResidual P₀ S_noise w η) =
      l2InnerMatrix (P₀.prod (multivariateGaussian 0 S_noise))
        (liftInternalL2 P₀ S_noise ∘ w) (noisyProjectionResidual P₀ S_noise w η) := by
    ext i j; rw [l2CovMatrix_apply, l2InnerMatrix_apply, Function.comp_apply]
    conv_lhs => rw [noisyProjectionResidual_apply, inner_sub_left, sum_inner]
    rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_smul_left, conj_trivial, real_inner_comm,
        (noisyProjectionResidual_isOrthogonalProjection P₀ hS w hD j).2 _
          (Submodule.subset_span ⟨k, rfl⟩), mul_zero], sub_zero]
  rw [hcov, l2InnerMatrix_liftInternalL2_noisyProjectionResidual P₀ w w hD,
    ← l2CovMatrix_def P₀ w, l2InnerMatrix_transpose]

/-- Zero-mean preservation for `noisyProjectionResidual`. -/
theorem noisyProjectionResidual_mem_zeroMeanL2 (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_noise : Matrix K K ℝ) {u : I → Lp ℝ 2 P₀} {η : K → Lp ℝ 2 P₀}
    (hu : ∀ i, u i ∈ zeroMeanL2 P₀) (hη : ∀ k, η k ∈ zeroMeanL2 P₀) (i : I) :
    noisyProjectionResidual P₀ S_noise u η i ∈
      zeroMeanL2 (P₀.prod (multivariateGaussian 0 S_noise)) := by
  have hL {f : Lp ℝ 2 P₀} (hf : f ∈ zeroMeanL2 P₀) :
      liftInternalL2 P₀ S_noise f ∈ zeroMeanL2 (P₀.prod (multivariateGaussian 0 S_noise)) := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae (liftInternalL2_ae_eq P₀ S_noise f),
      show (fun z : 𝒵 × EuclideanSpace ℝ K ↦ (f : 𝒵 → ℝ) z.1) =
        fun z ↦ (f : 𝒵 → ℝ) z.1 * (1 : ℝ) from funext fun _ ↦ (mul_one _).symm,
      integral_prod_mul (f := (f : 𝒵 → ℝ)) (g := fun _ ↦ (1 : ℝ)),
      mem_zeroMeanL2_iff.mp hf, zero_mul]
  have hR (k : K) : liftGaussianNoiseL2 P₀ S_noise k ∈
      zeroMeanL2 (P₀.prod (multivariateGaussian 0 S_noise)) := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae (liftGaussianNoiseL2_ae_eq P₀ S_noise k),
      show (fun z : 𝒵 × EuclideanSpace ℝ K ↦ (gaussianNoiseCoord S_noise k : _ → ℝ) z.2) =
        fun z ↦ (1 : ℝ) * (gaussianNoiseCoord S_noise k : _ → ℝ) z.2 from
        funext fun _ ↦ (one_mul _).symm,
      integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := (gaussianNoiseCoord S_noise k : _ → ℝ)),
      integral_gaussianNoiseCoord, mul_zero]
  rw [noisyProjectionResidual_apply]
  exact (zeroMeanL2 _).sub_mem (hL (hu i))
    (Submodule.sum_mem _ fun k _ ↦ (zeroMeanL2 _).smul_mem _ ((zeroMeanL2 _).add_mem (hL (hη k))
      (hR k)))

end ProductSpaceProjection

/-! ### 3. Multi-Source Residual $e_{S+1}$ and Incremental Efficiency Gain (Remark 1) -/

section BlockSchurHelpers

private lemma posDef_block_topLeft {m n : Type*} {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hM : (fromBlocks A B Bᵀ D).PosDef) : A.PosDef := by
  have hsub : (fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  exact hsub ▸ hM.submatrix Sum.inl_injective

private lemma posDef_schurComplement {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) : (D - Bᵀ * A⁻¹ * B).PosDef := by
  have := Fintype.ofFinite n
  have hA : A.PosDef := posDef_block_topLeft hM
  have hD : D.PosDef := by
    have hsub : (fromBlocks A B Bᵀ D).submatrix Sum.inr Sum.inr = D := by ext i j; rfl
    exact hsub ▸ hM.submatrix Sum.inr_injective
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAs : (A⁻¹)ᵀ = A⁻¹ := Matrix.isHermitian_iff_isSymm.mp hA.posSemidef.inv.isHermitian
  have hDs : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  have hQ_herm : (D - Bᵀ * A⁻¹ * B).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    simp only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hAs, hDs, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hQ_herm, fun y hy ↦ ?_⟩
  let x : m → ℝ := -(A⁻¹ *ᵥ (B *ᵥ y))
  let v : m ⊕ n → ℝ := Sum.elim x y
  have hv : v ≠ 0 := fun h0 ↦ hy <| funext fun j ↦ by simpa [v] using congrFun h0 (Sum.inr j)
  have htop : A *ᵥ x + B *ᵥ y = 0 := by
    dsimp [x]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAu,
      Matrix.one_mulVec, neg_add_cancel]
  have hbot : Bᵀ *ᵥ x + D *ᵥ y = (D - Bᵀ * A⁻¹ * B) *ᵥ y := by
    dsimp [x]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, sub_eq_neg_add]
  have hdot : star v ⬝ᵥ (fromBlocks A B Bᵀ D) *ᵥ v = star y ⬝ᵥ (D - Bᵀ * A⁻¹ * B) *ᵥ y := by
    simp only [v, star_trivial, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      htop, hbot, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add]
  exact hdot ▸ (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv

private lemma block_quad_inv_sub_eq {I m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) (X₁ : Matrix I m ℝ) (X₂ : Matrix I n ℝ) :
    fromCols X₁ X₂ * (fromBlocks A B Bᵀ D)⁻¹ * (fromCols X₁ X₂)ᵀ - X₁ * A⁻¹ * X₁ᵀ =
      (X₂ - X₁ * A⁻¹ * B) * (D - Bᵀ * A⁻¹ * B)⁻¹ * (X₂ - X₁ * A⁻¹ * B)ᵀ := by
  have hA : A.PosDef := posDef_block_topLeft hM
  have hQ : (D - Bᵀ * A⁻¹ * B).PosDef := posDef_schurComplement hM
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hQu : IsUnit (D - Bᵀ * A⁻¹ * B).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hMu : IsUnit (fromBlocks A B Bᵀ D).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hAs : (A⁻¹)ᵀ = A⁻¹ := Matrix.isHermitian_iff_isSymm.mp hA.posSemidef.inv.isHermitian
  set Q := D - Bᵀ * A⁻¹ * B
  set L : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 (-(A⁻¹ * B)) 0 1
  set K : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks A⁻¹ 0 0 Q⁻¹
  have hLt : Lᵀ = fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1 := by
    simp [L, Matrix.fromBlocks_transpose, Matrix.transpose_mul, hAs]
  have hML : fromBlocks A B Bᵀ D * L = fromBlocks A 0 Bᵀ Q := by
    simp only [L, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul,
      neg_add_cancel, Q, sub_eq_neg_add]
  have hMLK : fromBlocks A B Bᵀ D * L * K = fromBlocks 1 0 (Bᵀ * A⁻¹) 1 := by
    rw [hML]
    simp only [K, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ hAu, Matrix.mul_nonsing_inv _ hQu]
  have hmul_one : fromBlocks A B Bᵀ D * (L * K * Lᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMLK, hLt]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, neg_zero, add_zero, zero_add, Matrix.mul_neg, add_neg_cancel,
      Matrix.fromBlocks_one]
  have hMinv : (fromBlocks A B Bᵀ D)⁻¹ = L * K * Lᵀ := by
    rw [← Matrix.mul_one (fromBlocks A B Bᵀ D)⁻¹, ← hmul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hMu, Matrix.one_mul]
  have hUL : fromCols X₁ X₂ * L = fromCols X₁ (X₂ - X₁ * A⁻¹ * B) := by
    simp only [L, Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg, Matrix.mul_assoc, sub_eq_neg_add]
  have hquad : fromCols X₁ X₂ * (fromBlocks A B Bᵀ D)⁻¹ * (fromCols X₁ X₂)ᵀ =
      X₁ * A⁻¹ * X₁ᵀ + (X₂ - X₁ * A⁻¹ * B) * Q⁻¹ * (X₂ - X₁ * A⁻¹ * B)ᵀ := by
    calc fromCols X₁ X₂ * (fromBlocks A B Bᵀ D)⁻¹ * (fromCols X₁ X₂)ᵀ
      _ = (fromCols X₁ X₂ * L) * K * (fromCols X₁ X₂ * L)ᵀ := by
          rw [hMinv, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = fromCols X₁ (X₂ - X₁ * A⁻¹ * B) * K * fromRows X₁ᵀ (X₂ - X₁ * A⁻¹ * B)ᵀ := by
          rw [hUL, Matrix.transpose_fromCols]
      _ = X₁ * A⁻¹ * X₁ᵀ + (X₂ - X₁ * A⁻¹ * B) * Q⁻¹ * (X₂ - X₁ * A⁻¹ * B)ᵀ := by
          simp only [K, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
            Matrix.fromCols_mul_fromRows]
  rw [hquad, add_sub_cancel_left]

private lemma eq_zero_of_quad_inv_eq_zero {I m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix I m ℝ} {Q : Matrix m m ℝ} (hQ : Q.PosDef) (h : X * Q⁻¹ * Xᵀ = 0) : X = 0 := by
  have hQi : Q⁻¹.PosDef := hQ.inv
  ext i j
  have hrow : X i = 0 := by
    by_contra hne
    have hdiag : (X * Q⁻¹ * Xᵀ) i i = star (X i) ⬝ᵥ Q⁻¹ *ᵥ X i := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, star_trivial,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hzero : (X * Q⁻¹ * Xᵀ) i i = 0 := by
      simpa only [Matrix.zero_apply] using congrFun (congrFun h i) i
    linarith [hdiag, hzero, (Matrix.posDef_iff_dotProduct_mulVec.mp hQi).2 hne]
  exact congrFun hrow j

end BlockSchurHelpers

section MultiSourceGain

universe u
variable {𝒵 I 𝒮 : Type*} [MeasurableSpace 𝒵] {J : 𝒮 → Type u} {J_new : Type u}

private lemma submatrix_augDenominator_eq_fromBlocks [DecidableEq 𝒮] (P₀ : Measure 𝒵)
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ)
    (S_new : Matrix J_new J_new ℝ) (ρ_new : ℝ)
    (η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀) (η_new : J_new → Lp ℝ 2 P₀) :
    (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
        l2CovMatrix P₀ (augInfluence η_S η_new)).submatrix
        (augSigmaEquiv J J_new).symm (augSigmaEquiv J J_new).symm =
      fromBlocks (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)
        (l2InnerMatrix P₀ η_S η_new) (l2InnerMatrix P₀ η_S η_new)ᵀ
        (ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new) := by
  ext (⟨s₁, j₁⟩ | j₁) (⟨s₂, j₂⟩ | j₂)
  · simp only [Matrix.submatrix_apply, Matrix.add_apply, augSigmaEquiv_symm_inl,
      Matrix.fromBlocks_apply₁₁, l2CovMatrix_apply, augInfluence_some, multiSourceExternalCov_def,
      Matrix.blockDiagonal'_apply]
    congr 1; split_ifs with h1 h2 h2
    · cases h1; rfl
    · exact False.elim (h2 (Option.some.inj h1))
    · exact False.elim (h1 (congrArg some h2))
    · rfl
  · simp [Matrix.submatrix_apply, Matrix.add_apply, augSigmaEquiv_symm_inl, augSigmaEquiv_symm_inr,
      Matrix.fromBlocks_apply₁₂, l2CovMatrix_apply, l2InnerMatrix_apply, multiSourceExternalCov_def,
      Matrix.blockDiagonal'_apply]
  · simp [Matrix.submatrix_apply, Matrix.add_apply, augSigmaEquiv_symm_inl, augSigmaEquiv_symm_inr,
      Matrix.fromBlocks_apply₂₁, l2CovMatrix_apply, l2InnerMatrix_transpose, l2InnerMatrix_apply,
      multiSourceExternalCov_def, Matrix.blockDiagonal'_apply]
  · simp [Matrix.submatrix_apply, Matrix.add_apply, augSigmaEquiv_symm_inr,
      Matrix.fromBlocks_apply₂₂, l2CovMatrix_apply, multiSourceExternalCov_def,
      Matrix.blockDiagonal'_apply]; rfl

private lemma submatrix_l2InnerMatrix_augInfluence_eq_fromCols (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀) (η_new : J_new → Lp ℝ 2 P₀) :
    (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new)).submatrix
        id (augSigmaEquiv J J_new).symm =
      fromCols (l2InnerMatrix P₀ φ_eff η_S) (l2InnerMatrix P₀ φ_eff η_new) := by
  ext i (⟨s, j⟩ | j) <;> simp [Matrix.submatrix_apply, l2InnerMatrix_apply]

/-- If the joint $(S+1)$-source denominator is positive definite, then the $S$-source
denominator $\Sigma_{[S]} + E(\eta_{\mathrm{e}, [S]} \eta_{\mathrm{e}, [S]}^\T)$ is
positive definite. -/
theorem posDef_multiSourceDenominator_of_aug [DecidableEq 𝒮] (P₀ : Measure 𝒵)
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S).PosDef := by
  have hblk := hD_aug.submatrix (augSigmaEquiv J J_new).symm.injective
  rw [submatrix_augDenominator_eq_fromBlocks] at hblk; exact posDef_block_topLeft hblk

section ExistingStudiesFinite

variable [Fintype 𝒮] [DecidableEq 𝒮] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]

/-- **Remark 1 projection residual $e_{S+1}$ (`EFusion.tex` line 530, `Supp-EFusion.tex`
line 1028)**: residual of projecting $\eta_{\mathrm{e}, S+1}$ onto
$\mathrm{span}(\eta_{\mathrm{e}, [S]} + \epsilon_{[S]})$ in
$L^2(P_0 \otimes N(0, \Sigma_{[S]}))$. -/
noncomputable def multiSourceProjResidual (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ)
    (η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀) (η_new : J_new → Lp ℝ 2 P₀) :
    J_new → Lp ℝ 2 (P₀.prod (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ))) :=
  noisyProjectionResidual P₀ (multiSourceExternalCov S_ext ρ) η_new η_S

/-- Exact cross-covariance identity for $E(\phi_{\mathrm{e}} e_{S+1}^\T)$ on
$P_0 \otimes N(0, \Sigma_{[S]})$. -/
theorem l2InnerMatrix_phi_multiSourceProjResidual (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} (η_new : J_new → Lp ℝ 2 P₀)
    (hD_S : (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S).PosDef) :
    l2InnerMatrix (P₀.prod (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ)))
      (liftInternalL2 P₀ (multiSourceExternalCov S_ext ρ) ∘ φ_eff)
      (multiSourceProjResidual P₀ S_ext ρ η_S η_new) =
      l2InnerMatrix P₀ φ_eff η_new - l2InnerMatrix P₀ φ_eff η_S *
        (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ * l2InnerMatrix P₀ η_S η_new :=
  l2InnerMatrix_liftInternalL2_noisyProjectionResidual P₀ φ_eff η_new hD_S

/-- Exact residual covariance identity for $E(e_{S+1} e_{S+1}^\T)$ on
$P_0 \otimes N(0, \Sigma_{[S]})$. -/
theorem l2CovMatrix_multiSourceProjResidual (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    (hS : ∀ s, (S_ext s).PosSemidef) (hρ : ∀ s, 0 < ρ s)
    {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} (η_new : J_new → Lp ℝ 2 P₀)
    (hD_S : (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S).PosDef) :
    l2CovMatrix (P₀.prod (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ)))
      (multiSourceProjResidual P₀ S_ext ρ η_S η_new) =
      l2CovMatrix P₀ η_new - l2InnerMatrix P₀ η_new η_S *
        (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ * l2InnerMatrix P₀ η_S η_new := by
  simpa only [multiSourceProjResidual, l2InnerMatrix_transpose] using
    l2CovMatrix_noisyProjectionResidual P₀ (posSemidef_multiSourceExternalCov hS hρ) η_new hD_S

/-- **Projection-residual interpretation of $B_{[S]}$ (`Supp-EFusion.tex` line 1023)**:
$B_{[S]}$ is the covariance of the residual of projecting $\phi_{\mathrm{e}}$ onto
$\mathrm{span}(\eta_{\mathrm{e}, [S]} + \epsilon_{[S]})$ in
$L^2(P_0 \otimes N(0, \Sigma_{[S]}))$. -/
theorem l2CovMatrix_noisyProjectionResidual_eq_multiSourceEfficiencyBound (P₀ : Measure 𝒵)
    [IsProbabilityMeasure P₀] {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    (hS : ∀ s, (S_ext s).PosSemidef) (hρ : ∀ s, 0 < ρ s)
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀}
    (hD_S : (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S).PosDef) :
    l2CovMatrix (P₀.prod (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ)))
      (noisyProjectionResidual P₀ (multiSourceExternalCov S_ext ρ) φ_eff η_S) =
      multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_S) (l2CovMatrix P₀ η_S) := by
  rw [l2CovMatrix_noisyProjectionResidual P₀ (posSemidef_multiSourceExternalCov hS hρ) φ_eff hD_S,
    multiSourceEfficiencyBound_def]

/-- Positive definiteness of the Schur complement
$\{E(\eta_{\mathrm{e}, S+1}\eta_{\mathrm{e}, S+1}^\T) -
E(\eta_{\mathrm{e}, S+1}\eta_{\mathrm{e}, [S]}^\T) D_{[S]}^{-1}
E(\eta_{\mathrm{e}, [S]}\eta_{\mathrm{e}, S+1}^\T)\} + \Sigma_{S+1}/\rho_{S+1}$. -/
theorem posDef_schurComplement_of_aug [Finite J_new] (P₀ : Measure 𝒵)
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    ((l2CovMatrix P₀ η_new - l2InnerMatrix P₀ η_new η_S *
        (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ * l2InnerMatrix P₀ η_S η_new) +
      ρ_new⁻¹ • S_new).PosDef := by
  have hblk := hD_aug.submatrix (augSigmaEquiv J J_new).symm.injective
  rw [submatrix_augDenominator_eq_fromBlocks] at hblk
  have hschur := posDef_schurComplement hblk; rw [l2InnerMatrix_transpose] at hschur
  have heq : ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new -
      l2InnerMatrix P₀ η_new η_S * (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ *
        l2InnerMatrix P₀ η_S η_new =
      (l2CovMatrix P₀ η_new - l2InnerMatrix P₀ η_new η_S *
          (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ *
          l2InnerMatrix P₀ η_S η_new) + ρ_new⁻¹ • S_new := by abel
  exact heq ▸ hschur

/-- Positive definiteness of $E(e_{S+1} e_{S+1}^\T) + \Sigma_{S+1}/\rho_{S+1}$ in Remark 1. -/
theorem posDef_l2CovMatrix_multiSourceProjResidual_add [Finite J_new] (P₀ : Measure 𝒵)
    [IsProbabilityMeasure P₀] {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    (hS : ∀ s, (S_ext s).PosSemidef) (hρ : ∀ s, 0 < ρ s)
    {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    (l2CovMatrix (P₀.prod (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ)))
        (multiSourceProjResidual P₀ S_ext ρ η_S η_new) + ρ_new⁻¹ • S_new).PosDef := by
  rw [l2CovMatrix_multiSourceProjResidual P₀ hS hρ η_new
    (posDef_multiSourceDenominator_of_aug P₀ hD_aug)]
  exact posDef_schurComplement_of_aug P₀ hD_aug

section AugmentedFinite

variable [Fintype J_new] [DecidableEq J_new]

/-- **Projection-residual interpretation of $B_{[S+1]}$ (`Supp-EFusion.tex` line 1023)**:
$B_{[S+1]}$ is the covariance of the residual of projecting $\phi_{\mathrm{e}}$ onto
$\mathrm{span}(\eta_{\mathrm{e}, [S+1]} + \epsilon_{[S+1]})$ in
$L^2(P_0 \otimes N(0, \Sigma_{[S+1]}))$. -/
theorem l2CovMatrix_noisyProjectionResidual_aug_eq_multiSourceEfficiencyBound (P₀ : Measure 𝒵)
    [IsProbabilityMeasure P₀] {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    (hS : ∀ s, (S_ext s).PosSemidef) (hρ : ∀ s, 0 < ρ s)
    (hS_new : S_new.PosSemidef) (hρ_new : 0 < ρ_new)
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    l2CovMatrix (P₀.prod (multivariateGaussian 0
        (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new))))
      (noisyProjectionResidual P₀
        (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new))
        φ_eff (augInfluence η_S η_new)) =
      multiSourceEfficiencyBound (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new)
        (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new))
        (l2CovMatrix P₀ (augInfluence η_S η_new)) :=
  l2CovMatrix_noisyProjectionResidual_eq_multiSourceEfficiencyBound P₀
    (posSemidef_augExternalCov_forall hS hS_new) (augSampleRatio_pos_forall hρ hρ_new) φ_eff hD_aug

/-- Algebraic form of Remark 1 (`\eqref{efficiency bound reduction}`, `EFusion.tex` line 528;
`Supp-EFusion.tex` lines 1024–1027): exact Schur-complement decomposition of
$B_{[S]} - B_{[S+1]}$. -/
theorem multiSourceEfficiencyBound_sub_aug_eq_algebraic (P₀ : Measure 𝒵)
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    let D_S := multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S
    let R := l2InnerMatrix P₀ φ_eff η_new -
      l2InnerMatrix P₀ φ_eff η_S * D_S⁻¹ * l2InnerMatrix P₀ η_S η_new
    let Q := (l2CovMatrix P₀ η_new -
      l2InnerMatrix P₀ η_new η_S * D_S⁻¹ * l2InnerMatrix P₀ η_S η_new) + ρ_new⁻¹ • S_new
    multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_S) (l2CovMatrix P₀ η_S) -
      multiSourceEfficiencyBound (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new)
        (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new))
        (l2CovMatrix P₀ (augInfluence η_S η_new)) = R * Q⁻¹ * Rᵀ := by
  intro D_S R Q
  set e := (augSigmaEquiv J J_new).symm
  set D_aug := multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
    l2CovMatrix P₀ (augInfluence η_S η_new)
  set U_raw := l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new)
  have hblk := submatrix_augDenominator_eq_fromBlocks P₀ S_ext ρ S_new ρ_new η_S η_new
  have hblk_pd : (fromBlocks D_S (l2InnerMatrix P₀ η_S η_new) (l2InnerMatrix P₀ η_S η_new)ᵀ
      (ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new)).PosDef := hblk ▸ hD_aug.submatrix e.injective
  have hU := submatrix_l2InnerMatrix_augInfluence_eq_fromCols P₀ φ_eff η_S η_new
  have hU_quad : U_raw * D_aug⁻¹ * U_rawᵀ =
      fromCols (l2InnerMatrix P₀ φ_eff η_S) (l2InnerMatrix P₀ φ_eff η_new) *
        (fromBlocks D_S (l2InnerMatrix P₀ η_S η_new) (l2InnerMatrix P₀ η_S η_new)ᵀ
          (ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new))⁻¹ *
        (fromCols (l2InnerMatrix P₀ φ_eff η_S) (l2InnerMatrix P₀ φ_eff η_new))ᵀ := by
    rw [← hU, ← hblk, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv,
      Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]; rfl
  rw [multiSourceEfficiencyBound_def, multiSourceEfficiencyBound_def, sub_sub_sub_cancel_left]
  change U_raw * D_aug⁻¹ * U_rawᵀ - l2InnerMatrix P₀ φ_eff η_S * D_S⁻¹ *
      (l2InnerMatrix P₀ φ_eff η_S)ᵀ = R * Q⁻¹ * Rᵀ
  rw [hU_quad, block_quad_inv_sub_eq hblk_pd]
  have hQ_eq : ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new -
      (l2InnerMatrix P₀ η_S η_new)ᵀ * D_S⁻¹ * l2InnerMatrix P₀ η_S η_new = Q := by
    dsimp [Q]; rw [l2InnerMatrix_transpose]; abel
  rw [hQ_eq]

/-- **Remark 1 (`\label{remark:multi-source}`, eq. `\eqref{efficiency bound reduction}`,
`EFusion.tex` line 528; `Supp-EFusion.tex` lines 1024–1027)**: adding an $(S+1)$-th external
summary statistic yields the exact efficiency gain
$B_{[S]} - B_{[S+1]} = E(\phi_{\mathrm{e}} e_{S+1}^\T)
\{E(e_{S+1} e_{S+1}^\T) + \Sigma_{S+1}/\rho_{S+1}\}^{-1} E(\phi_{\mathrm{e}} e_{S+1}^\T)^\T$,
where $e_{S+1}$ is `multiSourceProjResidual` on $P_0 \otimes N(0, \Sigma_{[S]})$. -/
theorem multiSourceEfficiencyBound_sub_aug_eq (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    (hS : ∀ s, (S_ext s).PosSemidef) (hρ : ∀ s, 0 < ρ s)
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    let S_S := multiSourceExternalCov S_ext ρ
    let Q_S := P₀.prod (multivariateGaussian 0 S_S)
    let e_new := multiSourceProjResidual P₀ S_ext ρ η_S η_new
    let C_φe := l2InnerMatrix Q_S (liftInternalL2 P₀ S_S ∘ φ_eff) e_new
    multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_S) (l2CovMatrix P₀ η_S) -
      multiSourceEfficiencyBound (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new)
        (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new))
        (l2CovMatrix P₀ (augInfluence η_S η_new)) =
      C_φe * (l2CovMatrix Q_S e_new + ρ_new⁻¹ • S_new)⁻¹ * C_φeᵀ := by
  intro S_S Q_S e_new C_φe
  have hD_S := posDef_multiSourceDenominator_of_aug P₀ hD_aug
  rw [show C_φe = l2InnerMatrix P₀ φ_eff η_new -
      l2InnerMatrix P₀ φ_eff η_S * (S_S + l2CovMatrix P₀ η_S)⁻¹ * l2InnerMatrix P₀ η_S η_new from
      l2InnerMatrix_phi_multiSourceProjResidual P₀ φ_eff η_new hD_S,
    show l2CovMatrix Q_S e_new = l2CovMatrix P₀ η_new -
      l2InnerMatrix P₀ η_new η_S * (S_S + l2CovMatrix P₀ η_S)⁻¹ * l2InnerMatrix P₀ η_S η_new from
      l2CovMatrix_multiSourceProjResidual P₀ hS hρ η_new hD_S]
  exact multiSourceEfficiencyBound_sub_aug_eq_algebraic P₀ φ_eff hD_aug

/-- **Remark 1 monotonicity (`Supp-EFusion.tex` line 1026)**: incorporating an additional external
summary statistic never increases the semiparametric efficiency bound, $B_{[S]} - B_{[S+1]}
\succeq 0$. -/
theorem posSemidef_multiSourceEfficiencyBound_sub_aug (P₀ : Measure 𝒵)
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    (multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_S) (l2CovMatrix P₀ η_S) -
      multiSourceEfficiencyBound (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new)
        (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new))
        (l2CovMatrix P₀ (augInfluence η_S η_new))).PosSemidef := by
  rw [multiSourceEfficiencyBound_sub_aug_eq_algebraic P₀ φ_eff hD_aug,
    ← parametricCramerRaoBound_def]
  exact posSemidef_parametricCramerRaoBound _ (posDef_schurComplement_of_aug P₀ hD_aug)

/-- **Remark 1 zero-gain criterion**: adding an $(S+1)$-th external study brings no efficiency
gain ($B_{[S]} = B_{[S+1]}$) if and only if $E(\phi_{\mathrm{e}} e_{S+1}^\T) = 0$. -/
theorem multiSourceEfficiencyBound_eq_aug_iff (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    {S_new : Matrix J_new J_new ℝ} {ρ_new : ℝ}
    (φ_eff : I → Lp ℝ 2 P₀) {η_S : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {η_new : J_new → Lp ℝ 2 P₀}
    (hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef) :
    multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_S) (l2CovMatrix P₀ η_S) =
      multiSourceEfficiencyBound (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new)
        (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new))
        (l2CovMatrix P₀ (augInfluence η_S η_new)) ↔
      l2InnerMatrix (P₀.prod (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ)))
        (liftInternalL2 P₀ (multiSourceExternalCov S_ext ρ) ∘ φ_eff)
        (multiSourceProjResidual P₀ S_ext ρ η_S η_new) = 0 := by
  rw [l2InnerMatrix_phi_multiSourceProjResidual P₀ φ_eff η_new
    (posDef_multiSourceDenominator_of_aug P₀ hD_aug),
    ← sub_eq_zero, multiSourceEfficiencyBound_sub_aug_eq_algebraic P₀ φ_eff hD_aug]
  refine ⟨eq_zero_of_quad_inv_eq_zero (posDef_schurComplement_of_aug P₀ hD_aug), fun hR ↦ ?_⟩
  rw [hR, Matrix.zero_mul, Matrix.zero_mul]

end AugmentedFinite
end ExistingStudiesFinite
end MultiSourceGain

/-! ### 4. Concrete Non-Vacuity Witness on `Bool` ($S = 1 \to S + 1 = 2$) -/

section NonVacuityWitness

local instance instIsProbabilityMeasureGainSymmBernoulli :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  isProbabilityMeasure_symmBernoulliBool

private abbrev gainBoolSign : Bool → ℝ := fun b ↦ if b then 1 else -1

private lemma integral_gainSymmBernoulli (f : Bool → ℝ) :
    ∫ b, f b ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) =
      2⁻¹ * f true + 2⁻¹ * f false := by
  rw [integral_add_measure (Integrable.of_finite.smul_measure (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ ⊤))
    (Integrable.of_finite.smul_measure (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ ⊤)),
    integral_smul_measure, integral_smul_measure]; simp

/-- **Concrete non-vacuity witness for Remark 1 on `Bool` ($S = 1 \to S + 1 = 2$)**:
under symmetric Bernoulli $P_0$, adding a second independent external study with positive-definite
covariance produces a strictly positive definite incremental efficiency gain
$B_{[1]} - B_{[2]} = (1/6) \succ 0$. -/
theorem exists_multiSourceGain_nonvacuity_witness :
    let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ (φ_eff : Fin 1 → Lp ℝ 2 P₀) (η_S : (Σ _ : Fin 1, Fin 1) → Lp ℝ 2 P₀)
      (η_new : Fin 1 → Lp ℝ 2 P₀) (S_ext : (s : Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (ρ : Fin 1 → ℝ) (S_new : Matrix (Fin 1) (Fin 1) ℝ) (ρ_new : ℝ),
      (∀ i, φ_eff i ∈ zeroMeanL2 P₀) ∧ (∀ p, η_S p ∈ zeroMeanL2 P₀) ∧
      (∀ j, η_new j ∈ zeroMeanL2 P₀) ∧ (∀ s, (S_ext s).PosDef) ∧ (∀ s, 0 < ρ s) ∧
      S_new.PosDef ∧ 0 < ρ_new ∧
      (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
        l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef ∧
      (multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
          (l2InnerMatrix P₀ φ_eff η_S) (l2CovMatrix P₀ η_S) -
        multiSourceEfficiencyBound (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new)
          (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff (augInfluence η_S η_new))
          (l2CovMatrix P₀ (augInfluence η_S η_new))).PosDef := by
  intro P₀
  have hmem : MemLp gainBoolSign 2 P₀ :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [gainBoolSign])
  let g : Lp ℝ 2 P₀ := hmem.toLp gainBoolSign
  have hg_zero : g ∈ zeroMeanL2 P₀ := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae hmem.coeFn_toLp]
    change ∫ b, gainBoolSign b ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 0
    rw [integral_gainSymmBernoulli]; norm_num [gainBoolSign]
  have hg_inner : ⟪g, g⟫_ℝ = 1 := by
    rw [L2.inner_def, integral_congr_ae (hmem.coeFn_toLp.mono fun b hb ↦ by
      dsimp only; rw [hb]; cases b <;> norm_num [gainBoolSign] :
      (fun b : Bool ↦ ⟪g b, g b⟫_ℝ) =ᵐ[P₀] fun _ ↦ (1 : ℝ)), integral_const, probReal_univ]; simp
  have hg_norm : ‖g‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hg_inner]
  let φ_eff : Fin 1 → Lp ℝ 2 P₀ := fun _ ↦ g
  let η_S : (Σ _ : Fin 1, Fin 1) → Lp ℝ 2 P₀ := fun _ ↦ g
  let η_new : Fin 1 → Lp ℝ 2 P₀ := fun _ ↦ g
  let S_ext : (s : Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let S_new : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ρ_new : ℝ := 1
  have hD_S : multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S = (2 : ℝ) • 1 := by
    ext ⟨s₁, j₁⟩ ⟨s₂, j₂⟩; fin_cases s₁; fin_cases j₁; fin_cases s₂; fin_cases j₂
    simp [multiSourceExternalCov_apply_same, l2CovMatrix_apply, S_ext, ρ, η_S, hg_norm]; norm_num
  have hD_aug : (multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)).PosDef := by
    set e := augSigmaEquiv (fun _ : Fin 1 ↦ Fin 1) (Fin 1)
    set M := multiSourceExternalCov (augExternalCov S_ext S_new) (augSampleRatio ρ ρ_new) +
      l2CovMatrix P₀ (augInfluence η_S η_new)
    have hM_eq : M = (M.submatrix e.symm e.symm).submatrix e e := by ext p q; simp
    have hblk_pd : (M.submatrix e.symm e.symm).PosDef := by
      rw [submatrix_augDenominator_eq_fromBlocks]
      have hHerm : (fromBlocks (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)
          (l2InnerMatrix P₀ η_S η_new) (l2InnerMatrix P₀ η_S η_new)ᵀ
          (ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new)).IsHermitian := by
        rw [Matrix.isHermitian_fromBlocks_iff]
        exact ⟨hD_S ▸ Matrix.isHermitian_one.smul (IsSelfAdjoint.all (2 : ℝ)), rfl, rfl,
          (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ρ_new⁻¹)).add
            (isHermitian_l2CovMatrix P₀ _)⟩
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv ↦ ?_⟩
      set a : ℝ := v (Sum.inl ⟨0, 0⟩); set b : ℝ := v (Sum.inr 0)
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h0; push Not at h0
        exact hv <| funext fun x ↦ by
          rcases x with ⟨s, j⟩ | j
          · fin_cases s; fin_cases j; exact h0.1
          · fin_cases j; exact h0.2
      have hquad : star v ⬝ᵥ fromBlocks (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)
          (l2InnerMatrix P₀ η_S η_new) (l2InnerMatrix P₀ η_S η_new)ᵀ
          (ρ_new⁻¹ • S_new + l2CovMatrix P₀ η_new) *ᵥ v = a ^ 2 + b ^ 2 + (a + b) ^ 2 := by
        rw [hD_S]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type, Fintype.sum_sigma,
          Fintype.sum_unique, Fin.default_eq_zero, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, l2CovMatrix_apply,
          l2InnerMatrix_apply, smul_eq_mul, inv_one, one_mul, η_S, η_new, S_new, ρ_new, hg_inner]
        have h1s : (1 : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ)
            ⟨default, default⟩ ⟨0, 0⟩ = 1 := Matrix.one_apply_eq _
        have h1n : (1 : Matrix (Fin 1) (Fin 1) ℝ) default 0 = 1 := Matrix.one_apply_eq _
        rw [h1s, h1n]; dsimp only [a, b]; ring
      rw [hquad]; rcases hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg (a + b)]
      · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb, sq_nonneg (a + b)]
    exact hM_eq ▸ hblk_pd.submatrix e.injective
  refine ⟨φ_eff, η_S, η_new, S_ext, ρ, S_new, ρ_new, fun _ ↦ hg_zero, fun _ ↦ hg_zero,
    fun _ ↦ hg_zero, fun _ ↦ Matrix.PosDef.one, fun _ ↦ zero_lt_one, Matrix.PosDef.one,
    zero_lt_one, hD_aug, ?_⟩
  rw [multiSourceEfficiencyBound_sub_aug_eq_algebraic P₀ φ_eff hD_aug]
  have hD_S_inv : (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ = (2⁻¹ : ℝ) • 1 := by
    rw [hD_S]; refine Matrix.inv_eq_left_inv ?_
    ext ⟨s₁, j₁⟩ ⟨s₂, j₂⟩; fin_cases s₁; fin_cases j₁; fin_cases s₂; fin_cases j₂
    simp [Matrix.mul_apply, Fintype.sum_sigma]
  have hR_eq : l2InnerMatrix P₀ φ_eff η_new - l2InnerMatrix P₀ φ_eff η_S *
      (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ *
      l2InnerMatrix P₀ η_S η_new = (2⁻¹ : ℝ) • 1 := by
    rw [hD_S_inv]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.sub_apply, Matrix.mul_apply, l2InnerMatrix_apply, φ_eff, η_S, η_new, hg_norm]
    norm_num
  have hQ_eq : (l2CovMatrix P₀ η_new - l2InnerMatrix P₀ η_new η_S *
      (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_S)⁻¹ *
      l2InnerMatrix P₀ η_S η_new) + ρ_new⁻¹ • S_new = ((3 : ℝ) / 2) • 1 := by
    rw [hD_S_inv]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, l2CovMatrix_apply,
      l2InnerMatrix_apply, η_S, η_new, S_new, ρ_new, hg_norm]; norm_num
  have hQ_inv : (((3 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = ((2 : ℝ) / 3) • 1 := by
    refine Matrix.inv_eq_left_inv ?_; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hgain : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (((3 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
      ((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = ((6 : ℝ)⁻¹) • 1 := by
    rw [hQ_inv]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  rw [hR_eq, hQ_eq, hgain]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < (6 : ℝ)⁻¹)

end NonVacuityWitness

end Papers.arxiv_2210_00200
