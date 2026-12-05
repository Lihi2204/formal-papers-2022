module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v1),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.ConjugatePriors
public import Papers.arxiv_2212_13612.MatrixPrelims

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Known-Mean Conjugate Priors for Compound-Symmetric Precision and Covariance

Formalizes Section 2 (Theorems 1 and 2), Section 3.2, and
Appendix A of `arXiv:2212.13612v1`, proved unconditionally under
standard Lean axioms:

1. **Gamma linear transformation prior and Theorem 1**:
   `csGammaLinearPriorPDFReal`, `csGammaLinearPriorMeasure_eq_withDensity`,
   `isProbabilityMeasure_csGammaLinearPriorMeasure`, `csGammaLinearPriorMeasure_compl_csCone`,
   `csPrecLikelihood_mul_csGammaLinearPriorPDFReal`, and `thm_cs_prec_prior` (with the paper's
   transposed $\alpha_1, \alpha_2$ shape updates repaired).
2. **Normalizing constant and $(m, \beta_1, \beta_2)$ conjugacy (Section 3.2)**:
   `csPrecPriorMeasure_eq_withDensity_csPrecPriorPDFReal` and `thm_cs_prec_prior_m_beta`.
3. **Inverse-Gamma linear transformation prior and Theorem 2**:
   `csInvGammaLinearPriorPDFReal`, `csInvGammaLinearPriorMeasure_eq_withDensity`,
   `isProbabilityMeasure_csInvGammaLinearPriorMeasure`,
   `csCovLikelihood_mul_csInvGammaLinearPriorPDFReal`, and `thm_cs_var_prior`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`):
  * Section 2.1:
    `csPrecLikelihood_mul_csGammaLinearPriorPDFReal`, `thm_cs_prec_prior`.
  * Section 2.2:
    `csCovLikelihood_mul_csInvGammaLinearPriorPDFReal`, `thm_cs_var_prior`.
  * Section 3.2:
    `csPrecPriorMeasure_eq_withDensity_csPrecPriorPDFReal`, `thm_cs_prec_prior_m_beta`.
  * Appendix A: `csGammaLinearPriorPDFReal`,
    `csGammaLinearPriorMeasure_eq_withDensity`, `csInvGammaLinearPriorPDFReal`,
    `csInvGammaLinearPriorMeasure_eq_withDensity`.

## Formalization Notes

In `arXiv:2212.13612v1`, Theorem 1 (`\label{thm:cs_prec_prior}`, Section 2.1) transposes the shape
updates for $\alpha_1$ and $\alpha_2$ as $\alpha_1 \mapsto \alpha_1 + n(d-1)/2$ and
$\alpha_2 \mapsto \alpha_2 + n/2$. Because $Y_1 \sim \Gamma(\alpha_1, \lambda_1)$ governs
$\eta_1 + (d - 1)\eta_2$ (multiplicity $1$) while $Y_2 \sim \Gamma(\alpha_2, \lambda_2)$ governs
$\eta_1 - \eta_2$ (multiplicity $d - 1$), as shown in Appendix A and Section 3.2, the exact
posterior shape updates are $\alpha_1 \mapsto \alpha_1 + n/2$ and
$\alpha_2 \mapsto \alpha_2 + n(d-1)/2$, which are formalized here.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2212_13612

/-! ### 1. Gamma Linear Transformation Prior and Change of Variables -/

section GammaLinearPrior

private lemma measurableSet_csCone (d : ℕ) : MeasurableSet (csCone d) := by
  rw [csCone_def, show {p : ℝ × ℝ | 0 < p.1 ∧ -p.1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < p.1} =
      {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | -p.1 / ((d : ℝ) - 1) < p.2} ∩
        {p : ℝ × ℝ | p.2 < p.1}) by ext p; simp]
  exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    ((isOpen_lt (continuous_fst.neg.div_const _) continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_fst).measurableSet)

private lemma measurable_cone_ite {d : ℕ} {P : Prop} [Decidable P] {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ ↦ by
      classical
      exact if P ∧ p ∈ csCone d then f p else 0 := by
  classical
  by_cases hP : P
  · have heq : (fun p : ℝ × ℝ ↦ if P ∧ p ∈ csCone d then f p else 0) =
        (csCone d).indicator f := by
      ext p; by_cases hp : p ∈ csCone d <;> simp [hP, hp]
    rw [heq]; exact hf.indicator (measurableSet_csCone d)
  · have heq : (fun p : ℝ × ℝ ↦ if P ∧ p ∈ csCone d then f p else 0) = 0 := by
      ext p; simp [hP]
    rw [heq]; exact measurable_const

/-- Real-valued density of $\boldsymbol{\eta} = \mathbf{C}_d \mathbf{Y}$ for independent
$Y_j \sim \Gamma(\alpha_j, \lambda_j)$ ($j = 1, 2$), supported on $\mathcal{C}_d$. -/
def csGammaLinearPriorPDFReal (d : ℕ) (α₁ α₂ lam₁ lam₂ η₁ η₂ : ℝ) : ℝ := by
  classical
  exact if 2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ (η₁, η₂) ∈ csCone d then
    (((d : ℝ) - 1) ^ α₂ / (d : ℝ) ^ (α₁ + α₂ - 1)) *
      (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
      (η₁ - η₂) ^ (α₂ - 1) * (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁ - 1) *
      Real.exp (-((lam₁ + ((d : ℝ) - 1) * lam₂) / (d : ℝ)) * η₁ -
        (((d : ℝ) - 1) / (d : ℝ)) * (lam₁ - lam₂) * η₂)
  else 0

/-- Definitional unfolding of `csGammaLinearPriorPDFReal`. -/
theorem csGammaLinearPriorPDFReal_def (d : ℕ) (α₁ α₂ lam₁ lam₂ η₁ η₂ : ℝ) :
    csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ η₁ η₂ = by
      classical
      exact if 2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ (η₁, η₂) ∈ csCone d then
        (((d : ℝ) - 1) ^ α₂ / (d : ℝ) ^ (α₁ + α₂ - 1)) *
          (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
          (η₁ - η₂) ^ (α₂ - 1) * (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁ - 1) *
          Real.exp (-((lam₁ + ((d : ℝ) - 1) * lam₂) / (d : ℝ)) * η₁ -
            (((d : ℝ) - 1) / (d : ℝ)) * (lam₁ - lam₂) * η₂)
      else 0 := by rfl

/-- Formula for `csGammaLinearPriorPDFReal` on the valid parameter and cone locus. -/
@[simp, grind =]
theorem csGammaLinearPriorPDFReal_of_mem {d : ℕ} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℝ}
    (hd : 2 ≤ d) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hη : (η₁, η₂) ∈ csCone d) :
    csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ η₁ η₂ =
      (((d : ℝ) - 1) ^ α₂ / (d : ℝ) ^ (α₁ + α₂ - 1)) *
        (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
        (η₁ - η₂) ^ (α₂ - 1) * (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁ - 1) *
        Real.exp (-((lam₁ + ((d : ℝ) - 1) * lam₂) / (d : ℝ)) * η₁ -
          (((d : ℝ) - 1) / (d : ℝ)) * (lam₁ - lam₂) * η₂) := by
  classical
  simp [csGammaLinearPriorPDFReal_def, hd, hα₁, hα₂, hlam₁, hlam₂, hη]

/-- Vanishing of `csGammaLinearPriorPDFReal` outside `csCone d`. -/
@[simp, grind =]
theorem csGammaLinearPriorPDFReal_of_not_mem_cone {d : ℕ} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∉ csCone d) :
    csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ η₁ η₂ = 0 := by
  classical
  rw [csGammaLinearPriorPDFReal_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.2.2.2.2.2 hη

/-- Vanishing of `csGammaLinearPriorPDFReal` outside the valid parameter locus. -/
@[simp, grind =]
theorem csGammaLinearPriorPDFReal_of_not_valid {d : ℕ} {α₁ α₂ lam₁ lam₂ η₁ η₂ : ℝ}
    (h : ¬ (2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂)) :
    csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ η₁ η₂ = 0 := by
  classical
  rw [csGammaLinearPriorPDFReal_def, ite_eq_right_iff]
  exact fun h' ↦ absurd ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩ h

/-- Nonnegativity of `csGammaLinearPriorPDFReal` everywhere. -/
theorem csGammaLinearPriorPDFReal_nonneg (d : ℕ) (α₁ α₂ lam₁ lam₂ η₁ η₂ : ℝ) :
    0 ≤ csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ η₁ η₂ := by
  by_cases hv : 2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂
  · obtain ⟨hd, hα₁, hα₂, hlam₁, hlam₂⟩ := hv
    by_cases hη : (η₁, η₂) ∈ csCone d
    · rw [csGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hη]
      obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
      have : (0 : ℝ) < (d : ℝ) := by linarith
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have := Real.Gamma_pos_of_pos hα₁; have := Real.Gamma_pos_of_pos hα₂
      positivity
    · rw [csGammaLinearPriorPDFReal_of_not_mem_cone hη]
  · rw [csGammaLinearPriorPDFReal_of_not_valid hv]

/-- Borel measurability of `csGammaLinearPriorPDFReal` on `ℝ × ℝ`. -/
theorem measurable_csGammaLinearPriorPDFReal (d : ℕ) (α₁ α₂ lam₁ lam₂ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ p.1 p.2 := by
  classical
  have heq : (fun p : ℝ × ℝ ↦ csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ if (2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂) ∧ p ∈ csCone d then
        (((d : ℝ) - 1) ^ α₂ / (d : ℝ) ^ (α₁ + α₂ - 1)) *
          (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
          (p.1 - p.2) ^ (α₂ - 1) * (p.1 + ((d : ℝ) - 1) * p.2) ^ (α₁ - 1) *
          Real.exp (-((lam₁ + ((d : ℝ) - 1) * lam₂) / (d : ℝ)) * p.1 -
            (((d : ℝ) - 1) / (d : ℝ)) * (lam₁ - lam₂) * p.2)
      else 0 := by
    ext p; simp [csGammaLinearPriorPDFReal_def, and_assoc]
  rw [heq]; exact measurable_cone_ite (by fun_prop)

private def csLinTransLE {d : ℕ} (hd : 2 ≤ d) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := csLinTrans d
  map_add' x y := by ext <;> simp [csLinTrans_apply] <;> ring
  map_smul' r x := by ext <;> simp [csLinTrans_apply] <;> ring
  invFun := csLinTransInv d
  left_inv := csLinTransInv_csLinTrans hd
  right_inv := csLinTrans_csLinTransInv hd

private noncomputable def csLinTransCLE {d : ℕ} (hd : 2 ≤ d) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (csLinTransLE hd).toContinuousLinearEquiv

private lemma measurable_csLinTrans {d : ℕ} (hd : 2 ≤ d) : Measurable (csLinTrans d) :=
  (csLinTransCLE hd).continuous.measurable

private lemma abs_det_inv_csLinTransCLE {d : ℕ} (hd : 2 ≤ d) :
    |(LinearMap.det ((csLinTransCLE hd : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))⁻¹| =
      ((d : ℝ) - 1) / (d : ℝ) := by
  have hmat :
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        ((csLinTransCLE hd : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
        csLinTransMat d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, csLinTransCLE, csLinTransLE,
        csLinTrans_apply, csLinTransMat_apply, div_eq_inv_mul]
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hmat, abs_inv,
    (det_csLinTransMat hd).2, inv_div]

private lemma volume_prod_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  rw [← (volume_preserving_finTwoArrow ℝ).map_eq]
  exact e.toAddEquiv.isAddHaarMeasure_map (volume : Measure (Fin 2 → ℝ)) e.continuous
    e.symm.continuous

private lemma prod_withDensity_ofReal_eq
    (μ ν : Measure ℝ) [SigmaFinite ν]
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).prod
        (ν.withDensity fun y ↦ ENNReal.ofReal (g y)) =
      (μ.prod ν).withDensity fun p ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) := by
  have hfg : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) :=
    (hf.comp measurable_fst).ennreal_ofReal.mul (hg.comp measurable_snd).ennreal_ofReal
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul μ hf.ennreal_ofReal
      (measurable_measure_prodMk_left hs),
    lintegral_prod _ (hfg.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, withDensity_apply _ (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator (hs.preimage measurable_prodMk_left),
    ← lintegral_const_mul _ (hg.ennreal_ofReal.indicator (hs.preimage measurable_prodMk_left))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s <;> simp [hxy]

private lemma map_csLinTrans_withDensity {d : ℕ} (hd : 2 ≤ d)
    {g h : ℝ × ℝ → ℝ}
    (hg_supp : ∀ y, y ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → g y = 0)
    (hh_supp : ∀ η, η ∉ csCone d → h η = 0)
    (h_cov : ∀ y ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      (((d : ℝ) - 1) / (d : ℝ)) * g y = h (csLinTrans d y)) :
    ((volume : Measure (ℝ × ℝ)).withDensity fun y ↦ ENNReal.ofReal (g y)).map (csLinTrans d) =
      (volume : Measure (ℝ × ℝ)).withDensity fun η ↦ ENNReal.ofReal (h η) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hjac_nonneg : (0 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by linarith
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_isAddHaarMeasure
  have hT_eq : csLinTrans d = fun y : ℝ × ℝ ↦ (0 : ℝ × ℝ) + csLinTransCLE hd y := by
    ext y <;> simp [csLinTransCLE, csLinTransLE]
  rw [hT_eq, Measure.map_affine_withDensity volume (csLinTransCLE hd) 0]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have hsymm : (csLinTransCLE hd).symm η = csLinTransInv d η := rfl
  simp only [sub_zero]
  rw [abs_det_inv_csLinTransCLE hd, hsymm, ← ENNReal.ofReal_mul hjac_nonneg]
  congr 1
  by_cases hη : η ∈ csCone d
  · rw [h_cov _ (csLinTransInv_mem_quadrantPos hd hη), csLinTrans_csLinTransInv hd η]
  · have hy : csLinTransInv d η ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun hym ↦ by
      have hmem := csLinTrans_mem_csCone hd hym
      rw [csLinTrans_csLinTransInv hd η] at hmem
      exact hη hmem
    rw [hg_supp _ hy, mul_zero, hh_supp η hη]

private lemma isProbabilityMeasure_csLinTrans_prod {d : ℕ} (hd : 2 ≤ d)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure ((μ₁.prod μ₂).map (csLinTrans d)) :=
  ⟨by rw [Measure.map_apply (measurable_csLinTrans hd) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma gammaPDFReal_mul_cov {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {y : ℝ × ℝ} (hy : y ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    (((d : ℝ) - 1) / (d : ℝ)) *
        (ProbabilityTheory.gammaPDFReal α₁ lam₁ y.1 *
          ProbabilityTheory.gammaPDFReal α₂ lam₂ y.2) =
      csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ (csLinTrans d y).1 (csLinTrans d y).2 := by
  obtain ⟨hy1, hy2⟩ := hy
  rw [Set.mem_Ioi] at hy1 hy2
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [csGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ (csLinTrans_mem_csCone hd ⟨hy1, hy2⟩),
    TauCeti.Probability.gammaPDFReal_of_nonneg hy1.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hy2.le]
  have hsub : (csLinTrans d y).1 - (csLinTrans d y).2 = ((d : ℝ) / ((d : ℝ) - 1)) * y.2 := by
    simp only [csLinTrans_apply]; field_simp [hd1_pos.ne']; ring
  have hsum : (csLinTrans d y).1 + ((d : ℝ) - 1) * (csLinTrans d y).2 = (d : ℝ) * y.1 := by
    simp only [csLinTrans_apply]; field_simp [hd1_pos.ne']; ring
  have hexp :
      -((lam₁ + ((d : ℝ) - 1) * lam₂) / (d : ℝ)) * (csLinTrans d y).1 -
          (((d : ℝ) - 1) / (d : ℝ)) * (lam₁ - lam₂) * (csLinTrans d y).2 =
        -(lam₁ * y.1) + -(lam₂ * y.2) := by
    simp only [csLinTrans_apply]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
  rw [hsub, hsum, hexp, Real.exp_add, Real.mul_rpow (by positivity) hy2.le,
    Real.div_rpow hd_pos.le hd1_pos.le, Real.mul_rpow hd_pos.le hy1.le]
  have hd1_pow : ((d : ℝ) - 1) ^ α₂ * (1 / ((d : ℝ) - 1) ^ (α₂ - 1)) = (d : ℝ) - 1 := by
    rw [Real.rpow_sub hd1_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hd1_pos α₂).ne', hd1_pos.ne']
  have hd_pow :
      (d : ℝ) * ((d : ℝ) ^ (α₂ - 1) * (d : ℝ) ^ (α₁ - 1)) / (d : ℝ) ^ (α₁ + α₂ - 1) = 1 := by
    rw [← Real.rpow_add hd_pos]
    have h1 : (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one (d : ℝ)).symm
    conv_lhs => lhs; lhs; rw [h1]
    rw [← Real.rpow_add hd_pos]
    have hexp0 : (1 : ℝ) + (α₂ - 1 + (α₁ - 1)) = α₁ + α₂ - 1 := by ring
    rw [hexp0, div_self (Real.rpow_pos_of_pos hd_pos (α₁ + α₂ - 1)).ne']
  calc
    (((d : ℝ) - 1) / (d : ℝ)) *
        (lam₁ ^ α₁ / Real.Gamma α₁ * y.1 ^ (α₁ - 1) * Real.exp (-(lam₁ * y.1)) *
          (lam₂ ^ α₂ / Real.Gamma α₂ * y.2 ^ (α₂ - 1) * Real.exp (-(lam₂ * y.2))))
      = ((((d : ℝ) - 1) ^ α₂ * (1 / ((d : ℝ) - 1) ^ (α₂ - 1))) / ((d : ℝ) - 1)) *
          ((d : ℝ) * ((d : ℝ) ^ (α₂ - 1) * (d : ℝ) ^ (α₁ - 1)) / (d : ℝ) ^ (α₁ + α₂ - 1)) *
          ((((d : ℝ) - 1) / (d : ℝ)) *
            (lam₁ ^ α₁ / Real.Gamma α₁ * y.1 ^ (α₁ - 1) * Real.exp (-(lam₁ * y.1)) *
              (lam₂ ^ α₂ / Real.Gamma α₂ * y.2 ^ (α₂ - 1) * Real.exp (-(lam₂ * y.2))))) := by
        rw [hd1_pow, div_self hd1_pos.ne', hd_pow, one_mul, one_mul]
    _ = _ := by
        field_simp [hd_pos.ne', hd1_pos.ne',
          (Real.Gamma_pos_of_pos hα₁).ne', (Real.Gamma_pos_of_pos hα₂).ne']

/-- **Change-of-variables density theorem for $\mathbf{C}_d \mathbf{Y}$** (Appendix A). -/
theorem csGammaLinearPriorMeasure_eq_withDensity {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂ =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ p.1 p.2) := by
  have hgam : ∀ a r, ProbabilityTheory.gammaMeasure a r =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gammaPDFReal a r) x) := by
    intro a r
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp [hx, ProbabilityTheory.gammaPDF_eq, hx.le, ProbabilityTheory.gammaPDFReal]
    · simp [hx]
  rw [csGammaLinearPriorMeasure_def, hgam α₁ lam₁, hgam α₂ lam₂,
    prod_withDensity_ofReal_eq volume volume
      ((ProbabilityTheory.measurable_gammaPDFReal α₁ lam₁).indicator measurableSet_Ioi)
      ((ProbabilityTheory.measurable_gammaPDFReal α₂ lam₂).indicator measurableSet_Ioi),
    ← Measure.volume_eq_prod,
    withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ (ENNReal.ofReal_mul
      (Set.indicator_nonneg (fun _ _ ↦ ProbabilityTheory.gammaPDFReal_nonneg hα₁ hlam₁ _) _)).symm)]
  refine map_csLinTrans_withDensity hd (fun y hy ↦ ?_)
    (fun η hη ↦ csGammaLinearPriorPDFReal_of_not_mem_cone hη) (fun y hy ↦ ?_)
  · by_cases hy1 : y.1 ∈ Set.Ioi (0 : ℝ)
    · have hy2 : y.2 ∉ Set.Ioi (0 : ℝ) := fun h2 ↦ hy ⟨hy1, h2⟩
      simp only [Set.indicator_of_notMem hy2, mul_zero]
    · simp only [Set.indicator_of_notMem hy1, zero_mul]
  · simp only [Set.indicator_of_mem hy.1, Set.indicator_of_mem hy.2]
    exact gammaPDFReal_mul_cov hd hα₁ hα₂ hlam₁ hlam₂ hy

/-- For valid parameters, `csGammaLinearPriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_csGammaLinearPriorMeasure {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    IsProbabilityMeasure (csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα₁ hlam₁
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα₂ hlam₂
  rw [csGammaLinearPriorMeasure_def]
  exact isProbabilityMeasure_csLinTrans_prod hd _ _

/-- `csGammaLinearPriorMeasure` assigns zero mass to `(csCone d)ᶜ` when `2 ≤ d`. -/
theorem csGammaLinearPriorMeasure_compl_csCone {d : ℕ} (hd : 2 ≤ d) (α₁ α₂ lam₁ lam₂ : ℝ) :
    csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂ (csCone d)ᶜ = 0 := by
  have hae : ∀ᵐ y ∂(ProbabilityTheory.gammaMeasure α₁ lam₁).prod
      (ProbabilityTheory.gammaMeasure α₂ lam₂), y ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
  rw [csGammaLinearPriorMeasure_def,
    Measure.map_apply (measurable_csLinTrans hd) (measurableSet_csCone d).compl]
  exact measure_mono_null (t := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ)
    (fun _ hy hmem ↦ hy (csLinTrans_mem_csCone hd hmem)) (ae_iff.mp hae)

end GammaLinearPrior

/-! ### 2. Theorem 1: Known-Mean Conjugate Prior for Compound-Symmetric Precision -/

section Theorem1Precision

/-- Marginal likelihood / posterior normalizing factor for `csPrecLikelihood` integrated against
`csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂`. -/
def csPrecPosteriorConst (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (α₁ α₂ lam₁ lam₂ : ℝ) : ℝ :=
  let α₁' := α₁ + (n : ℝ) / 2
  let α₂' := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
  let lam₁' := lam₁ + onesDotMulVecOne S
  let lam₂' := lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1)
  Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
    ((d : ℝ) ^ (((n * d : ℕ) : ℝ) / 2) / ((d : ℝ) - 1) ^ (((n * (d - 1) : ℕ) : ℝ) / 2)) *
    ((lam₁ ^ α₁ * lam₂ ^ α₂) / (lam₁' ^ α₁' * lam₂' ^ α₂')) *
    ((Real.Gamma α₁' * Real.Gamma α₂') / (Real.Gamma α₁ * Real.Gamma α₂))

/-- Definitional unfolding of `csPrecPosteriorConst`. -/
theorem csPrecPosteriorConst_def (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (α₁ α₂ lam₁ lam₂ : ℝ) :
    csPrecPosteriorConst n d S α₁ α₂ lam₁ lam₂ =
      let α₁' := α₁ + (n : ℝ) / 2
      let α₂' := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
      let lam₁' := lam₁ + onesDotMulVecOne S
      let lam₂' := lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1)
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        ((d : ℝ) ^ (((n * d : ℕ) : ℝ) / 2) / ((d : ℝ) - 1) ^ (((n * (d - 1) : ℕ) : ℝ) / 2)) *
        ((lam₁ ^ α₁ * lam₂ ^ α₂) / (lam₁' ^ α₁' * lam₂' ^ α₂')) *
        ((Real.Gamma α₁' * Real.Gamma α₂') / (Real.Gamma α₁ * Real.Gamma α₂)) := by rfl

/-- Pointwise likelihood-prior product identity for Theorem 1. -/
theorem csPrecLikelihood_mul_csGammaLinearPriorPDFReal {n d : ℕ} (hd : 2 ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) {α₁ α₂ lam₁ lam₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hlam₁' : 0 < lam₁ + onesDotMulVecOne S)
    (hlam₂' : 0 < lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1))
    (η₁ η₂ : ℝ) :
    csPrecLikelihood n d S η₁ η₂ * csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ η₁ η₂ =
      csPrecPosteriorConst n d S α₁ α₂ lam₁ lam₂ *
        csGammaLinearPriorPDFReal d (α₁ + (n : ℝ) / 2) (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2)
          (lam₁ + onesDotMulVecOne S)
          (lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1)) η₁ η₂ := by
  by_cases hη : (η₁, η₂) ∈ csCone d
  · obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd1_nat : 1 ≤ d := by omega
    have hα₁' : 0 < α₁ + (n : ℝ) / 2 := by positivity
    have hα₂' : 0 < α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2 := by positivity
    rw [csPrecLikelihood_apply, csGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hη,
      csGammaLinearPriorPDFReal_of_mem hd hα₁' hα₂' hlam₁' hlam₂' hη,
      csPrecPosteriorConst_def]
    dsimp only
    have hp_sub :
        (η₁ - η₂) ^ (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2 - 1) =
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) * (η₁ - η₂) ^ (α₂ - 1) := by
      rw [← Real.rpow_add hsub]; congr 1; ring
    have hp_sum :
        (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁ + (n : ℝ) / 2 - 1) =
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) * (η₁ + ((d : ℝ) - 1) * η₂) ^ (α₁ - 1) := by
      rw [← Real.rpow_add hsum]; congr 1; ring
    have hexp :
        Real.exp (-(((lam₁ + onesDotMulVecOne S) +
              ((d : ℝ) - 1) * (lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1))) /
              (d : ℝ)) * η₁ -
            (((d : ℝ) - 1) / (d : ℝ)) * ((lam₁ + onesDotMulVecOne S) -
              (lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1))) * η₂) =
          Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace)) *
            Real.exp (-((lam₁ + ((d : ℝ) - 1) * lam₂) / (d : ℝ)) * η₁ -
              (((d : ℝ) - 1) / (d : ℝ)) * (lam₁ - lam₂) * η₂) := by
      rw [← Real.exp_add]; congr 1; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have hd1_rpow :
        ((d : ℝ) - 1) ^ α₂ = ((d : ℝ) - 1) ^ (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) /
          ((d : ℝ) - 1) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) := by
      rw [Real.rpow_add hd1_pos,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hd1_pos (((n * (d - 1) : ℕ) : ℝ) / 2)).ne']
    have hd_rpow :
        (d : ℝ) ^ (α₁ + α₂ - 1) =
          (d : ℝ) ^ ((α₁ + (n : ℝ) / 2) + (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) - 1) /
            (d : ℝ) ^ (((n * d : ℕ) : ℝ) / 2) := by
      have hexp_d : (α₁ + (n : ℝ) / 2) + (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) - 1 =
          (α₁ + α₂ - 1) + ((n * d : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1_nat, Nat.cast_one]; ring
      rw [hexp_d, Real.rpow_add hd_pos,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hd_pos (((n * d : ℕ) : ℝ) / 2)).ne']
    rw [hp_sub, hp_sum, hexp, hd1_rpow, hd_rpow]
    let C_cancel :=
      (lam₁ + onesDotMulVecOne S) ^ (α₁ + (n : ℝ) / 2) *
        ((lam₁ + onesDotMulVecOne S) ^ (α₁ + (n : ℝ) / 2))⁻¹ *
      ((lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1)) ^
          (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) *
        ((lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1)) ^
          (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2))⁻¹) *
      (Real.Gamma (α₁ + (n : ℝ) / 2) * (Real.Gamma (α₁ + (n : ℝ) / 2))⁻¹) *
      (Real.Gamma (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) *
        (Real.Gamma (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2))⁻¹)
    have hcancel : C_cancel = 1 := by
      dsimp only [C_cancel]
      rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam₁' _).ne',
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam₂' _).ne',
        mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα₁').ne',
        mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα₂').ne']
      ring
    calc
      _ = _ * C_cancel := by rw [hcancel, mul_one]
      _ = _ := by
        dsimp only [C_cancel]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
  · simp [csGammaLinearPriorPDFReal_of_not_mem_cone hη]

private lemma bayes_posterior_of_withDensity_eq
    {μ₀ μ₁ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ₁]
    {f₀ f₁ L : ℝ × ℝ → ℝ} {C : ℝ}
    (hμ₀ : μ₀ = volume.withDensity fun p ↦ ENNReal.ofReal (f₀ p))
    (hμ₁ : μ₁ = volume.withDensity fun p ↦ ENNReal.ofReal (f₁ p))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁) (hL_meas : Measurable L)
    (hL_nonneg : ∀ p, f₀ p ≠ 0 → 0 ≤ L p)
    (hC : 0 < C)
    (hprod : ∀ p, L p * f₀ p = C * f₁ p) :
    Integrable L μ₀ ∧
      ∫ p, L p ∂μ₀ = C ∧
      (ENNReal.ofReal (∫ p, L p ∂μ₀))⁻¹ • μ₀.withDensity (fun p ↦ ENNReal.ofReal (L p)) = μ₁ := by
  have hwd : μ₀.withDensity (fun p ↦ ENNReal.ofReal (L p)) = ENNReal.ofReal C • μ₁ := by
    rw [hμ₀, ← withDensity_mul _ hf₀_meas.ennreal_ofReal hL_meas.ennreal_ofReal, hμ₁]
    ext A hA
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul, withDensity_apply _ hA,
      ← lintegral_const_mul _ hf₁_meas.ennreal_ofReal]
    refine setLIntegral_congr_fun hA fun p _ ↦ ?_
    by_cases hp0 : f₀ p = 0
    · simp [hp0, (mul_eq_zero.mp (by rw [← hprod p, hp0, mul_zero])).resolve_left hC.ne']
    · simp only [Pi.mul_apply]
      rw [mul_comm, ← ENNReal.ofReal_mul (hL_nonneg p hp0), hprod p, ENNReal.ofReal_mul hC.le]
  have hlint : ∫⁻ p, ENNReal.ofReal (L p) ∂μ₀ = ENNReal.ofReal C := by
    simpa [withDensity_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul, measure_univ] using
      congr_arg (fun m : Measure (ℝ × ℝ) ↦ m Set.univ) hwd
  have hae_nonneg : ∀ᵐ p ∂μ₀, 0 ≤ L p := by
    rw [hμ₀, ae_withDensity_iff hf₀_meas.ennreal_ofReal]
    refine Filter.Eventually.of_forall fun p hp0 ↦ hL_nonneg p fun h0 ↦ by simp [h0] at hp0
  have heq_int : ∫ p, L p ∂μ₀ = C := by
    rw [integral_eq_lintegral_of_nonneg_ae hae_nonneg hL_meas.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal hC.le]
  refine ⟨⟨hL_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hae_nonneg, hlint]; exact ENNReal.ofReal_lt_top⟩,
    heq_int, ?_⟩
  rw [heq_int, hwd, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top, one_smul]

/-- **Theorem 1 (`\label{thm:cs_prec_prior}`, Section 2.1)**: conjugate Bayesian update for
`csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂` under `csPrecLikelihood n d S`. -/
theorem thm_cs_prec_prior {n d : ℕ} (hd : 2 ≤ d) (S : Matrix (Fin d) (Fin d) ℝ)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hS_ones : 0 ≤ onesDotMulVecOne S) (hS_bound : onesDotMulVecOne S ≤ (d : ℝ) * S.trace) :
    let α₁' := α₁ + (n : ℝ) / 2
    let α₂' := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
    let lam₁' := lam₁ + onesDotMulVecOne S
    let lam₂' := lam₂ + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1)
    let μ₀ := csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂
    let L := fun p : ℝ × ℝ ↦ csPrecLikelihood n d S p.1 p.2
    Integrable L μ₀ ∧
      ∫ p, L p ∂μ₀ = csPrecPosteriorConst n d S α₁ α₂ lam₁ lam₂ ∧
      (ENNReal.ofReal (∫ p, L p ∂μ₀))⁻¹ • μ₀.withDensity (fun p ↦ ENNReal.ofReal (L p)) =
        csGammaLinearPriorMeasure d α₁' α₂' lam₁' lam₂' := by
  intro α₁' α₂' lam₁' lam₂' μ₀ L
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hα₁' : 0 < α₁' := by dsimp only [α₁']; positivity
  have hα₂' : 0 < α₂' := by dsimp only [α₂']; positivity
  have hlam₁' : 0 < lam₁' := by dsimp only [lam₁']; linarith
  have hlam₂' : 0 < lam₂' := by
    dsimp only [lam₂']; linarith [div_nonneg (sub_nonneg.mpr hS_bound) hd1_pos.le]
  have : IsProbabilityMeasure (csGammaLinearPriorMeasure d α₁' α₂' lam₁' lam₂') :=
    isProbabilityMeasure_csGammaLinearPriorMeasure hd hα₁' hα₂' hlam₁' hlam₂'
  have hC : 0 < csPrecPosteriorConst n d S α₁ α₂ lam₁ lam₂ := by
    rw [csPrecPosteriorConst_def]; dsimp only
    have := Real.Gamma_pos_of_pos hα₁; have := Real.Gamma_pos_of_pos hα₂
    have := Real.Gamma_pos_of_pos hα₁'; have := Real.Gamma_pos_of_pos hα₂'
    have := Real.pi_pos; positivity
  have hL_meas : Measurable L := by
    rw [show L = fun p : ℝ × ℝ ↦ Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (p.1 - p.2) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (p.1 + ((d : ℝ) - 1) * p.2) ^ ((n : ℝ) / 2) *
        Real.exp (-p.1 * S.trace - p.2 * (onesDotMulVecOne S - S.trace)) from
      funext fun p ↦ csPrecLikelihood_def n d S p.1 p.2]
    fun_prop
  refine bayes_posterior_of_withDensity_eq
    (csGammaLinearPriorMeasure_eq_withDensity hd hα₁ hα₂ hlam₁ hlam₂)
    (csGammaLinearPriorMeasure_eq_withDensity hd hα₁' hα₂' hlam₁' hlam₂')
    (measurable_csGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂)
    (measurable_csGammaLinearPriorPDFReal d α₁' α₂' lam₁' lam₂') hL_meas (fun p hp0 ↦ ?_) hC
    (fun p ↦ csPrecLikelihood_mul_csGammaLinearPriorPDFReal hd S hα₁ hα₂ hlam₁ hlam₂
      hlam₁' hlam₂' p.1 p.2)
  have hcone : p ∈ csCone d := by
    by_contra hnc; exact hp0 (csGammaLinearPriorPDFReal_of_not_mem_cone hnc)
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd p).mp hcone
  dsimp only [L]; rw [csPrecLikelihood_apply]; have := Real.pi_pos; positivity

/-- Positive semidefiniteness of `S` implies `0 ≤ onesDotMulVecOne S ≤ d * S.trace`. -/
theorem posSemidef_onesDotMulVecOne_bounds {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    0 ≤ onesDotMulVecOne S ∧ onesDotMulVecOne S ≤ (d : ℝ) * S.trace := by
  refine ⟨?_, ?_⟩
  · simpa [onesDotMulVecOne_apply, Matrix.mulVec, dotProduct] using
      hS.dotProduct_mulVec_nonneg (fun _ : Fin d ↦ (1 : ℝ))
  · by_cases hd0 : d = 0
    · subst hd0; simp [onesDotMulVecOne_apply]
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      let u : Fin d → ℝ := fun _ ↦ 1
      have hsum_nonneg : 0 ≤ ∑ k : Fin d, (u - (d : ℝ) • Pi.single k (1 : ℝ)) ⬝ᵥ
          (S *ᵥ (u - (d : ℝ) • Pi.single k (1 : ℝ))) :=
        Finset.sum_nonneg fun k _ ↦
          hS.dotProduct_mulVec_nonneg (u - (d : ℝ) • Pi.single k (1 : ℝ))
      have hsum_eq : (∑ k : Fin d, (u - (d : ℝ) • Pi.single k (1 : ℝ)) ⬝ᵥ
            (S *ᵥ (u - (d : ℝ) • Pi.single k (1 : ℝ)))) =
          (d : ℝ) * ((d : ℝ) * S.trace - onesDotMulVecOne S) := by
        have hterm : ∀ k : Fin d, (u - (d : ℝ) • Pi.single k (1 : ℝ)) ⬝ᵥ
              (S *ᵥ (u - (d : ℝ) • Pi.single k (1 : ℝ))) =
            onesDotMulVecOne S - 2 * (d : ℝ) * (∑ j : Fin d, S k j) + (d : ℝ) ^ 2 * S k k := by
          intro k
          have hrowcol : (∑ i : Fin d, S i k) = ∑ x : Fin d, S k x :=
            Finset.sum_congr rfl fun j _ ↦ hS.1.apply k j
          simp only [u, onesDotMulVecOne_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
            Pi.smul_apply, Pi.single_apply, smul_eq_mul, Finset.sum_sub_distrib,
            sub_mul, mul_sub, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
            mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
          rw [show (∑ i : Fin d, S i k) = ∑ x : Fin d, S k x from hrowcol]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have htr : (∑ k : Fin d, S k k) = S.trace := rfl
        have hones : (∑ k : Fin d, ∑ j : Fin d, S k j) = onesDotMulVecOne S :=
          (onesDotMulVecOne_apply S).symm
        rw [htr, hones]; ring
      rw [hsum_eq] at hsum_nonneg
      linarith [nonneg_of_mul_nonneg_right hsum_nonneg hd_pos]

/-- Uncentered sample scatter matrix `sampleScatter x` is positive semidefinite. -/
theorem sampleScatter_posSemidef {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleScatter x).PosSemidef := by
  rw [sampleScatter_def]
  exact Matrix.posSemidef_sum Finset.univ fun i _ ↦
    Matrix.posSemidef_vecMulVec_self_star (x i).ofLp

end Theorem1Precision

/-! ### 3. Section 3.2 Normalizing Constant and $(m, \beta_1, \beta_2)$ Conjugacy -/

section Section32Parameterization

private lemma csGammaLinearPriorPDFReal_eq_csPrecPriorPDFReal {d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) (η₁ η₂ : ℝ) :
    csGammaLinearPriorPDFReal d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1)) η₁ η₂ =
      csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ := by
  by_cases hη : (η₁, η₂) ∈ csCone d
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hα₁ : 0 < (m + 2) / 2 := by linarith
    have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := by
      have : 0 < m * ((d : ℝ) - 1) := mul_pos hm hd1_pos; linarith
    have hlam₁ : 0 < β₁ + β₂ := by linarith
    have hlam₂_eq : β₁ - β₂ / ((d : ℝ) - 1) = (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']
    have hlam₂ : 0 < β₁ - β₂ / ((d : ℝ) - 1) := by
      rw [hlam₂_eq]; exact div_pos (sub_pos.mpr hhigh) hd1_pos
    rw [csGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hη,
      csPrecPriorPDFReal_of_mem hd hm hβ₁ hlow hhigh hη, csPriorNormConst_apply]
    have hlam₂_rpow :
        (β₁ - β₂ / ((d : ℝ) - 1)) ^ ((m * ((d : ℝ) - 1) + 2) / 2) =
          (((d : ℝ) - 1) * β₁ - β₂) ^ ((m * ((d : ℝ) - 1) + 2) / 2) /
            ((d : ℝ) - 1) ^ ((m * ((d : ℝ) - 1) + 2) / 2) := by
      rw [hlam₂_eq, Real.div_rpow (sub_nonneg.mpr hhigh.le) hd1_pos.le]
    have hexp_d : (m + 2) / 2 + (m * ((d : ℝ) - 1) + 2) / 2 - 1 = (m * (d : ℝ) + 2) / 2 := by ring
    have hexp_sub : (m * ((d : ℝ) - 1) + 2) / 2 - 1 = m * ((d : ℝ) - 1) / 2 := by ring
    have hexp_sum : (m + 2) / 2 - 1 = m / 2 := by ring
    have hexp_arg :
        -(((β₁ + β₂) + ((d : ℝ) - 1) * (β₁ - β₂ / ((d : ℝ) - 1))) / (d : ℝ)) * η₁ -
            (((d : ℝ) - 1) / (d : ℝ)) * ((β₁ + β₂) - (β₁ - β₂ / ((d : ℝ) - 1))) * η₂ =
          -β₁ * η₁ - β₂ * η₂ := by
      field_simp [hd_pos.ne', hd1_pos.ne']; ring
    rw [hlam₂_rpow, hexp_d, hexp_sub, hexp_sum, hexp_arg]
    field_simp [(Real.rpow_pos_of_pos hd1_pos _).ne', (Real.rpow_pos_of_pos hd_pos _).ne',
      (Real.Gamma_pos_of_pos hα₁).ne', (Real.Gamma_pos_of_pos hα₂).ne']
  · rw [csGammaLinearPriorPDFReal_of_not_mem_cone hη, csPrecPriorPDFReal_of_not_mem_cone hη]

/-- **Section 3.2 normalizing constant & density identity**:
`csPrecPriorMeasure d m β₁ β₂` has Lebesgue density `csPrecPriorPDFReal d m β₁ β₂`. -/
theorem csPrecPriorMeasure_eq_withDensity_csPrecPriorPDFReal {d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    csPrecPriorMeasure d m β₁ β₂ =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hα₁ : 0 < (m + 2) / 2 := by linarith
  have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := by
    have : 0 < m * ((d : ℝ) - 1) := mul_pos hm hd1_pos; linarith
  have hlam₁ : 0 < β₁ + β₂ := by linarith
  have hlam₂ : 0 < β₁ - β₂ / ((d : ℝ) - 1) := by
    have heq : β₁ - β₂ / ((d : ℝ) - 1) = (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']
    rw [heq]; exact div_pos (sub_pos.mpr hhigh) hd1_pos
  rw [csPrecPriorMeasure_def, csGammaLinearPriorMeasure_eq_withDensity hd hα₁ hα₂ hlam₁ hlam₂]
  congr 1 with p
  rw [csGammaLinearPriorPDFReal_eq_csPrecPriorPDFReal hd hm hβ₁ hlow hhigh p.1 p.2]

/-- **Section 3.2 $(m, \beta_1, \beta_2)$ conjugacy**: updating `csPrecPriorMeasure d m β₁ β₂` by
`csPrecLikelihood n d S` yields `csPrecPriorMeasure d (m + n) (β₁ + S.trace)
(β₂ + (onesDotMulVecOne S - S.trace))`. -/
theorem thm_cs_prec_prior_m_beta {n d : ℕ} (hd : 2 ≤ d) (S : Matrix (Fin d) (Fin d) ℝ)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (hS_ones : 0 ≤ onesDotMulVecOne S) (hS_bound : onesDotMulVecOne S ≤ (d : ℝ) * S.trace) :
    let m' := m + (n : ℝ)
    let β₁' := β₁ + S.trace
    let β₂' := β₂ + (onesDotMulVecOne S - S.trace)
    let μ₀ := csPrecPriorMeasure d m β₁ β₂
    let L := fun p : ℝ × ℝ ↦ csPrecLikelihood n d S p.1 p.2
    Integrable L μ₀ ∧
      (ENNReal.ofReal (∫ p, L p ∂μ₀))⁻¹ • μ₀.withDensity (fun p ↦ ENNReal.ofReal (L p)) =
        csPrecPriorMeasure d m' β₁' β₂' := by
  intro m' β₁' β₂' μ₀ L
  have _ := hβ₁
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1_nat : 1 ≤ d := by omega
  have hα₁ : 0 < (m + 2) / 2 := by linarith
  have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := by
    have : 0 < m * ((d : ℝ) - 1) := mul_pos hm hd1_pos; linarith
  have hlam₁ : 0 < β₁ + β₂ := by linarith
  have hlam₂ : 0 < β₁ - β₂ / ((d : ℝ) - 1) := by
    have heq : β₁ - β₂ / ((d : ℝ) - 1) = (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']
    rw [heq]; exact div_pos (sub_pos.mpr hhigh) hd1_pos
  obtain ⟨hint, _, hpost⟩ := thm_cs_prec_prior hd S hα₁ hα₂ hlam₁ hlam₂ hS_ones hS_bound
  have hα₁_eq : (m' + 2) / 2 = (m + 2) / 2 + (n : ℝ) / 2 := by dsimp only [m']; ring
  have hα₂_eq : (m' * ((d : ℝ) - 1) + 2) / 2 =
      (m * ((d : ℝ) - 1) + 2) / 2 + ((n * (d - 1) : ℕ) : ℝ) / 2 := by
    dsimp only [m']; rw [Nat.cast_mul, Nat.cast_sub hd1_nat, Nat.cast_one]; ring
  have hlam₁_eq : β₁' + β₂' = (β₁ + β₂) + onesDotMulVecOne S := by dsimp only [β₁', β₂']; ring
  have hlam₂_eq : β₁' - β₂' / ((d : ℝ) - 1) =
      (β₁ - β₂ / ((d : ℝ) - 1)) + ((d : ℝ) * S.trace - onesDotMulVecOne S) / ((d : ℝ) - 1) := by
    dsimp only [β₁', β₂']; field_simp [hd1_pos.ne']; ring
  have hμ₀ : csGammaLinearPriorMeasure d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
      (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1)) = μ₀ := (csPrecPriorMeasure_def d m β₁ β₂).symm
  rw [hμ₀] at hint hpost
  refine ⟨hint, ?_⟩
  rw [csPrecPriorMeasure_def, hα₁_eq, hα₂_eq, hlam₁_eq, hlam₂_eq]
  exact hpost

end Section32Parameterization

/-! ### 4. Inverse-Gamma Linear Transformation Prior and Theorem 2 -/

section InverseGammaLinearPrior

/-- Real-valued density of $\boldsymbol{\sigma} = \mathbf{C}_d \mathbf{Z}$ for independent
$Z_j \sim \Gamma^{-1}(\alpha_j, \lambda_j)$ ($j = 1, 2$), supported on $\mathcal{C}_d$. -/
def csInvGammaLinearPriorPDFReal (d : ℕ) (α₁ α₂ lam₁ lam₂ σ₁ σ₂ : ℝ) : ℝ := by
  classical
  exact if 2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ (σ₁, σ₂) ∈ csCone d then
    ((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
      (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
      (σ₁ - σ₂) ^ (-α₂ - 1) * (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-α₁ - 1) *
      Real.exp (-(d : ℝ) * lam₁ / (σ₁ + ((d : ℝ) - 1) * σ₂) -
        (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / (σ₁ - σ₂))
  else 0

/-- Definitional unfolding of `csInvGammaLinearPriorPDFReal`. -/
theorem csInvGammaLinearPriorPDFReal_def (d : ℕ) (α₁ α₂ lam₁ lam₂ σ₁ σ₂ : ℝ) :
    csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ σ₁ σ₂ = by
      classical
      exact if 2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ (σ₁, σ₂) ∈ csCone d then
        ((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
          (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
          (σ₁ - σ₂) ^ (-α₂ - 1) * (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-α₁ - 1) *
          Real.exp (-(d : ℝ) * lam₁ / (σ₁ + ((d : ℝ) - 1) * σ₂) -
            (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / (σ₁ - σ₂))
      else 0 := by rfl

/-- Formula for `csInvGammaLinearPriorPDFReal` on the valid parameter and cone locus. -/
@[simp, grind =]
theorem csInvGammaLinearPriorPDFReal_of_mem {d : ℕ} {α₁ α₂ lam₁ lam₂ σ₁ σ₂ : ℝ}
    (hd : 2 ≤ d) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hσ : (σ₁, σ₂) ∈ csCone d) :
    csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ σ₁ σ₂ =
      ((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
        (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
        (σ₁ - σ₂) ^ (-α₂ - 1) * (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-α₁ - 1) *
        Real.exp (-(d : ℝ) * lam₁ / (σ₁ + ((d : ℝ) - 1) * σ₂) -
          (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / (σ₁ - σ₂)) := by
  classical
  simp [csInvGammaLinearPriorPDFReal_def, hd, hα₁, hα₂, hlam₁, hlam₂, hσ]

/-- Vanishing of `csInvGammaLinearPriorPDFReal` outside `csCone d`. -/
@[simp, grind =]
theorem csInvGammaLinearPriorPDFReal_of_not_mem_cone {d : ℕ} {α₁ α₂ lam₁ lam₂ σ₁ σ₂ : ℝ}
    (hσ : (σ₁, σ₂) ∉ csCone d) :
    csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ σ₁ σ₂ = 0 := by
  classical
  rw [csInvGammaLinearPriorPDFReal_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.2.2.2.2.2 hσ

/-- Vanishing of `csInvGammaLinearPriorPDFReal` outside the valid parameter locus. -/
@[simp, grind =]
theorem csInvGammaLinearPriorPDFReal_of_not_valid {d : ℕ} {α₁ α₂ lam₁ lam₂ σ₁ σ₂ : ℝ}
    (h : ¬ (2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂)) :
    csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ σ₁ σ₂ = 0 := by
  classical
  rw [csInvGammaLinearPriorPDFReal_def, ite_eq_right_iff]
  exact fun h' ↦ absurd ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩ h

/-- Nonnegativity of `csInvGammaLinearPriorPDFReal` everywhere. -/
theorem csInvGammaLinearPriorPDFReal_nonneg (d : ℕ) (α₁ α₂ lam₁ lam₂ σ₁ σ₂ : ℝ) :
    0 ≤ csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ σ₁ σ₂ := by
  by_cases hv : 2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂
  · obtain ⟨hd, hα₁, hα₂, hlam₁, hlam₂⟩ := hv
    by_cases hσ : (σ₁, σ₂) ∈ csCone d
    · rw [csInvGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hσ]
      obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (σ₁, σ₂)).mp hσ
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
      have : (0 : ℝ) < (d : ℝ) := by linarith
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have := Real.Gamma_pos_of_pos hα₁; have := Real.Gamma_pos_of_pos hα₂
      positivity
    · rw [csInvGammaLinearPriorPDFReal_of_not_mem_cone hσ]
  · rw [csInvGammaLinearPriorPDFReal_of_not_valid hv]

/-- Borel measurability of `csInvGammaLinearPriorPDFReal` on `ℝ × ℝ`. -/
theorem measurable_csInvGammaLinearPriorPDFReal (d : ℕ) (α₁ α₂ lam₁ lam₂ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ p.1 p.2 := by
  classical
  have heq : (fun p : ℝ × ℝ ↦ csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ if (2 ≤ d ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂) ∧ p ∈ csCone d then
        ((d : ℝ) ^ (α₁ + α₂ + 1) / ((d : ℝ) - 1) ^ α₂) *
          (lam₁ ^ α₁ * lam₂ ^ α₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
          (p.1 - p.2) ^ (-α₂ - 1) * (p.1 + ((d : ℝ) - 1) * p.2) ^ (-α₁ - 1) *
          Real.exp (-(d : ℝ) * lam₁ / (p.1 + ((d : ℝ) - 1) * p.2) -
            (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / (p.1 - p.2))
      else 0 := by
    ext p; simp [csInvGammaLinearPriorPDFReal_def, and_assoc]
  rw [heq]; exact measurable_cone_ite (by fun_prop)

private lemma inverseGammaPDFReal_mul_cov {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {z : ℝ × ℝ} (hz : z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    (((d : ℝ) - 1) / (d : ℝ)) *
        (TauCeti.Probability.inverseGammaPDFReal α₁ lam₁ z.1 *
          TauCeti.Probability.inverseGammaPDFReal α₂ lam₂ z.2) =
      csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ (csLinTrans d z).1 (csLinTrans d z).2 := by
  obtain ⟨hz1, hz2⟩ := hz
  rw [Set.mem_Ioi] at hz1 hz2
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [csInvGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂
      (csLinTrans_mem_csCone hd ⟨hz1, hz2⟩),
    TauCeti.Probability.inverseGammaPDFReal_of_pos hα₁ hlam₁ hz1,
    TauCeti.Probability.inverseGammaPDFReal_of_pos hα₂ hlam₂ hz2]
  have hsub : (csLinTrans d z).1 - (csLinTrans d z).2 = ((d : ℝ) / ((d : ℝ) - 1)) * z.2 := by
    simp only [csLinTrans_apply]; field_simp [hd1_pos.ne']; ring
  have hsum : (csLinTrans d z).1 + ((d : ℝ) - 1) * (csLinTrans d z).2 = (d : ℝ) * z.1 := by
    simp only [csLinTrans_apply]; field_simp [hd1_pos.ne']; ring
  have hexp :
      -(d : ℝ) * lam₁ / ((csLinTrans d z).1 + ((d : ℝ) - 1) * (csLinTrans d z).2) -
          (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / ((csLinTrans d z).1 - (csLinTrans d z).2) =
        -lam₁ / z.1 + -lam₂ / z.2 := by
    rw [hsum, hsub]; field_simp [hd_pos.ne', hd1_pos.ne', hz1.ne', hz2.ne']; ring
  rw [hexp, hsub, hsum, Real.exp_add, Real.mul_rpow (by positivity) hz2.le,
    Real.div_rpow hd_pos.le hd1_pos.le, Real.mul_rpow hd_pos.le hz1.le]
  have hd_pow :
      (d : ℝ) * ((d : ℝ) ^ (α₁ + α₂ + 1) * ((d : ℝ) ^ (-α₂ - 1) * (d : ℝ) ^ (-α₁ - 1))) = 1 := by
    rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
    have h1 : (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one (d : ℝ)).symm
    conv_lhs => lhs; rw [h1]
    rw [← Real.rpow_add hd_pos]
    have hexp0 : (1 : ℝ) + (α₁ + α₂ + 1 + (-α₂ - 1 + (-α₁ - 1))) = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  have hd1_pow :
      ((d : ℝ) - 1) * (((d : ℝ) - 1) ^ α₂ * ((d : ℝ) - 1) ^ (-α₂ - 1)) = 1 := by
    rw [← Real.rpow_add hd1_pos]
    have h1 : (d : ℝ) - 1 = ((d : ℝ) - 1) ^ (1 : ℝ) := (Real.rpow_one ((d : ℝ) - 1)).symm
    conv_lhs => lhs; rw [h1]
    rw [← Real.rpow_add hd1_pos]
    have hexp0 : (1 : ℝ) + (α₂ + (-α₂ - 1)) = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  calc
    (((d : ℝ) - 1) / (d : ℝ)) *
        (lam₁ ^ α₁ / Real.Gamma α₁ * z.1 ^ (-α₁ - 1) * Real.exp (-lam₁ / z.1) *
          (lam₂ ^ α₂ / Real.Gamma α₂ * z.2 ^ (-α₂ - 1) * Real.exp (-lam₂ / z.2)))
      = ((d : ℝ) * ((d : ℝ) ^ (α₁ + α₂ + 1) * ((d : ℝ) ^ (-α₂ - 1) * (d : ℝ) ^ (-α₁ - 1)))) /
          (((d : ℝ) - 1) * (((d : ℝ) - 1) ^ α₂ * ((d : ℝ) - 1) ^ (-α₂ - 1))) *
          ((((d : ℝ) - 1) / (d : ℝ)) *
            (lam₁ ^ α₁ / Real.Gamma α₁ * z.1 ^ (-α₁ - 1) * Real.exp (-lam₁ / z.1) *
              (lam₂ ^ α₂ / Real.Gamma α₂ * z.2 ^ (-α₂ - 1) * Real.exp (-lam₂ / z.2)))) := by
        rw [hd_pow, hd1_pow, div_one, one_mul]
    _ = _ := by
        field_simp [hd_pos.ne', hd1_pos.ne',
          (Real.Gamma_pos_of_pos hα₁).ne', (Real.Gamma_pos_of_pos hα₂).ne',
          (Real.rpow_pos_of_pos hd1_pos (-α₂ - 1)).ne',
          (Real.rpow_pos_of_pos hd1_pos α₂).ne']

/-- **Change-of-variables density theorem for $\mathbf{C}_d \mathbf{Z}$** (Appendix A,
`\label{thm:cs_var_prior}` proof). -/
theorem csInvGammaLinearPriorMeasure_eq_withDensity {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    csInvGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂ =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ p.1 p.2) := by
  rw [csInvGammaLinearPriorMeasure_def,
    TauCeti.Probability.inverseGammaMeasure_eq_withDensity α₁ lam₁,
    TauCeti.Probability.inverseGammaMeasure_eq_withDensity α₂ lam₂,
    show TauCeti.Probability.inverseGammaPDF α₁ lam₁ =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α₁ lam₁ x) from
      funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal α₁ lam₁),
    show TauCeti.Probability.inverseGammaPDF α₂ lam₂ =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α₂ lam₂ x) from
      funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal α₂ lam₂),
    prod_withDensity_ofReal_eq (μ := volume) (ν := volume)
      (f := TauCeti.Probability.inverseGammaPDFReal α₁ lam₁)
      (g := TauCeti.Probability.inverseGammaPDFReal α₂ lam₂)
      (TauCeti.Probability.measurable_inverseGammaPDFReal α₁ lam₁)
      (TauCeti.Probability.measurable_inverseGammaPDFReal α₂ lam₂),
    ← Measure.volume_eq_prod]
  have hmul_eq : (volume.withDensity fun p : ℝ × ℝ ↦
      ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α₁ lam₁ p.1) *
        ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α₂ lam₂ p.2)) =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α₁ lam₁ p.1 *
          TauCeti.Probability.inverseGammaPDFReal α₂ lam₂ p.2) :=
    withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ (ENNReal.ofReal_mul
      (TauCeti.Probability.inverseGammaPDFReal_nonneg α₁ lam₁ p.1)).symm)
  rw [hmul_eq]
  refine map_csLinTrans_withDensity hd (fun z hz ↦ ?_)
    (fun σ hσ ↦ csInvGammaLinearPriorPDFReal_of_not_mem_cone hσ)
    (fun z hz ↦ inverseGammaPDFReal_mul_cov hd hα₁ hα₂ hlam₁ hlam₂ hz)
  by_cases hz1 : z.1 ≤ 0
  · rw [TauCeti.Probability.inverseGammaPDFReal_of_nonpos hz1, zero_mul]
  · push Not at hz1
    have hz2 : z.2 ≤ 0 := by by_contra h2; push Not at h2; exact hz ⟨hz1, h2⟩
    rw [TauCeti.Probability.inverseGammaPDFReal_of_nonpos hz2, mul_zero]

/-- For valid parameters, `csInvGammaLinearPriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_csInvGammaLinearPriorMeasure {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    IsProbabilityMeasure (csInvGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂) := by
  have := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hα₁ hlam₁
  have := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hα₂ hlam₂
  rw [csInvGammaLinearPriorMeasure_def]
  exact isProbabilityMeasure_csLinTrans_prod hd _ _

/-- Marginal likelihood / posterior normalizing factor for `csCovLikelihood` integrated against
`csInvGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂`. -/
def csCovPosteriorConst (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (α₁ α₂ lam₁ lam₂ : ℝ) : ℝ :=
  let α₁' := α₁ + (n : ℝ) / 2
  let α₂' := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
  let lam₁' := lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2)
  let lam₂' := lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2)
  (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
    (((d : ℝ) - 1) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) / (d : ℝ) ^ (((n * d : ℕ) : ℝ) / 2)) *
    ((lam₁ ^ α₁ * lam₂ ^ α₂) / (lam₁' ^ α₁' * lam₂' ^ α₂')) *
    ((Real.Gamma α₁' * Real.Gamma α₂') / (Real.Gamma α₁ * Real.Gamma α₂))

/-- Definitional unfolding of `csCovPosteriorConst`. -/
theorem csCovPosteriorConst_def (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (α₁ α₂ lam₁ lam₂ : ℝ) :
    csCovPosteriorConst n d S α₁ α₂ lam₁ lam₂ =
      let α₁' := α₁ + (n : ℝ) / 2
      let α₂' := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
      let lam₁' := lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2)
      let lam₂' :=
        lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2)
      (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
        (((d : ℝ) - 1) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) / (d : ℝ) ^ (((n * d : ℕ) : ℝ) / 2)) *
        ((lam₁ ^ α₁ * lam₂ ^ α₂) / (lam₁' ^ α₁' * lam₂' ^ α₂')) *
        ((Real.Gamma α₁' * Real.Gamma α₂') / (Real.Gamma α₁ * Real.Gamma α₂)) := by rfl

/-- Pointwise likelihood-prior product identity for Theorem 2. -/
theorem csCovLikelihood_mul_csInvGammaLinearPriorPDFReal {n d : ℕ} (hd : 2 ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) {α₁ α₂ lam₁ lam₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hlam₁' : 0 < lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2))
    (hlam₂' :
      0 < lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2))
    (σ₁ σ₂ : ℝ) :
    csCovLikelihood n d S σ₁ σ₂ * csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂ σ₁ σ₂ =
      csCovPosteriorConst n d S α₁ α₂ lam₁ lam₂ *
        csInvGammaLinearPriorPDFReal d (α₁ + (n : ℝ) / 2) (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2)
          (lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2))
          (lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2))
          σ₁ σ₂ := by
  by_cases hσ : (σ₁, σ₂) ∈ csCone d
  · obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (σ₁, σ₂)).mp hσ
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd1_nat : 1 ≤ d := by omega
    have hα₁' : 0 < α₁ + (n : ℝ) / 2 := by positivity
    have hα₂' : 0 < α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2 := by positivity
    rw [csCovLikelihood_apply, csInvGammaLinearPriorPDFReal_of_mem hd hα₁ hα₂ hlam₁ hlam₂ hσ,
      csInvGammaLinearPriorPDFReal_of_mem hd hα₁' hα₂' hlam₁' hlam₂' hσ,
      csCovPosteriorConst_def]
    dsimp only
    have hp_sub :
        (σ₁ - σ₂) ^ (-(α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) - 1) =
          (σ₁ - σ₂) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) * (σ₁ - σ₂) ^ (-α₂ - 1) := by
      rw [← Real.rpow_add hsub]; congr 1; ring
    have hp_sum :
        (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-(α₁ + (n : ℝ) / 2) - 1) =
          (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((n : ℝ) / 2)) *
            (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-α₁ - 1) := by
      rw [← Real.rpow_add hsum]; congr 1; ring
    have hexp :
        Real.exp (-(d : ℝ) * (lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2)) /
              (σ₁ + ((d : ℝ) - 1) * σ₂) -
            (((d : ℝ) / ((d : ℝ) - 1)) *
              (lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) /
                (2 * (d : ℝ) ^ 2))) / (σ₁ - σ₂)) =
          Real.exp (-(1 / 2 : ℝ) *
              ((S.trace - onesDotMulVecOne S / (d : ℝ)) / (σ₁ - σ₂) +
                (onesDotMulVecOne S / (d : ℝ)) / (σ₁ + ((d : ℝ) - 1) * σ₂))) *
            Real.exp (-(d : ℝ) * lam₁ / (σ₁ + ((d : ℝ) - 1) * σ₂) -
              (((d : ℝ) / ((d : ℝ) - 1)) * lam₂) / (σ₁ - σ₂)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hd_pos.ne', hd1_pos.ne', hsub.ne', hsum.ne']; ring
    have hd_rpow :
        (d : ℝ) ^ (α₁ + α₂ + 1) =
          (d : ℝ) ^ ((α₁ + (n : ℝ) / 2) + (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) + 1) /
            (d : ℝ) ^ (((n * d : ℕ) : ℝ) / 2) := by
      have hexp_d : (α₁ + (n : ℝ) / 2) + (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) + 1 =
          (α₁ + α₂ + 1) + ((n * d : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1_nat, Nat.cast_one]; ring
      rw [hexp_d]; symm
      rw [Real.rpow_add hd_pos,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hd_pos (((n * d : ℕ) : ℝ) / 2)).ne']
    have hd1_rpow :
        ((d : ℝ) - 1) ^ α₂ = ((d : ℝ) - 1) ^ (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) /
          ((d : ℝ) - 1) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) := by
      rw [Real.rpow_add hd1_pos,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hd1_pos (((n * (d - 1) : ℕ) : ℝ) / 2)).ne']
    rw [hp_sub, hp_sum, hexp, hd_rpow, hd1_rpow]
    let C_cancel :=
      (lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2)) ^ (α₁ + (n : ℝ) / 2) *
        ((lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2)) ^ (α₁ + (n : ℝ) / 2))⁻¹ *
      ((lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2)) ^
          (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) *
        ((lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2)) ^
          (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2))⁻¹) *
      (Real.Gamma (α₁ + (n : ℝ) / 2) * (Real.Gamma (α₁ + (n : ℝ) / 2))⁻¹) *
      (Real.Gamma (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2) *
        (Real.Gamma (α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2))⁻¹)
    have hcancel : C_cancel = 1 := by
      dsimp only [C_cancel]
      rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam₁' _).ne',
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam₂' _).ne',
        mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα₁').ne',
        mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα₂').ne']
      ring
    calc
      _ = _ * C_cancel := by rw [hcancel, mul_one]
      _ = _ := by
        dsimp only [C_cancel]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
  · simp [csInvGammaLinearPriorPDFReal_of_not_mem_cone hσ]

/-- **Theorem 2 (`\label{thm:cs_var_prior}`, Section 2.2)**: conjugate Bayesian update for
`csInvGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂` under `csCovLikelihood n d S`. -/
theorem thm_cs_var_prior {n d : ℕ} (hd : 2 ≤ d) (S : Matrix (Fin d) (Fin d) ℝ)
    {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hS_ones : 0 ≤ onesDotMulVecOne S) (hS_bound : onesDotMulVecOne S ≤ (d : ℝ) * S.trace) :
    let α₁' := α₁ + (n : ℝ) / 2
    let α₂' := α₂ + ((n * (d - 1) : ℕ) : ℝ) / 2
    let lam₁' := lam₁ + onesDotMulVecOne S / (2 * (d : ℝ) ^ 2)
    let lam₂' := lam₂ + ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) / (2 * (d : ℝ) ^ 2)
    let μ₀ := csInvGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂
    let L := fun p : ℝ × ℝ ↦ csCovLikelihood n d S p.1 p.2
    Integrable L μ₀ ∧
      ∫ p, L p ∂μ₀ = csCovPosteriorConst n d S α₁ α₂ lam₁ lam₂ ∧
      (ENNReal.ofReal (∫ p, L p ∂μ₀))⁻¹ • μ₀.withDensity (fun p ↦ ENNReal.ofReal (L p)) =
        csInvGammaLinearPriorMeasure d α₁' α₂' lam₁' lam₂' := by
  intro α₁' α₂' lam₁' lam₂' μ₀ L
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hα₁' : 0 < α₁' := by dsimp only [α₁']; positivity
  have hα₂' : 0 < α₂' := by dsimp only [α₂']; positivity
  have hlam₁' : 0 < lam₁' := by
    dsimp only [lam₁']; linarith [show 0 ≤ onesDotMulVecOne S / (2 * (d : ℝ) ^ 2) by positivity]
  have hlam₂' : 0 < lam₂' := by
    dsimp only [lam₂']
    have hnum : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) :=
      mul_nonneg hd1_pos.le (sub_nonneg.mpr hS_bound)
    linarith [show 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) * S.trace - onesDotMulVecOne S) /
      (2 * (d : ℝ) ^ 2) by positivity]
  have : IsProbabilityMeasure (csInvGammaLinearPriorMeasure d α₁' α₂' lam₁' lam₂') :=
    isProbabilityMeasure_csInvGammaLinearPriorMeasure hd hα₁' hα₂' hlam₁' hlam₂'
  have hC : 0 < csCovPosteriorConst n d S α₁ α₂ lam₁ lam₂ := by
    rw [csCovPosteriorConst_def]; dsimp only
    have := Real.Gamma_pos_of_pos hα₁; have := Real.Gamma_pos_of_pos hα₂
    have := Real.Gamma_pos_of_pos hα₁'; have := Real.Gamma_pos_of_pos hα₂'
    have := Real.pi_pos; positivity
  have hL_meas : Measurable L := by
    rw [show L = fun p : ℝ × ℝ ↦ (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
        (p.1 - p.2) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) *
        (p.1 + ((d : ℝ) - 1) * p.2) ^ (-((n : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) *
          ((S.trace - onesDotMulVecOne S / (d : ℝ)) / (p.1 - p.2) +
            (onesDotMulVecOne S / (d : ℝ)) / (p.1 + ((d : ℝ) - 1) * p.2))) from
      funext fun p ↦ csCovLikelihood_def n d S p.1 p.2]
    fun_prop
  refine bayes_posterior_of_withDensity_eq
    (csInvGammaLinearPriorMeasure_eq_withDensity hd hα₁ hα₂ hlam₁ hlam₂)
    (csInvGammaLinearPriorMeasure_eq_withDensity hd hα₁' hα₂' hlam₁' hlam₂')
    (measurable_csInvGammaLinearPriorPDFReal d α₁ α₂ lam₁ lam₂)
    (measurable_csInvGammaLinearPriorPDFReal d α₁' α₂' lam₁' lam₂') hL_meas (fun p hp0 ↦ ?_) hC
    (fun p ↦ csCovLikelihood_mul_csInvGammaLinearPriorPDFReal hd S hα₁ hα₂ hlam₁ hlam₂
      hlam₁' hlam₂' p.1 p.2)
  have hcone : p ∈ csCone d := by
    by_contra hnc; exact hp0 (csInvGammaLinearPriorPDFReal_of_not_mem_cone hnc)
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd p).mp hcone
  dsimp only [L]; rw [csCovLikelihood_apply]; have := Real.pi_pos; positivity

end InverseGammaLinearPrior

end Papers.arxiv_2212_13612

end
