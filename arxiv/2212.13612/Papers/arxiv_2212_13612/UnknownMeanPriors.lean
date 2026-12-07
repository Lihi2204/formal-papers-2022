module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v2),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.UnknownMean
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Measure-Level Unknown-Mean Conjugate Priors for Compound-Symmetric Models

Formalizes the hierarchical probability measures and measure-level `withDensity` Bayesian
posterior identities for Theorems 4.1 and 4.2 of `arXiv:2212.13612v2` (Section 4), complementing
the pointwise kernel identities in `UnknownMean.lean` and proved unconditionally under standard
Lean axioms:

1. **Conditional Gaussian kernels and joint hierarchical prior measures**:
   `normalCsPrecCondKernel`, `normalCsPrecPriorMeasure`, `normalCsCovCondKernel`,
   `normalCsCovPriorMeasure`, their Lebesgue density presentations
   (`normalCsPrecPriorMeasure_eq_withDensity`, `normalCsCovPriorMeasure_eq_withDensity`), and
   probability-measure proofs (`isProbabilityMeasure_normalCsPrecPriorMeasure`,
   `isProbabilityMeasure_normalCsCovPriorMeasure`).
2. **Measure-level conjugate posterior theorems (Theorems 4.1 and 4.2)**:
   `thm_prec_prior_unknown_mean` and `thm_var_prior_unknown_mean`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v2`):
  * Section 4, Theorem 4.1: `normalCsPrecCondKernel`, `normalCsPrecPriorMeasure`,
    `thm_prec_prior_unknown_mean`.
  * Section 4, Theorem 4.2: `normalCsCovCondKernel`, `normalCsCovPriorMeasure`,
    `thm_var_prior_unknown_mean`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2212_13612

/-! ### 1. Measurability and Matrix Helpers -/

section Helpers

private lemma d_sub_one_pos_real {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  linarith

private lemma measurableSet_csCone (d : ℕ) : MeasurableSet (csCone d) := by
  rw [show csCone d = {p : ℝ × ℝ | 0 < p.1 ∧ -p.1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < p.1} from
    Set.ext fun p ↦ mem_csCone_iff d p]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt (measurable_fst.neg.div_const _) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))

private lemma measurable_det_of_entries {α : Type*} [MeasurableSpace α] {d : ℕ}
    {S : α → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i j, Measurable fun a ↦ S a i j) :
    Measurable fun a ↦ (S a).det := by
  simp_rw [Matrix.det_apply]
  exact Finset.measurable_sum _ fun σ _ ↦
    (Finset.measurable_prod _ fun i _ ↦ hS (σ i) i).const_smul _

private lemma measurable_inv_entries_of_entries {α : Type*} [MeasurableSpace α] {d : ℕ}
    {S : α → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i j, Measurable fun a ↦ S a i j) :
    ∀ i j, Measurable fun a ↦ (S a)⁻¹ i j := by
  intro i j
  have hdet := measurable_det_of_entries hS
  have hadj : Measurable fun a ↦ (S a).adjugate i j := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_det_of_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hr] using hS r c
  rw [show (fun a ↦ (S a)⁻¹ i j) = fun a ↦ (S a).det⁻¹ * (S a).adjugate i j by
    ext a; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]]
  exact hdet.inv.mul hadj

private lemma measurable_multivariateGaussianPDFReal_of_entries {α : Type*} [MeasurableSpace α]
    {d : ℕ} {S : α → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i j, Measurable fun a ↦ S a i j)
    {u : α → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) :
    Measurable fun a ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (S a).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪u a, (S a)⁻¹.toEuclideanLin (u a)⟫ / 2) := by
  have hdet := measurable_det_of_entries hS
  have hinv := measurable_inv_entries_of_entries hS
  have hcoord : ∀ i : Fin d, Measurable fun a ↦ u a i := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hu
  have hquad : Measurable fun a ↦ ⟪u a, (S a)⁻¹.toEuclideanLin (u a)⟫ := by
    rw [show (fun a ↦ ⟪u a, (S a)⁻¹.toEuclideanLin (u a)⟫) =
        fun a ↦ ∑ i : Fin d, u a i * ∑ j : Fin d, (S a)⁻¹ i j * u a j by
      ext a
      have h1 : ⟪u a, (S a)⁻¹.toEuclideanLin (u a)⟫ = (u a).ofLp ⬝ᵥ ((S a)⁻¹ *ᵥ (u a).ofLp) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [h1, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec, dotProduct]]
    exact Finset.measurable_sum _ fun i _ ↦
      (hcoord i).mul (Finset.measurable_sum _ fun j _ ↦ (hinv i j).mul (hcoord j))
  exact ((hdet.pow_const _).const_mul _).mul ((hquad.neg.div_const 2).exp)

private lemma measurable_csMatrix_inv_entries (d : ℕ) (c : ℝ) :
    ∀ i j : Fin d, Measurable fun p : ℝ × ℝ ↦ (c • (csMatrix d p.1 p.2)⁻¹) i j := by
  have hinv := measurable_inv_entries_of_entries (S := fun p : ℝ × ℝ ↦ csMatrix d p.1 p.2)
    fun i j ↦ by simp only [csMatrix_apply]; split_ifs <;> fun_prop
  intro i j
  rw [show (fun p : ℝ × ℝ ↦ (c • (csMatrix d p.1 p.2)⁻¹) i j) =
      fun p ↦ c * (csMatrix d p.1 p.2)⁻¹ i j from rfl]
  exact (hinv i j).const_mul c

private lemma measurable_csMatrix_smul_entries (d : ℕ) (c : ℝ) :
    ∀ i j : Fin d, Measurable fun p : ℝ × ℝ ↦ (c • csMatrix d p.1 p.2) i j := fun i j ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul, csMatrix_apply]
  split_ifs <;> fun_prop

private lemma measurable_csPrecPriorPDFReal_of_valid {d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂)
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    Measurable fun p : ℝ × ℝ ↦ csPrecPriorPDFReal d m β₁ β₂ p.1 p.2 := by
  have h_eq : (fun p : ℝ × ℝ ↦ csPrecPriorPDFReal d m β₁ β₂ p.1 p.2) =
      fun p ↦ csGammaLinearPriorPDFReal d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1)) p.1 p.2 :=
    funext fun p ↦ (csGammaLinearPriorPDFReal_eq_csPrecPriorPDFReal hd hm hβ₁ hlow hhigh
      p.1 p.2).symm
  rw [h_eq]
  exact measurable_csGammaLinearPriorPDFReal d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
    (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1))

end Helpers

/-! ### 2. Conditional Gaussian Kernels and Joint Hierarchical Prior Measures -/

section JointMeasures

/-- Conditional Gaussian kernel $\boldsymbol\mu \mid (\eta_1, \eta_2) \sim
\mathcal{N}_d(\boldsymbol\nu, \frac{1}{2 m_{\boldsymbol\mu}}\boldsymbol{\mathcal{H}}^{-1})$
for Theorem 4.1. -/
def normalCsPrecCondKernel (d : ℕ) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.Kernel (ℝ × ℝ) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const (ℝ × ℝ) volume)
    (fun p μ ↦ TauCeti.Probability.multivariateGaussianPDF ν
      ((2 * m_μ)⁻¹ • (csMatrix d p.1 p.2)⁻¹) μ)

/-- Definitional unfolding of `normalCsPrecCondKernel`. -/
theorem normalCsPrecCondKernel_def (d : ℕ) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    normalCsPrecCondKernel d m_μ ν =
      ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const (ℝ × ℝ) volume)
        (fun p μ ↦ TauCeti.Probability.multivariateGaussianPDF ν
          ((2 * m_μ)⁻¹ • (csMatrix d p.1 p.2)⁻¹) μ) := by rfl

/-- Joint hierarchical prior measure on $((\eta_1, \eta_2), \boldsymbol\mu)$ in Theorem 4.1. -/
def normalCsPrecPriorMeasure (d : ℕ) (m_μ m_H : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) : Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) :=
  (csPrecPriorMeasure d m_H β₁ β₂) ⊗ₘ (normalCsPrecCondKernel d m_μ ν)

/-- Definitional unfolding of `normalCsPrecPriorMeasure`. -/
theorem normalCsPrecPriorMeasure_def (d : ℕ) (m_μ m_H : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) :
    normalCsPrecPriorMeasure d m_μ m_H ν β₁ β₂ =
      (csPrecPriorMeasure d m_H β₁ β₂) ⊗ₘ (normalCsPrecCondKernel d m_μ ν) := by rfl

/-- Conditional Gaussian kernel $\boldsymbol\mu \mid (\sigma_1, \sigma_2) \sim
\mathcal{N}_d(\boldsymbol\nu, \frac{1}{m_{\boldsymbol\mu}}\boldsymbol\Sigma)$
for Theorem 4.2. -/
def normalCsCovCondKernel (d : ℕ) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.Kernel (ℝ × ℝ) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const (ℝ × ℝ) volume)
    (fun p μ ↦ TauCeti.Probability.multivariateGaussianPDF ν
      ((1 / m_μ) • csMatrix d p.1 p.2) μ)

/-- Definitional unfolding of `normalCsCovCondKernel`. -/
theorem normalCsCovCondKernel_def (d : ℕ) (m_μ : ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    normalCsCovCondKernel d m_μ ν =
      ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const (ℝ × ℝ) volume)
        (fun p μ ↦ TauCeti.Probability.multivariateGaussianPDF ν
          ((1 / m_μ) • csMatrix d p.1 p.2) μ) := by rfl

/-- Joint hierarchical prior measure on $((\sigma_1, \sigma_2), \boldsymbol\mu)$ in Theorem 4.2. -/
def normalCsCovPriorMeasure (d : ℕ) (m_μ mSigma lam₁ lam₂ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) : Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) :=
  (csCovPriorMeasure d mSigma lam₁ lam₂) ⊗ₘ (normalCsCovCondKernel d m_μ ν)

/-- Definitional unfolding of `normalCsCovPriorMeasure`. -/
theorem normalCsCovPriorMeasure_def (d : ℕ) (m_μ mSigma lam₁ lam₂ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) :
    normalCsCovPriorMeasure d m_μ mSigma lam₁ lam₂ ν =
      (csCovPriorMeasure d mSigma lam₁ lam₂) ⊗ₘ (normalCsCovCondKernel d m_μ ν) := by rfl

private lemma measurable_normalCsPrecCondPDFReal (d : ℕ) (m_μ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry fun p : ℝ × ℝ ↦ fun μ : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal ν
        ((2 * m_μ)⁻¹ • (csMatrix d p.1 p.2)⁻¹) μ) := by
  have hm := measurable_multivariateGaussianPDFReal_of_entries
    (S := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (2 * m_μ)⁻¹ • (csMatrix d q.1.1 q.1.2)⁻¹)
    (fun i j ↦ (measurable_csMatrix_inv_entries d (2 * m_μ)⁻¹ i j).comp measurable_fst)
    (measurable_snd.sub (measurable_const (a := ν)))
  convert hm using 1
  ext ⟨p, μ⟩
  simp [Function.uncurry, TauCeti.Probability.multivariateGaussianPDFReal_def]

private lemma measurable_normalCsCovCondPDFReal (d : ℕ) (m_μ : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry fun p : ℝ × ℝ ↦ fun μ : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal ν
        ((1 / m_μ) • csMatrix d p.1 p.2) μ) := by
  have hm := measurable_multivariateGaussianPDFReal_of_entries
    (S := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (1 / m_μ) • csMatrix d q.1.1 q.1.2)
    (fun i j ↦ (measurable_csMatrix_smul_entries d (1 / m_μ) i j).comp measurable_fst)
    (measurable_snd.sub (measurable_const (a := ν)))
  convert hm using 1
  ext ⟨p, μ⟩
  simp [Function.uncurry, TauCeti.Probability.multivariateGaussianPDFReal_def]

/-- Evaluation of `normalCsPrecCondKernel` on `csCone d` recovers $\mathcal{N}_d(\boldsymbol\nu,
\frac{1}{2 m_{\boldsymbol\mu}} \boldsymbol{\mathcal{H}}^{-1})$. -/
theorem normalCsPrecCondKernel_apply {d : ℕ} (hd : 2 ≤ d) {m_μ : ℝ} (hm_μ : 0 < m_μ)
    (ν : EuclideanSpace ℝ (Fin d)) {p : ℝ × ℝ} (hp : p ∈ csCone d) :
    normalCsPrecCondKernel d m_μ ν p =
      ProbabilityTheory.multivariateGaussian ν ((2 * m_μ)⁻¹ • (csMatrix d p.1 p.2)⁻¹) := by
  have hm : Measurable (Function.uncurry fun (p : ℝ × ℝ) (μ : EuclideanSpace ℝ (Fin d)) ↦
      TauCeti.Probability.multivariateGaussianPDF ν
        ((2 * m_μ)⁻¹ • (csMatrix d p.1 p.2)⁻¹) μ) := by
    convert (measurable_normalCsPrecCondPDFReal d m_μ ν).ennreal_ofReal using 1
    ext ⟨q, μ⟩; simp [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [normalCsPrecCondKernel_def, ProbabilityTheory.Kernel.withDensity_apply _ hm,
    ProbabilityTheory.Kernel.const_apply]
  have hpd : ((2 * m_μ)⁻¹ • (csMatrix d p.1 p.2)⁻¹).PosDef :=
    ((csMatrix_posDef_iff hd p.1 p.2).mpr hp).inv.smul (by positivity)
  exact (TauCeti.Probability.multivariateGaussian_eq_withDensity hpd ν).symm

/-- Evaluation of `normalCsCovCondKernel` on `csCone d` recovers $\mathcal{N}_d(\boldsymbol\nu,
\frac{1}{m_{\boldsymbol\mu}} \boldsymbol\Sigma)$. -/
theorem normalCsCovCondKernel_apply {d : ℕ} (hd : 2 ≤ d) {m_μ : ℝ} (hm_μ : 0 < m_μ)
    (ν : EuclideanSpace ℝ (Fin d)) {p : ℝ × ℝ} (hp : p ∈ csCone d) :
    normalCsCovCondKernel d m_μ ν p =
      ProbabilityTheory.multivariateGaussian ν ((1 / m_μ) • csMatrix d p.1 p.2) := by
  have hm : Measurable (Function.uncurry fun (p : ℝ × ℝ) (μ : EuclideanSpace ℝ (Fin d)) ↦
      TauCeti.Probability.multivariateGaussianPDF ν
        ((1 / m_μ) • csMatrix d p.1 p.2) μ) := by
    convert (measurable_normalCsCovCondPDFReal d m_μ ν).ennreal_ofReal using 1
    ext ⟨q, μ⟩; simp [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [normalCsCovCondKernel_def, ProbabilityTheory.Kernel.withDensity_apply _ hm,
    ProbabilityTheory.Kernel.const_apply]
  have hpd : ((1 / m_μ) • csMatrix d p.1 p.2).PosDef :=
    ((csMatrix_posDef_iff hd p.1 p.2).mpr hp).smul (by positivity)
  exact (TauCeti.Probability.multivariateGaussian_eq_withDensity hpd ν).symm

private lemma compProd_withDensity_eq_withDensity {d : ℕ}
    {μ_marg : Measure (ℝ × ℝ)} [SFinite μ_marg]
    {f_marg : ℝ × ℝ → ℝ} (hf_meas : Measurable f_marg)
    (hμ_wd : μ_marg = volume.withDensity fun p ↦ ENNReal.ofReal (f_marg p))
    {g_cond : ℝ × ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g_cond))
    (hg_nonneg : ∀ p μ, 0 ≤ g_cond p μ) :
    μ_marg ⊗ₘ
        (ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const (ℝ × ℝ) volume)
          (fun p μ ↦ ENNReal.ofReal (g_cond p μ))) =
      (volume : Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d))).withDensity
        fun q ↦ ENNReal.ofReal (g_cond q.1 q.2 * f_marg q.1) := by
  let κ := ProbabilityTheory.Kernel.withDensity
    (ProbabilityTheory.Kernel.const (ℝ × ℝ) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun p μ ↦ ENNReal.ofReal (g_cond p μ))
  have hκ_meas : Measurable (Function.uncurry fun p μ ↦ ENNReal.ofReal (g_cond p μ)) :=
    hg_meas.ennreal_ofReal
  have : ProbabilityTheory.IsSFiniteKernel κ :=
    ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  have hjoint_meas : Measurable fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (g_cond q.1 q.2 * f_marg q.1) :=
    (hg_meas.mul (hf_meas.comp measurable_fst)).ennreal_ofReal
  ext s hs
  rw [Measure.compProd_apply hs, Measure.volume_eq_prod, withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _ (hjoint_meas.indicator hs).aemeasurable]
  rw [hμ_wd, lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun p ↦ ?_
  have hg1_meas : Measurable fun μ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g_cond p μ) :=
    (hg_meas.comp (measurable_prodMk_left (x := p))).ennreal_ofReal
  rw [Pi.mul_apply, ProbabilityTheory.Kernel.withDensity_apply' _ hκ_meas,
    ProbabilityTheory.Kernel.const_apply, ← lintegral_indicator (measurable_prodMk_left hs)]
  have h_eq_rhs :
      ENNReal.ofReal (f_marg p) *
          ∫⁻ μ : EuclideanSpace ℝ (Fin d),
            (Prod.mk p ⁻¹' s).indicator (fun μ ↦ ENNReal.ofReal (g_cond p μ)) μ =
        ∫⁻ μ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (f_marg p) *
            (Prod.mk p ⁻¹' s).indicator (fun μ ↦ ENNReal.ofReal (g_cond p μ)) μ :=
    (lintegral_const_mul _ (hg1_meas.indicator (measurable_prodMk_left hs))).symm
  refine h_eq_rhs.trans (lintegral_congr fun μ ↦ ?_)
  by_cases hmem : (p, μ) ∈ s
  · have hmem' : μ ∈ Prod.mk p ⁻¹' s := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    change ENNReal.ofReal (f_marg p) * ENNReal.ofReal (g_cond p μ) =
      ENNReal.ofReal (g_cond p μ * f_marg p)
    rw [mul_comm, ENNReal.ofReal_mul (hg_nonneg p μ)]
  · have hmem' : μ ∉ Prod.mk p ⁻¹' s := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]

/-- Lebesgue density presentation of `normalCsPrecPriorMeasure` in Theorem 4.1. -/
theorem normalCsPrecPriorMeasure_eq_withDensity {d : ℕ} (hd : 2 ≤ d)
    {m_μ m_H β₁ β₂ : ℝ} (hm_H : 0 < m_H) (hβ₁ : 0 < β₁)
    (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (ν : EuclideanSpace ℝ (Fin d)) :
    normalCsPrecPriorMeasure d m_μ m_H ν β₁ β₂ =
      volume.withDensity fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (normalCsPrecPriorPDFReal d m_μ m_H ν β₁ β₂ q.2 q.1.1 q.1.2) := by
  have hd1 := d_sub_one_pos_real hd
  have hm1 : 0 < (m_H + 2) / 2 := by positivity
  have hm2 : 0 < (m_H * ((d : ℝ) - 1) + 2) / 2 := by positivity
  have hr1 : 0 < β₁ + β₂ := by linarith
  have hr2 : 0 < β₁ - β₂ / ((d : ℝ) - 1) := by rw [sub_pos, div_lt_iff₀ hd1]; linarith
  have : IsProbabilityMeasure (csPrecPriorMeasure d m_H β₁ β₂) := by
    rw [csPrecPriorMeasure_def]
    exact isProbabilityMeasure_csGammaLinearPriorMeasure hd hm1 hm2 hr1 hr2
  have hwd := compProd_withDensity_eq_withDensity
    (measurable_csPrecPriorPDFReal_of_valid hd hm_H hβ₁ hlow hhigh)
    (csPrecPriorMeasure_eq_withDensity_csPrecPriorPDFReal hd hm_H hβ₁ hlow hhigh)
    (measurable_normalCsPrecCondPDFReal d m_μ ν)
    (fun p μ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  simpa [normalCsPrecPriorMeasure_def, normalCsPrecCondKernel_def,
    TauCeti.Probability.multivariateGaussianPDF_def, normalCsPrecPriorPDFReal_def] using hwd

/-- Lebesgue density presentation of `normalCsCovPriorMeasure` in Theorem 4.2. -/
theorem normalCsCovPriorMeasure_eq_withDensity {d : ℕ} (hd : 2 ≤ d)
    {m_μ mSigma lam₁ lam₂ : ℝ} (hmSigma : 0 < mSigma) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ν : EuclideanSpace ℝ (Fin d)) :
    normalCsCovPriorMeasure d m_μ mSigma lam₁ lam₂ ν =
      volume.withDensity fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (normalCsCovPriorPDFReal d m_μ mSigma lam₁ lam₂ ν q.2 q.1.1 q.1.2) := by
  have hd1 := d_sub_one_pos_real hd
  have ha1 : 0 < (mSigma + 2) / 2 := by positivity
  have ha2 : 0 < (mSigma * ((d : ℝ) - 1) + 2) / 2 := by positivity
  have : IsProbabilityMeasure (csCovPriorMeasure d mSigma lam₁ lam₂) := by
    rw [csCovPriorMeasure_def]
    exact isProbabilityMeasure_csInvGammaLinearPriorMeasure hd ha1 ha2 hlam₁ hlam₂
  have hwd := compProd_withDensity_eq_withDensity
    (μ_marg := csCovPriorMeasure d mSigma lam₁ lam₂)
    (measurable_csInvGammaLinearPriorPDFReal d ((mSigma + 2) / 2)
      ((mSigma * ((d : ℝ) - 1) + 2) / 2) lam₁ lam₂)
    (by
      rw [csCovPriorMeasure_def]
      exact csInvGammaLinearPriorMeasure_eq_withDensity hd ha1 ha2 hlam₁ hlam₂)
    (measurable_normalCsCovCondPDFReal d m_μ ν)
    (fun p μ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  simpa [normalCsCovPriorMeasure_def, normalCsCovCondKernel_def,
    TauCeti.Probability.multivariateGaussianPDF_def, normalCsCovPriorPDFReal_def] using hwd

private lemma isProbabilityMeasure_compProd_ae_univ {d : ℕ}
    {μ_marg : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ_marg]
    {κ : ProbabilityTheory.Kernel (ℝ × ℝ) (EuclideanSpace ℝ (Fin d))}
    [ProbabilityTheory.IsSFiniteKernel κ]
    (hκ : ∀ᵐ p ∂μ_marg, κ p Set.univ = 1) :
    IsProbabilityMeasure (μ_marg ⊗ₘ κ) := by
  refine ⟨?_⟩
  rw [Measure.compProd_apply MeasurableSet.univ]
  have hcongr : (fun p : ℝ × ℝ ↦ κ p (Prod.mk p ⁻¹' Set.univ)) =ᵐ[μ_marg] fun _ ↦ 1 :=
    hκ.mono fun p hp ↦ by simpa using hp
  rw [lintegral_congr_ae hcongr, lintegral_one, measure_univ]

/-- For valid hyperparameters, `normalCsPrecPriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_normalCsPrecPriorMeasure {d : ℕ} (hd : 2 ≤ d)
    {m_μ m_H β₁ β₂ : ℝ} (hm_μ : 0 < m_μ) (hm_H : 0 < m_H) (_hβ₁ : 0 < β₁)
    (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (ν : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (normalCsPrecPriorMeasure d m_μ m_H ν β₁ β₂) := by
  have hd1 := d_sub_one_pos_real hd
  have hm1 : 0 < (m_H + 2) / 2 := by positivity
  have hm2 : 0 < (m_H * ((d : ℝ) - 1) + 2) / 2 := by positivity
  have hr1 : 0 < β₁ + β₂ := by linarith
  have hr2 : 0 < β₁ - β₂ / ((d : ℝ) - 1) := by rw [sub_pos, div_lt_iff₀ hd1]; linarith
  have : IsProbabilityMeasure (csPrecPriorMeasure d m_H β₁ β₂) := by
    rw [csPrecPriorMeasure_def]
    exact isProbabilityMeasure_csGammaLinearPriorMeasure hd hm1 hm2 hr1 hr2
  have : ProbabilityTheory.IsSFiniteKernel (normalCsPrecCondKernel d m_μ ν) := by
    rw [normalCsPrecCondKernel_def]
    exact ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]; exact ENNReal.ofReal_ne_top
  refine isProbabilityMeasure_compProd_ae_univ ?_
  have hae : ∀ᵐ p ∂(csPrecPriorMeasure d m_H β₁ β₂), p ∈ csCone d := by
    change (csPrecPriorMeasure d m_H β₁ β₂) (csCone d)ᶜ = 0
    rw [csPrecPriorMeasure_def]
    exact csGammaLinearPriorMeasure_compl_csCone hd _ _ _ _
  exact hae.mono fun p hp ↦ by rw [normalCsPrecCondKernel_apply hd hm_μ ν hp, measure_univ]

/-- For valid hyperparameters, `normalCsCovPriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_normalCsCovPriorMeasure {d : ℕ} (hd : 2 ≤ d)
    {m_μ mSigma lam₁ lam₂ : ℝ} (hm_μ : 0 < m_μ) (hmSigma : 0 < mSigma)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ν : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (normalCsCovPriorMeasure d m_μ mSigma lam₁ lam₂ ν) := by
  have hd1 := d_sub_one_pos_real hd
  have ha1 : 0 < (mSigma + 2) / 2 := by positivity
  have ha2 : 0 < (mSigma * ((d : ℝ) - 1) + 2) / 2 := by positivity
  have : IsProbabilityMeasure (csCovPriorMeasure d mSigma lam₁ lam₂) := by
    rw [csCovPriorMeasure_def]
    exact isProbabilityMeasure_csInvGammaLinearPriorMeasure hd ha1 ha2 hlam₁ hlam₂
  have : ProbabilityTheory.IsSFiniteKernel (normalCsCovCondKernel d m_μ ν) := by
    rw [normalCsCovCondKernel_def]
    exact ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]; exact ENNReal.ofReal_ne_top
  refine isProbabilityMeasure_compProd_ae_univ ?_
  have hae : ∀ᵐ p ∂(csCovPriorMeasure d mSigma lam₁ lam₂), p ∈ csCone d := by
    change (csCovPriorMeasure d mSigma lam₁ lam₂) (csCone d)ᶜ = 0
    rw [csCovPriorMeasure_def,
      csInvGammaLinearPriorMeasure_eq_withDensity hd ha1 ha2 hlam₁ hlam₂,
      withDensity_apply _ (measurableSet_csCone d).compl]
    refine (setLIntegral_congr_fun (measurableSet_csCone d).compl fun p hp ↦ ?_).trans
      MeasureTheory.lintegral_zero
    rw [csInvGammaLinearPriorPDFReal_of_not_mem_cone hp, ENNReal.ofReal_zero]
  exact hae.mono fun p hp ↦ by rw [normalCsCovCondKernel_apply hd hm_μ ν hp, measure_univ]

end JointMeasures

/-! ### 3. Measure-Level Conjugate Posterior Theorems (Theorems 4.1 and 4.2) -/

section MeasureLevelConjugacy

private lemma bayes_posterior_unknown_mean_of_withDensity_eq {d : ℕ}
    {μ₀ μ₁ : Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₁]
    {f₀ f₁ L : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hμ₀ : μ₀ = volume.withDensity fun q ↦ ENNReal.ofReal (f₀ q))
    (hμ₁ : μ₁ = volume.withDensity fun q ↦ ENNReal.ofReal (f₁ q))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁) (hL_meas : Measurable L)
    (hL_nonneg : ∀ q, f₀ q ≠ 0 → 0 ≤ L q) (hC : 0 < C)
    (hprod : ∀ q, L q * f₀ q = C * f₁ q) :
    Integrable L μ₀ ∧ ∫ q, L q ∂μ₀ = C ∧
      (ENNReal.ofReal (∫ q, L q ∂μ₀))⁻¹ • μ₀.withDensity (fun q ↦ ENNReal.ofReal (L q)) = μ₁ := by
  have hwd : μ₀.withDensity (fun q ↦ ENNReal.ofReal (L q)) = ENNReal.ofReal C • μ₁ := by
    rw [hμ₀, ← withDensity_mul _ hf₀_meas.ennreal_ofReal hL_meas.ennreal_ofReal, hμ₁]
    ext A hA
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul, withDensity_apply _ hA,
      ← lintegral_const_mul _ hf₁_meas.ennreal_ofReal]
    refine setLIntegral_congr_fun hA fun q _ ↦ ?_
    by_cases hq0 : f₀ q = 0
    · simp [hq0, (mul_eq_zero.mp (by rw [← hprod q, hq0, mul_zero])).resolve_left hC.ne']
    · simp only [Pi.mul_apply]
      rw [mul_comm, ← ENNReal.ofReal_mul (hL_nonneg q hq0), hprod q, ENNReal.ofReal_mul hC.le]
  have hlint : ∫⁻ q, ENNReal.ofReal (L q) ∂μ₀ = ENNReal.ofReal C := by
    simpa [withDensity_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul, measure_univ] using
      congr_arg (fun m : Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) ↦ m Set.univ) hwd
  have hae_nonneg : ∀ᵐ q ∂μ₀, 0 ≤ L q := by
    rw [hμ₀, ae_withDensity_iff hf₀_meas.ennreal_ofReal]
    exact Filter.Eventually.of_forall fun q hq0 ↦ hL_nonneg q fun h0 ↦ by simp [h0] at hq0
  have heq_int : ∫ q, L q ∂μ₀ = C := by
    rw [integral_eq_lintegral_of_nonneg_ae hae_nonneg hL_meas.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal hC.le]
  refine ⟨⟨hL_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hae_nonneg, hlint]; exact ENNReal.ofReal_lt_top⟩,
    heq_int, ?_⟩
  rw [heq_int, hwd, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top, one_smul]

/-- **Theorem 4.1 (measure-level posterior conjugacy)**: updating `normalCsPrecPriorMeasure` by
`csPrecUnknownMeanLikelihood` yields the normalized posterior `normalCsPrecPriorMeasure` with
updated hyperparameters `(m_μ + n, m_H + n, ν', β₁', β₂')`. -/
theorem thm_prec_prior_unknown_mean {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {m_μ m_H β₁ β₂ : ℝ} (hm_μ : 0 < m_μ) (hm_H : 0 < m_H)
    (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν : EuclideanSpace ℝ (Fin d)) :
    let m_μ' := precUnknownMeanPostMμ n m_μ
    let m_H' := precUnknownMeanPostMH n m_H
    let ν' := precUnknownMeanPostNu x m_μ ν
    let β₁' := precUnknownMeanPostBeta1 x m_μ ν β₁
    let β₂' := precUnknownMeanPostBeta2 x m_μ ν β₂
    let μ₀ := normalCsPrecPriorMeasure d m_μ m_H ν β₁ β₂
    let L := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      csPrecUnknownMeanLikelihood n d x q.2 q.1.1 q.1.2
    Integrable L μ₀ ∧
      ∫ q, L q ∂μ₀ = precUnknownMeanPostConst n d x m_μ m_H ν β₁ β₂ ∧
      (ENNReal.ofReal (∫ q, L q ∂μ₀))⁻¹ • μ₀.withDensity (fun q ↦ ENNReal.ofReal (L q)) =
        normalCsPrecPriorMeasure d m_μ' m_H' ν' β₁' β₂' := by
  intro m_μ' m_H' ν' β₁' β₂' μ₀ L
  have hm_μ' : 0 < m_μ' := precUnknownMeanPostMμ_pos n hm_μ
  have hm_H' : 0 < m_H' := precUnknownMeanPostMH_pos n hm_H
  obtain ⟨hβ₁', hlow', hhigh'⟩ := precUnknownMeanPostBeta_mem_cone hd hm_μ hβ₁ hlow hhigh x ν
  have : IsProbabilityMeasure (normalCsPrecPriorMeasure d m_μ' m_H' ν' β₁' β₂') :=
    isProbabilityMeasure_normalCsPrecPriorMeasure hd hm_μ' hm_H' hβ₁' hlow' hhigh' ν'
  have hL_meas : Measurable L := by
    simp only [L, csPrecUnknownMeanLikelihood_def]
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    simpa [TauCeti.Probability.multivariateGaussianPDFReal_def] using
      measurable_multivariateGaussianPDFReal_of_entries
        (S := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (2 : ℝ)⁻¹ • (csMatrix d q.1.1 q.1.2)⁻¹)
        (fun a b ↦ (measurable_csMatrix_inv_entries d (2 : ℝ)⁻¹ a b).comp measurable_fst)
        ((measurable_const (a := x i)).sub measurable_snd)
  have hf_meas : ∀ {a b c₁ c₂ : ℝ} (v : EuclideanSpace ℝ (Fin d)),
      0 < b → 0 < c₁ → -c₁ < c₂ → c₂ < ((d : ℝ) - 1) * c₁ →
      Measurable fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        normalCsPrecPriorPDFReal d a b v c₁ c₂ q.2 q.1.1 q.1.2 :=
    fun {a b c₁ c₂} v hb hc₁ hcl hch ↦ by
      simp only [normalCsPrecPriorPDFReal_def]
      exact (measurable_normalCsPrecCondPDFReal d a v).mul
        ((measurable_csPrecPriorPDFReal_of_valid hd hb hc₁ hcl hch).comp measurable_fst)
  refine bayes_posterior_unknown_mean_of_withDensity_eq
    (normalCsPrecPriorMeasure_eq_withDensity hd hm_H hβ₁ hlow hhigh ν)
    (normalCsPrecPriorMeasure_eq_withDensity hd hm_H' hβ₁' hlow' hhigh' ν')
    (hf_meas ν hm_H hβ₁ hlow hhigh) (hf_meas ν' hm_H' hβ₁' hlow' hhigh') hL_meas
    (fun q _ ↦ by
      dsimp only [L]; rw [csPrecUnknownMeanLikelihood_apply]
      exact Finset.prod_nonneg fun i _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
    (precUnknownMeanPostConst_pos hd hm_μ hm_H hβ₁ hlow hhigh x ν)
    (fun q ↦ thm_prec_prior_unknown_mean_kernel hd hn hm_μ hm_H hβ₁ hlow hhigh x ν q.2
      q.1.1 q.1.2)

/-- **Theorem 4.2 (measure-level posterior conjugacy)**: updating `normalCsCovPriorMeasure` by
`csCovUnknownMeanLikelihood` yields the normalized posterior `normalCsCovPriorMeasure` with
updated hyperparameters `(m_μ + n, m_Σ + n, λ₁', λ₂', ν')`. -/
theorem thm_var_prior_unknown_mean {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {m_μ mSigma lam₁ lam₂ : ℝ} (hm_μ : 0 < m_μ) (hmSigma : 0 < mSigma)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ν : EuclideanSpace ℝ (Fin d)) :
    let m_μ' := precUnknownMeanPostMμ n m_μ
    let mSigma' := covUnknownMeanPostMSigma n mSigma
    let lam₁' := covUnknownMeanPostLam1 x m_μ ν lam₁
    let lam₂' := covUnknownMeanPostLam2 x m_μ ν lam₂
    let ν' := precUnknownMeanPostNu x m_μ ν
    let μ₀ := normalCsCovPriorMeasure d m_μ mSigma lam₁ lam₂ ν
    let L := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      csCovUnknownMeanLikelihood n d x q.2 q.1.1 q.1.2
    Integrable L μ₀ ∧
      ∫ q, L q ∂μ₀ = covUnknownMeanPostConst n d x m_μ mSigma ν lam₁ lam₂ ∧
      (ENNReal.ofReal (∫ q, L q ∂μ₀))⁻¹ • μ₀.withDensity (fun q ↦ ENNReal.ofReal (L q)) =
        normalCsCovPriorMeasure d m_μ' mSigma' lam₁' lam₂' ν' := by
  intro m_μ' mSigma' lam₁' lam₂' ν' μ₀ L
  have hm_μ' : 0 < m_μ' := precUnknownMeanPostMμ_pos n hm_μ
  have hmSigma' : 0 < mSigma' := covUnknownMeanPostMSigma_pos n hmSigma
  obtain ⟨hlam₁', hlam₂'⟩ := covUnknownMeanPostLam_pos hd hm_μ hlam₁ hlam₂ x ν
  have : IsProbabilityMeasure (normalCsCovPriorMeasure d m_μ' mSigma' lam₁' lam₂' ν') :=
    isProbabilityMeasure_normalCsCovPriorMeasure hd hm_μ' hmSigma' hlam₁' hlam₂' ν'
  have hL_meas : Measurable L := by
    simp only [L, csCovUnknownMeanLikelihood_def]
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    simpa [TauCeti.Probability.multivariateGaussianPDFReal_def] using
      measurable_multivariateGaussianPDFReal_of_entries
        (S := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ csMatrix d q.1.1 q.1.2)
        (fun a b ↦ by
          simp only [csMatrix_apply]; split_ifs <;> fun_prop)
        ((measurable_const (a := x i)).sub measurable_snd)
  have hf_meas : ∀ (a b c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      Measurable fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        normalCsCovPriorPDFReal d a b c₁ c₂ v q.2 q.1.1 q.1.2 := fun a b c₁ c₂ v ↦ by
    simp only [normalCsCovPriorPDFReal_def]
    exact (measurable_normalCsCovCondPDFReal d a v).mul
      ((measurable_csInvGammaLinearPriorPDFReal d ((b + 2) / 2)
        ((b * ((d : ℝ) - 1) + 2) / 2) c₁ c₂).comp measurable_fst)
  refine bayes_posterior_unknown_mean_of_withDensity_eq
    (normalCsCovPriorMeasure_eq_withDensity hd hmSigma hlam₁ hlam₂ ν)
    (normalCsCovPriorMeasure_eq_withDensity hd hmSigma' hlam₁' hlam₂' ν')
    (hf_meas m_μ mSigma lam₁ lam₂ ν) (hf_meas m_μ' mSigma' lam₁' lam₂' ν') hL_meas
    (fun q _ ↦ by
      dsimp only [L]; rw [csCovUnknownMeanLikelihood_apply]
      exact Finset.prod_nonneg fun i _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
    (covUnknownMeanPostConst_pos hd hm_μ hmSigma hlam₁ hlam₂ x ν)
    (fun q ↦ thm_var_prior_unknown_mean_kernel hd hn hm_μ hmSigma hlam₁ hlam₂ x ν q.2
      q.1.1 q.1.2)

end MeasureLevelConjugacy

section NonVacuity

example :
    ∃ x : Fin 1 → EuclideanSpace ℝ (Fin 2), ∃ ν : EuclideanSpace ℝ (Fin 2),
      Integrable (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
          csPrecUnknownMeanLikelihood 1 2 x q.2 q.1.1 q.1.2)
        (normalCsPrecPriorMeasure 2 1 1 ν 1 0) :=
  ⟨fun _ ↦ 0, 0,
    (thm_prec_prior_unknown_mean (n := 1) (d := 2) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).1⟩

example :
    ∃ x : Fin 1 → EuclideanSpace ℝ (Fin 2), ∃ ν : EuclideanSpace ℝ (Fin 2),
      Integrable (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
          csCovUnknownMeanLikelihood 1 2 x q.2 q.1.1 q.1.2)
        (normalCsCovPriorMeasure 2 1 1 1 1 ν) :=
  ⟨fun _ ↦ 0, 0,
    (thm_var_prior_unknown_mean (n := 1) (d := 2) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).1⟩

end NonVacuity

end Papers.arxiv_2212_13612

end
