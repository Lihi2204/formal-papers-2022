module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v1),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.Defs
public import Papers.arxiv_2209_13184.Examples
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Weak Derivative and Importance Sampling Weak Derivative (ISWD) Theorems

Formalizes Sections 2.1 and 3.2 of Cheng Jie and Michael C. Fu, *Using Importance Sampling in
Estimating Weak Derivative* (`arXiv:2209.13184v1`):
1. **Weak derivative decompositions and CDF sensitivity** (`hasWeakDensityDeriv_gaussian`,
   `hasWeakDensityDeriv_gamma`, `hasWeakDensityDeriv_exponential`,
   `integral_deriv_Iic_eq_cdfOfDensity_deriv`, `hasDerivAt_cdfOfDensity`):
   instantiations of `HasWeakDensityDeriv` from Section 2.2 and the CDF weak derivative identity
   $\partial_\theta F(x; \theta) = \int_{-\infty}^x \partial_\theta f(t; \theta)\,dt =
   c(\theta) \int_{-\infty}^x (f^+(t; \theta) - f^-(t; \theta))\,dt$.
2. **Product-density sensitivity and classical WD identities**
   (`prodDensity_eq_mul_prodDensityExcept`, `prodDensity_update_eq`,
   `wdIidEstimator_eq_wdSumEstimator`, `hasDerivAt_integral_prodDensity_coord`):
   leave-one-out factorization and coordinatewise sensitivity (Equations (4), (6), (10)).
3. **ISWD unbiasedness theorems** (`iswdIidEstimator_eq_iswdSumEstimator`,
   `iswdCoordEstimator_mul_prodDensity_eq`, `integral_iswdCoordEstimator_eq_wd`,
   `integral_iswdCoordEstimator_eq_deriv`, `integral_iswdIidEstimator_eq_deriv`):
   equivalence of single-run likelihood-ratio estimators to classical WD estimators and
   unbiasedness for heterogeneous and i.i.d. coordinates (Equations (14)–(15)).

## Formalization notes

In `main.tex:155,160`, the leave-one-out joint density is written $f_{-1}(x_1, \dots, x_N)$
instead of $f_{-i}(x_1, \dots, x_N)$. We use `prodDensityExcept f i x` indexed by `i`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2209_13184

section ParametricDifferentiationHelper

private lemma hasDerivAt_integral_of_ae_dominated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℝ → α → ℝ} {g' bound : α → ℝ} {P : α → Prop}
    {θ ε : ℝ} (hε : 0 < ε)
    (h_meas : ∀ t ∈ Metric.ball θ ε, AEStronglyMeasurable (g t) μ)
    (h_int : Integrable (g θ) μ)
    (hg'_meas : AEStronglyMeasurable g' μ)
    (hbound_int : Integrable bound μ)
    (hP : ∀ᵐ x ∂μ, P x)
    (hae_θ : (fun x ↦ deriv (fun s ↦ g s x) θ) =ᵐ[μ] g')
    (hderiv : ∀ x, P x → ∀ t ∈ Metric.ball θ ε,
      ∃ d, HasDerivAt (fun s ↦ g s x) d t ∧ ‖d‖ ≤ bound x) :
    HasDerivAt (fun t ↦ ∫ x, g t x ∂μ) (∫ x, g' x ∂μ) θ := by
  have hae_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball θ ε, ‖deriv (fun s ↦ g s x) t‖ ≤ bound x := by
    filter_upwards [hP] with x hx t ht
    obtain ⟨d, hd, hdb⟩ := hderiv x hx t ht
    rwa [hd.deriv]
  have hae_deriv : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball θ ε,
      HasDerivAt (fun s ↦ g s x) (deriv (fun s ↦ g s x) t) t := by
    filter_upwards [hP] with x hx t ht
    obtain ⟨d, hd, _⟩ := hderiv x hx t ht
    rwa [hd.deriv]
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds θ hε) (Filter.eventually_of_mem (Metric.ball_mem_nhds θ hε) h_meas)
    h_int (hg'_meas.congr hae_θ.symm) hae_bound hbound_int hae_deriv
  rw [integral_congr_ae hae_θ] at hparam
  exact hparam.2

end ParametricDifferentiationHelper

section WeakDensityDecomposition

/-- Non-vacuity instance (Gaussian): $\mathcal{N}(\theta, \sigma^2)$ satisfies
`HasWeakDensityDeriv` on all of `ℝ` ($S = \emptyset$) for every $\theta \in \mathbb{R}$ and
$\sigma > 0$. -/
theorem hasWeakDensityDeriv_gaussian (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasWeakDensityDeriv
      (fun x t ↦ gaussianPDFReal t (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x)
      (fun x t ↦ gaussianPosDensity t σ x)
      (fun x t ↦ gaussianNegDensity t σ x)
      (fun _ ↦ gaussianWeakCoeff σ)
      ∅ θ where
  null_except := measure_empty
  pos_nonneg x := gaussianPosDensity_nonneg θ σ x
  neg_nonneg x := gaussianNegDensity_nonneg θ σ x
  pos_measurable := measurable_gaussianPosDensity θ σ
  neg_measurable := measurable_gaussianNegDensity θ σ
  pos_integral_one := integral_gaussianPosDensity θ hσ
  neg_integral_one := integral_gaussianNegDensity θ hσ
  hasDerivAt_density x _ := hasDerivAt_gaussianPDFReal θ hσ x

/-- Non-vacuity instance (Gamma): $\mathrm{Gamma}(\alpha, \theta)$ satisfies
`HasWeakDensityDeriv` with null exception set $S = \{0\}$ for every $\alpha > 0, \theta > 0$. -/
theorem hasWeakDensityDeriv_gamma {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    HasWeakDensityDeriv
      (fun x t ↦ gammaPDFReal α t⁻¹ x)
      (fun x t ↦ gammaPosDensity α t x)
      (fun x t ↦ gammaNegDensity α t x)
      (gammaWeakCoeff α)
      {0} θ where
  null_except := measure_singleton 0
  pos_nonneg x := gammaPosDensity_nonneg hα hθ x
  neg_nonneg x := gammaNegDensity_nonneg hα hθ x
  pos_measurable := by rw [gammaPosDensity_def]; exact measurable_gammaPDFReal (α + 1) θ⁻¹
  neg_measurable := by rw [gammaNegDensity_def]; exact measurable_gammaPDFReal α θ⁻¹
  pos_integral_one := integral_gammaPosDensity hα hθ
  neg_integral_one := integral_gammaNegDensity hα hθ
  hasDerivAt_density _ hx := hasDerivAt_gammaPDFReal hα hθ hx

/-- Non-vacuity instance (Exponential): $\mathrm{Exp}(\theta)$ satisfies `HasWeakDensityDeriv`
with null exception set $S = \{0\}$ for every $\theta > 0$. -/
theorem hasWeakDensityDeriv_exponential {θ : ℝ} (hθ : 0 < θ) :
    HasWeakDensityDeriv
      (fun x t ↦ exponentialPDFReal t⁻¹ x)
      (fun x t ↦ expPosDensity t x)
      (fun x t ↦ expNegDensity t x)
      expWeakCoeff
      {0} θ where
  null_except := measure_singleton 0
  pos_nonneg x := by
    rw [expPosDensity_apply]
    exact gammaPDFReal_nonneg (by norm_num) (inv_pos.mpr hθ) x
  neg_nonneg x := by
    rw [expNegDensity_apply]
    exact exponentialPDFReal_nonneg (inv_pos.mpr hθ) x
  pos_measurable := by rw [expPosDensity_def]; exact measurable_gammaPDFReal 2 θ⁻¹
  neg_measurable := by rw [expNegDensity_def]; exact measurable_exponentialPDFReal θ⁻¹
  pos_integral_one := integral_expPosDensity hθ
  neg_integral_one := integral_expNegDensity hθ
  hasDerivAt_density _ hx := hasDerivAt_exponentialPDFReal hθ hx

private lemma hasDerivAt_cdfOfDensity_aux {f fPos fNeg : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    {S : Set ℝ} {θ x : ℝ} {ε : ℝ} {bound : ℝ → ℝ}
    (hwd : HasWeakDensityDeriv f fPos fNeg c S θ)
    (hε : 0 < ε)
    (hf_meas : ∀ t ∈ Metric.ball θ ε, AEStronglyMeasurable (fun y ↦ f y t)
      (volume.restrict (Set.Iic x)))
    (hf_int : IntegrableOn (fun y ↦ f y θ) (Set.Iic x))
    (hbound_int : IntegrableOn bound (Set.Iic x))
    (hderiv : ∀ y ∈ Set.Iic x, y ∉ S → ∀ t ∈ Metric.ball θ ε,
      ∃ d, HasDerivAt (fun s ↦ f y s) d t ∧ ‖d‖ ≤ bound y) :
    HasDerivAt (fun t ↦ cdfOfDensity f t x)
      (∫ y in Set.Iic x, deriv (fun s ↦ f y s) θ) θ ∧
      (fun y ↦ deriv (fun s ↦ f y s) θ) =ᵐ[volume.restrict (Set.Iic x)]
        fun y ↦ c θ * (fPos y θ - fNeg y θ) := by
  let μx := volume.restrict (Set.Iic x)
  have hnull_compl : ∀ᵐ y ∂volume, y ∉ S := ae_iff.mpr (by simpa using hwd.null_except)
  have hP : ∀ᵐ y ∂μx, y ∈ Set.Iic x ∧ y ∉ S := by
    dsimp only [μx]
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hnull_compl] with y hyS hyx
    exact ⟨hyx, hyS⟩
  have hae_θ_eq : (fun y ↦ deriv (fun s ↦ f y s) θ) =ᵐ[μx]
      fun y ↦ c θ * (fPos y θ - fNeg y θ) := by
    filter_upwards [hP] with y hy
    exact (hwd.hasDerivAt_density y hy.2).deriv
  have hd_meas : AEStronglyMeasurable (fun y ↦ deriv (fun s ↦ f y s) θ) μx :=
    ((hwd.pos_measurable.sub hwd.neg_measurable).const_mul (c θ)).aestronglyMeasurable.congr
      hae_θ_eq.symm
  have hparam := hasDerivAt_integral_of_ae_dominated (μ := μx)
    (g := fun t y ↦ f y t) (g' := fun y ↦ deriv (fun s ↦ f y s) θ)
    (P := fun y ↦ y ∈ Set.Iic x ∧ y ∉ S) hε hf_meas hf_int hd_meas hbound_int hP
    Filter.EventuallyEq.rfl fun y hy t ht ↦ hderiv y hy.1 hy.2 t ht
  simp only [cdfOfDensity_apply]
  exact ⟨hparam, hae_θ_eq⟩

/-- **CDF Weak Derivative Identity** (`main.tex`, Section 2.1, lines 193–207):
Under a locally integrable dominating bound on $\partial_\theta f(t; \vartheta)$ over
$t \in (-\infty, x]$,
$\frac{\partial}{\partial \theta} \int_{-\infty}^x f(t; \theta)\,dt =
c(\theta) \int_{-\infty}^x \bigl(f^+(t; \theta) - f^-(t; \theta)\bigr)\,dt$. -/
theorem hasDerivAt_cdfOfDensity {f fPos fNeg : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    {S : Set ℝ} {θ x : ℝ} {ε : ℝ} {bound : ℝ → ℝ}
    (hwd : HasWeakDensityDeriv f fPos fNeg c S θ)
    (hε : 0 < ε)
    (hf_meas : ∀ t ∈ Metric.ball θ ε, AEStronglyMeasurable (fun y ↦ f y t)
      (volume.restrict (Set.Iic x)))
    (hf_int : IntegrableOn (fun y ↦ f y θ) (Set.Iic x))
    (hbound_int : IntegrableOn bound (Set.Iic x))
    (hderiv : ∀ y ∈ Set.Iic x, y ∉ S → ∀ t ∈ Metric.ball θ ε,
      ∃ d, HasDerivAt (fun s ↦ f y s) d t ∧ ‖d‖ ≤ bound y) :
    HasDerivAt (fun t ↦ cdfOfDensity f t x)
      (c θ * ∫ t in Set.Iic x, (fPos t θ - fNeg t θ)) θ := by
  obtain ⟨hparam, hae_θ_eq⟩ :=
    hasDerivAt_cdfOfDensity_aux hwd hε hf_meas hf_int hbound_int hderiv
  rw [integral_congr_ae hae_θ_eq, integral_const_mul] at hparam
  exact hparam

/-- **CDF Integral-of-Derivative Identity** (`main.tex`, Section 2.1, lines 193–207):
Under the dominated-differentiation hypotheses of `hasDerivAt_cdfOfDensity`,
$\int_{-\infty}^x \partial_\theta f(t; \theta)\,dt =
c(\theta) \int_{-\infty}^x \bigl(f^+(t; \theta) - f^-(t; \theta)\bigr)\,dt$. -/
theorem integral_deriv_Iic_eq_cdfOfDensity_deriv {f fPos fNeg : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    {S : Set ℝ} {θ x : ℝ} {ε : ℝ} {bound : ℝ → ℝ}
    (hwd : HasWeakDensityDeriv f fPos fNeg c S θ)
    (hε : 0 < ε)
    (hf_meas : ∀ t ∈ Metric.ball θ ε, AEStronglyMeasurable (fun y ↦ f y t)
      (volume.restrict (Set.Iic x)))
    (hf_int : IntegrableOn (fun y ↦ f y θ) (Set.Iic x))
    (hbound_int : IntegrableOn bound (Set.Iic x))
    (hderiv : ∀ y ∈ Set.Iic x, y ∉ S → ∀ t ∈ Metric.ball θ ε,
      ∃ d, HasDerivAt (fun s ↦ f y s) d t ∧ ‖d‖ ≤ bound y) :
    (∫ t in Set.Iic x, deriv (fun s ↦ f t s) θ) =
      c θ * ∫ t in Set.Iic x, (fPos t θ - fNeg t θ) :=
  (hasDerivAt_cdfOfDensity_aux hwd hε hf_meas hf_int hbound_int hderiv).1.unique
    (hasDerivAt_cdfOfDensity hwd hε hf_meas hf_int hbound_int hderiv)

end WeakDensityDecomposition

section ProductDensitiesAndEstimators

/-- Factorization $f(x) = f_i(x_i) f_{-i}(x)$. -/
theorem prodDensity_eq_mul_prodDensityExcept {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N)
    (x : Fin N → ℝ) :
    prodDensity f x = f i (x i) * prodDensityExcept f i x := by
  rw [prodDensity_apply, prodDensityExcept_apply]
  exact (mul_prod_erase univ (fun j ↦ f j (x j)) (mem_univ i)).symm

/-- Updating coordinate $i$'s density to $g$ replaces $f_i(x_i)$ by $g(x_i)$ in the product
density: $f[i \mapsto g](x) = g(x_i) f_{-i}(x)$. -/
theorem prodDensity_update_eq {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) (g : ℝ → ℝ)
    (x : Fin N → ℝ) :
    prodDensity (Function.update f i g) x = g (x i) * prodDensityExcept f i x := by
  rw [prodDensity_eq_mul_prodDensityExcept (Function.update f i g) i x,
    Function.update_self, prodDensityExcept_apply, prodDensityExcept_apply]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- Consistency of `wdIidEstimator` and `wdSumEstimator` when $c_i = c(\theta)$. -/
theorem wdIidEstimator_eq_wdSumEstimator {N : ℕ} (cθ : ℝ) (Y : (Fin N → ℝ) → ℝ)
    (X XPos XNeg : Fin N → ℝ) :
    wdIidEstimator cθ Y X XPos XNeg = wdSumEstimator (fun _ ↦ cθ) Y X XPos XNeg := by
  simp only [wdIidEstimator_apply, wdSumEstimator_apply, wdCoordEstimator_apply, mul_sum]

/-- Consistency of `iswdIidEstimator` and `iswdSumEstimator` for i.i.d. coordinates. -/
theorem iswdIidEstimator_eq_iswdSumEstimator {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ)
    (Y : (Fin N → ℝ) → ℝ) (X : Fin N → ℝ) :
    iswdIidEstimator cθ f fPos fNeg Y X =
      iswdSumEstimator (fun _ ↦ cθ) (fun _ ↦ f) (fun _ ↦ fPos) (fun _ ↦ fNeg) Y X := by
  simp only [iswdIidEstimator_apply, iswdSumEstimator_apply, iswdCoordEstimator_apply]

end ProductDensitiesAndEstimators

section SensitivityAndISWDTheorems

/-- Cylinder sets `{x : Fin N → ℝ | x i ∈ S}` over a Lebesgue-null set `S : Set ℝ` have zero
product Lebesgue measure on `Fin N → ℝ`. -/
lemma volume_eval_mem_eq_zero {N : ℕ} (i : Fin N) {S : Set ℝ} (hS : volume S = 0) :
    volume {x : Fin N → ℝ | x i ∈ S} = 0 := by
  obtain ⟨T, hST, _, hT_vol⟩ := exists_measurable_superset_of_null hS
  refine measure_mono_null
    (s := {x : Fin N → ℝ | x i ∈ S}) (t := {x : Fin N → ℝ | x i ∈ T})
    (fun _ hx ↦ hST hx) ?_
  have hpi : {x : Fin N → ℝ | x i ∈ T} =
      Set.pi Set.univ (fun j : Fin N ↦ if j = i then T else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hxi j ↦ by split_ifs with hji <;> [exact hji ▸ hxi; trivial],
      fun h ↦ by simpa using h i⟩
  rw [hpi, volume_pi_pi]
  exact prod_eq_zero (mem_univ i) (by simp [hT_vol])

/-- Pointwise change-of-measure identity for the single-coordinate ISWD estimator:
whenever $f_i(x_i) \ne 0$ whenever $Y(x)(f_i^+(x_i) - f_i^-(x_i)) f_{-i}(x) \ne 0$,
$\mathrm{iswdCoordEstimator}(x) \cdot f(x) =
c_i Y(x)\bigl(f[i \mapsto f_i^+](x) - f[i \mapsto f_i^-](x)\bigr)$. -/
theorem iswdCoordEstimator_mul_prodDensity_eq {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N)
    (hsupp : ∀ x : Fin N → ℝ,
      Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x ≠ 0 → f i (x i) ≠ 0)
    (x : Fin N → ℝ) :
    iswdCoordEstimator c f fPos fNeg Y i x * prodDensity f x =
      c i * Y x * (prodDensity (Function.update f i (fPos i)) x -
        prodDensity (Function.update f i (fNeg i)) x) := by
  rw [prodDensity_eq_mul_prodDensityExcept f i x,
    prodDensity_update_eq f i (fPos i) x, prodDensity_update_eq f i (fNeg i) x,
    iswdCoordEstimator_apply]
  by_cases hzero : Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x = 0
  · have h1 : c i * Y x * (fPos i (x i) / f i (x i) - fNeg i (x i) / f i (x i)) *
        (f i (x i) * prodDensityExcept f i x) =
        c i * (Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x) *
          (f i (x i) / f i (x i)) := by ring
    have h2 : c i * Y x * (fPos i (x i) * prodDensityExcept f i x -
        fNeg i (x i) * prodDensityExcept f i x) =
        c i * (Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x) := by ring
    rw [h1, h2, hzero]
    simp
  · field_simp [hsupp x hzero]

/-- **Integral ISWD = WD Identity** (`main.tex`, Section 3.2, lines 423–470):
Integrating the single-coordinate ISWD estimator against the nominal joint density $f(x)$
equals $c_i \int Y(x) (f[i \mapsto f_i^+](x) - f[i \mapsto f_i^-](x))\,dx$. -/
theorem integral_iswdCoordEstimator_eq_wd {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N)
    (hsupp : ∀ x : Fin N → ℝ,
      Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x ≠ 0 → f i (x i) ≠ 0) :
    ∫ x : Fin N → ℝ, iswdCoordEstimator c f fPos fNeg Y i x * prodDensity f x =
      c i * ∫ x : Fin N → ℝ, Y x * (prodDensity (Function.update f i (fPos i)) x -
        prodDensity (Function.update f i (fNeg i)) x) := by
  have hcongr : ∫ x : Fin N → ℝ, iswdCoordEstimator c f fPos fNeg Y i x * prodDensity f x =
      ∫ x : Fin N → ℝ, c i * (Y x * (prodDensity (Function.update f i (fPos i)) x -
        prodDensity (Function.update f i (fNeg i)) x)) := by
    congr 1 with x
    rw [iswdCoordEstimator_mul_prodDensity_eq c f fPos fNeg Y i hsupp x]
    ring
  rw [hcongr, integral_const_mul]

/-- **Coordinatewise Sensitivity & Weak Derivative Formula** (Equations (4) and (6),
`main.tex`, Section 2.1, lines 139–157 and 212–239):
Differentiating $\int Y(x) \prod_{j=1}^N f_j(x_j; \theta_j)\,dx$ with respect to $\theta_i$
yields $c_i(\theta_i) \int Y(x) \bigl(f[i \mapsto f_i^+(\cdot, \theta_i)](x) -
f[i \mapsto f_i^-(\cdot, \theta_i)](x)\bigr)\,dx$. -/
theorem hasDerivAt_integral_prodDensity_coord {N : ℕ}
    (f fPos fNeg : Fin N → ℝ → ℝ → ℝ) (c : Fin N → ℝ → ℝ)
    (Θ : Fin N → ℝ) (i : Fin N) {S : Set ℝ} {ε : ℝ} {bound : (Fin N → ℝ) → ℝ}
    (hwd : HasWeakDensityDeriv (f i) (fPos i) (fNeg i) (c i) S (Θ i))
    (Y : (Fin N → ℝ) → ℝ)
    (hε : 0 < ε)
    (h_meas : ∀ t ∈ Metric.ball (Θ i) ε, AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun j y ↦ f j y (Θ j)) x))
    (hd_meas : AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ c i (Θ i) * (Y x *
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x -
         prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x)))
      volume)
    (hbound_int : Integrable bound)
    (hderiv : ∀ x : Fin N → ℝ, x i ∉ S → ∀ t ∈ Metric.ball (Θ i) ε,
      ∃ d, HasDerivAt
        (fun s ↦ Y x * prodDensity
          (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y s)) x) d t ∧
        ‖d‖ ≤ bound x) :
    HasDerivAt
      (fun t ↦ ∫ x : Fin N → ℝ, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x)
      (c i (Θ i) * ∫ x : Fin N → ℝ, Y x *
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x -
         prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x))
      (Θ i) := by
  have hcompl : ∀ᵐ x : Fin N → ℝ ∂volume, x i ∉ S :=
    ae_iff.mpr (by simpa using volume_eval_mem_eq_zero i hwd.null_except)
  let g : ℝ → (Fin N → ℝ) → ℝ := fun t x ↦
    Y x * prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x
  let g_θ : (Fin N → ℝ) → ℝ := fun x ↦
    c i (Θ i) * (Y x *
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x -
       prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x))
  have hae_θ_hasDeriv : ∀ᵐ x : Fin N → ℝ ∂volume, HasDerivAt (fun s ↦ g s x) (g_θ x) (Θ i) := by
    filter_upwards [hcompl] with x hx
    let f₀ : Fin N → ℝ → ℝ := fun j y ↦ f j y (Θ j)
    have hfun : (fun s ↦ g s x) = fun s ↦ (Y x * prodDensityExcept f₀ i x) * f i (x i) s := by
      ext s; dsimp only [g]; rw [prodDensity_update_eq f₀ i (fun y ↦ f i y s) x]; ring
    rw [hfun]
    have hd := (hwd.hasDerivAt_density (x i) hx).const_mul (Y x * prodDensityExcept f₀ i x)
    convert hd using 1
    dsimp only [g_θ]
    rw [prodDensity_update_eq f₀ i (fun y ↦ fPos i y (Θ i)) x,
      prodDensity_update_eq f₀ i (fun y ↦ fNeg i y (Θ i)) x]
    ring
  have h_int_at : Integrable (g (Θ i)) := by
    have hupd : Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y (Θ i)) =
        fun j y ↦ f j y (Θ j) := Function.update_eq_self_iff.mpr rfl
    dsimp only [g]; rwa [hupd]
  have hparam := hasDerivAt_integral_of_ae_dominated hε h_meas h_int_at hd_meas hbound_int
    hcompl (hae_θ_hasDeriv.mono fun _ hx ↦ hx.deriv) hderiv
  rw [integral_const_mul] at hparam
  exact hparam

/-- **Coordinatewise ISWD Unbiasedness Theorem** (`main.tex`, Section 3.2, lines 423–470):
Under the weak derivative decomposition of $f_i$, the expectation of the single-coordinate
ISWD estimator equals the exact partial derivative
$\frac{\partial}{\partial \theta_i} \int Y(x) \prod_{j=1}^N f_j(x_j; \theta_j)\,dx$. -/
theorem integral_iswdCoordEstimator_eq_deriv {N : ℕ}
    (f fPos fNeg : Fin N → ℝ → ℝ → ℝ) (c : Fin N → ℝ → ℝ)
    (Θ : Fin N → ℝ) (i : Fin N) {S : Set ℝ} {ε : ℝ} {bound : (Fin N → ℝ) → ℝ}
    (hwd : HasWeakDensityDeriv (f i) (fPos i) (fNeg i) (c i) S (Θ i))
    (Y : (Fin N → ℝ) → ℝ)
    (hsupp : ∀ x : Fin N → ℝ,
      Y x * (fPos i (x i) (Θ i) - fNeg i (x i) (Θ i)) *
        prodDensityExcept (fun j y ↦ f j y (Θ j)) i x ≠ 0 → f i (x i) (Θ i) ≠ 0)
    (hε : 0 < ε)
    (h_meas : ∀ t ∈ Metric.ball (Θ i) ε, AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun j y ↦ f j y (Θ j)) x))
    (hd_meas : AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ c i (Θ i) * (Y x *
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x -
         prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x)))
      volume)
    (hbound_int : Integrable bound)
    (hderiv : ∀ x : Fin N → ℝ, x i ∉ S → ∀ t ∈ Metric.ball (Θ i) ε,
      ∃ d, HasDerivAt
        (fun s ↦ Y x * prodDensity
          (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y s)) x) d t ∧
        ‖d‖ ≤ bound x) :
    HasDerivAt
      (fun t ↦ ∫ x : Fin N → ℝ, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x)
      (∫ x : Fin N → ℝ, iswdCoordEstimator (fun j ↦ c j (Θ j))
        (fun j y ↦ f j y (Θ j)) (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y i x *
        prodDensity (fun j y ↦ f j y (Θ j)) x)
      (Θ i) := by
  rw [integral_iswdCoordEstimator_eq_wd (fun j ↦ c j (Θ j))
    (fun j y ↦ f j y (Θ j)) (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y i hsupp]
  exact hasDerivAt_integral_prodDensity_coord f fPos fNeg c Θ i hwd Y hε
    h_meas h_int hd_meas hbound_int hderiv

/-- Leibniz product rule for a finite product of differentiable real-valued functions. -/
lemma hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (u : Finset ι)
    {g : ι → ℝ → ℝ} {g' : ι → ℝ} {θ : ℝ}
    (hg : ∀ i ∈ u, HasDerivAt (g i) (g' i) θ) :
    HasDerivAt (fun s ↦ ∏ i ∈ u, g i s)
      (∑ i ∈ u, g' i * ∏ j ∈ u.erase i, g j θ) θ := by
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (1 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∏ i ∈ insert a s, g i t) = fun t ↦ g a t * ∏ i ∈ s, g i t := by
      ext t; exact prod_insert ha
    rw [hfun]
    have hd := (hg a (mem_insert_self a s)).mul (ih fun i hi ↦ hg i (mem_insert_of_mem hi))
    convert hd using 1
    rw [sum_insert ha, erase_insert ha]
    have htail : ∑ i ∈ s, g' i * ∏ j ∈ (insert a s).erase i, g j θ =
        g a θ * ∑ i ∈ s, g' i * ∏ j ∈ s.erase i, g j θ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have ha_not_erase : a ∉ s.erase i := fun h ↦ ha (mem_of_mem_erase h)
      rw [erase_insert_of_ne hne, prod_insert ha_not_erase]
      ring
    rw [htail]

/-- **I.i.d. Single-Run ISWD Unbiasedness Theorem** (Equation (15), `main.tex`, Section 3.2,
lines 475–520):
When $X_1, \dots, X_N$ are i.i.d. with common density $f(\cdot; \theta)$ admitting weak derivative
decomposition $\partial_\theta f = c(\theta)(f^+ - f^-)$, the single-run ISWD estimator
$\sum_{i=1}^N c(\theta) Y(X) \bigl(\frac{f^+(X_i)}{f(X_i)} - \frac{f^-(X_i)}{f(X_i)}\bigr)$
is an unbiased estimator of $\frac{d}{d\theta} \int Y(x) \prod_{j=1}^N f(x_j; \theta)\,dx$. -/
theorem integral_iswdIidEstimator_eq_deriv {N : ℕ}
    (f fPos fNeg : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (θ : ℝ) {S : Set ℝ} {ε : ℝ} {bound : (Fin N → ℝ) → ℝ}
    (hwd : HasWeakDensityDeriv f fPos fNeg c S θ)
    (Y : (Fin N → ℝ) → ℝ)
    (hsupp : ∀ i : Fin N, ∀ x : Fin N → ℝ,
      Y x * (fPos (x i) θ - fNeg (x i) θ) *
        prodDensityExcept (fun _ y ↦ f y θ) i x ≠ 0 → f (x i) θ ≠ 0)
    (hε : 0 < ε)
    (h_meas : ∀ t ∈ Metric.ball θ ε, AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y t) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y θ) x))
    (hbound_int : Integrable bound)
    (hderiv : ∀ x : Fin N → ℝ, (∀ i : Fin N, x i ∉ S) → ∀ t ∈ Metric.ball θ ε,
      ∃ d, HasDerivAt (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) d t ∧
        ‖d‖ ≤ bound x)
    (hint_iswd : ∀ i : Fin N, Integrable
      (fun x : Fin N → ℝ ↦ iswdCoordEstimator (fun _ ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i x *
        prodDensity (fun _ y ↦ f y θ) x)) :
    HasDerivAt
      (fun t ↦ ∫ x : Fin N → ℝ, Y x * prodDensity (fun _ y ↦ f y t) x)
      (∫ x : Fin N → ℝ, iswdIidEstimator (c θ) (fun y ↦ f y θ) (fun y ↦ fPos y θ)
        (fun y ↦ fNeg y θ) Y x * prodDensity (fun _ y ↦ f y θ) x)
      θ := by
  have hnull_all : volume {x : Fin N → ℝ | ¬ ∀ i : Fin N, x i ∉ S} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_eval_mem_eq_zero i hwd.null_except)
    push Not at hx
    rcases hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hcompl : ∀ᵐ x : Fin N → ℝ ∂volume, ∀ i : Fin N, x i ∉ S :=
    ae_iff.mpr (by simpa using hnull_all)
  let g_i : Fin N → (Fin N → ℝ) → ℝ := fun i x ↦
    iswdCoordEstimator (fun _ ↦ c θ) (fun _ y ↦ f y θ)
      (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i x *
      prodDensity (fun _ y ↦ f y θ) x
  have hsum_int : Integrable (fun x : Fin N → ℝ ↦ ∑ i : Fin N, g_i i x) := by
    suffices ∀ s : Finset (Fin N), Integrable (fun x : Fin N → ℝ ↦ ∑ i ∈ s, g_i i x) from this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      exact (hint_iswd a).add ih
  have hae_θ_hasDeriv : ∀ᵐ x : Fin N → ℝ ∂volume,
      HasDerivAt (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x)
        (∑ i : Fin N, g_i i x) θ := by
    filter_upwards [hcompl] with x hx
    have hprod_deriv : HasDerivAt (fun s ↦ prodDensity (fun _ y ↦ f y s) x)
        (∑ i : Fin N, (c θ * (fPos (x i) θ - fNeg (x i) θ)) *
          prodDensityExcept (fun _ y ↦ f y θ) i x) θ := by
      simp only [prodDensity_def, prodDensityExcept_apply]
      exact hasDerivAt_finset_prod_real univ (fun i _ ↦ hwd.hasDerivAt_density (x i) (hx i))
    have hd := hprod_deriv.const_mul (Y x)
    convert hd using 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [g_i]
    rw [iswdCoordEstimator_mul_prodDensity_eq (fun _ ↦ c θ) (fun _ y ↦ f y θ)
      (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i (hsupp i) x]
    rw [prodDensity_update_eq (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ) x,
      prodDensity_update_eq (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ) x]
    ring
  have hparam := hasDerivAt_integral_of_ae_dominated hε h_meas h_int hsum_int.aestronglyMeasurable
    hbound_int hcompl (hae_θ_hasDeriv.mono fun _ hx ↦ hx.deriv) hderiv
  have heq_sum : (fun x : Fin N → ℝ ↦ iswdIidEstimator (c θ) (fun y ↦ f y θ)
      (fun y ↦ fPos y θ) (fun y ↦ fNeg y θ) Y x * prodDensity (fun _ y ↦ f y θ) x) =
      fun x : Fin N → ℝ ↦ ∑ i : Fin N, g_i i x := by
    ext x
    simp only [iswdIidEstimator_apply, g_i, iswdCoordEstimator_apply, sum_mul]
  rwa [heq_sum]

end SensitivityAndISWDTheorems

end Papers.arxiv_2209_13184
