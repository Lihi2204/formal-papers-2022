module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02908.Algorithm

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Damping Quadratic Form and Uniform Feasible Damping Bound

This module formalizes in Lean with standard Lean axioms the damping quadratic form, spectral
bound, lower bound on the descent-to-curvature ratio (Lemma 3.6), and uniform a priori feasible
damping parameter selection (Remark 3.7) from Section 3.6 of Georgios Papanikos and Benedikt Wirth,
*"A non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.matL2NormSq`, `Papers.arxiv_2206_02908.dampingScale`,
  `Papers.arxiv_2206_02908.invDampingScale`, `Papers.arxiv_2206_02908.backprojWeightedCount`,
  `Papers.arxiv_2206_02908.dampingQuadForm`, `Papers.arxiv_2206_02908.dampingQuadFormNorm`,
  `Papers.arxiv_2206_02908.descentTermA`, `Papers.arxiv_2206_02908.curvatureTermC`:
  damping quadratic form $Q_b$, spectral norm $\lambda_b$, descent term $A_k^\varepsilon$, and
  curvature term $C_k$.
* `Papers.arxiv_2206_02908.damping_lower_bound_of_weights`,
  `Papers.arxiv_2206_02908.damping_lower_bound_ratio_of_weights`,
  `Papers.arxiv_2206_02908.damping_lower_bound_of_Linf`: Lemma 3.6 lower bound
  $A_k^\varepsilon / C_k \ge ((1 + \varepsilon)\lambda_y)^{-1}$ and its multiplicative form
  $C_k \le (1 + \varepsilon)\lambda_y A_k^\varepsilon$.
* `Papers.arxiv_2206_02908.dampingQuadFormNorm_le_of_le`,
  `Papers.arxiv_2206_02908.exists_uniform_feasible_damping`: Remark 3.7 monotonicity of
  $\lambda_b$ in the weight $b$ and uniform feasible damping parameter $\omega_* > 0$.

## Source correspondence

* Section 3.6, Lemma 3.6: `matL2NormSq`, `dampingScale`,
  `invDampingScale`, `backprojWeightedCount`, `dampingQuadForm`, `dampingQuadFormNorm`,
  `descentTermA`, `curvatureTermC`, `damping_lower_bound_of_weights`,
  `damping_lower_bound_ratio_of_weights`, `damping_lower_bound_of_Linf`.
* Section 3.6, Remark 3.7: `dampingQuadFormNorm_le_of_le`,
  `exists_uniform_feasible_damping`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter Function Matrix
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02908

/-! ### Private Helpers -/

private lemma ae_abs_le_lpTop_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, |r x| ≤ ‖r‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (r : α → ℝ)) (μ := μ)] with x hx
  have htop : eLpNormEssSup (r : α → ℝ) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable r)]; exact Lp.eLpNorm_ne_top r
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable r)]
  simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono htop hx

private lemma ae_norm_mul_le_norm_mul_ca {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ‖r x * f x‖ ≤ ‖‖r‖ * f x‖ := by
  filter_upwards [ae_abs_le_lpTop_norm r] with x hx
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg r), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma memLp_mul_lpTop_L2_ca {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) : MemLp (fun x ↦ r x * f x) 2 μ :=
  ((Lp.memLp f).const_mul ‖r‖).mono
    ((Lp.aestronglyMeasurable r).mul (Lp.aestronglyMeasurable f)) (ae_norm_mul_le_norm_mul_ca r f)

/-- Bounded multiplication operator $L^2(\mu) \to L^2(\mu)$ induced by an $L^\infty(\mu)$
weight. -/
def mulLinftyL2Op {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_mul_lpTop_L2_ca r f).toLp _
      map_add' f g := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_lpTop_L2_ca r (f + g)),
          Lp.coeFn_add ((memLp_mul_lpTop_L2_ca r f).toLp _)
            ((memLp_mul_lpTop_L2_ca r g).toLp _),
          MemLp.coeFn_toLp (memLp_mul_lpTop_L2_ca r f),
          MemLp.coeFn_toLp (memLp_mul_lpTop_L2_ca r g), Lp.coeFn_add f g]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5; rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' c f := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_lpTop_L2_ca r (c • f)),
          Lp.coeFn_smul c ((memLp_mul_lpTop_L2_ca r f).toLp _),
          MemLp.coeFn_toLp (memLp_mul_lpTop_L2_ca r f), Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    ‖r‖ fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp _ (memLp_mul_lpTop_L2_ca r f), Lp.norm_def]
      have hmono := eLpNorm_mono_ae ((Lp.aestronglyMeasurable r).mul (Lp.aestronglyMeasurable f))
        (ae_norm_mul_le_norm_mul_ca r f) (p := 2)
      have hsmul : eLpNorm (fun x ↦ ‖r‖ * f x) 2 μ =
          ENNReal.ofReal ‖r‖ * eLpNorm (f : α → ℝ) 2 μ := by
        simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg r)]
          using eLpNorm_const_smul (‖r‖ : ℝ) (f : α → ℝ) (p := 2) (μ := μ)
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) (hmono.trans_eq hsmul)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg r)] at hto

private lemma coeFn_mulLinftyL2Op {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) (f : Lp ℝ 2 μ) :
    (mulLinftyL2Op r f : α → ℝ) =ᵐ[μ] fun x ↦ r x * f x :=
  MemLp.coeFn_toLp (memLp_mul_lpTop_L2_ca r f)

private lemma norm_mulLinftyL2Op_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) : ‖mulLinftyL2Op r‖ ≤ ‖r‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg r) _

private lemma integrable_sum_finset_ca {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]; exact hf.1.add (ih hf.2)

private lemma integral_sum_finset_ca {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_sum_finset_ca s hf.2), ih hf.2]

private lemma integrable_g_of_bdd_ca {Emin Emax : ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g E)
    {C : ℝ} (hg_bdd : ∀ᵐ E ∂energyMeasure Emin Emax, g E ≤ C) :
    Integrable g (energyMeasure Emin Emax) := by
  have := isFiniteMeasure_energyMeasure Emin Emax
  exact (integrable_const (max C 0)).mono' hg_meas.aestronglyMeasurable <| by
    filter_upwards [hg_nonneg, hg_bdd] with _ h0 hC
    rw [Real.norm_of_nonneg h0]; exact hC.trans (le_max_left _ _)

private lemma divXRayDual_mono_ae_ca {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {h₁ h₂ : Lp ℝ p (rayMeasure Ω ξ)}
    (hle : ∀ᵐ r ∂rayMeasure Ω ξ, h₁ r ≤ h₂ r) :
    ∀ᵐ z ∂domainMeasure Ω,
      divXRayDual hΩb hdisj p h₁ z ≤ divXRayDual hΩb hdisj p h₂ z := by
  have hsub_nn : ∀ᵐ r ∂rayMeasure Ω ξ, 0 ≤ (h₂ - h₁) r := by
    filter_upwards [Lp.coeFn_sub h₂ h₁, hle] with _ hsub hle'
    rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hle'
  filter_upwards [divXRayDual_nonneg hΩb hdisj (h₂ - h₁) hsub_nn,
    Lp.coeFn_sub (divXRayDual hΩb hdisj p h₂) (divXRayDual hΩb hdisj p h₁)] with z hnn hsub
  rw [map_sub] at hnn; rw [hsub, Pi.sub_apply] at hnn; linarith

/-! ### 1. Damping Quadratic Form and Lower Bound (Lemma 3.6 & Remark 3.7) -/

section DampingBound

variable {n Nmat : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}

/-- Squared $L^2(\Omega; \mathbb{R}^{N_{\mathrm{mat}}})$ norm
$\|\boldsymbol{\psi}\|_{L^2}^2 = \sum_{i=1}^{N_{\mathrm{mat}}} \|\psi_i\|_{L^2(\Omega)}^2$. -/
def matL2NormSq (ψ : MaterialDistributionLp Ω 2 Nmat) : ℝ :=
  ∑ i : Fin Nmat, ‖ψ i‖ ^ 2

/-- Definitional unfolding of `matL2NormSq`. -/
theorem matL2NormSq_def (ψ : MaterialDistributionLp Ω 2 Nmat) :
    matL2NormSq ψ = ∑ i : Fin Nmat, ‖ψ i‖ ^ 2 := by rw [matL2NormSq]

/-- Nonnegativity of `matL2NormSq`. -/
theorem matL2NormSq_nonneg (ψ : MaterialDistributionLp Ω 2 Nmat) : 0 ≤ matL2NormSq ψ := by
  rw [matL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Integral representation $\mathtt{matL2NormSq}\ \boldsymbol{\psi} =
\sum_i \int_\Omega \psi_i(z)^2\,\mathrm{d}\mathcal{L}^n(z)$. -/
theorem matL2NormSq_eq_sum_integral (ψ : MaterialDistributionLp Ω 2 Nmat) :
    matL2NormSq ψ = ∑ i : Fin Nmat, ∫ z, (ψ i z) ^ 2 ∂domainMeasure Ω := by
  rw [matL2NormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

@[simp]
theorem matL2NormSq_zero : matL2NormSq (0 : MaterialDistributionLp Ω 2 Nmat) = 0 := by
  rw [matL2NormSq_def]; simp

@[simp]
theorem matL2NormSq_smul (c : ℝ) (ψ : MaterialDistributionLp Ω 2 Nmat) :
    matL2NormSq (c • ψ) = c ^ 2 * matL2NormSq ψ := by
  rw [matL2NormSq_def, matL2NormSq_def]
  simp [norm_smul, mul_pow, Finset.mul_sum]

private lemma norm_sq_eq_zero_of_matL2NormSq_eq_zero {ψ : MaterialDistributionLp Ω 2 Nmat}
    (h0 : matL2NormSq ψ = 0) (i : Fin Nmat) : ψ i = 0 := by
  rw [matL2NormSq_def] at h0
  have hsq : ‖ψ i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma memLp_dampingScale {b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)} (i : Fin Nmat) :
    MemLp (fun z ↦ Real.sqrt (b i z)) ⊤ (domainMeasure Ω) := by
  refine memLp_top_of_bound
    (Real.continuous_sqrt.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (b i)))
    (Real.sqrt ‖b i‖) ?_
  filter_upwards [ae_abs_le_lpTop_norm (b i)] with z hbz
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans hbz)

/-- Scale function $s_i = \sqrt{b_i} \in L^\infty(\Omega)$ associated with a backprojected weight
$b_i \in L^\infty(\Omega)$. -/
def dampingScale (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)) (i : Fin Nmat) :
    Lp ℝ ⊤ (domainMeasure Ω) :=
  (memLp_dampingScale i).toLp (fun z ↦ Real.sqrt (b i z))

/-- Almost-everywhere formula for `dampingScale`. -/
theorem coeFn_dampingScale (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)) (i : Fin Nmat) :
    (dampingScale b i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun z ↦ Real.sqrt (b i z) :=
  MemLp.coeFn_toLp (memLp_dampingScale i)

private lemma memLp_invDampingScale {b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) (i : Fin Nmat) :
    MemLp (fun z ↦ (Real.sqrt (b i z))⁻¹) ⊤ (domainMeasure Ω) := by
  obtain ⟨c, hc, hble⟩ := hb
  have haesm : AEStronglyMeasurable (fun z ↦ (Real.sqrt (b i z))⁻¹) (domainMeasure Ω) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (b i))).aemeasurable.inv.aestronglyMeasurable
  refine memLp_top_of_bound haesm (Real.sqrt c)⁻¹ ?_
  filter_upwards [hble i] with z hz
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ hsc (Real.sqrt_le_sqrt hz)

/-- Reciprocal scale $s_i^{-1} \in L^\infty(\Omega)$ for uniformly positive weights $b_i \ge c > 0$.
-/
def invDampingScale (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) (i : Fin Nmat) :
    Lp ℝ ⊤ (domainMeasure Ω) :=
  (memLp_invDampingScale hb i).toLp (fun z ↦ (Real.sqrt (b i z))⁻¹)

private lemma coeFn_invDampingScale {b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) (i : Fin Nmat) :
    (invDampingScale b hb i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun z ↦ (Real.sqrt (b i z))⁻¹ :=
  MemLp.coeFn_toLp (memLp_invDampingScale hb i)

private lemma divScaleL2_coeFn {b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (ψ : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    (mulLinftyL2Op (invDampingScale b hb i) (ψ i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure Ω] fun z ↦ ψ i z / Real.sqrt (b i z) := by
  filter_upwards [coeFn_mulLinftyL2Op (invDampingScale b hb i) (ψ i),
    coeFn_invDampingScale hb i] with z h1 h2
  rw [h1, h2, div_eq_inv_mul]

section GeometricDamping

variable [Fact (2 ≤ n)]
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]

private lemma integrable_weightedPhotonCountFromY
    (Emin Emax : ℝ) (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (y : Lp ℝ ⊤ (energyRayMeasure Ω ξ Emin Emax)) (i : Fin Nmat) :
    Integrable (fun Er : ℝ × RaySpace n ↦ y Er * g i Er.1)
      (energyRayMeasure Ω ξ Emin Emax) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) Emin Emax
  obtain ⟨C, hC⟩ := hg_bdd i
  have hmeas_prod : AEStronglyMeasurable (fun Er : ℝ × RaySpace n ↦ y Er * g i Er.1)
      (energyRayMeasure Ω ξ Emin Emax) :=
    (Lp.aestronglyMeasurable y).mul ((hg_meas i).comp measurable_fst).aestronglyMeasurable
  have hC_fst : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, |g i Er.1| ≤ C :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hC
  refine (integrable_const (‖y‖ * max C 0)).mono' hmeas_prod ?_
  filter_upwards [ae_abs_le_lpTop_norm y, hC_fst] with Er hEr hCE
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hEr (hCE.trans (le_max_left _ _)) (abs_nonneg _) (norm_nonneg _)

private lemma memLp_weightedPhotonCountFromY
    (Emin Emax : ℝ) (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (y : Lp ℝ ⊤ (energyRayMeasure Ω ξ Emin Emax)) (i : Fin Nmat) :
    MemLp (fun r ↦ ∫ E, y (E, r) * g i E ∂energyMeasure Emin Emax) ⊤ (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) Emin Emax
  obtain ⟨C, hC⟩ := hg_bdd i
  have hint_prod := integrable_weightedPhotonCountFromY (Ω := Ω) (ξ := ξ) Emin Emax g hg_meas
    hg_bdd y i
  have haesm : AEStronglyMeasurable (fun r ↦ ∫ E, y (E, r) * g i E ∂energyMeasure Emin Emax)
      (rayMeasure Ω ξ) :=
    (hint_prod.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
  have hint_slice := (integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod
  have hy_swap := Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
    Measure.measurePreserving_swap.quasiMeasurePreserving (ae_abs_le_lpTop_norm y))
  let M : ℝ := ‖y‖ * max C 0 * (energyMeasure Emin Emax).real Set.univ
  refine memLp_top_of_bound haesm M ?_
  filter_upwards [hint_slice.1, hy_swap] with r hint_r hyr
  have hbd_E : ∀ᵐ E ∂energyMeasure Emin Emax, ‖y (E, r) * g i E‖ ≤ ‖y‖ * max C 0 := by
    filter_upwards [hyr, hC] with E hEr hCE
    dsimp only [Prod.swap] at hEr
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hEr (hCE.trans (le_max_left _ _)) (abs_nonneg _) (norm_nonneg _)
  calc ‖∫ E, y (E, r) * g i E ∂energyMeasure Emin Emax‖
      ≤ ∫ E, ‖y (E, r) * g i E‖ ∂energyMeasure Emin Emax := norm_integral_le_integral_norm _
    _ ≤ ∫ _E, ‖y‖ * max C 0 ∂energyMeasure Emin Emax :=
        integral_mono_ae hint_r.norm (integrable_const _) hbd_E
    _ = M := by rw [integral_const, smul_eq_mul, mul_comm]

variable (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Backprojected energy-weighted photon count
$\mathscr{D}^*(\int_{E_{\min}}^{E_{\max}} y g_i\,\mathrm{d}E) \in L^\infty(\Omega)$ for an
arbitrary photon count $y \in L^\infty([E_{\min}, E_{\max}] \times \Sigma)$. -/
def backprojWeightedCount (Emin Emax : ℝ) (g : Fin Nmat → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (y : Lp ℝ ⊤ (energyRayMeasure Ω ξ Emin Emax)) (i : Fin Nmat) :
    Lp ℝ ⊤ (domainMeasure Ω) :=
  divXRayDual hΩb hdisj ⊤
    ((memLp_weightedPhotonCountFromY (Ω := Ω) (ξ := ξ) Emin Emax g hg_meas hg_bdd y i).toLp _)

/-- Uniform positive lower bound on `backprojWeightedCount` when $y \ge y_{\mathrm{lo}} > 0$
a.e., $g_i \ge 0$ a.e., and $\int_{E_{\min}}^{E_{\max}} g_i\,\mathrm{d}E > 0$. -/
theorem backprojWeightedCount_pos_lower_bound (Emin Emax : ℝ) (g : Fin Nmat → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    {y : Lp ℝ ⊤ (energyRayMeasure Ω ξ Emin Emax)} {y_lo : ℝ} (hy_lo : 0 < y_lo)
    (hy_lb : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, y_lo ≤ y Er) :
    ∃ cbp : ℝ, 0 < cbp ∧ ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
      cbp ≤ backprojWeightedCount hΩb hdisj Emin Emax g hg_meas hg_bdd y i z := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨cD, hcD_pos, hcD⟩ := divXRayDual_pos_lower_bound hΩb hdisj
  rcases Nat.eq_zero_or_pos Nmat with rfl | hNpos
  · exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin Nmat)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    let cG : ℝ := Finset.inf' Finset.univ hne (fun i ↦ ∫ E, g i E ∂energyMeasure Emin Emax)
    have hcG_pos : 0 < cG := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hg_int_pos i
    have hcG_le : ∀ i : Fin Nmat, cG ≤ ∫ E, g i E ∂energyMeasure Emin Emax :=
      fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨(y_lo * cG) * cD, mul_pos (mul_pos hy_lo hcG_pos) hcD_pos, fun i ↦ ?_⟩
    obtain ⟨Ci, hCi⟩ := hg_bdd i
    have hgi_int : Integrable (g i) (energyMeasure Emin Emax) :=
      integrable_g_of_bdd_ca (hg_meas i) (hg_nonneg i)
        (hCi.mono fun _ hE ↦ (le_abs_self _).trans hE)
    have hmem := memLp_weightedPhotonCountFromY (Ω := Ω) (ξ := ξ) Emin Emax g hg_meas hg_bdd y i
    let wLp := hmem.toLp _
    have hint_prod :=
      integrable_weightedPhotonCountFromY (Ω := Ω) (ξ := ξ) Emin Emax g hg_meas hg_bdd y i
    have hint_slice := (integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod
    have hy_swap := Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
      Measure.measurePreserving_swap.quasiMeasurePreserving hy_lb)
    have hray : ∀ᵐ r ∂rayMeasure Ω ξ, y_lo * cG ≤ wLp r := by
      filter_upwards [MemLp.coeFn_toLp hmem, hint_slice.1, hy_swap] with r hcoe hint_r hyr
      rw [hcoe]
      have h_le : ∫ E, y_lo * g i E ∂energyMeasure Emin Emax ≤
          ∫ E, y (E, r) * g i E ∂energyMeasure Emin Emax := by
        refine integral_mono_ae (hgi_int.const_mul y_lo) hint_r ?_
        filter_upwards [hyr, hg_nonneg i] with E hEr hg0
        exact mul_le_mul_of_nonneg_right hEr hg0
      rw [integral_const_mul] at h_le
      exact (mul_le_mul_of_nonneg_left (hcG_le i) hy_lo.le).trans h_le
    exact hcD wLp (mul_nonneg hy_lo.le hcG_pos.le) hray

/-- Quadratic form $Q_b(\boldsymbol{\psi}, \boldsymbol{\psi}) = \frac{1}{2} \int_\Sigma
\bigl(\mathscr{D}(\psi_i / s_i)\bigr)^T G \mathscr{D}(\psi_j / s_j)\,\mathrm{d}\mathcal{H}^n$
on $L^2(\Omega; \mathbb{R}^{N_{\mathrm{mat}}})$ with $s_i = \sqrt{b_i}$ for uniformly positive
weights $b_i \ge c > 0$. -/
def dampingQuadForm (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (ψ : MaterialDistributionLp Ω 2 Nmat) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin Nmat, ∑ j : Fin Nmat, G i j *
    ⟪divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)),
      divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ j))⟫

/-- Integral formulation of `dampingQuadForm` matching Lemma 3.6. -/
theorem dampingQuadForm_eq_integral (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (ψ : MaterialDistributionLp Ω 2 Nmat) :
    dampingQuadForm hΩb hdisj G b hb ψ =
      (1 / 2 : ℝ) * ∫ r, ∑ i : Fin Nmat, ∑ j : Fin Nmat,
        divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)) r * G i j *
        divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ j)) r
        ∂rayMeasure Ω ξ := by
  let D := fun i : Fin Nmat ↦
    divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i))
  have hint_ij (i j : Fin Nmat) :
      Integrable (fun r ↦ D i r * G i j * D j r) (rayMeasure Ω ξ) := by
    refine ((L2.integrable_inner (𝕜 := ℝ) (D i) (D j)).const_mul (G i j)).congr ?_
    exact Eventually.of_forall fun r ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring
  rw [dampingQuadForm]
  congr 1
  rw [integral_sum_finset_ca Finset.univ fun i _ ↦
    integrable_sum_finset_ca Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_finset_ca Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring

@[simp]
theorem dampingQuadForm_zero (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) :
    dampingQuadForm hΩb hdisj G b hb 0 = 0 := by
  rw [dampingQuadForm]; simp

@[simp]
theorem dampingQuadForm_smul (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (c : ℝ) (ψ : MaterialDistributionLp Ω 2 Nmat) :
    dampingQuadForm hΩb hdisj G b hb (c • ψ) = c ^ 2 * dampingQuadForm hΩb hdisj G b hb ψ := by
  rw [dampingQuadForm, dampingQuadForm]
  simp only [Pi.smul_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `dampingQuadForm` whenever $G$ is positive semidefinite. -/
theorem dampingQuadForm_nonneg {G : Matrix (Fin Nmat) (Fin Nmat) ℝ} (hG : G.PosSemidef)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (ψ : MaterialDistributionLp Ω 2 Nmat) :
    0 ≤ dampingQuadForm hΩb hdisj G b hb ψ := by
  rw [dampingQuadForm_eq_integral]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae (Eventually.of_forall fun r ↦ ?_))
  let v : Fin Nmat → ℝ := fun i ↦
    divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)) r
  have hdot := hG.dotProduct_mulVec_nonneg v
  simpa only [Pi.zero_apply, dotProduct, Pi.star_apply, star_trivial, mulVec, Finset.mul_sum,
    mul_assoc, v] using hdot

private lemma bddAbove_dampingQuadForm (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) :
    BddAbove {t : ℝ | ∃ ψ : MaterialDistributionLp Ω 2 Nmat,
      matL2NormSq ψ ≤ 1 ∧ t = dampingQuadForm hΩb hdisj G b hb ψ} := by
  let invN (i : Fin Nmat) : ℝ := ‖invDampingScale b hb i‖
  let K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin Nmat, ∑ j : Fin Nmat,
    |G i j| * (‖divXRay hΩb hdisj 2‖ * invN i) * (‖divXRay hΩb hdisj 2‖ * invN j)
  refine ⟨K, ?_⟩
  rintro t ⟨ψ, hψ, rfl⟩
  rw [matL2NormSq_def] at hψ
  have hnorm_le (i : Fin Nmat) : ‖ψ i‖ ≤ 1 := by
    have hsq : ‖ψ i‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ψ j‖) (Finset.mem_univ i)).trans hψ
    nlinarith [norm_nonneg (ψ i)]
  have hD_le (i : Fin Nmat) :
      ‖divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i))‖ ≤
        ‖divXRay hΩb hdisj 2‖ * invN i :=
    ((divXRay hΩb hdisj 2).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_left
        (((mulLinftyL2Op (invDampingScale b hb i)).le_opNorm _).trans <|
          (mul_le_mul (norm_mulLinftyL2Op_le _) (hnorm_le i) (norm_nonneg _)
            (norm_nonneg _)).trans_eq (mul_one _))
        (norm_nonneg _)
  rw [dampingQuadForm]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  have habs := abs_real_inner_le_norm
    (divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)))
    (divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ j)))
  calc G i j * ⟪divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)),
          divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ j))⟫
      ≤ |G i j * ⟪divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)),
          divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ j))⟫| := le_abs_self _
    _ = |G i j| * |⟪divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ i)),
          divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ j))⟫| := abs_mul _ _
    _ ≤ |G i j| * ((‖divXRay hΩb hdisj 2‖ * invN i) * (‖divXRay hΩb hdisj 2‖ * invN j)) :=
        mul_le_mul_of_nonneg_left (habs.trans (mul_le_mul (hD_le i) (hD_le j) (norm_nonneg _)
          (by positivity))) (abs_nonneg _)
    _ = |G i j| * (‖divXRay hΩb hdisj 2‖ * invN i) * (‖divXRay hΩb hdisj 2‖ * invN j) := by ring

/-- Spectral norm $\lambda_b = \sup_{\|\boldsymbol{\psi}\|_{L^2} \le 1}
Q_b(\boldsymbol{\psi}, \boldsymbol{\psi})$ of the symmetric quadratic form `dampingQuadForm`. -/
def dampingQuadFormNorm (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) : ℝ :=
  sSup {t : ℝ | ∃ ψ : MaterialDistributionLp Ω 2 Nmat,
    matL2NormSq ψ ≤ 1 ∧ t = dampingQuadForm hΩb hdisj G b hb ψ}

/-- Nonnegativity of `dampingQuadFormNorm`. -/
theorem dampingQuadFormNorm_nonneg (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) :
    0 ≤ dampingQuadFormNorm hΩb hdisj G b hb :=
  le_csSup (bddAbove_dampingQuadForm hΩb hdisj G b hb)
    ⟨0, by simp, (dampingQuadForm_zero hΩb hdisj G b hb).symm⟩

/-- Variational Rayleigh bound $Q_b(\boldsymbol{\psi}, \boldsymbol{\psi}) \le \lambda_b
\|\boldsymbol{\psi}\|_{L^2}^2$ for all
$\boldsymbol{\psi} \in L^2(\Omega; \mathbb{R}^{N_{\mathrm{mat}}})$. -/
theorem dampingQuadForm_le_norm_mul (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (ψ : MaterialDistributionLp Ω 2 Nmat) :
    dampingQuadForm hΩb hdisj G b hb ψ ≤
      dampingQuadFormNorm hΩb hdisj G b hb * matL2NormSq ψ := by
  rcases (matL2NormSq_nonneg ψ).eq_or_lt with hzero | hpos
  · have hψ0 : ψ = 0 := funext fun i ↦ norm_sq_eq_zero_of_matL2NormSq_eq_zero hzero.symm i
    rw [hψ0, dampingQuadForm_zero, matL2NormSq_zero, mul_zero]
  · let r : ℝ := Real.sqrt (matL2NormSq ψ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    let ψ₁ : MaterialDistributionLp Ω 2 Nmat := r⁻¹ • ψ
    have hψ₁_norm : matL2NormSq ψ₁ ≤ 1 := by
      rw [matL2NormSq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hsup : dampingQuadForm hΩb hdisj G b hb ψ₁ ≤ dampingQuadFormNorm hΩb hdisj G b hb :=
      le_csSup (bddAbove_dampingQuadForm hΩb hdisj G b hb) ⟨ψ₁, hψ₁_norm, rfl⟩
    have hscaled : dampingQuadForm hΩb hdisj G b hb ψ =
        matL2NormSq ψ * dampingQuadForm hΩb hdisj G b hb ψ₁ := by
      rw [dampingQuadForm_smul, inv_pow, Real.sq_sqrt hpos.le, ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hscaled, mul_comm]
    exact mul_le_mul_of_nonneg_right hsup hpos.le

/-- Strict positivity $\lambda_b > 0$ when $\Omega$ is nonempty, $N_{\mathrm{mat}} \ge 1$, and $G$
is positive definite. -/
theorem dampingQuadFormNorm_pos [NeZero Nmat]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {G : Matrix (Fin Nmat) (Fin Nmat) ℝ} (hG : G.PosDef)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z) :
    0 < dampingQuadFormNorm hΩb hdisj G b hb := by
  let i₀ : Fin Nmat := ⟨0, NeZero.pos Nmat⟩
  let u₁ : Lp ℝ 2 (domainMeasure Ω) := domainConstOne hΩb 2
  let ψ₀ : MaterialDistributionLp Ω 2 Nmat :=
    fun i ↦ if i = i₀ then mulLinftyL2Op (dampingScale b i₀) u₁ else 0
  have hmul_eq : mulLinftyL2Op (invDampingScale b hb i₀) (ψ₀ i₀) = u₁ := by
    ext1
    simp only [ψ₀, ↓reduceIte]
    have ⟨c, hc, hble⟩ := hb
    filter_upwards [coeFn_mulLinftyL2Op (invDampingScale b hb i₀)
        (mulLinftyL2Op (dampingScale b i₀) u₁),
      coeFn_mulLinftyL2Op (dampingScale b i₀) u₁, coeFn_invDampingScale hb i₀,
      coeFn_dampingScale b i₀, hble i₀] with z h1 h2 hinv hs hbz
    rw [h1, h2, hinv, hs]
    have hsq_pos : 0 < Real.sqrt (b i₀ z) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hbz)
    field_simp [hsq_pos.ne']
  have hD_ne : divXRay hΩb hdisj 2 u₁ ≠ 0 := divXRay_const_one_ne_zero hΩ hΩb hdisj 2
  have hQ_pos : 0 < dampingQuadForm hΩb hdisj G b hb ψ₀ := by
    rw [dampingQuadForm]
    have hdiag : ∀ i j : Fin Nmat,
        G i j *
          ⟪divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb i) (ψ₀ i)),
            divXRay hΩb hdisj 2 (mulLinftyL2Op (invDampingScale b hb j) (ψ₀ j))⟫ =
        if i = i₀ ∧ j = i₀ then G i₀ i₀ * ‖divXRay hΩb hdisj 2 u₁‖ ^ 2 else 0 := by
      intro i j
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi hj; simp [hmul_eq]
      · simp [ψ₀, hi, hj]
      · simp [ψ₀, hi, hj]
      · simp [ψ₀, hi, hj]
    simp_rw [hdiag]
    have hG00 : 0 < G i₀ i₀ := by
      let e0 : Fin Nmat → ℝ := fun j ↦ if j = i₀ then 1 else 0
      have he0_ne : e0 ≠ 0 := Function.ne_iff.mpr ⟨i₀, by simp [e0]⟩
      have hvec := hG.dotProduct_mulVec_pos he0_ne
      simpa [e0, dotProduct, mulVec] using hvec
    have hfilter : ∑ i : Fin Nmat, ∑ j : Fin Nmat,
        (if i = i₀ ∧ j = i₀ then G i₀ i₀ * ‖divXRay hΩb hdisj 2 u₁‖ ^ 2 else 0) =
        G i₀ i₀ * ‖divXRay hΩb hdisj 2 u₁‖ ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hfilter]
    exact mul_pos (by positivity) (mul_pos hG00 (sq_pos_of_pos (norm_pos_iff.mpr hD_ne)))
  have hnorm_pos : 0 < matL2NormSq ψ₀ := by
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (matL2NormSq_nonneg ψ₀)
    have hψ0 : ψ₀ = 0 := funext fun i ↦ norm_sq_eq_zero_of_matL2NormSq_eq_zero h0 i
    rw [hψ0, dampingQuadForm_zero] at hQ_pos
    exact lt_irrefl _ hQ_pos
  exact lt_of_lt_of_le (div_pos hQ_pos hnorm_pos)
    ((div_le_iff₀ hnorm_pos).mpr (dampingQuadForm_le_norm_mul hΩb hdisj G b hb ψ₀))

/-- Descent energy term
$A_k^\varepsilon = \sum_{i=1}^{N_{\mathrm{mat}}} \int_\Omega
\frac{b_i (w_i^k - w_i^{k-1})^2}{w_i^{k-1} + \varepsilon}\,\mathrm{d}\mathcal{L}^n \in
\mathbb{R}$. -/
def descentTermA (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)) (ε : ℝ)
    (wPrev wCurr : MaterialDistributionLp Ω 2 Nmat) : ℝ :=
  ∑ i : Fin Nmat, ∫ z, b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε) ∂domainMeasure Ω

omit [Fact (2 ≤ n)] in
/-- Definitional unfolding of `descentTermA`. -/
theorem descentTermA_def (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)) (ε : ℝ)
    (wPrev wCurr : MaterialDistributionLp Ω 2 Nmat) :
    descentTermA b ε wPrev wCurr =
      ∑ i : Fin Nmat,
        ∫ z, b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε) ∂domainMeasure Ω := by
  rw [descentTermA]

/-- Curvature quadratic term
$C_k = \frac{1}{2} \int_\Sigma (\mathscr{D}(\boldsymbol{w}^k - \boldsymbol{w}^{k-1}))^T G
\mathscr{D}(\boldsymbol{w}^k - \boldsymbol{w}^{k-1})\,\mathrm{d}\mathcal{H}^n \in \mathbb{R}$. -/
def curvatureTermC (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (wPrev wCurr : MaterialDistributionLp Ω 2 Nmat) : ℝ :=
  (1 / 2 : ℝ) * ∫ r, ∑ i : Fin Nmat, ∑ j : Fin Nmat,
    divXRay hΩb hdisj 2 (wCurr i - wPrev i) r * G i j *
      divXRay hΩb hdisj 2 (wCurr j - wPrev j) r ∂rayMeasure Ω ξ

/-- Definitional unfolding of `curvatureTermC`. -/
theorem curvatureTermC_def (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (wPrev wCurr : MaterialDistributionLp Ω 2 Nmat) :
    curvatureTermC hΩb hdisj G wPrev wCurr =
      (1 / 2 : ℝ) * ∫ r, ∑ i : Fin Nmat, ∑ j : Fin Nmat,
        divXRay hΩb hdisj 2 (wCurr i - wPrev i) r * G i j *
          divXRay hΩb hdisj 2 (wCurr j - wPrev j) r ∂rayMeasure Ω ξ := by
  rw [curvatureTermC]

omit [Fact (2 ≤ n)] in
/-- Nonnegativity of `descentTermA` for nonnegative weights $b_i \ge 0$, $\varepsilon > 0$, and
box-admissible $\boldsymbol{w}^{k-1}$. -/
theorem descentTermA_nonneg {b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hb : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ b i z)
    {ε : ℝ} (hε : 0 < ε) {wPrev : MaterialDistributionLp Ω 2 Nmat}
    (hwPrev : IsBoxAdmissible wPrev) (wCurr : MaterialDistributionLp Ω 2 Nmat) :
    0 ≤ descentTermA b ε wPrev wCurr := by
  rw [descentTermA]
  refine Finset.sum_nonneg fun i _ ↦ integral_nonneg_of_ae ?_
  filter_upwards [hb i, (isBoxAdmissible_def wPrev).mp hwPrev i] with z hbz hbox
  exact div_nonneg (mul_nonneg hbz (sq_nonneg _)) (by linarith [hbox.1])

/-- **Lemma 3.6 (, weight form, multiplicative)**: for uniformly positive
weights $b_i \ge c > 0$ and box-admissible $\boldsymbol{w}^{k-1}$,
$C_k \le (1 + \varepsilon) \lambda_b A_k^\varepsilon$. -/
theorem damping_lower_bound_of_weights (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    {ε : ℝ} (hε : 0 < ε) {wPrev : MaterialDistributionLp Ω 2 Nmat}
    (hwPrev : IsBoxAdmissible wPrev) (wCurr : MaterialDistributionLp Ω 2 Nmat) :
    curvatureTermC hΩb hdisj G wPrev wCurr ≤
      (1 + ε) * dampingQuadFormNorm hΩb hdisj G b hb * descentTermA b ε wPrev wCurr := by
  have ⟨c, hc, hble⟩ := hb
  let ψ : MaterialDistributionLp Ω 2 Nmat :=
    fun i ↦ mulLinftyL2Op (dampingScale b i) (wCurr i - wPrev i)
  have hdiv_eq (i : Fin Nmat) :
      mulLinftyL2Op (invDampingScale b hb i) (ψ i) = wCurr i - wPrev i := by
    ext1
    filter_upwards [divScaleL2_coeFn hb ψ i,
      coeFn_mulLinftyL2Op (dampingScale b i) (wCurr i - wPrev i),
      coeFn_dampingScale b i, Lp.coeFn_sub (wCurr i) (wPrev i), hble i]
      with z hdiv hmul hs hsub hbz
    rw [hdiv, hmul, hs]
    have hsq_pos : 0 < Real.sqrt (b i z) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hbz)
    exact mul_div_cancel_left₀ _ hsq_pos.ne'
  have hC_eq : curvatureTermC hΩb hdisj G wPrev wCurr =
      dampingQuadForm hΩb hdisj G b hb ψ := by
    rw [curvatureTermC, dampingQuadForm_eq_integral]
    simp_rw [hdiv_eq]
  have hnorm_le : matL2NormSq ψ ≤ (1 + ε) * descentTermA b ε wPrev wCurr := by
    rw [matL2NormSq_eq_sum_integral, descentTermA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← integral_const_mul]
    have hsq_int : Integrable (fun z ↦ (ψ i z) ^ 2) (domainMeasure Ω) :=
      (Lp.memLp (ψ i)).integrable_sq
    have hrhs_int : Integrable
        (fun z ↦ (1 + ε) * (b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)))
        (domainMeasure Ω) := by
      have hsq : Integrable (fun z ↦ (wCurr i z - wPrev i z) ^ 2) (domainMeasure Ω) :=
        (((Lp.memLp (wCurr i)).sub (Lp.memLp (wPrev i))).integrable_sq).congr
          (Eventually.of_forall fun _ ↦ rfl)
      have haesm : AEStronglyMeasurable
          (fun z ↦ (1 + ε) * (b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)))
          (domainMeasure Ω) :=
        aestronglyMeasurable_const.mul
          (((Lp.aestronglyMeasurable (b i)).mul
            (((Lp.aestronglyMeasurable (wCurr i)).sub
              (Lp.aestronglyMeasurable (wPrev i))).pow 2)).aemeasurable.div
            ((Lp.aestronglyMeasurable (wPrev i)).add aestronglyMeasurable_const).aemeasurable
            ).aestronglyMeasurable
      refine (hsq.const_mul ((1 + ε) * ‖b i‖ / ε)).mono' haesm ?_
      filter_upwards [ae_abs_le_lpTop_norm (b i), (isBoxAdmissible_def wPrev).mp hwPrev i]
        with z hbz hbox
      have hden_ge : ε ≤ wPrev i z + ε := by linarith [hbox.1]
      have hden_pos : 0 < wPrev i z + ε := lt_of_lt_of_le hε hden_ge
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith), abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg (wCurr i z - wPrev i z)), abs_of_pos hden_pos]
      have hquot : |b i z| * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε) ≤
          ‖b i‖ * (wCurr i z - wPrev i z) ^ 2 / ε :=
        div_le_div₀ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hbz (sq_nonneg _)) hε hden_ge
      calc (1 + ε) * (|b i z| * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε))
          ≤ (1 + ε) * (‖b i‖ * (wCurr i z - wPrev i z) ^ 2 / ε) :=
            mul_le_mul_of_nonneg_left hquot (by linarith)
        _ = (1 + ε) * ‖b i‖ / ε * (wCurr i z - wPrev i z) ^ 2 := by ring
    refine integral_mono_ae hsq_int hrhs_int ?_
    filter_upwards [coeFn_mulLinftyL2Op (dampingScale b i) (wCurr i - wPrev i),
      coeFn_dampingScale b i, Lp.coeFn_sub (wCurr i) (wPrev i), hble i,
      (isBoxAdmissible_def wPrev).mp hwPrev i] with z hmul hs hsub hbz hbox
    have hbz0 : 0 ≤ b i z := le_trans hc.le hbz
    rw [hmul, hs, hsub, Pi.sub_apply, mul_pow, Real.sq_sqrt hbz0]
    have hden_pos : 0 < wPrev i z + ε := by linarith [hbox.1]
    have hden_le : wPrev i z + ε ≤ 1 + ε := by linarith [hbox.2]
    rw [show (1 + ε) * (b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)) =
        (b i z * (wCurr i z - wPrev i z) ^ 2) * ((1 + ε) / (wPrev i z + ε)) by ring]
    exact le_mul_of_one_le_right (mul_nonneg hbz0 (sq_nonneg _)) ((one_le_div hden_pos).mpr hden_le)
  calc curvatureTermC hΩb hdisj G wPrev wCurr
      = dampingQuadForm hΩb hdisj G b hb ψ := hC_eq
    _ ≤ dampingQuadFormNorm hΩb hdisj G b hb * matL2NormSq ψ :=
        dampingQuadForm_le_norm_mul hΩb hdisj G b hb ψ
    _ ≤ dampingQuadFormNorm hΩb hdisj G b hb *
          ((1 + ε) * descentTermA b ε wPrev wCurr) :=
        mul_le_mul_of_nonneg_left hnorm_le (dampingQuadFormNorm_nonneg hΩb hdisj G b hb)
    _ = (1 + ε) * dampingQuadFormNorm hΩb hdisj G b hb *
          descentTermA b ε wPrev wCurr := by ring

/-- **Lemma 3.6 (, weight form, ratio)**: whenever $C_k > 0$ and
$\lambda_b > 0$,
$\frac{1}{1+\varepsilon} \frac{1}{\lambda_b} \le \frac{A_k^\varepsilon}{C_k}$. -/
theorem damping_lower_bound_ratio_of_weights (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω))
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    {ε : ℝ} (hε : 0 < ε) {wPrev : MaterialDistributionLp Ω 2 Nmat}
    (hwPrev : IsBoxAdmissible wPrev) (wCurr : MaterialDistributionLp Ω 2 Nmat)
    (hC_pos : 0 < curvatureTermC hΩb hdisj G wPrev wCurr)
    (hlam_pos : 0 < dampingQuadFormNorm hΩb hdisj G b hb) :
    (1 + ε)⁻¹ * (dampingQuadFormNorm hΩb hdisj G b hb)⁻¹ ≤
      descentTermA b ε wPrev wCurr / curvatureTermC hΩb hdisj G wPrev wCurr := by
  have hmul := damping_lower_bound_of_weights hΩb hdisj G b hb hε hwPrev wCurr
  have hden : 0 < (1 + ε) * dampingQuadFormNorm hΩb hdisj G b hb := mul_pos (by linarith) hlam_pos
  rw [← mul_inv, inv_eq_one_div]
  rw [div_le_div_iff₀ hden hC_pos]
  linarith

/-- **Lemma 3.6 (, $L^\infty$ photon-count form)**: for any uniformly
positive photon count $y \in L^\infty((E_{\min}, E_{\max}) \times \Sigma)$ with
$y \ge y_{\mathrm{lo}} > 0$ a.e. and positive-integral attenuation coefficients $g_i$, the
spectral bound $\lambda_y = \sup_{\|\boldsymbol{\psi}\|_{L^2} \le 1} Q_y(\boldsymbol{\psi},
\boldsymbol{\psi})$ satisfies $C_k \le (1 + \varepsilon) \lambda_y A_k^\varepsilon$ (and
$((1+\varepsilon)\lambda_y)^{-1} \le A_k^\varepsilon / C_k$ whenever $C_k > 0$ and
$\lambda_y > 0$). -/
theorem damping_lower_bound_of_Linf (Emin Emax : ℝ) (g : Fin Nmat → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    (y : Lp ℝ ⊤ (energyRayMeasure Ω ξ Emin Emax))
    {y_lo : ℝ} (hy_lo : 0 < y_lo)
    (hy_lb : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, y_lo ≤ y Er)
    {ε : ℝ} (hε : 0 < ε) {wPrev : MaterialDistributionLp Ω 2 Nmat}
    (hwPrev : IsBoxAdmissible wPrev) (wCurr : MaterialDistributionLp Ω 2 Nmat) :
    let b := backprojWeightedCount hΩb hdisj Emin Emax g hg_meas hg_bdd y
    let hb := backprojWeightedCount_pos_lower_bound hΩb hdisj Emin Emax g hg_meas hg_nonneg hg_bdd
      hg_int_pos hy_lo hy_lb
    curvatureTermC hΩb hdisj G wPrev wCurr ≤
      (1 + ε) * dampingQuadFormNorm hΩb hdisj G b hb * descentTermA b ε wPrev wCurr ∧
    (0 < curvatureTermC hΩb hdisj G wPrev wCurr →
      0 < dampingQuadFormNorm hΩb hdisj G b hb →
      (1 + ε)⁻¹ * (dampingQuadFormNorm hΩb hdisj G b hb)⁻¹ ≤
        descentTermA b ε wPrev wCurr / curvatureTermC hΩb hdisj G wPrev wCurr) :=
  let b := backprojWeightedCount hΩb hdisj Emin Emax g hg_meas hg_bdd y
  let hb := backprojWeightedCount_pos_lower_bound hΩb hdisj Emin Emax g hg_meas hg_nonneg hg_bdd
    hg_int_pos hy_lo hy_lb
  ⟨damping_lower_bound_of_weights hΩb hdisj G b hb hε hwPrev wCurr,
   fun hC hlam ↦ damping_lower_bound_ratio_of_weights hΩb hdisj G b hb hε hwPrev wCurr hC hlam⟩

/-- **Remark 3.7 (, weight monotonicity)**: if $0 < c \le b_{\mathrm{lo}, i}
\le b_i$ a.e. on $\Omega$, then $\lambda_b \le \lambda_{b_{\mathrm{lo}}}$. -/
theorem dampingQuadFormNorm_le_of_le (G : Matrix (Fin Nmat) (Fin Nmat) ℝ)
    {b_lo b : Fin Nmat → Lp ℝ ⊤ (domainMeasure Ω)}
    (hb_lo : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b_lo i z)
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z)
    (hle : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, b_lo i z ≤ b i z) :
    dampingQuadFormNorm hΩb hdisj G b hb ≤ dampingQuadFormNorm hΩb hdisj G b_lo hb_lo := by
  refine csSup_le ⟨0, ⟨0, by simp, (dampingQuadForm_zero hΩb hdisj G b hb).symm⟩⟩ ?_
  rintro t ⟨ψ, hψ, rfl⟩
  have hmem_ratio (i : Fin Nmat) :
      MemLp (fun z ↦ Real.sqrt (b_lo i z) / Real.sqrt (b i z)) ⊤ (domainMeasure Ω) := by
    have ⟨c, hc, hble⟩ := hb
    have hmeas : AEStronglyMeasurable (fun z ↦ Real.sqrt (b_lo i z) / Real.sqrt (b i z))
        (domainMeasure Ω) :=
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (b_lo i))).aemeasurable.div
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (b i))).aemeasurable).aestronglyMeasurable
    refine memLp_top_of_bound hmeas 1 ?_
    filter_upwards [hble i, hle i] with z hbz hle_z
    have hs_pos : 0 < Real.sqrt (b i z) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hbz)
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs_pos.le)]
    exact (div_le_one hs_pos).mpr (Real.sqrt_le_sqrt hle_z)
  let qRatio (i : Fin Nmat) : Lp ℝ ⊤ (domainMeasure Ω) :=
    (hmem_ratio i).toLp (fun z ↦ Real.sqrt (b_lo i z) / Real.sqrt (b i z))
  let ψTilde : MaterialDistributionLp Ω 2 Nmat := fun i ↦ mulLinftyL2Op (qRatio i) (ψ i)
  have hdiv_eq (i : Fin Nmat) :
      mulLinftyL2Op (invDampingScale b_lo hb_lo i) (ψTilde i) =
        mulLinftyL2Op (invDampingScale b hb i) (ψ i) := by
    ext1
    have ⟨c₀, hc₀, hlo⟩ := hb_lo
    have ⟨c, hc, hhi⟩ := hb
    filter_upwards [coeFn_mulLinftyL2Op (invDampingScale b_lo hb_lo i) (ψTilde i),
      coeFn_mulLinftyL2Op (qRatio i) (ψ i), MemLp.coeFn_toLp (hmem_ratio i),
      coeFn_invDampingScale hb_lo i, coeFn_mulLinftyL2Op (invDampingScale b hb i) (ψ i),
      coeFn_invDampingScale hb i, hlo i, hhi i] with z h1 h2 hq hinv0 h3 hinv h0z hz
    rw [h1, h2, hq, hinv0, h3, hinv]
    have hs0_pos : 0 < Real.sqrt (b_lo i z) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀ h0z)
    have hs_pos : 0 < Real.sqrt (b i z) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hz)
    field_simp [hs0_pos.ne', hs_pos.ne']
  have hQ_eq : dampingQuadForm hΩb hdisj G b hb ψ =
      dampingQuadForm hΩb hdisj G b_lo hb_lo ψTilde := by
    simp only [dampingQuadForm, hdiv_eq]
  have hnorm_le : matL2NormSq ψTilde ≤ matL2NormSq ψ := by
    rw [matL2NormSq_eq_sum_integral, matL2NormSq_eq_sum_integral]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ⟨c, hc, hhi⟩ := hb
    refine integral_mono_ae ((Lp.memLp (ψTilde i)).integrable_sq)
      ((Lp.memLp (ψ i)).integrable_sq) ?_
    filter_upwards [coeFn_mulLinftyL2Op (qRatio i) (ψ i), MemLp.coeFn_toLp (hmem_ratio i),
      hhi i, hle i] with z h1 hq hbz hle_z
    rw [h1, hq]
    have hs_pos : 0 < Real.sqrt (b i z) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hbz)
    have hq_le : Real.sqrt (b_lo i z) / Real.sqrt (b i z) ≤ 1 :=
      (div_le_one hs_pos).mpr (Real.sqrt_le_sqrt hle_z)
    have hq_nn : 0 ≤ Real.sqrt (b_lo i z) / Real.sqrt (b i z) :=
      div_nonneg (Real.sqrt_nonneg _) hs_pos.le
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [hQ_eq]
  calc dampingQuadForm hΩb hdisj G b_lo hb_lo ψTilde
      ≤ dampingQuadFormNorm hΩb hdisj G b_lo hb_lo * matL2NormSq ψTilde :=
        dampingQuadForm_le_norm_mul hΩb hdisj G b_lo hb_lo ψTilde
    _ ≤ dampingQuadFormNorm hΩb hdisj G b_lo hb_lo * 1 :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans hψ)
          (dampingQuadFormNorm_nonneg hΩb hdisj G b_lo hb_lo)
    _ = dampingQuadFormNorm hΩb hdisj G b_lo hb_lo := mul_one _

/-- **Lemma 3.6 & Remark 3.7 (Algorithm 1 specialization)**: for $I_0 \ge c_I > 0$ integrable,
$g_i \ge 0$ essentially bounded with $\int g_i > 0$, $f \in L^\infty(\Sigma)$, positive definite
attenuation Gram matrix $G$, and nonempty bounded open $\Omega$, there exists a uniform a priori
damping parameter $\omega_* > 0$ (and $\omega_* \in (0, 1)$) independent of $\boldsymbol{w}$
satisfying the Proposition 3.3 curvature bound $C_k \le \frac{1-\eta}{\omega} A_k^\varepsilon$
for all box-admissible $\boldsymbol{w}^{k-1}$ and $\boldsymbol{w}^k$. -/
theorem exists_uniform_feasible_damping [NeZero Nmat]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {G : Matrix (Fin Nmat) (Fin Nmat) ℝ} (hG : G.PosDef)
    {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ωStar : ℝ, 0 < ωStar ∧ ωStar < 1 ∧
      ∀ (ω : ℝ), 0 < ω → ω ≤ ωStar →
      ∀ (wPrev wCurr : MaterialDistributionLp Ω 2 Nmat), IsBoxAdmissible wPrev →
        let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
          (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
          wPrev
        curvatureTermC hΩb hdisj G wPrev wCurr ≤
          ((1 - η) / ω) * descentTermA b ε wPrev wCurr := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) Emin Emax
  have ⟨Mf, hMf⟩ := hf_bdd
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  obtain ⟨y_lo, hy_lo_pos, hy_lo_le⟩ := exists_pos_lower_bound_optimalPhotonCount hΩb hdisj Emin
    Emax I₀ hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hσ f
    (hMf.mono fun _ hr ↦ (abs_le.mp hr).1)
  have hg_abs_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C := fun i ↦
    let ⟨C, hC⟩ := hg_bdd i
    ⟨C, (hg_nonneg i).mp (hC.mono fun _ hle h0 ↦ by rwa [abs_of_nonneg h0])⟩
  let yConst : Lp ℝ ⊤ (energyRayMeasure Ω ξ Emin Emax) := (memLp_const y_lo).toLp (fun _ ↦ y_lo)
  have hyConst_ae : (yConst : ℝ × RaySpace n → ℝ) =ᵐ[energyRayMeasure Ω ξ Emin Emax] fun _ ↦ y_lo :=
    MemLp.coeFn_toLp (memLp_const y_lo)
  let b_lo := backprojWeightedCount hΩb hdisj Emin Emax g hg_meas hg_abs_bdd yConst
  have hb_lo := backprojWeightedCount_pos_lower_bound hΩb hdisj Emin Emax g hg_meas hg_nonneg
    hg_abs_bdd hg_int_pos hy_lo_pos (hyConst_ae.mono fun _ h ↦ h.ge)
  have hlam_pos : 0 < dampingQuadFormNorm hΩb hdisj G b_lo hb_lo :=
    dampingQuadFormNorm_pos hΩb hdisj hΩ hG b_lo hb_lo
  let ω₀ : ℝ := (1 - η) / ((1 + ε) * dampingQuadFormNorm hΩb hdisj G b_lo hb_lo)
  have hω₀_pos : 0 < ω₀ := div_pos (sub_pos.mpr hη1) (mul_pos (by linarith) hlam_pos)
  refine ⟨min (1 / 2) ω₀, lt_min (by norm_num) hω₀_pos, (min_le_left _ _).trans_lt (by norm_num),
    fun ω hω hω_le wPrev wCurr hwPrev ↦ ?_⟩
  have hω_le_ω₀ : ω ≤ ω₀ := hω_le.trans (min_le_right _ _)
  let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
    (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd wPrev
  obtain ⟨cbp, hcbp_pos, hcbp⟩ := exists_pos_lower_bound_backprojWeightedY hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hg_int_pos hσ f hf_bdd
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ z ∂domainMeasure Ω, c ≤ b i z :=
    ⟨cbp, hcbp_pos, fun i ↦ by simpa only [b, backprojWeightedY_def] using hcbp wPrev hwPrev i⟩
  have hle_b : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, b_lo i z ≤ b i z := by
    intro i
    have hmem_lo := memLp_weightedPhotonCountFromY (Ω := Ω) (ξ := ξ) Emin Emax g hg_meas
      hg_abs_bdd yConst i
    have hray_le : ∀ᵐ r ∂rayMeasure Ω ξ,
        (hmem_lo.toLp _ : RaySpace n → ℝ) r ≤
          weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
            hg_nonneg hg_bdd hσ f hf_bdd ⊤ wPrev i r := by
      have hint_prod := integrable_weightedPhotonCountFromY (Ω := Ω) (ξ := ξ) Emin Emax g hg_meas
        hg_abs_bdd yConst i
      have hint_slice := (integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod
      have hy_swap := Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving
        (hyConst_ae.and (hy_lo_le wPrev hwPrev)))
      have hy_raw_swap := Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving
        (coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g
          hg_meas hg_nonneg hσ f hwPrev.isNonnegMaterial))
      obtain ⟨Ci, hCi⟩ := hg_bdd i
      filter_upwards [MemLp.coeFn_toLp hmem_lo,
        coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ hwPrev.isNonnegMaterial i,
        hint_slice.1, hy_swap, hy_raw_swap, hMf,
        ae_all_iff.mpr fun j ↦ divXRay_nonneg hΩb hdisj (wPrev j)
          ((isNonnegMaterial_def _).mp hwPrev.isNonnegMaterial j)]
        with r hcoe_lo hcoe_w hint_r hy_Er hy_raw_r hfr hDr
      rw [hcoe_lo, hcoe_w, weightedOptimalPhotonCountRaw_def]
      have hInt_raw : Integrable
          (fun E ↦ optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev (E, r) * g i E)
          (energyMeasure Emin Emax) := by
        have hmeas_E : Measurable
            (fun E ↦ optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev (E, r) * g i E) := by
          rw [show (fun E ↦ optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev (E, r) *
              g i E) = fun E ↦
              I₀ E * Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj 2 (wPrev j) r) *
                Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev r)
                  / σ ^ 2) * g i E from funext fun _ ↦ by
            rw [optimalPhotonCountRaw_def, expectedIntensityRaw_def]]
          exact (((hI₀_meas.mul (Real.continuous_exp.measurable.comp
            ((Finset.measurable_sum Finset.univ fun j _ ↦
              (hg_meas j).mul measurable_const).neg))).mul measurable_const).mul (hg_meas i))
        refine (hI₀_int.mul_const (max Ci 0 * Real.exp (Mf / σ ^ 2))).mono'
          hmeas_E.aestronglyMeasurable ?_
        have hY0 := (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nn
          g hσ f wPrev r).1
        filter_upwards [hI₀_nn, ae_all_iff.mpr hg_nonneg, hCi] with E hI0 hgn hCE
        rw [optimalPhotonCountRaw_def, expectedIntensityRaw_def]
        have hsum0 : 0 ≤ ∑ j : Fin Nmat, g j E * divXRay hΩb hdisj 2 (wPrev j) r :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hgn j) (hDr j)
        have hexp1 : Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj 2 (wPrev j) r) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum0)
        have hexp2 : Real.exp
            ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev r) / σ ^ 2) ≤
            Real.exp (Mf / σ ^ 2) :=
          Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hfr).2, hY0]) (sq_nonneg σ))
        have hnn : 0 ≤ I₀ E *
            Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj 2 (wPrev j) r) *
            Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev r) /
              σ ^ 2) * g i E :=
          mul_nonneg (mul_nonneg (mul_nonneg hI0 (Real.exp_pos _).le) (Real.exp_pos _).le) (hgn i)
        rw [Real.norm_of_nonneg hnn]
        calc I₀ E * Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj 2 (wPrev j) r) *
              Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wPrev r) /
                σ ^ 2) * g i E
            ≤ I₀ E * 1 * Real.exp (Mf / σ ^ 2) * max Ci 0 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hI0) hexp2
                (Real.exp_pos _).le (mul_nonneg hI0 zero_le_one))
                (hCE.trans (le_max_left _ _)) (hgn i)
                (mul_nonneg (mul_nonneg hI0 zero_le_one) (Real.exp_pos _).le)
          _ = I₀ E * (max Ci 0 * Real.exp (Mf / σ ^ 2)) := by ring
      refine integral_mono_ae hint_r hInt_raw ?_
      filter_upwards [hy_Er, hy_raw_r, hg_nonneg i] with E hEr hraw hg0
      dsimp only [Prod.swap] at hEr hraw
      rw [← hraw]
      exact mul_le_mul_of_nonneg_right (hEr.1.le.trans hEr.2) hg0
    have hdual := divXRayDual_mono_ae_ca hΩb hdisj hray_le
    dsimp only [b_lo, b, backprojWeightedCount]
    rw [backprojWeightedY_def]
    exact hdual
  have hlam_le : dampingQuadFormNorm hΩb hdisj G b hb ≤
      dampingQuadFormNorm hΩb hdisj G b_lo hb_lo :=
    dampingQuadFormNorm_le_of_le hΩb hdisj G hb_lo hb hle_b
  have hdamp := damping_lower_bound_of_weights hΩb hdisj G b hb hε hwPrev wCurr
  have hA_nn : 0 ≤ descentTermA b ε wPrev wCurr := by
    refine descentTermA_nonneg (fun i ↦ ?_) hε hwPrev wCurr
    dsimp only [b]
    rw [backprojWeightedY_def]
    exact (hcbp wPrev hwPrev i).mono fun _ h ↦ hcbp_pos.le.trans h
  have hcoeff : (1 + ε) * dampingQuadFormNorm hΩb hdisj G b hb ≤ (1 - η) / ω := by
    have h1 : (1 + ε) * dampingQuadFormNorm hΩb hdisj G b hb ≤
        (1 + ε) * dampingQuadFormNorm hΩb hdisj G b_lo hb_lo :=
      mul_le_mul_of_nonneg_left hlam_le (by linarith)
    have h2 : (1 + ε) * dampingQuadFormNorm hΩb hdisj G b_lo hb_lo ≤ (1 - η) / ω := by
      rw [le_div_iff₀ hω]
      have h3 := (le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < 1 + ε) hlam_pos)).mp hω_le_ω₀
      linarith
    exact h1.trans h2
  exact hdamp.trans (mul_le_mul_of_nonneg_right hcoeff hA_nn)

end GeometricDamping

end DampingBound

end Papers.arxiv_2206_02908
