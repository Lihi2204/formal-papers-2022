module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07474.EllipticError
public import Papers.arxiv_2206_07474.RademacherRules
public import Papers.arxiv_2206_07474.ReQUApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Formalized Source Notes, Quadrature Scaling, and Counterexamples

Establishes, under standard Lean axioms, six quantitative formalization notes for
`arXiv:2206.07474v1` (`Error_MRM_SINUMv0.tex`):

1. **Boundary-measure quadrature scaling** (Eq. (2.1)–Eq. (2.2), lines 146--171):
   `integral_empiricalLossNeumann_eq`, `integral_empiricalLossDirichlet_eq`, and the $d = 2$ strict
   discrepancy witness `exists_integral_empiricalLossNeumann_ne_expectedLossNeumann` ($1 < 4$).
2. **Appendix A periodic cosine-series refutation** (lines 1173--1183): `paperPeriodicCosSet`,
   `exists_barron_not_approximated_by_paperPeriodicCosSet`, `not_paper_appendixA_cosine_lemma`,
   and `not_paper_appendixA_cosine_lemma_at_barronNorm`.
3. **Appendix A sign-index refutation** (lines 1085--1099): `paperReLUInterpWrongSigns`,
   `sq_satisfies_oneDim_C2_hypotheses`, `paperReLUInterpWrongSigns_sq_one_zero`, and
   `paperReLUInterpWrongSigns_sq_three_error_gt`.
4. **Loss-error proof-constant counterexamples** (Lemma 3.3 line 377 and
   Lemma 3.6 line 497): `not_neumann_proof_const_step` and
   `not_dirichlet_proof_const_step`.
5. **Matrix operator norm vs. row-wise Euclidean norm in $W^m_{\boldsymbol{u}}$** (lines 244, 557,
   724): `not_vecNetClass_subset_vecNetClassOp` and
   `exists_mem_vecReQUClass_not_mem_vecReQUClassOp`.
6. **Bounded-error necessity for the simplified pure-$\sqrt{E_3 + E_4}$ form of Theorem 3.4**
   (Theorem 3.4, lines 401--416): `not_dirichlet_empirical_pure_sqrt_unbounded`.
-/

public section
noncomputable section
open scoped Papers.arxiv_2206_07474

namespace Papers.arxiv_2206_07474

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Boundary-Measure Quadrature Scaling Identities and Discrepancy Witness -/
section BoundaryQuadratureScaling

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ}
    (hg : Integrable g ν) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hm := integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hf.map_eq] at hm; exact hm.symm

private lemma integral_empAvg_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {h : α → ℝ} (hh : Integrable h μ) :
    Integrable (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i))
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ x : Fin n → α, (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) ∂Measure.pi fun _ : Fin n ↦ μ) =
        ∫ y, h y ∂μ := by
  let P := Measure.pi (fun _ : Fin n ↦ μ)
  have heval (i : Fin n) : MeasurePreserving (fun x : Fin n → α ↦ x i) P μ :=
    measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have hint_i (i : Fin n) : Integrable (fun x : Fin n → α ↦ h (x i)) P :=
    (heval i).integrable_comp_of_integrable hh
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul (n : ℝ)⁻¹, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [fun i : Fin n ↦ integral_comp_measurePreserving (heval i) hh,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

private lemma integral_add_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {F : α → ℝ} {G : β → ℝ} (hF : Integrable F μ₁) (hG : Integrable G μ₂) :
    (∫ s : α × β, (F s.1 + G s.2) ∂(μ₁.prod μ₂)) = (∫ a, F a ∂μ₁) + ∫ b, G b ∂μ₂ := by
  rw [integral_add (hF.comp_fst μ₂) (hG.comp_snd μ₁),
    integral_comp_measurePreserving (measurePreserving_fst (μ := μ₁) (ν := μ₂)) hF,
    integral_comp_measurePreserving (measurePreserving_snd (μ := μ₁) (ν := μ₂)) hG]

private lemma continuous_vec_of_coord_contDiff1 {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) : Continuous ψ := by
  rw [show ψ = fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ ψ x j) from funext fun x ↦ by ext j; rfl]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (hψ j).continuous)

private lemma integrable_sq_of_lp2_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) {r : α → ℝ} (hr : (u : α → ℝ) =ᵐ[μ] r) :
    Integrable (fun x ↦ (r x) ^ 2) μ :=
  ((Lp.memLp u).norm.integrable_sq).congr (hr.mono fun _ hx ↦ by dsimp only; rw [hx,
    Real.norm_eq_abs, sq_abs])

private lemma integrable_grad_diff_sq_unitCube {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (1 : ℕ∞) φ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    Integrable (fun x ↦ ‖∇ φ x - ψ x‖ ^ 2) (unitCubeInteriorProbMeasure d) := by
  have hcont : Continuous fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 :=
    ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).sub (continuous_vec_of_coord_contDiff1 hψ)).norm).pow 2
  rw [unitCubeInteriorProbMeasure_def]
  exact (hcont.continuousOn.integrableOn_compact (isCompact_unitClosedCube d)).mono_set
    (unitCubeOpens_subset_unitClosedCube d)

private lemma integrable_neumannIntLossDensity_unitCube {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] f)
    (lam₁ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    Integrable (neumannIntLossDensity f lam₁ φ ψ) (unitCubeInteriorProbMeasure d) := by
  let hΩb := isBounded_unitCubeOpens d
  let φW := w1pOfContDiff1 hΩb hφ; let ψH := sobolevH1VecOfContDiff1 hΩb hψ
  have hr := integrable_sq_of_lp2_ae (-sobolevDivL ψH + W1p.value φW - fLp) (by
    filter_upwards [Lp.coeFn_sub (-sobolevDivL ψH + W1p.value φW) fLp,
      Lp.coeFn_add (-sobolevDivL ψH) (W1p.value φW), Lp.coeFn_neg (sobolevDivL ψH),
      sobolevDivL_ae_eq_pointwiseDiv hΩb hψ (sobolevH1VecOfContDiff1_value_ae hΩb hψ),
      w1pOfContDiff1_value_ae hΩb hφ, hf_ae] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.neg_apply, h4, h5, h6])
  rw [show neumannIntLossDensity f lam₁ φ ψ = fun x ↦
      ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-pointwiseDiv ψ x + φ x - f x) ^ 2 from
    funext (neumannIntLossDensity_def f lam₁ φ ψ)]
  exact (integrable_grad_diff_sq_unitCube hφ hψ).add
    (by rw [unitCubeInteriorProbMeasure_def]; exact hr.const_mul lam₁)

private lemma integrable_dirichletIntLossDensity_unitCube {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] f)
    (lam₁ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    Integrable (dirichletIntLossDensity f lam₁ φ ψ) (unitCubeInteriorProbMeasure d) := by
  let hΩb := isBounded_unitCubeOpens d; let ψH := sobolevH1VecOfContDiff1 hΩb hψ
  have hr := integrable_sq_of_lp2_ae (-sobolevDivL ψH - fLp) (by
    filter_upwards [Lp.coeFn_sub (-sobolevDivL ψH) fLp, Lp.coeFn_neg (sobolevDivL ψH),
      sobolevDivL_ae_eq_pointwiseDiv hΩb hψ (sobolevH1VecOfContDiff1_value_ae hΩb hψ),
      hf_ae] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, h4])
  rw [show dirichletIntLossDensity f lam₁ φ ψ = fun x ↦
      ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-pointwiseDiv ψ x - f x) ^ 2 from
    funext (dirichletIntLossDensity_def f lam₁ φ ψ)]
  exact (integrable_grad_diff_sq_unitCube hφ hψ).add
    (by rw [unitCubeInteriorProbMeasure_def]; exact hr.const_mul lam₁)

private lemma integrable_neumannBdryLossDensity_unitCube {d : ℕ} (hd : 0 < d)
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] g₁)
    (lam₂ : ℝ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    Integrable (neumannBdryLossDensity (unitCubeOuterNormal d) g₁ lam₂ ψ)
      (unitCubeBoundaryProbMeasure d) := by
  let hΩ := isBoundedLipschitzDomain_unitCubeOpens hd; let hΩb := isBounded_unitCubeOpens d
  let ψH := sobolevH1VecOfContDiff1 hΩb hψ
  have hb := integrable_sq_of_lp2_ae (HDiv.normalFrontierTraceL hd hΩ ψH - g₁Lp) (by
    filter_upwards [Lp.coeFn_sub (HDiv.normalFrontierTraceL hd hΩ ψH) g₁Lp,
      HDiv.normalFrontierTraceL_ae_eq_of_continuousOn hd hΩ
        (continuous_vec_of_coord_contDiff1 hψ).continuousOn
        (hdivValue_ofSobolevH1VecL_sobolevH1VecOfContDiff1_ae hΩb hψ), hg₁_ae] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3])
  rw [unitCubeBoundaryProbMeasure_def, show neumannBdryLossDensity (unitCubeOuterNormal d) g₁ lam₂ ψ
      = fun y ↦ lam₂ * (⟪ψ y, unitCubeOuterNormal d y⟫_ℝ - g₁ y) ^ 2 from
    funext (neumannBdryLossDensity_def (unitCubeOuterNormal d) g₁ lam₂ ψ)]
  exact (hb.const_mul lam₂).smul_measure
    (ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hd.ne')))

private lemma integrable_dirichletBdryLossDensity_unitCube {d : ℕ} (hd : 0 < d)
    {g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] g₂)
    (lam₂ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    Integrable (dirichletBdryLossDensity g₂ lam₂ φ) (unitCubeBoundaryProbMeasure d) := by
  let hΩ := isBoundedLipschitzDomain_unitCubeOpens hd; let hΩb := isBounded_unitCubeOpens d
  let φW := w1pOfContDiff1 hΩb hφ
  have hb := integrable_sq_of_lp2_ae (frontierTraceEuclidL hd hΩ φW - g₂Lp) (by
    filter_upwards [Lp.coeFn_sub (frontierTraceEuclidL hd hΩ φW) g₂Lp,
      frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hφ.continuous.continuousOn
        (w1pOfContDiff1_value_ae hΩb hφ), hg₂_ae] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3])
  rw [unitCubeBoundaryProbMeasure_def, show dirichletBdryLossDensity g₂ lam₂ φ =
      fun y ↦ lam₂ * (φ y - g₂ y) ^ 2 from funext (dirichletBdryLossDensity_def g₂ lam₂ φ)]
  exact (hb.const_mul lam₂).smul_measure
    (ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hd.ne')))

/-- **Neumann empirical-to-expected quadrature scaling on $(0, 1)^d$**: integrating the Monte Carlo
empirical Neumann loss over i.i.d. uniform interior and boundary samples on $(0, 1)^d$ yields the
population Neumann loss with boundary weight scaled by $|\partial(0, 1)^d|^{-1} = (2d)^{-1}$. -/
theorem integral_empiricalLossNeumann_eq {d n nBar : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hnBar : 0 < nBar) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] g₁)
    (lam₁ lam₂ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    (∫ s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)),
        empiricalLossNeumann f (unitCubeOuterNormal d) g₁ lam₁ lam₂ s.1 s.2 φ ψ
        ∂((Measure.pi fun _ : Fin n ↦ unitCubeInteriorProbMeasure d).prod
          (Measure.pi fun _ : Fin nBar ↦ unitCubeBoundaryProbMeasure d))) =
      expectedLossNeumann hd (isBoundedLipschitzDomain_unitCubeOpens hd) fLp g₁Lp
        lam₁ (lam₂ / (2 * (d : ℝ)))
        (w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ)
        (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hInt := integral_empAvg_pi hn (integrable_neumannIntLossDensity_unitCube hf_ae lam₁ hφ hψ)
  have hBdry := integral_empAvg_pi hnBar
    (integrable_neumannBdryLossDensity_unitCube hd hg₁_ae lam₂ hψ)
  simp_rw [empiricalLossNeumann_def]
  rw [integral_add_prod_prob hInt.1 hBdry.1, hInt.2, hBdry.2,
    integral_unitCubeInteriorProbMeasure_eq, integral_unitCubeBoundaryProbMeasure_eq,
    integral_neumannIntLossDensity_eq (isBounded_unitCubeOpens d) hf_ae lam₁ hφ hψ
      (w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ)
      (sobolevH1VecOfContDiff1_value_ae (isBounded_unitCubeOpens d) hψ),
    integral_neumannBdryLossDensity_eq hd (isBoundedLipschitzDomain_unitCubeOpens hd) hg₁_ae lam₂
      hψ (sobolevH1VecOfContDiff1_value_ae (isBounded_unitCubeOpens d) hψ),
    expectedLossNeumann_def]; ring

/-- **Dirichlet empirical-to-expected quadrature scaling on $(0, 1)^d$**: integrating the Monte
Carlo empirical Dirichlet loss over i.i.d. uniform interior and boundary samples on $(0, 1)^d$
yields the population Dirichlet loss with boundary weight scaled by
$|\partial(0, 1)^d|^{-1} = (2d)^{-1}$. -/
theorem integral_empiricalLossDirichlet_eq {d n nBar : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hnBar : 0 < nBar) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] g₂)
    (lam₁ lam₂ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    (∫ s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)),
        empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2 φ ψ
        ∂((Measure.pi fun _ : Fin n ↦ unitCubeInteriorProbMeasure d).prod
          (Measure.pi fun _ : Fin nBar ↦ unitCubeBoundaryProbMeasure d))) =
      expectedLossDirichlet hd (isBoundedLipschitzDomain_unitCubeOpens hd) fLp g₂Lp
        lam₁ (lam₂ / (2 * (d : ℝ)))
        (w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ)
        (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hInt := integral_empAvg_pi hn (integrable_dirichletIntLossDensity_unitCube hf_ae lam₁ hφ hψ)
  have hBdry := integral_empAvg_pi hnBar
    (integrable_dirichletBdryLossDensity_unitCube hd hg₂_ae lam₂ hφ)
  simp_rw [empiricalLossDirichlet_def]
  rw [integral_add_prod_prob hInt.1 hBdry.1, hInt.2, hBdry.2,
    integral_unitCubeInteriorProbMeasure_eq, integral_unitCubeBoundaryProbMeasure_eq,
    integral_dirichletIntLossDensity_eq (isBounded_unitCubeOpens d) hf_ae lam₁ hφ hψ
      (w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ)
      (sobolevH1VecOfContDiff1_value_ae (isBounded_unitCubeOpens d) hψ),
    integral_dirichletBdryLossDensity_eq hd (isBoundedLipschitzDomain_unitCubeOpens hd) hg₂_ae lam₂
      hφ (w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ),
    expectedLossDirichlet_def]; ring

/-- **Strict boundary-scaling discrepancy witness on $(0, 1)^2$**: for $d = 2$, $n = \bar{n} = 1$,
$\lambda_1 = \lambda_2 = 1$, $\phi = 0$, $\boldsymbol{\psi} = 0$, $f = 0$, and $g_1 \equiv 1$, the
expectation of the empirical Neumann loss is $1$ while the unscaled population Neumann loss is
$|\partial(0, 1)^2| = 4 > 1$. -/
theorem exists_integral_empiricalLossNeumann_ne_expectedLossNeumann :
    let Ω := unitCubeOpens 2
    let hΩ := isBoundedLipschitzDomain_unitCubeOpens (d := 2) (by norm_num)
    let hΩb := isBounded_unitCubeOpens 2
    let P := (Measure.pi fun _ : Fin 1 ↦ unitCubeInteriorProbMeasure 2).prod
      (Measure.pi fun _ : Fin 1 ↦ unitCubeBoundaryProbMeasure 2)
    ∃ (f g₁ φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
      (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
      (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hψ : ∀ j : Fin 2, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)),
      (fLp : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f ∧
      (g₁Lp : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g₁ ∧
      (∫ s, empiricalLossNeumann f (unitCubeOuterNormal 2) g₁ 1 1 s.1 s.2 φ ψ ∂P) = 1 ∧
      expectedLossNeumann (by norm_num) hΩ fLp g₁Lp 1 1
        (w1pOfContDiff1 hΩb hφ) (sobolevH1VecOfContDiff1 hΩb hψ) = 4 ∧
      (∫ s, empiricalLossNeumann f (unitCubeOuterNormal 2) g₁ 1 1 s.1 s.2 φ ψ ∂P) <
        expectedLossNeumann (by norm_num) hΩ fLp g₁Lp 1 1
          (w1pOfContDiff1 hΩb hφ) (sobolevH1VecOfContDiff1 hΩb hψ) := by
  intro Ω hΩ hΩb P
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure σ := ⟨by
    rw [show σ Set.univ = 2 * (2 : ℝ≥0∞) from euclideanSurfaceMeasure_unitCubeOpens_univ
      (by norm_num)]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top 2)⟩
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  let fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := 0
  let g₁Lp : Lp ℝ 2 σ := (memLp_const (1 : ℝ)).toLp g₁
  have hφ : ContDiff ℝ (1 : ℕ∞) (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := contDiff_const
  have hψ : ∀ j : Fin 2, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j) := fun _ ↦ contDiff_const
  have hf_ae := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  have hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ] g₁ :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hφW0 : w1pOfContDiff1 hΩb hφ = 0 := w1pOfContDiff1_zero hΩb
  have hψH0 : sobolevH1VecOfContDiff1 hΩb hψ = 0 :=
    PiLp.ext fun j ↦ by rw [sobolevH1VecOfContDiff1_apply]; exact w1pOfContDiff1_zero hΩb
  have hrg0 : gradResidual (w1pOfContDiff1 hΩb hφ) (sobolevH1VecOfContDiff1 hΩb hψ) = 0 := by
    rw [hφW0, hψH0, gradResidual_def, ← w1pGradPiLpL_apply, map_zero, map_zero, sub_self, norm_zero]
  have hre0 : neumannEqResidual fLp (w1pOfContDiff1 hΩb hφ) (sobolevH1VecOfContDiff1 hΩb hψ) = 0 :=
    by rw [hφW0, hψH0, neumannEqResidual_def, map_zero, neg_zero, ← W1p.valueL_apply, map_zero,
      add_zero, show fLp = 0 from rfl, sub_self, norm_zero]
  have hrb4 : neumannBdryResidual (by norm_num) hΩ g₁Lp (sobolevH1VecOfContDiff1 hΩb hψ) ^ 2 = 4 :=
    by rw [hψH0, neumannBdryResidual_def, map_zero, zero_sub, norm_neg,
      ← Lp.integral_norm_sq_eq_norm_sq g₁Lp,
      show (∫ y, ‖g₁Lp y‖ ^ 2 ∂σ) = ∫ _y, (1 : ℝ) ∂σ from
        integral_congr_ae (hg₁_ae.mono fun y hy ↦ by dsimp only [g₁] at hy ⊢; rw [hy]; norm_num),
      integral_const, smul_eq_mul, mul_one, Measure.real_def,
      show (σ Set.univ).toReal = 2 * (2 : ℝ) from
        toReal_euclideanSurfaceMeasure_unitCubeOpens_univ (d := 2) (by norm_num)]; norm_num
  have hexp_emp : (∫ s, empiricalLossNeumann 0 (unitCubeOuterNormal 2) g₁ 1 1 s.1 s.2 0 ψ ∂P) =
      1 := by
    rw [integral_empiricalLossNeumann_eq (by norm_num) (by norm_num) (by norm_num) hf_ae hg₁_ae
      1 1 hφ hψ, expectedLossNeumann_def, hrg0, hre0, hrb4]; norm_num
  have hexp_pop : expectedLossNeumann (by norm_num) hΩ fLp g₁Lp 1 1
      (w1pOfContDiff1 hΩb hφ) (sobolevH1VecOfContDiff1 hΩb hψ) = 4 := by
    rw [expectedLossNeumann_def, hrg0, hre0, hrb4]; norm_num
  exact ⟨0, g₁, 0, ψ, fLp, g₁Lp, hφ, hψ, hf_ae, hg₁_ae, hexp_emp, hexp_pop, by linarith⟩

end BoundaryQuadratureScaling

/-! ### Section 2: Refutation of the Periodic Cosine-Series Lemma in Appendix A -/
section PeriodicCosineRefutation

/-- The periodic cosine generator set $\mathcal{F}_{\cos}(B)$ of integer-frequency modes
$\frac{\gamma}{1 + \pi^3 \|k\|_2^3} \cos(\pi (k \cdot x + b))$ with $k \in \mathbb{Z}^d \setminus
\{0\}$, $|\gamma| \le B$, and $b \in \{0, 1\}$. -/
def paperPeriodicCosSet (d : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (γ : ℝ) (_ : |γ| ≤ B) (b : Fin 2),
    g = fun x ↦ (γ / (1 + Real.pi ^ 3 * ‖WithLp.toLp 2 (fun j ↦ (k j : ℝ))‖ ^ 3)) *
      Real.cos (Real.pi * (∑ j : Fin d, (k j : ℝ) * x j + (b : ℝ)))}
/-- Definitional expansion of `paperPeriodicCosSet`. -/
theorem paperPeriodicCosSet_def (d : ℕ) (B : ℝ) :
    paperPeriodicCosSet d B =
      {g | ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (γ : ℝ) (_ : |γ| ≤ B) (b : Fin 2),
        g = fun x ↦ (γ / (1 + Real.pi ^ 3 * ‖WithLp.toLp 2 (fun j ↦ (k j : ℝ))‖ ^ 3)) *
          Real.cos (Real.pi * (∑ j : Fin d, (k j : ℝ) * x j + (b : ℝ)))} := by rfl
/-- Membership characterization for `paperPeriodicCosSet`. -/
@[simp] theorem mem_paperPeriodicCosSet_iff {d : ℕ} {B : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    g ∈ paperPeriodicCosSet d B ↔
      ∃ (k : Fin d → ℤ) (_ : k ≠ 0) (γ : ℝ) (_ : |γ| ≤ B) (b : Fin 2),
        g = fun x ↦ (γ / (1 + Real.pi ^ 3 * ‖WithLp.toLp 2 (fun j ↦ (k j : ℝ))‖ ^ 3)) *
          Real.cos (Real.pi * (∑ j : Fin d, (k j : ℝ) * x j + (b : ℝ))) := by exact Iff.rfl

/-- Every function in `paperPeriodicCosSet d B` is globally $C^\infty(\mathbb{R}^d)$. -/
theorem contDiff_of_mem_paperPeriodicCosSet {d : ℕ} {B : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ paperPeriodicCosSet d B) : ContDiff ℝ (⊤ : ℕ∞) g := by
  rcases hg with ⟨k, _, γ, _, b, rfl⟩
  have hsum : ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, (k j : ℝ) * x j :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (hsum.add contDiff_const)))

/-- Every constant-shifted finite linear combination of functions in `paperPeriodicCosSet d B` is
globally $C^1(\mathbb{R}^d)$. -/
theorem contDiff_one_const_add_sum_paperPeriodicCosSet {d m : ℕ} {B : ℝ} (c : ℝ)
    (μ : Fin m → ℝ) {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i : Fin m, g i ∈ paperPeriodicCosSet d B) :
    ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + ∑ i : Fin m, μ i * g i x) :=
  (contDiff_const.add (ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_of_mem_paperPeriodicCosSet (hg i)))).of_le (by simp)

private def embed1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
private lemma differentiable_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) :
    Differentiable ℝ (deriv f) :=
  (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2.differentiable
    one_ne_zero
private lemma continuous_deriv_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) :
    Continuous (deriv (deriv f)) :=
  (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2.continuous_deriv
    le_rfl

private lemma mem_paperPeriodicCosSet_one_props {B : ℝ} {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : g ∈ paperPeriodicCosSet 1 B) :
    ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ g (embed1D t)) ∧
      deriv (fun t : ℝ ↦ g (embed1D t)) 0 = 0 ∧ deriv (fun t : ℝ ↦ g (embed1D t)) 1 = 0 ∧
      ∀ t : ℝ, |deriv (deriv (fun s : ℝ ↦ g (embed1D s))) t| ≤ B := by
  rcases hg with ⟨k, hk, γ, hγ, b, rfl⟩
  let k0 : ℤ := k 0
  have hk0 : k0 ≠ 0 := fun h0 ↦ hk (funext fun j ↦ by fin_cases j; exact h0)
  have hk0_abs : (1 : ℝ) ≤ |(k0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hknorm : ‖WithLp.toLp 2 (fun j : Fin 1 ↦ (k j : ℝ))‖ = |(k0 : ℝ)| := by
    rw [EuclideanSpace.norm_eq]; simp [k0, Real.sqrt_sq_eq_abs]
  set A : ℝ := γ / (1 + Real.pi ^ 3 * ‖WithLp.toLp 2 (fun j : Fin 1 ↦ (k j : ℝ))‖ ^ 3)
  have hfn : (fun t : ℝ ↦ A * Real.cos (Real.pi * (∑ j : Fin 1, (k j : ℝ) * embed1D t j +
      (b : ℝ)))) = fun t : ℝ ↦ A * Real.cos (Real.pi * ((k0 : ℝ) * t + (b : ℝ))) :=
    funext fun t ↦ by simp [embed1D, k0]
  have harg (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.pi * ((k0 : ℝ) * s + (b : ℝ)))
      (Real.pi * (k0 : ℝ)) t := by
    simpa using (((hasDerivAt_id t).const_mul (k0 : ℝ)).add_const (b : ℝ)).const_mul Real.pi
  have hd1_eq : deriv (fun s : ℝ ↦ A * Real.cos (Real.pi * ((k0 : ℝ) * s + (b : ℝ)))) =
      fun t : ℝ ↦ -A * (Real.pi * (k0 : ℝ)) * Real.sin (Real.pi * ((k0 : ℝ) * t + (b : ℝ))) :=
    funext fun t ↦ (((Real.hasDerivAt_cos _).comp t (harg t)).const_mul A |>.congr_deriv
      (by ring)).deriv
  have hd2 (t : ℝ) : HasDerivAt
      (fun s : ℝ ↦ -A * (Real.pi * (k0 : ℝ)) * Real.sin (Real.pi * ((k0 : ℝ) * s + (b : ℝ))))
      (-A * (Real.pi * (k0 : ℝ)) ^ 2 * Real.cos (Real.pi * ((k0 : ℝ) * t + (b : ℝ)))) t :=
    (((Real.hasDerivAt_sin _).comp t (harg t)).const_mul (-A * (Real.pi * (k0 : ℝ)))).congr_deriv
      (by ring)
  rw [hfn]
  refine ⟨contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const))), ?_, ?_, ?_⟩
  · have hsin0 : Real.sin (Real.pi * ((k0 : ℝ) * 0 + (b : ℝ))) = 0 := by
      rw [mul_zero, zero_add, mul_comm]; exact Real.sin_nat_mul_pi b.val
    rw [hd1_eq]; dsimp only; rw [hsin0, mul_zero]
  · have hsin1 : Real.sin (Real.pi * ((k0 : ℝ) * 1 + (b : ℝ))) = 0 := by
      rw [mul_one, mul_comm, show ((k0 : ℝ) + (b.val : ℝ)) = ((k0 + (b.val : ℤ) : ℤ) : ℝ) by
        push_cast; ring]; exact Real.sin_int_mul_pi (k0 + (b.val : ℤ))
    rw [hd1_eq]; dsimp only; rw [hsin1, mul_zero]
  · intro t; rw [hd1_eq, (hd2 t).deriv]
    have hden_pos : 0 < 1 + Real.pi ^ 3 * |(k0 : ℝ)| ^ 3 := by positivity
    have hnum_le_den : (Real.pi * |(k0 : ℝ)|) ^ 2 ≤ 1 + Real.pi ^ 3 * |(k0 : ℝ)| ^ 3 := by
      have h1 : 1 ≤ Real.pi * |(k0 : ℝ)| :=
        one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hk0_abs
      have hpow : (Real.pi * |(k0 : ℝ)|) ^ 2 ≤ (Real.pi * |(k0 : ℝ)|) ^ 3 := by
        nlinarith [sq_nonneg (Real.pi * |(k0 : ℝ)|)]
      rw [mul_pow] at hpow; linarith
    have habs_A : |A| = |γ| / (1 + Real.pi ^ 3 * |(k0 : ℝ)| ^ 3) := by
      simp only [A, hknorm, abs_div, abs_of_pos hden_pos]
    calc |-A * (Real.pi * (k0 : ℝ)) ^ 2 * Real.cos (Real.pi * ((k0 : ℝ) * t + (b : ℝ)))|
        = |A| * (Real.pi * |(k0 : ℝ)|) ^ 2 * |Real.cos (Real.pi * ((k0 : ℝ) * t + (b : ℝ)))| := by
          rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ |A| * (Real.pi * |(k0 : ℝ)|) ^ 2 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |γ| * ((Real.pi * |(k0 : ℝ)|) ^ 2 / (1 + Real.pi ^ 3 * |(k0 : ℝ)| ^ 3)) := by
          rw [mul_one, habs_A]; ring
      _ ≤ B * 1 := mul_le_mul hγ ((div_le_one hden_pos).mpr hnum_le_den) (by positivity)
          ((abs_nonneg γ).trans hγ)
      _ = B := mul_one B

private lemma integral_unitCube1_eq_intervalIntegral {h : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hh : Continuous h) :
    (∫ x in (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))), h x) =
      ∫ t in (0 : ℝ)..1, h (embed1D t) := by
  rw [volume_restrict_unitCubeOpens_eq_map_pi 1,
    integral_map (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.aemeasurable
      hh.aestronglyMeasurable]
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  let e0 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e0 (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ volume.restrict (Icc (0 : ℝ) 1)) 0
  simp_rw [fun v : Fin 1 → ℝ ↦ show h ((EuclideanSpace.equiv (Fin 1) ℝ).symm v) =
    h (embed1D (e0 v)) from congrArg h (by ext j; fin_cases j; rfl)]
  rw [hmp.integral_comp' (g := fun t ↦ h (embed1D t)),
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]

private lemma norm_gradient_embed1D_sq {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ContDiff ℝ (1 : ℕ∞) f) (t : ℝ) :
    ‖∇ f (embed1D t)‖ ^ 2 = (deriv (fun s : ℝ ↦ f (embed1D s)) t) ^ 2 := by
  have hemb : HasDerivAt embed1D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
    rw [show embed1D = fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
      funext fun s ↦ by ext j; fin_cases j; simp [embed1D, EuclideanSpace.single]]
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hd : HasDerivAt (fun s ↦ f (embed1D s))
      (fderiv ℝ f (embed1D t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) t :=
    (hf.differentiable one_ne_zero (embed1D t)).hasFDerivAt.comp_hasDerivAt t hemb
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    show (∇ f (embed1D t)) 0 = deriv (fun s ↦ f (embed1D s)) t by
      rw [hd.deriv, ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial]]

private lemma sq_integral_abs_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, |f t|) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
  set s : ℝ := ∫ t in (0 : ℝ)..1, |f t|
  have h1 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume 0 1 := (hf.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t ↦ (2 * s) * |f t|) volume 0 1 :=
    (continuous_const.mul hf.abs).intervalIntegrable 0 1
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (|f t| - s) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [show (fun t ↦ (|f t| - s) ^ 2) = fun t ↦ (f t) ^ 2 - (2 * s) * |f t| + s ^ 2 from
      funext fun t ↦ by rw [sub_sq, sq_abs]; ring,
    intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hnn
  dsimp only [s] at hnn ⊢; nlinarith

private lemma deriv_finset_sum_mul {m : ℕ} (μ : Fin m → ℝ) {F : Fin m → ℝ → ℝ}
    (hF : ∀ i, Differentiable ℝ (F i)) (t : ℝ) :
    deriv (fun s ↦ ∑ i : Fin m, μ i * F i s) t = ∑ i : Fin m, μ i * deriv (F i) t :=
  (HasDerivAt.fun_sum fun i _ ↦ (hF i t).hasDerivAt.const_mul (μ i)).deriv

private lemma one_dim_deriv_sq_lower_bound {U : ℝ → ℝ} {B : ℝ} (hU : ContDiff ℝ (2 : ℕ∞) U)
    (hU'0 : deriv U 0 = 0) (hU'1 : deriv U 1 = 0) (hU'' : ∀ t : ℝ, |deriv (deriv U) t| ≤ B) :
    (1 / (2 * ((Nat.ceil (2 * B) + 1 : ℕ) : ℝ))) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, (1 - deriv U t) ^ 2 := by
  let M : ℕ := Nat.ceil (2 * B) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge : 2 * B ≤ (M : ℝ) + 1 := by
    have hceil : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil (2 * B)
    have hMcast : (M : ℝ) = (Nat.ceil (2 * B) : ℝ) + 1 := by push_cast [M]; ring
    linarith
  have hU_d2 : Differentiable ℝ (deriv U) := differentiable_deriv_of_contDiff_two hU
  have hU''_cont : Continuous (deriv (deriv U)) := continuous_deriv_deriv_of_contDiff_two hU
  let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ M; let φ' : ℝ → ℝ := fun t ↦ -(M : ℝ) * (1 - t) ^ (M - 1)
  have hφ_cont : Continuous φ := (continuous_const.sub continuous_id).pow M
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow (M - 1))
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    exact (h1.pow M).congr_deriv (by dsimp only [φ']; ring)
  have hibp : (∫ t in (0 : ℝ)..1, deriv U t * φ' t) =
      -(∫ t in (0 : ℝ)..1, deriv (deriv U) t * φ t) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := deriv U) (v := φ)
      (u' := deriv (deriv U)) (v' := φ') (a := 0) (b := 1) (fun t _ ↦ (hU_d2 t).hasDerivAt)
      (fun t _ ↦ hφ_deriv t) (hU''_cont.intervalIntegrable 0 1) (hφ'_cont.intervalIntegrable 0 1)
    rw [hU'1, hU'0, zero_mul, zero_mul, sub_zero] at h; linarith
  have hU'_int_le : |∫ t in (0 : ℝ)..1, deriv U t * φ' t| ≤ 1 / 2 := by
    rw [hibp, abs_neg]
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (f := fun t ↦ deriv (deriv U) t * φ t) (μ := volume) zero_le_one
    have h2 : (∫ t in (0 : ℝ)..1, |deriv (deriv U) t * φ t|) ≤ ∫ t in (0 : ℝ)..1, B * φ t :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hU''_cont.mul hφ_cont).abs.intervalIntegrable 0 1)
        ((continuous_const.mul hφ_cont).intervalIntegrable 0 1) fun t ht ↦ by
          have hφnn : 0 ≤ φ t := pow_nonneg (by linarith [ht.2]) M
          rw [abs_mul, abs_of_nonneg hφnn]; exact mul_le_mul_of_nonneg_right (hU'' t) hφnn
    rw [intervalIntegral.integral_const_mul, show (∫ t in (0 : ℝ)..1, φ t) = 1 / ((M : ℝ) + 1) by
      simpa [φ, integral_pow] using
        intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ M) (1 : ℝ) (a := 0) (b := 1)] at h2
    exact (h1.trans h2).trans (by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hdiff_lb : (1 / 2 : ℝ) ≤ |∫ t in (0 : ℝ)..1, (1 - deriv U t) * φ' t| := by
    have h2int : IntervalIntegrable (fun t ↦ deriv U t * φ' t) volume 0 1 :=
      (hU_d2.continuous.mul hφ'_cont).intervalIntegrable 0 1
    rw [show (fun t ↦ (1 - deriv U t) * φ' t) = fun t ↦ φ' t - deriv U t * φ' t from
        funext fun t ↦ by ring,
      intervalIntegral.integral_sub (hφ'_cont.intervalIntegrable 0 1) h2int,
      show (∫ t in (0 : ℝ)..1, φ' t) = -1 by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
          (hφ'_cont.intervalIntegrable 0 1)]; simp [φ, M]]
    have htri := abs_sub_abs_le_abs_sub (-1 : ℝ) (∫ t in (0 : ℝ)..1, deriv U t * φ' t)
    rw [abs_neg, abs_one] at htri; linarith
  have hdiff_ub : |∫ t in (0 : ℝ)..1, (1 - deriv U t) * φ' t| ≤
      (M : ℝ) * ∫ t in (0 : ℝ)..1, |1 - deriv U t| := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (f := fun t ↦ (1 - deriv U t) * φ' t) (μ := volume) zero_le_one
    have h2 : (∫ t in (0 : ℝ)..1, |(1 - deriv U t) * φ' t|) ≤
        ∫ t in (0 : ℝ)..1, (M : ℝ) * |1 - deriv U t| :=
      intervalIntegral.integral_mono_on zero_le_one
        ((((continuous_const.sub hU_d2.continuous).mul hφ'_cont).abs).intervalIntegrable 0 1)
        ((continuous_const.mul (continuous_const.sub hU_d2.continuous).abs).intervalIntegrable 0 1)
        fun t ht ↦ by
          have hpow : (1 - t) ^ (M - 1) ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
          have hnn : 0 ≤ (1 - t) ^ (M - 1) := pow_nonneg (by linarith [ht.2]) (M - 1)
          have hφ'le : |φ' t| ≤ (M : ℝ) := by
            rw [show φ' t = -(M : ℝ) * (1 - t) ^ (M - 1) from rfl, abs_mul, abs_neg,
              abs_of_pos hM_pos, abs_of_nonneg hnn]; nlinarith
          rw [abs_mul, mul_comm (M : ℝ)]; exact mul_le_mul_of_nonneg_left hφ'le (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2; exact h1.trans h2
  have hl1_lb : 1 / (2 * (M : ℝ)) ≤ ∫ t in (0 : ℝ)..1, |1 - deriv U t| := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact (pow_le_pow_left₀ (by positivity) hl1_lb 2).trans
    (sq_integral_abs_le_integral_sq (continuous_const.sub hU_d2.continuous))

/-- **Quantitative $H^1$ separation from `paperPeriodicCosSet`**: the linear function
$u(x) = x_0$ on $\Omega = (0, 1)^1$ belongs to $\mathcal{B}^3(\Omega)$, yet for any $B \ge 0$ and
any constant shift $c \in \mathbb{R}$ there exists $\delta > 0$ such that every convex combination
$u_m$ of elements of `paperPeriodicCosSet 1 B` satisfies $\|u - (c + u_m)\|_{H^1(\Omega)} \ge
\delta$. -/
theorem exists_barron_not_approximated_by_paperPeriodicCosSet :
    ∃ hu : MemBarron (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))) 3
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0),
      ∀ (B : ℝ), 0 ≤ B → ∀ (c : ℝ),
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (m : ℕ) (μ : Fin m → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin 1) → ℝ),
            (∀ i, 0 ≤ μ i) → (∑ i : Fin m, μ i = 1) →
            (∀ i, g i ∈ paperPeriodicCosSet 1 B) →
            ∀ hcd : ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + ∑ i : Fin m, μ i * g i x),
              δ ≤ ‖w1pOfMemBarron (isBounded_unitCubeOpens 1) (by norm_num) hu -
                w1pOfContDiff1 (isBounded_unitCubeOpens 1) hcd‖ := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hu : MemBarron (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))) 3 u :=
    ContDiff.memBarron_of_isBounded (isBounded_unitCubeOpens 1) (by norm_num) hu_smooth
  refine ⟨hu, fun B _ c ↦ ⟨1 / (2 * ((Nat.ceil (2 * B) + 1 : ℕ) : ℝ)), by positivity,
    fun m μ g hμ0 hμ1 hg hcd ↦ ?_⟩⟩
  let U : ℝ → ℝ := fun t ↦ ∑ i : Fin m, μ i * g i (embed1D t)
  have hgi (i : Fin m) := mem_paperPeriodicCosSet_one_props (hg i)
  have hU_c2 : ContDiff ℝ (2 : ℕ∞) U := ContDiff.sum fun i _ ↦ contDiff_const.mul (hgi i).1
  have hU'_eq (t : ℝ) : deriv U t = ∑ i : Fin m, μ i * deriv (fun s ↦ g i (embed1D s)) t :=
    deriv_finset_sum_mul μ (fun i ↦ (hgi i).1.differentiable (by decide)) t
  have hU''_bound (t : ℝ) : |deriv (deriv U) t| ≤ B := by
    rw [show deriv U = fun s ↦ ∑ i : Fin m, μ i * deriv (fun r ↦ g i (embed1D r)) s from
      funext hU'_eq,
        deriv_finset_sum_mul μ (fun i ↦ differentiable_deriv_of_contDiff_two (hgi i).1)]
    calc |∑ i : Fin m, μ i * deriv (deriv (fun r ↦ g i (embed1D r))) t|
        ≤ ∑ i : Fin m, |μ i * deriv (deriv (fun r ↦ g i (embed1D r))) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, μ i * B := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hμ0 i)]
          exact mul_le_mul_of_nonneg_left ((hgi i).2.2.2 t) (hμ0 i)
      _ = B := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hl2_lb := one_dim_deriv_sq_lower_bound hU_c2
    (by rw [hU'_eq]; exact Finset.sum_eq_zero fun i _ ↦ by rw [(hgi i).2.1, mul_zero])
    (by rw [hU'_eq]; exact Finset.sum_eq_zero fun i _ ↦ by rw [(hgi i).2.2.1, mul_zero]) hU''_bound
  have hu_cd : ContDiff ℝ (1 : ℕ∞) u := hu_smooth.of_le (by simp)
  have hsub_w1p : w1pOfMemBarron (isBounded_unitCubeOpens 1) (by norm_num) hu -
      w1pOfContDiff1 (isBounded_unitCubeOpens 1) hcd =
      w1pOfContDiff1 (isBounded_unitCubeOpens 1) (hu_cd.sub hcd) := by
    rw [← w1pOfContDiff1_eq_w1pOfMemBarron (isBounded_unitCubeOpens 1) (by norm_num) hu_cd hu,
      w1pOfContDiff1_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hsub_w1p, norm_w1pOfContDiff1_sq_eq]
  have hval_nn : 0 ≤ ∫ x in (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))),
      (u x - (c + ∑ i : Fin m, μ i * g i x)) ^ 2 :=
    setIntegral_nonneg (unitCubeOpens 1).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hgrad_cont : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖∇ (fun y ↦ u y - (c + ∑ i : Fin m, μ i * g i y)) x‖ ^ 2 :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp
      ((hu_cd.sub hcd).continuous_fderiv one_ne_zero)).norm).pow 2
  have hgrad_eq : (∫ x in (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ‖∇ (fun y ↦ u y - (c + ∑ i : Fin m, μ i * g i y)) x‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, (1 - deriv U t) ^ 2 := by
    rw [integral_unitCube1_eq_intervalIntegral hgrad_cont]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ s - c - U s) (1 - deriv U t) t :=
      ((hasDerivAt_id t).sub_const c).sub (hU_c2.differentiable (by decide) t).hasDerivAt
    rw [norm_gradient_embed1D_sq (hu_cd.sub hcd) t,
      show (fun s : ℝ ↦ u (embed1D s) - (c + ∑ i : Fin m, μ i * g i (embed1D s))) =
        fun s : ℝ ↦ s - c - U s from funext fun s ↦ by simp only [u, embed1D, U]; ring, hd.deriv]
  linarith

/-- **Refutation of the Appendix A periodic cosine-series lemma**: on $\Omega = (0, 1)^1$, the
Barron function $u(x) = x_0 \in \mathcal{B}^3(\Omega)$ cannot be approximated at rate $B / \sqrt{m}$
in $H^1(\Omega)$ by constant-shifted convex combinations from `paperPeriodicCosSet 1 B`. -/
theorem not_paper_appendixA_cosine_lemma :
    ∃ hu : MemBarron (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))) 3
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0),
      ∀ (B : ℝ), 0 ≤ B → ∀ (c : ℝ),
        ∃ m : ℕ, 0 < m ∧
          ¬ ∃ (μ : Fin m → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin 1) → ℝ),
            (∀ i, 0 ≤ μ i) ∧ (∑ i : Fin m, μ i = 1) ∧
            (∀ i, g i ∈ paperPeriodicCosSet 1 B) ∧
            ∃ hcd : ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + ∑ i : Fin m, μ i * g i x),
              ‖w1pOfMemBarron (isBounded_unitCubeOpens 1) (by norm_num) hu -
                w1pOfContDiff1 (isBounded_unitCubeOpens 1) hcd‖ ≤ B / Real.sqrt m := by
  obtain ⟨hu, hsep⟩ := exists_barron_not_approximated_by_paperPeriodicCosSet
  refine ⟨hu, fun B hB c ↦ ?_⟩
  obtain ⟨δ, hδ, hlb⟩ := hsep B hB c
  let m : ℕ := Nat.floor ((B / δ) ^ 2) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : (B / δ) ^ 2 < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one ((B / δ) ^ 2)
  have hrate_lt : B / Real.sqrt m < δ := by
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
    have hlt_sqrt : B / δ < Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hB hδ.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hm_gt
    rw [div_lt_iff₀ hsqrt_pos]; exact ((div_lt_iff₀ hδ).mp hlt_sqrt).trans_eq (mul_comm _ _)
  refine ⟨m, hm_pos, ?_⟩
  intro h; rcases h with ⟨μ, g, hμ0, hμ1, hg, hcd, hle⟩
  exact not_lt_of_ge ((hlb m μ g hμ0 hμ1 hg hcd).trans hle) hrate_lt

/-- Specialization of `not_paper_appendixA_cosine_lemma` to the exact Barron-norm radius
$B = \|u\|_{\mathcal{B}^3(\Omega)}$. -/
theorem not_paper_appendixA_cosine_lemma_at_barronNorm :
    ∃ hu : MemBarron (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))) 3
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0),
      let B := barronNorm (unitCubeOpens 1 : Set (EuclideanSpace ℝ (Fin 1))) 3
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      ∀ c : ℝ, ∃ m : ℕ, 0 < m ∧
        ¬ ∃ (μ : Fin m → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin 1) → ℝ),
          (∀ i, 0 ≤ μ i) ∧ (∑ i : Fin m, μ i = 1) ∧
          (∀ i, g i ∈ paperPeriodicCosSet 1 B) ∧
          ∃ hcd : ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + ∑ i : Fin m, μ i * g i x),
            ‖w1pOfMemBarron (isBounded_unitCubeOpens 1) (by norm_num) hu -
              w1pOfContDiff1 (isBounded_unitCubeOpens 1) hcd‖ ≤ B / Real.sqrt m := by
  obtain ⟨hu, hneg⟩ := not_paper_appendixA_cosine_lemma
  exact ⟨hu, fun c ↦ hneg _ (barronNorm_nonneg _ _ _) c⟩

end PeriodicCosineRefutation

/-! ### Section 3: Refutation of the Sign-Index Formula in Appendix A -/
section SignIndexRefutation

/-- Uniform grid knot $z_i = -1 + i / m$ on $[-1, 1]$. -/
def paperReLUGridKnot (m i : ℕ) : ℝ := -1 + (i : ℝ) / (m : ℝ)
/-- Definitional expansion of `paperReLUGridKnot`. -/
theorem paperReLUGridKnot_def (m i : ℕ) :
    paperReLUGridKnot m i = -1 + (i : ℝ) / (m : ℝ) := by rfl
/-- Piecewise finite-difference coefficient $a_i$ on the uniform mesh $\{z_i\}_{i=0}^{2m}$ with
step size $h = 1 / m$. -/
def paperReLUCoeff (g : ℝ → ℝ) (m i : ℕ) : ℝ :=
  let h : ℝ := 1 / (m : ℝ); let z := paperReLUGridKnot m
  if i = m + 1 then (g (z (m + 1)) - g (z m)) / h
  else if i = m then (g (z (m - 1)) - g (z m)) / h
  else if m + 1 < i then (g (z i) - 2 * g (z (i - 1)) + g (z (i - 2))) / h
  else (g (z (i - 1)) - 2 * g (z i) + g (z (i + 1))) / h
/-- Definitional expansion of `paperReLUCoeff`. -/
theorem paperReLUCoeff_def (g : ℝ → ℝ) (m i : ℕ) :
    paperReLUCoeff g m i =
      let h : ℝ := 1 / (m : ℝ); let z := paperReLUGridKnot m
      if i = m + 1 then (g (z (m + 1)) - g (z m)) / h
      else if i = m then (g (z (m - 1)) - g (z m)) / h
      else if m + 1 < i then (g (z i) - 2 * g (z (i - 1)) + g (z (i - 2))) / h
      else (g (z (i - 1)) - 2 * g (z i) + g (z (i + 1))) / h := by rfl
/-- Literal sign assignment $\epsilon_i = +1$ for $i \le m$ and $\epsilon_i = -1$ for $i > m$. -/
def paperReLUWrongSign (m i : ℕ) : ℝ := if i ≤ m then 1 else -1
/-- Definitional expansion of `paperReLUWrongSign`. -/
theorem paperReLUWrongSign_def (m i : ℕ) :
    paperReLUWrongSign m i = if i ≤ m then 1 else -1 := by rfl
/-- Literal ReLU interpolant formula
$g_m(z) = g(0) + \sum_{i=1}^{2m} a_i\,\mathrm{ReLU}(\epsilon_i (z - z_i))$ using
`paperReLUCoeff` and `paperReLUWrongSign`. -/
def paperReLUInterpWrongSigns (g : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  g 0 + ∑ i ∈ Finset.Icc 1 (2 * m),
    paperReLUCoeff g m i * Real.relu (paperReLUWrongSign m i * (z - paperReLUGridKnot m i))
/-- Definitional expansion of `paperReLUInterpWrongSigns`. -/
theorem paperReLUInterpWrongSigns_def (g : ℝ → ℝ) (m : ℕ) (z : ℝ) :
    paperReLUInterpWrongSigns g m z =
      g 0 + ∑ i ∈ Finset.Icc 1 (2 * m),
        paperReLUCoeff g m i * Real.relu (paperReLUWrongSign m i * (z - paperReLUGridKnot m i)) :=
  by rfl

private lemma sum_Icc_one_six (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 6, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have h1 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [h1]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]; ring

/-- The quadratic test function $g(z) = z^2$ satisfies all regularity hypotheses of the 1D ReLU
interpolation lemma on $[-1, 1]$ with $B = 2$: $g \in C^2(\mathbb{R})$, $g'(0) = 0$, and
$|g^{(s)}(z)| \le 2$ for all $s \le 2$ and $z \in [-1, 1]$. -/
theorem sq_satisfies_oneDim_C2_hypotheses :
    let g : ℝ → ℝ := fun z ↦ z ^ 2
    ContDiff ℝ (2 : ℕ∞) g ∧ deriv g 0 = 0 ∧
      ∀ s ≤ 2, ∀ z ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv s g z| ≤ 2 := by
  intro g
  have hd1 : deriv g = fun z : ℝ ↦ 2 * z := funext fun z ↦ by simp [g]
  have hd2 : deriv (deriv g) = fun _ : ℝ ↦ (2 : ℝ) := by rw [hd1]; exact funext fun z ↦ by simp
  refine ⟨contDiff_id.pow 2, by simp [hd1], fun s hs z hz ↦ ?_⟩
  have habs : |z| ≤ 1 := abs_le.mpr hz
  interval_cases s
  · rw [iteratedDeriv_zero]; nlinarith [abs_nonneg z, show |z ^ 2| = |z| ^ 2 from abs_pow z 2]
  · rw [iteratedDeriv_one, hd1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; norm_num

/-- At $m = 1$, the literal sign-index formula applied to $g(z) = z^2$ evaluates to $1 \ne 0 =
g(0)$ at $z = 0$. -/
theorem paperReLUInterpWrongSigns_sq_one_zero :
    let g : ℝ → ℝ := fun z ↦ z ^ 2
    paperReLUInterpWrongSigns g 1 0 = 1 ∧ paperReLUInterpWrongSigns g 1 0 ≠ g 0 := by
  intro g
  have hval : paperReLUInterpWrongSigns g 1 0 = 1 := by
    rw [paperReLUInterpWrongSigns_def, show Finset.Icc 1 (2 * 1) = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [paperReLUCoeff_def, paperReLUWrongSign_def, paperReLUGridKnot_def, g,
      Real.relu_def]; norm_num
  exact ⟨hval, by rw [hval]; norm_num [g]⟩

/-- At $m = 3$, the literal sign-index formula applied to $g(z) = z^2$ (with $B = 2$) evaluates to
$17/9$ at $z = 0$, strictly violating the claimed $W^{1,\infty}$ error bound $2B / m = 4/3$. -/
theorem paperReLUInterpWrongSigns_sq_three_error_gt :
    let g : ℝ → ℝ := fun z ↦ z ^ 2
    paperReLUInterpWrongSigns g 3 0 = 17 / 9 ∧
      (2 * 2 : ℝ) / (3 : ℝ) < |g 0 - paperReLUInterpWrongSigns g 3 0| := by
  intro g
  have hval : paperReLUInterpWrongSigns g 3 0 = 17 / 9 := by
    rw [paperReLUInterpWrongSigns_def, show 2 * 3 = 6 from rfl, sum_Icc_one_six]
    simp only [paperReLUCoeff_def, paperReLUWrongSign_def, paperReLUGridKnot_def, g,
      Real.relu_def]; norm_num
  exact ⟨hval, by rw [hval]; norm_num [g]⟩

end SignIndexRefutation

/-! ### Section 4: Loss-Error Proof-Constant Counterexamples -/
section LossErrorConstantCounterexamples

/-- Counterexample to the algebraic constant-combination step in Lemma 3.3
(lines 373--377): since $\|\tilde{\boldsymbol{\psi}} - \nabla u^*_N\|_{L^2}^2$ appears in both
$\|\cdot\|_{H_{\mathrm{div}}}^2$ and $\|\cdot\|_{H^1}^2$, the RHS coefficient is
$2 c_1 = 2 \max\{1, 2\lambda_1, \lambda_2 C_\Omega\}$, while the LHS coefficient is
$2 + \lambda_2 C_\Omega$; this inequality fails at $\lambda_1 = 1/2$, $\lambda_2 = 1/2$,
$C_\Omega = 1$ ($5/2 > 2$). -/
theorem not_neumann_proof_const_step :
    ¬ ∀ (lam₁ lam₂ CΩ : ℝ), 0 < lam₁ → 0 < lam₂ → 1 ≤ CΩ →
      2 + lam₂ * CΩ ≤ 2 * max 1 (max (2 * lam₁) (lam₂ * CΩ)) := by
  intro h; have hbad := h (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) le_rfl; norm_num at hbad

/-- Sharp repair for the Neumann constant step: replacing `1` with `2` (`neumannLossConst`) makes
$2 + \lambda_2 C_\Omega \le 2 \max\{2, 2\lambda_1, \lambda_2 C_\Omega\}$ hold unconditionally. -/
theorem neumann_proof_const_step_repaired (lam₁ lam₂ CΩ : ℝ) :
    2 + lam₂ * CΩ ≤ 2 * max 2 (max (2 * lam₁) (lam₂ * CΩ)) := by
  have h1 : (2 : ℝ) ≤ max 2 (max (2 * lam₁) (lam₂ * CΩ)) := le_max_left _ _
  have h2 : lam₂ * CΩ ≤ max 2 (max (2 * lam₁) (lam₂ * CΩ)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- Counterexample to the algebraic constant-combination step in the Dirichlet loss-error proof:
whenever $\lambda_2 > 0$ and $C_\Omega \ge 1$, the stated constant
$C_4 = \max\{2, \lambda_2 C_\Omega\}$ is strictly smaller than $2 + \lambda_2 C_\Omega$. -/
theorem not_dirichlet_proof_const_step {lam₂ CΩ : ℝ} (hlam₂ : 0 < lam₂) (hCΩ : 1 ≤ CΩ) :
    max 2 (lam₂ * CΩ) < 2 + lam₂ * CΩ :=
  have hprod : 0 < lam₂ * CΩ := mul_pos hlam₂ (lt_of_lt_of_le zero_lt_one hCΩ)
  max_lt (by linarith) (by linarith)

end LossErrorConstantCounterexamples

/-! ### Section 5: Operator Norm vs. Row-Wise Euclidean Norm in `W^m_u` -/
section VectorNormDiscrepancy

private lemma abs_requ_second_diff_le (t δ : ℝ) :
    |requ (t + δ) - 2 * requ t + requ (t - δ)| ≤ 2 * δ ^ 2 := by
  rw [abs_le]
  rcases le_total 0 (t + δ) with h1 | h1 <;> (try rw [requ_of_nonneg h1]) <;>
      (try rw [requ_of_nonpos h1]) <;>
    rcases le_total 0 t with h2 | h2 <;> (try rw [requ_of_nonneg h2]) <;>
      (try rw [requ_of_nonpos h2]) <;>
    rcases le_total 0 (t - δ) with h3 | h3 <;> (try rw [requ_of_nonneg h3]) <;>
      (try rw [requ_of_nonpos h3]) <;>
    constructor <;> nlinarith [sq_nonneg δ, sq_nonneg (t + δ), sq_nonneg (t - δ)]

/-- At $d = 2$, for any width $m \ge 1$ and scale $B > 0$, `vecNetClass 2 m requ (fun _ ↦ B)`
strictly contains `vecNetClassOp 2 m requ (fun _ ↦ B)`: the row-wise bounded network
$\psi(x) = (8 B\,\mathrm{ReQU}(x_0),\, 8 B\,\mathrm{ReQU}(x_0))$ lies in `vecNetClass` (with both
coordinates in `scalarNetClass 2 m requ B`) yet violates the spectral-norm constraint
$\|\boldsymbol{W}_i\|_{\mathrm{op}} \le 1$ of `vecNetClassOp`. -/
theorem not_vecNetClass_subset_vecNetClassOp {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 < B) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ψ ∈ vecNetClass 2 m requ (fun _ ↦ B) ∧
        ψ ∉ vecNetClassOp 2 m requ (fun _ ↦ B) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let θ : ScalarTwoLayerWeights 2 m := (0, fun _ ↦ 8 * B, fun _ ↦ e₀, fun _ ↦ 0)
  have hθ : θ ∈ scalarWeightBox 2 m B :=
    mem_scalarWeightBox_iff.mpr ⟨by simp [θ]; linarith,
      fun _ ↦ by dsimp only [θ]; rw [abs_of_pos (by positivity)],
      fun _ ↦ by simp [θ, e₀], fun _ ↦ by simp [θ]⟩
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
      evalScalarTwoLayer requ θ x = 8 * B * requ (x 0) := fun x ↦ by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [evalScalarTwoLayer_def, θ, zero_add, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, add_zero]
    rw [show ⟪e₀, x⟫_ℝ = x 0 by simp [e₀, EuclideanSpace.inner_single_left]]
    rw [inv_mul_cancel_left₀ hm0]
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ 8 * B * requ (x 0))
  have hψ_mem : ψ ∈ vecNetClass 2 m requ (fun _ ↦ B) := by
    rw [mem_vecNetClass_iff]
    refine ⟨fun _ ↦ θ, mem_vecWeightBox_iff.mpr fun _ ↦ hθ, ?_⟩
    funext x; exact PiLp.ext fun j ↦ by simp [heval, ψ]
  refine ⟨ψ, hψ_mem, ?_⟩
  rw [vecNetClassOp_def]
  rintro ⟨Φ, hΦ_box, hΦ⟩
  obtain ⟨_, ha, hW, _⟩ := mem_vecOpWeightBox_iff.mp hΦ_box
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  have hv_norm : ‖v‖ = 1 / 2 := by
    simp [v, e₀, norm_smul]
  have hdiff_le : ∀ j : Fin 2,
      |ψ (x₀ + v) j - 2 * ψ x₀ j + ψ (x₀ - v) j| ≤
        16 * B * (m : ℝ)⁻¹ * ∑ i : Fin m, (Φ.2.2.1 i v j) ^ 2 := fun j ↦ by
    have hψ_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        ψ x j = evalVecOpTwoLayer requ Φ x j := fun x ↦ congrArg (fun f ↦ f x j) hΦ.symm
    rw [hψ_eq (x₀ + v), hψ_eq x₀, hψ_eq (x₀ - v)]
    simp only [evalVecOpTwoLayer_apply, map_add, map_sub, PiLp.add_apply, PiLp.sub_apply]
    have halg : (Φ.1 j + (m : ℝ)⁻¹ * ∑ i : Fin m,
          Φ.2.1 i j * requ (Φ.2.2.1 i x₀ j + Φ.2.2.1 i v j + Φ.2.2.2 i j)) -
        2 * (Φ.1 j + (m : ℝ)⁻¹ * ∑ i : Fin m,
          Φ.2.1 i j * requ (Φ.2.2.1 i x₀ j + Φ.2.2.2 i j)) +
        (Φ.1 j + (m : ℝ)⁻¹ * ∑ i : Fin m,
          Φ.2.1 i j * requ (Φ.2.2.1 i x₀ j - Φ.2.2.1 i v j + Φ.2.2.2 i j)) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, Φ.2.1 i j *
          (requ ((Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) + Φ.2.2.1 i v j) -
            2 * requ (Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) +
            requ ((Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) - Φ.2.2.1 i v j)) := by
      have hlin : ∀ S₁ S₂ S₃ : ℝ,
          (Φ.1 j + (m : ℝ)⁻¹ * S₁) - 2 * (Φ.1 j + (m : ℝ)⁻¹ * S₂) + (Φ.1 j + (m : ℝ)⁻¹ * S₃) =
            (m : ℝ)⁻¹ * (S₁ - 2 * S₂ + S₃) := fun _ _ _ ↦ by ring
      rw [hlin]
      refine congrArg ((m : ℝ)⁻¹ * ·) ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Φ.2.2.1 i x₀ j + Φ.2.2.1 i v j + Φ.2.2.2 i j =
          (Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) + Φ.2.2.1 i v j by ring,
        show Φ.2.2.1 i x₀ j - Φ.2.2.1 i v j + Φ.2.2.2 i j =
          (Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) - Φ.2.2.1 i v j by ring]
      ring
    rw [halg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    have hsum_le : |∑ i : Fin m, Φ.2.1 i j *
          (requ ((Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) + Φ.2.2.1 i v j) -
            2 * requ (Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) +
            requ ((Φ.2.2.1 i x₀ j + Φ.2.2.2 i j) - Φ.2.2.1 i v j))| ≤
        ∑ i : Fin m, 16 * B * (Φ.2.2.1 i v j) ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (ha i j) (abs_requ_second_diff_le _ _) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg m))
    refine hmul.trans_eq ?_
    rw [← Finset.mul_sum]; ring
  have hsum_bd : ∑ j : Fin 2, |ψ (x₀ + v) j - 2 * ψ x₀ j + ψ (x₀ - v) j| ≤ 4 * B := by
    have hstep := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hdiff_le j
    rw [← Finset.mul_sum, Finset.sum_comm] at hstep
    have hinner : ∑ i : Fin m, ∑ j : Fin 2, (Φ.2.2.1 i v j) ^ 2 ≤ (m : ℝ) * (1 / 4 : ℝ) := by
      calc ∑ i : Fin m, ∑ j : Fin 2, (Φ.2.2.1 i v j) ^ 2
          = ∑ i : Fin m, ‖Φ.2.2.1 i v‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 : ‖Φ.2.2.1 i v‖ ≤ 1 / 2 :=
              ((Φ.2.2.1 i).le_opNorm v).trans <| by
                rw [hv_norm]; exact (mul_le_mul_of_nonneg_right (hW i) (by norm_num)).trans_eq
                  (one_mul _)
            nlinarith [norm_nonneg (Φ.2.2.1 i v)]
        _ = (m : ℝ) * (1 / 4 : ℝ) := by simp
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 16 * B * (m : ℝ)⁻¹)
    exact hstep.trans (hmul.trans_eq (by field_simp; ring))
  have hlhs : ∑ j : Fin 2, |ψ (x₀ + v) j - 2 * ψ x₀ j + ψ (x₀ - v) j| = 8 * B := by
    have hval_j : ∀ j : Fin 2, |ψ (x₀ + v) j - 2 * ψ x₀ j + ψ (x₀ - v) j| = 4 * B := fun _ ↦ by
      have hx1 : (x₀ + v) 0 = 1 := by simp [x₀, v, e₀]; norm_num
      have hx0 : x₀ 0 = 1 / 2 := by simp [x₀]
      have hx2 : (x₀ - v) 0 = 0 := by simp [x₀, v, e₀]
      simp only [ψ, hx1, hx0, hx2, requ_def, Real.relu_def]
      norm_num
      rw [show 8 * B - 2 * (8 * B * (1 / 4)) = 4 * B by ring, abs_of_pos (by positivity)]
    simp [hval_j]
    ring
  linarith

/-- On $(0, 1)^2$, for $u(x) = (\cos(\pi x_0), \cos(\pi x_0)) \in \mathcal{B}^3((0, 1)^2;
\mathbb{R}^2)$ and any width $m \ge 1$, the row-wise bounded class `vecReQUClass` strictly
contains the matrix-operator-norm class `vecReQUClassOp` (`Error_MRM_SINUMv0.tex` lines 244, 557,
724). -/
theorem exists_mem_vecReQUClass_not_mem_vecReQUClassOp {m : ℕ} (hm : 0 < m) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := unitCubeOpens 2
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.cos (Real.pi * x 0))
    MemVecBarron3 Ω u ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ψ ∈ vecReQUClass Ω m u ∧ ψ ∉ vecReQUClassOp Ω m u := by
  intro Ω u
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (Real.pi * x 0)
  have hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀ :=
    Real.contDiff_cos.comp
      ((contDiff_const (c := Real.pi)).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hu₀_mem : MemBarron3 Ω u₀ :=
    ContDiff.memBarron_of_isBounded (isBounded_unitCubeOpens 2) (by norm_num) hu₀_cd
  have hu_mem : MemVecBarron3 Ω u := (memVecBarron_iff Ω 3 u).mpr fun _ ↦ hu₀_mem
  have hB_pos : 0 < barronNorm3 Ω u₀ := by
    have hx : (WithLp.toLp 2 ![1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
      dsimp only [Ω]; rw [coe_unitCubeOpens]; intro k; fin_cases k <;> simp <;> norm_num
    have hval : 0 < u₀ (WithLp.toLp 2 ![1 / 4, 1 / 4]) := by
      change 0 < Real.cos (Real.pi * (![1 / 4, 1 / 4] : Fin 2 → ℝ) 0)
      simp only [Matrix.cons_val_zero]
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
    exact (abs_pos.mpr hval.ne').trans_le (abs_apply_le_barronNorm (by norm_num) hu₀_mem hx)
  obtain ⟨ψ, hψ_in, hψ_not⟩ := not_vecNetClass_subset_vecNetClassOp hm hB_pos
  have hcoord : (fun j : Fin 2 ↦ barronNorm3 Ω (fun x ↦ u x j)) = fun _ ↦ barronNorm3 Ω u₀ := rfl
  refine ⟨hu_mem, ψ, ?_, ?_⟩
  · rw [vecReQUClass_def, hcoord]; exact hψ_in
  · rw [vecReQUClassOp_def, hcoord]; exact hψ_not

end VectorNormDiscrepancy

/-! ### Section 6: Bounded-Error Guard for the Pure-`√(E₃ + E₄)` Form of Theorem 3.4 -/
section DirichletPureSqrtGuard

/-- Counterexample showing that the simplified pure-$\sqrt{E_3 + E_4}$ form of Theorem 3.4
(`Error_MRM_SINUMv0.tex` lines 401--416) cannot hold with a constant independent of an upper bound
$M$ on $E_3 + E_4$ when $V$ is unrestricted: on $\Omega = (0, 1)^1$ with $u^*_D = 0$, $f = 0$,
$g_2 = 0$, and uniformly bounded $W = \{0\}$, singleton classes $V = \{c\}$ yield
$\|\hat{\phi} - u^*_D\|_{H^1}^2 = c^2$ against $\sqrt{E_3 + E_4} = O(c)$. -/
theorem not_dirichlet_empirical_pure_sqrt_unbounded (C : ℝ) :
    let Ω := unitCubeOpens 1
    let hΩ := isBoundedLipschitzDomain_unitCubeOpens Nat.zero_lt_one
    let hΩb := isBounded_unitCubeOpens 1
    ∃ (hu : IsDirichletClassicalSol Ω 0 0 0)
      (V : Set (W1p volume Ω 2)) (W : Set (SobolevH1Vec Ω))
      (Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ)
      (φHat : W1p volume Ω 2) (ψHat : SobolevH1Vec Ω) (E₃ : ℝ),
      V.Nonempty ∧ W.Nonempty ∧ φHat ∈ V ∧ ψHat ∈ W ∧
      (∀ φ ∈ V, ∀ ψ ∈ W, Lemp φHat ψHat ≤ Lemp φ ψ) ∧
      ‖HDiv.normalFrontierTraceL Nat.zero_lt_one hΩ ψHat‖ ≤ 0 ∧
      (∀ φ ∈ V, ∀ ψ ∈ W,
        |expectedLossDirichlet Nat.zero_lt_one hΩ (0 : Lp ℝ 2 _) (0 : Lp ℝ 2 _) 1 1 φ ψ -
          Lemp φ ψ| ≤ E₃ / 2) ∧
      C * Real.sqrt (E₃ +
        (sInf ((fun ψ : SobolevH1Vec Ω ↦
            ‖HDiv.ofSobolevH1VecL (ψ - hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2) '' W) +
          sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - hu.c2.toW1p hΩb‖ ^ 2) '' V))) <
        ‖φHat - hu.c2.toW1p hΩb‖ ^ 2 := by
  intro Ω hΩ hΩb
  have hu : IsDirichletClassicalSol Ω 0 0 0 :=
    IsDirichletClassicalSol.of_pde Nat.zero_lt_one hΩ (.of_contDiff Ω contDiff_const)
      (fun x _ ↦ by
        change -Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0
        rw [← pointwiseDiv_gradient_eq_laplacian contDiff_const, gradient_fun_const',
          show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 from rfl,
          pointwiseDiv_zero, neg_zero])
      (fun _ _ ↦ rfl)
  let K : ℝ := Real.sqrt (2 * traceConst Nat.zero_lt_one hΩ + 3)
  let c : ℝ := max 1 (C * K + 1)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hCK_lt : C * K < c := (lt_add_one (C * K)).trans_le (le_max_right _ _)
  let φ_c : W1p volume Ω 2 :=
    w1pOfContDiff1 hΩb (contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c))
  have hφ_norm : ‖φ_c‖ ^ 2 = c ^ 2 := by
    rw [norm_w1pOfContDiff1_sq_eq]
    simp [Measure.real_def]
  have hv0 : (W1p.value (0 : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
    rw [W1p.value_zero]; exact Lp.coeFn_zero ℝ 2 _
  have hu_zero : hu.c2.toW1p hΩb = 0 := (hu.c2.eq_toW1p_of_value_ae hΩb hv0).symm
  have hug_zero : hu.c2.gradToSobolevH1Vec hΩb = 0 :=
    (hu.c2.eq_gradToSobolevH1Vec_of_value_ae hΩb fun _ ↦ by
      simpa only [PiLp.zero_apply,
        show (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
        gradient_fun_const'] using hv0).symm
  let Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ := fun _ _ ↦
    empiricalLossDirichlet 0 0 1 1 (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) (fun _ ↦ c) (fun _ ↦ 0)
  have hLemp_eq : Lemp φ_c 0 = c ^ 2 := by
    simp [Lemp, empiricalLossDirichlet_def, dirichletIntLossDensity_def,
      dirichletBdryLossDensity_def, pointwiseDiv_def]
  have hval : ‖W1p.value φ_c‖ ^ 2 = c ^ 2 := by
    have : IsProbabilityMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
      rw [← unitCubeInteriorProbMeasure_def]; infer_instance
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (W1p.value φ_c x) ^ 2 =
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 1))), c ^ 2 :=
      integral_congr_ae ((w1pOfContDiff1_value_ae hΩb
        (contDiff_const : ContDiff ℝ (1 : ℕ∞)
          (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c))).mono fun _ hx ↦ congrArg (· ^ 2) hx)
    rw [hcongr]
    simp [integral_const, probReal_univ]
  have hgrad0 : gradResidual φ_c 0 = 0 := by
    have hgrad_norm0 : ‖W1p.gradient φ_c‖ = 0 :=
      sq_eq_zero_iff.mp (by linarith [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq φ_c])
    rw [gradResidual_def, map_zero, sub_zero, norm_w1pGradPiLp_eq, hgrad_norm0]
  have heq0 : dirichletEqResidual (0 : Lp ℝ 2 _) (0 : SobolevH1Vec Ω) = 0 := by
    simp [dirichletEqResidual_def]
  have hbd0 : expectedLossDirichlet Nat.zero_lt_one hΩ (0 : Lp ℝ 2 _) (0 : Lp ℝ 2 _) 1 1 φ_c 0 ≤
      traceConst Nat.zero_lt_one hΩ * c ^ 2 := by
    rw [expectedLossDirichlet_def, hgrad0, heq0, dirichletBdryResidual_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add, sub_zero, one_mul]
    exact (norm_frontierTraceEuclidL_sq_le Nat.zero_lt_one hΩ φ_c).trans_eq (by rw [hφ_norm])
  let E₃ : ℝ := 2 * (traceConst Nat.zero_lt_one hΩ + 1) * c ^ 2
  refine ⟨hu, {φ_c}, {0}, Lemp, φ_c, 0, E₃, Set.singleton_nonempty φ_c, Set.singleton_nonempty 0,
    Set.mem_singleton _, Set.mem_singleton _, fun _ _ _ _ ↦ le_rfl, by simp, ?_, ?_⟩
  · rintro _ rfl _ rfl
    rw [hLemp_eq, abs_le]
    have hexp_nn : 0 ≤ expectedLossDirichlet Nat.zero_lt_one hΩ (0 : Lp ℝ 2 _) (0 : Lp ℝ 2 _)
        1 1 φ_c 0 := by
      rw [expectedLossDirichlet_def]
      exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg zero_le_one (sq_nonneg _)))
        (mul_nonneg zero_le_one (sq_nonneg _))
    have hE₃_half : E₃ / 2 = (traceConst Nat.zero_lt_one hΩ + 1) * c ^ 2 := by
      dsimp only [E₃]; ring
    rw [hE₃_half]
    constructor <;> nlinarith [pos_traceConst Nat.zero_lt_one hΩ, sq_nonneg c]
  · rw [hu_zero, hug_zero]
    simp only [Set.image_singleton, csInf_singleton, sub_zero, map_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, hφ_norm]
    have hEsum : E₃ + c ^ 2 = (2 * traceConst Nat.zero_lt_one hΩ + 3) * c ^ 2 := by
      dsimp only [E₃]; ring
    rw [hEsum, Real.sqrt_mul (by linarith [pos_traceConst Nat.zero_lt_one hΩ]),
      Real.sqrt_sq hc_pos.le]
    change C * (K * c) < c ^ 2
    rw [← mul_assoc]
    nlinarith [mul_lt_mul_of_pos_right hCK_lt hc_pos]

end DirichletPureSqrtGuard
end Papers.arxiv_2206_07474
