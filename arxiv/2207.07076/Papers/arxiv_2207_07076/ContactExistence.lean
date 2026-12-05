/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunru Bai, Nicusor Costea, Shengda Zeng,
   "Existence results for variational-hemivariational inequality systems with nonlinear
   couplings", arXiv:2207.07076, https://arxiv.org/abs/2207.07076, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07076.ContactMechanics
public import Papers.arxiv_2207_07076.Existence

import PaperLib.Analysis.Variational.AubinClarke
import PaperLib.Probability.GenericChaining.UniformConvexity
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Weak Solvability of the Contact Mechanics System via Bipotentials

In Lean with standard axioms, this module formalizes the weak existence theorem
(`Theorem \ref{ExistenceWeakSol}`) in Section 3 ("Applications to Contact Mechanics") of
Yunru Bai, Nicușor Costea, and Shengda Zeng, *Existence results for
variational-quasi-hemivariational inequality systems with nonlinear couplings*
(`arXiv:2207.07076v2`, `ERVHIS.tex`, lines 1182–1251):

1. **Aubin–Clarke boundary friction functional and estimate**: defines
   `contactFrictionEnergy` ($J(y) = \int_{\Gamma_3^a} j(x, y(x))\,d\Gamma$) on `L2GammaVec Ω Γ₃a`,
   establishes global Lipschitz continuity, and proves
   `J⁰(γ₁ u; γ₁ (v - u)) ≤ ∫ x in Γ₃a, j⁰_{,2}(x, u_τ(x); v_τ(x) - u_τ(x))`
   (`aubin_clarke_contact_estimate`).
2. **Verification of `(H_0')`, `(C)`, and nonemptiness of `\Theta(w)`**: instantiates
   `condH0'_contact` (using `Z₂ := ℝ`, `γ₂ := 0`, `L ≡ 0` so `γ₂` is compact) and
   `condC_contact`, and proves `nonempty_contactAdmissibleStressSet` via Korn's first clamped
   inequality (`korn_first_clamped_inequality`) and geometric Hahn–Banach separation
   (`geometric_hahn_banach_point_closed`).
3. **Weak solvability and non-compact identity counterexample**:
   proves `exists_weakContactSolution` by applying `exists_coupledVHVI` twice (on
   `\mathcal{K}_0 × Y` and `\mathcal{K}_0 × \Theta(u_1)`) and recombining via bipotential
   separability, and proves `not_isCompactOperator_id_l2OmegaSymm` showing that the identity
   operator on `L²(Ω; \mathcal{S}^m)` is non-compact on any nonempty open `Ω ⊆ ℝ^m`.

## Main declarations
* `Papers.arxiv_2207_07076.contactFrictionEnergy`,
  `Papers.arxiv_2207_07076.contactFrictionEnergy_def`,
  `Papers.arxiv_2207_07076.lipschitzWith_contactFrictionEnergy`,
  `Papers.arxiv_2207_07076.aubin_clarke_contact_estimate`,
  `Papers.arxiv_2207_07076.contactExternalLoad`,
  `Papers.arxiv_2207_07076.contactExternalLoad_def`,
  `Papers.arxiv_2207_07076.contactExternalLoad_apply`,
  `Papers.arxiv_2207_07076.condH0'_contact`,
  `Papers.arxiv_2207_07076.condC_contact`,
  `Papers.arxiv_2207_07076.nonempty_contactAdmissibleStressSet`,
  `Papers.arxiv_2207_07076.exists_weakContactSolution`,
  `Papers.arxiv_2207_07076.not_isCompactOperator_id_l2OmegaSymm`.

## Source correspondence
`ERVHIS.tex` (`arXiv:2207.07076v2`, Section 3, lines 1182–1251):
* Aubin–Clarke inequality `\label{Aub-Cla_Est}` (1201–1208): `contactFrictionEnergy`,
  `lipschitzWith_contactFrictionEnergy`, `aubin_clarke_contact_estimate`.
* Verification of `(H_0')` and `(C)` (1209–1214): `contactExternalLoad`, `condH0'_contact`,
  `condC_contact`.
* Nonemptiness of `\Theta(w)` (1145 & 1224): `nonempty_contactAdmissibleStressSet`.
* Weak existence theorem `\label{ExistenceWeakSol}` and intermediate systems
  `\label{IntermSol1}`–`\label{IntermSol3}` (1182–1251): `exists_weakContactSolution`.

## Formalization Notes
1. **Non-compact `γ₂` in proof of Theorem 3.1 (`\label{ExistenceWeakSol}`, `ERVHIS.tex`
   line 1187, `arXiv:2207.07076v2`)**:
   The printed proof sets $Z_2 := L^2(\Omega; \mathcal{S}^m)$, $\gamma_2 : Y \to Z_2$ to be the
   embedding (identity) operator, and $L \equiv 0$, and then invokes Theorem 2.1, which requires
   $\gamma_2$ to be a compact linear operator under
   `(H_0)(iii)`. On any nonempty open domain $\Omega \subseteq \mathbb{R}^m$,
   $L^2(\Omega; \mathcal{S}^m)$ is infinite-dimensional, so
   $\mathrm{id}_{L^2(\Omega; \mathcal{S}^m)}$ is not compact
   (`Papers.arxiv_2207_07076.not_isCompactOperator_id_l2OmegaSymm`). Taking $Z_2 := \mathbb{R}$
   and $\gamma_2 := 0$ preserves $L(\gamma_2(\sigma)) = 0$ identically while satisfying
   `(H_0')(iii)` in `Papers.arxiv_2207_07076.exists_weakContactSolution`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal
open TauCeti TauCeti.PDE VariationalAnalysis ConvexAnalysis

namespace Papers.arxiv_2207_07076

section WeakExistence

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- Surface friction energy functional `J(y) := ∫ x in Γ₃a, j(x, y(x)) dΓ` on `L2GammaVec Ω Γ₃a`. -/
def contactFrictionEnergy (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (Γ₃a : Set (EuclideanSpace ℝ (Fin m)))
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : L2GammaVec Ω Γ₃a) : ℝ :=
  clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j y

/-- Definitional unfolding of `contactFrictionEnergy`. -/
theorem contactFrictionEnergy_def (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (Γ₃a : Set (EuclideanSpace ℝ (Fin m)))
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : L2GammaVec Ω Γ₃a) :
    contactFrictionEnergy Ω Γ₃a j y =
      clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j y := by rfl

/-- Global Lipschitz bound on `contactFrictionEnergy` under `CondH3`. -/
theorem lipschitzWith_contactFrictionEnergy {Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j) :
    ∃ K : ℝ≥0, LipschitzWith K
      (clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rcases condH3_iff.mp h3 hpos with ⟨hj_meas, hj_zero, p, hp⟩
    refine ⟨‖p‖₊, lipschitzWith_clarkeIntegralFunctional hj_meas hj_zero ?_⟩
    exact hp.mono fun x hx t₁ t₂ ↦ (hx t₁ t₂).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    refine ⟨0, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    have hInt0 : ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ∫ x, f x ∂μΓ = 0 := fun f ↦ by
      rw [hμ0]; exact integral_zero_measure f
    have h0 (y : L2GammaVec Ω Γ₃a) : clarkeIntegralFunctional μΓ j y = 0 :=
      (clarkeIntegralFunctional_def μΓ j y).trans (hInt0 _)
    rw [h0 y₁, h0 y₂, dist_self, NNReal.coe_zero, zero_mul]

/-- **Aubin–Clarke boundary inequality** (`\label{Aub-Cla_Est}`, lines 1201–1208):
`J⁰(γ₁ u; γ₁ (v - u)) ≤ ∫ x in Γ₃a, j⁰_{,2}(x, u_τ(x); v_τ(x) - u_τ(x)) dΓ`. -/
theorem aubin_clarke_contact_estimate (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j) (u v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    clarkeDirDeriv
        (clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u)) ≤
      ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rcases condH3_iff.mp h3 hpos with ⟨hj_meas, hj_zero, _, hp⟩
    exact clarkeDirDeriv_clarkeIntegralFunctional_le_of_le_mul hj_meas hj_zero hp _ _
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    have hInt0 : ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ∫ x, f x ∂μΓ = 0 := fun f ↦ by
      rw [hμ0]; exact integral_zero_measure f
    have hJ0 : clarkeIntegralFunctional μΓ j = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ (clarkeIntegralFunctional_def μΓ j y).trans (hInt0 _)
    have hlip0 : ∃ U ∈ 𝓝 (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u),
        LipschitzOnWith 0 (fun _ : L2GammaVec Ω Γ₃a ↦ (0 : ℝ)) U :=
      ⟨Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩
    have hzero0 : clarkeDirDeriv (fun _ : L2GammaVec Ω Γ₃a ↦ (0 : ℝ))
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u)) = 0 := by
      have habs := abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith hlip0
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u))
      simp only [NNReal.coe_zero, zero_mul, abs_nonpos_iff] at habs
      exact habs
    have hdir0 : clarkeDirDeriv (clarkeIntegralFunctional μΓ j)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u)) = 0 :=
      (congrArg (fun F ↦ clarkeDirDeriv F (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u))) hJ0).trans hzero0
    exact hdir0.le.trans (hInt0 _).ge

/-- Continuous linear external load functional `v ↦ ⟪f₀, v⟫_H + ⟪f₂, v⟫_{L²(Γ₂)}` on `X`. -/
def contactExternalLoad (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂) :
    StrongDual ℝ (MixedDirichletH1Vec hm_pos hΩ Γ₁) :=
  ((innerSL ℝ f₀).comp
      ((LinearIsometryEquiv.toContinuousLinearEquiv (piLp2EquivLpEuclid m
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))).toContinuousLinearMap.comp
        (sobolevH1VecValueL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL))) +
    ((innerSL ℝ f₂).comp (contactTraceL hm_pos hΩ Γ₁ Γ₂))

/-- Definitional unfolding of `contactExternalLoad`. -/
theorem contactExternalLoad_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂) :
    contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂ =
      ((innerSL ℝ f₀).comp
          ((LinearIsometryEquiv.toContinuousLinearEquiv (piLp2EquivLpEuclid m
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))).toContinuousLinearMap.comp
            (sobolevH1VecValueL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL))) +
        ((innerSL ℝ f₂).comp (contactTraceL hm_pos hΩ Γ₁ Γ₂)) := by rfl

/-- Evaluation formula for `contactExternalLoad`. -/
@[simp, grind =] theorem contactExternalLoad_apply (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂ v =
      ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
        ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ := by
  rw [contactExternalLoad_def]
  rfl

private lemma strongDual_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : StrongDual ℝ E) {S : ℝ} (u : E) (hu : ‖u‖ ≤ S) :
    -‖F‖ * S ≤ F (0 - u) := by
  rw [zero_sub, map_neg]
  have h1 : F u ≤ ‖F‖ * ‖u‖ := (le_abs_self _).trans (F.le_opNorm u)
  have h2 : ‖F‖ * ‖u‖ ≤ ‖F‖ * S := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  linarith

private lemma strongDual_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) :
    (0 : StrongDual ℝ E) x = 0 := rfl

private lemma l2_mul_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (L2.integrable_inner (𝕜 := ℝ) f g).congr (Eventually.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)

private lemma l2_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    ∫ x, f x * g x ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hin : ∫ x, f x * g x ∂μ = ⟪f, g⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
  rw [hin]
  exact real_inner_le_norm f g

private lemma lp_coeFn_smul {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (t : ℝ) (f : Lp E 2 μ) :
    ∀ᵐ x ∂μ, (t • f) x = t • f x :=
  Lp.coeFn_smul t f

private lemma lp_coeFn_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f g : Lp E 2 μ) :
    ∀ᵐ x ∂μ, (f + g) x = f x + g x :=
  Lp.coeFn_add f g

private lemma indicator_zero_proper_convex_lsc {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {K : Set E} (hK_ne : K.Nonempty) :
    IsProperExtended (Set.indicator K (0 : E → EReal)) ∧
      Convex ℝ {p : E × ℝ | Set.indicator K (0 : E → EReal) p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (Set.indicator K (0 : E → EReal)) ∧
      (effectiveDom (Set.indicator K (0 : E → EReal)) ∩ K).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hzero : Set.indicator K (0 : E → EReal) = 0 := by ext x; simp
  rw [hzero]
  refine ⟨⟨⟨x₀, by simp⟩, fun _ ↦ by simp⟩, ?_, lowerSemicontinuous_const, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      at hp₁ hp₂ ⊢
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    nlinarith
  · have hdom : effectiveDom (0 : E → EReal) = Set.univ := by
      ext x; simp [mem_effectiveDom_iff]
    rw [hdom, Set.univ_inter]
    exact ⟨x₀, hx₀⟩

/-- Verification of `(H_0')` for the contact problem with `Z₂ := ℝ`, `γ₂ := 0`, `L ≡ 0`, and
`H ≡ 1` (lines 1201–1209). -/
theorem condH0'_contact (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j) :
    CondH0' (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
      (Set.indicator (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) 0)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a)
      (0 : L2OmegaSymm Ω →L[ℝ] ℝ)
      (clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j)
      (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : L2OmegaSymm Ω ↦ (1 : ℝ)) := by
  obtain ⟨h1, h2, h3', h4⟩ := indicator_zero_proper_convex_lsc
    ⟨0, zero_mem_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b⟩
  obtain ⟨K, hK⟩ := lipschitzWith_contactFrictionEnergy (Ω := Ω) h3
  rw [condH0'_iff]
  refine ⟨h1, h2, h3', h4, ⟨(K : ℝ) + 1, by positivity, fun x ↦ ⟨Set.univ, Filter.univ_mem,
      fun z _ w _ ↦ ?_⟩⟩,
    ⟨1, zero_lt_one, fun y ↦ ⟨Set.univ, Filter.univ_mem, fun z _ w _ ↦ by simp⟩⟩,
    isCompactOperator_tangentialTraceL hm_pos hΩ Γ₁ Γ₃a, isCompactOperator_zero,
    2, zero_lt_two, fun _ ↦ ⟨zero_lt_one, one_lt_two⟩, continuous_const⟩
  have h1' := hK.dist_le_mul z w
  rw [Real.dist_eq, dist_eq_norm] at h1'
  exact h1'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma contactCouplingB_split (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m)))
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) (μ : L2OmegaSymm Ω) :
    contactCouplingB hm_pos hΩ Γ₁ χ v μ =
      (∫ x, χ (symmStrainToL2SymmL (v : SobolevH1Vec Ω) x)
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) +
      (∫ x, realFenchelConjugateInner χ (μ x)
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let μvol := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  rw [contactCouplingB_def]
  rcases condH2_iff.mp h2 with ⟨_, _, ⟨α, β, hα, hβ, hsand⟩⟩
  have hi1 : Integrable (fun x ↦ χ (symmStrainToL2SymmL (v : SobolevH1Vec Ω) x)) μvol := by
    refine Integrable.mono'
      ((Lp.memLp (symmStrainToL2SymmL (v : SobolevH1Vec Ω))).norm.integrable_sq.const_mul β)
      (h2.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg ((mul_nonneg hα.1.le (sq_nonneg _)).trans (hsand _).1)]
    exact (hsand _).2
  have hi2 : Integrable (fun x ↦ realFenchelConjugateInner χ (μ x)) μvol := by
    refine Integrable.mono' ((Lp.memLp μ).norm.integrable_sq.const_mul (1 / (4 * α)))
      ((continuous_realFenchelConjugateInner hα.1 hβ.1 hsand).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg ((mul_nonneg (sub_pos.mpr hβ.2).le (sq_nonneg _)).trans
      (one_sub_mul_norm_sq_le_realFenchelConjugateInner hα.1 hsand (μ x)))]
    exact realFenchelConjugateInner_le_one_div_four_mul hα.1 (fun z ↦ (hsand z).1) (μ x)
  exact (integral_congr_ae (Eventually.of_forall fun x ↦
    contactBipotential_apply χ _ _)).trans (integral_add hi1 hi2)

private lemma contactCouplingB_sep (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m)))
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    (v₁ v₂ : MixedDirichletH1Vec hm_pos hΩ Γ₁) (μ₁ μ₂ : L2OmegaSymm Ω) :
    contactCouplingB hm_pos hΩ Γ₁ χ v₁ μ₁ - contactCouplingB hm_pos hΩ Γ₁ χ v₂ μ₁ =
      contactCouplingB hm_pos hΩ Γ₁ χ v₁ μ₂ - contactCouplingB hm_pos hΩ Γ₁ χ v₂ μ₂ := by
  rw [contactCouplingB_split hm_pos hΩ Γ₁ h2 v₁ μ₁,
    contactCouplingB_split hm_pos hΩ Γ₁ h2 v₂ μ₁,
    contactCouplingB_split hm_pos hΩ Γ₁ h2 v₁ μ₂,
    contactCouplingB_split hm_pos hΩ Γ₁ h2 v₂ μ₂]
  ring

private lemma condC_of_quadratic_coercive {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K₀ : Set X} (h0K : (0 : X) ∈ K₀) {Λ : Set Y} {τ₀ : Y} (hτ₀ : τ₀ ∈ Λ)
    (B : X → Y → ℝ) (F₀ : StrongDual ℝ X)
    {C : ℝ} (hC : 0 < C)
    (hcoerc : ∀ u : X, ∀ σ : Y, C * (‖u‖ ^ 2 + ‖σ‖ ^ 2) ≤ B u σ)
    (hB_id : ∀ u : X, ∀ σ : Y, 2 * B u σ - B 0 σ - B u τ₀ = B u σ - B 0 τ₀) :
    CondC K₀ Λ B (Set.indicator K₀ 0) (fun _ ↦ F₀) (fun _ ↦ 0) := by
  rw [condC_iff]
  refine ⟨0, ⟨mem_effectiveDom_iff.mpr (by simp [h0K]), h0K⟩, τ₀, hτ₀, fun M ↦ ?_⟩
  let R : ℝ := max 1 ((max M 0 + |B 0 τ₀| + ‖F₀‖ + 1) / C)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R, hR_pos, fun u _ σ _ hS ↦ ?_⟩
  let S : ℝ := √(‖u‖ ^ 2 + ‖σ‖ ^ 2)
  have hS_pos : 0 < S := lt_of_lt_of_le hR_pos hS
  have hS_ge_one : 1 ≤ S := (le_max_left _ _).trans hS
  have hS_sq : S ^ 2 = ‖u‖ ^ 2 + ‖σ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hu_le_S : ‖u‖ ≤ S := by
    have h1 : ‖u‖ ^ 2 ≤ S ^ 2 := by rw [hS_sq]; linarith [sq_nonneg ‖σ‖]
    nlinarith [norm_nonneg u]
  have hF_bound : -‖F₀‖ * S ≤ F₀ (0 - u) := strongDual_sub_bound F₀ u hu_le_S
  have hB0_bound : -|B 0 τ₀| ≤ -B 0 τ₀ := by linarith [le_abs_self (B 0 τ₀)]
  have hB_low : C * S ^ 2 ≤ B u σ := by rw [hS_sq]; exact hcoerc u σ
  have hG0 : (0 : StrongDual ℝ Y) (τ₀ - σ) = 0 := strongDual_zero_apply _
  have hB_eq := hB_id u σ
  have hnum : M * S ≤ 2 * B u σ - B 0 σ - B u τ₀ + F₀ (0 - u) +
      (0 : StrongDual ℝ Y) (τ₀ - σ) := by
    rw [hG0, add_zero, hB_eq]
    have hR_le : (max M 0 + |B 0 τ₀| + ‖F₀‖ + 1) / C ≤ S := (le_max_right _ _).trans hS
    have hCS : max M 0 + |B 0 τ₀| + ‖F₀‖ + 1 ≤ C * S := by
      linarith [(div_le_iff₀ hC).mp hR_le]
    have hCS2 : (max M 0 + |B 0 τ₀| + ‖F₀‖ + 1) * S ≤ C * S ^ 2 := by
      calc (max M 0 + |B 0 τ₀| + ‖F₀‖ + 1) * S ≤ (C * S) * S :=
            mul_le_mul_of_nonneg_right hCS hS_pos.le
        _ = C * S ^ 2 := by ring
    have h1 : M * S ≤ max M 0 * S := mul_le_mul_of_nonneg_right (le_max_left M 0) hS_pos.le
    have h2' : |B 0 τ₀| ≤ |B 0 τ₀| * S := by nlinarith [abs_nonneg (B 0 τ₀)]
    nlinarith
  exact (le_div_iff₀ hS_pos).mpr hnum

/-- Verification of coercivity `(C)` for the contact system on any `Λ ⊆ L2OmegaSymm Ω`
containing `τ₀` (lines 1209–1214). -/
theorem condC_contact (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {Λ : Set (L2OmegaSymm Ω)} {τ₀ : L2OmegaSymm Ω} (hτ₀ : τ₀ ∈ Λ) :
    CondC (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) Λ
      (contactCouplingB hm_pos hΩ Γ₁ χ)
      (Set.indicator (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) 0)
      (fun _ ↦ contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂) (fun _ ↦ 0) := by
  obtain ⟨C, hC, hcoerc⟩ := exists_pos_mul_norm_sq_le_contactCouplingB hm_pos hconn hpart h2
  refine condC_of_quadratic_coercive (zero_mem_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    hτ₀ (contactCouplingB hm_pos hΩ Γ₁ χ) (contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂)
    hC hcoerc fun u σ ↦ ?_
  have hsep := contactCouplingB_sep hm_pos hΩ Γ₁ h2 u 0 σ τ₀
  linarith

private def contactDualFunctional (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (w v : MixedDirichletH1Vec hm_pos hΩ Γ₁) : ℝ :=
  ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
    ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ -
    ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))

private lemma contactDualFunctional_zero (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w 0 = 0 := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  dsimp only [contactDualFunctional]
  let a1 : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (sobolevH1VecValueL ((0 : MixedDirichletH1Vec hm_pos hΩ Γ₁) : SobolevH1Vec Ω))⟫_ℝ
  let a2 : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ 0⟫_ℝ
  let a3 : ℝ := ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a 0 x) ∂μΓ
  have h1 : a1 = 0 := by
    dsimp only [a1]
    rw [Submodule.coe_zero, ContinuousLinearMap.map_zero sobolevH1VecValueL,
      LinearIsometryEquiv.map_zero, inner_zero_right]
  have h2 : a2 = 0 := by
    dsimp only [a2]
    exact (congrArg (inner ℝ f₂)
      (ContinuousLinearMap.map_zero (contactTraceL hm_pos hΩ Γ₁ Γ₂))).trans
      (inner_zero_right f₂)
  have h3_eq : a3 = 0 := by
    dsimp only [a3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 μΓ] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    have htr0 : tangentialTraceL hm_pos hΩ Γ₁ Γ₃a 0 x = 0 :=
      (congrArg (fun f : L2GammaVec Ω Γ₃a ↦ f x)
        (ContinuousLinearMap.map_zero (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a))).trans hx
    rw [htr0, clarkeDirDeriv_zero_right]
  change a1 + a2 - a3 = 0
  linarith only [h1, h2, h3_eq]

private lemma clarkeIntegral_tangential_smul
    {Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (w : L2GammaVec Ω Γ₃a) {t : ℝ} (ht_pos : 0 < t) (v : L2GammaVec Ω Γ₃a) :
    ∫ x, clarkeDirDeriv (j x) (w x) ((t • v) x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a) =
      t * ∫ x, clarkeDirDeriv (j x) (w x) (v x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  change ∫ x, _ ∂μΓ = t * ∫ x, _ ∂μΓ
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rw [← integral_const_mul]
    refine integral_congr_ae ?_
    rcases condH3_iff.mp h3 hpos with ⟨_, _, p, hp⟩
    filter_upwards [hp, lp_coeFn_smul t v] with x hpx hsm
    have hlip : LocallyLipschitz (j x) :=
      LipschitzWith.locallyLipschitz
        (LipschitzWith.of_dist_le_mul (f := j x) (K := ⟨max (p x) 0, le_max_right _ _⟩)
          fun t₁ t₂ ↦ (hpx t₁ t₂).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    rw [hsm, clarkeDirDeriv_smul_pos_of_locallyLipschitz hlip _ _ ht_pos]
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    rw [hμ0, integral_zero_measure, integral_zero_measure, mul_zero]

private lemma clarkeIntegral_tangential_add
    {Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (w v₁ v₂ : L2GammaVec Ω Γ₃a) :
    ∫ x, clarkeDirDeriv (j x) (w x) ((v₁ + v₂) x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a) ≤
      (∫ x, clarkeDirDeriv (j x) (w x) (v₁ x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)) +
      (∫ x, clarkeDirDeriv (j x) (w x) (v₂ x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  change ∫ x, _ ∂μΓ ≤ (∫ x, _ ∂μΓ) + ∫ x, _ ∂μΓ
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rcases condH3_iff.mp h3 hpos with ⟨hj_meas, _, p, hp⟩
    have hlip_abs := ae_abs_sub_le_abs_mul_of_le_mul hp
    have hi1 : Integrable (fun x ↦ clarkeDirDeriv (j x) (w x) (v₁ x)) μΓ :=
      integrable_clarkeDirDeriv_comp_lp hj_meas hlip_abs w v₁
    have hi2 : Integrable (fun x ↦ clarkeDirDeriv (j x) (w x) (v₂ x)) μΓ :=
      integrable_clarkeDirDeriv_comp_lp hj_meas hlip_abs w v₂
    have hi12 : Integrable (fun x ↦ clarkeDirDeriv (j x) (w x) ((v₁ + v₂) x)) μΓ :=
      integrable_clarkeDirDeriv_comp_lp hj_meas hlip_abs w (v₁ + v₂)
    rw [← integral_add hi1 hi2]
    refine integral_mono_ae hi12 (hi1.add hi2) ?_
    filter_upwards [hp, lp_coeFn_add v₁ v₂] with x hpx hadd
    have hlip : LocallyLipschitz (j x) :=
      LipschitzWith.locallyLipschitz
        (LipschitzWith.of_dist_le_mul (f := j x) (K := ⟨max (p x) 0, le_max_right _ _⟩)
          fun t₁ t₂ ↦ (hpx t₁ t₂).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    rw [hadd]
    exact clarkeDirDeriv_add_le_of_locallyLipschitz hlip _ _ _
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    rw [hμ0, integral_zero_measure, integral_zero_measure, integral_zero_measure]
    linarith only []

private lemma contactDualFunctional_smul (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁)
    {t : ℝ} (ht : 0 ≤ t) (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w (t • v) =
      t * contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w v := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul, zero_mul, contactDualFunctional_zero]
  · dsimp only [contactDualFunctional]
    let f_tv : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL ((t • v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
        SobolevH1Vec Ω))⟫_ℝ
    let f_v : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ
    let g_tv : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (t • v)⟫_ℝ
    let g_v : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ
    let j_tv : ℝ := ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (t • v) x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)
    let j_v : ℝ := ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)
    have h1 : f_tv = t * f_v := by
      dsimp only [f_tv, f_v]
      rw [Submodule.coe_smul, ContinuousLinearMap.map_smul sobolevH1VecValueL,
        LinearIsometryEquiv.map_smul, inner_smul_right]
    have h2 : g_tv = t * g_v := by
      dsimp only [g_tv, g_v]
      exact (congrArg (inner ℝ f₂)
        (ContinuousLinearMap.map_smul (contactTraceL hm_pos hΩ Γ₁ Γ₂) t v)).trans
        (inner_smul_right f₂ _ t)
    have hI : j_tv = t * j_v := by
      dsimp only [j_tv, j_v]
      have htr_sm : tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (t • v) =
          t • tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v :=
        ContinuousLinearMap.map_smul (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a) t v
      exact (congrArg (fun z : L2GammaVec Ω Γ₃a ↦
        ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x) (z x)
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a))
        htr_sm).trans (clarkeIntegral_tangential_smul h3 _ ht_pos _)
    change f_tv + g_tv - j_tv = t * (f_v + g_v - j_v)
    linarith only [h1, h2, hI]

private lemma contactDualFunctional_add (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (w v₁ v₂ : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w v₁ +
      contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w v₂ ≤
      contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w (v₁ + v₂) := by
  dsimp only [contactDualFunctional]
  let f_12 : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (sobolevH1VecValueL ((v₁ + v₂ : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
      SobolevH1Vec Ω))⟫_ℝ
  let f_1 : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (sobolevH1VecValueL (v₁ : SobolevH1Vec Ω))⟫_ℝ
  let f_2 : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (sobolevH1VecValueL (v₂ : SobolevH1Vec Ω))⟫_ℝ
  let g_12 : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v₁ + v₂)⟫_ℝ
  let g_1 : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v₁⟫_ℝ
  let g_2 : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v₂⟫_ℝ
  let j_12 : ℝ := ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v₁ + v₂) x)
    ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)
  let j_1 : ℝ := ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v₁ x)
    ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)
  let j_2 : ℝ := ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v₂ x)
    ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a)
  have h1 : f_12 = f_1 + f_2 := by
    dsimp only [f_12, f_1, f_2]
    rw [Submodule.coe_add, ContinuousLinearMap.map_add sobolevH1VecValueL,
      LinearIsometryEquiv.map_add, inner_add_right]
  have h2 : g_12 = g_1 + g_2 := by
    dsimp only [g_12, g_1, g_2]
    exact (congrArg (inner ℝ f₂)
      (ContinuousLinearMap.map_add (contactTraceL hm_pos hΩ Γ₁ Γ₂) v₁ v₂)).trans
      (inner_add_right f₂ _ _)
  have hint_le : j_12 ≤ j_1 + j_2 := by
    dsimp only [j_12, j_1, j_2]
    have htr_add : tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v₁ + v₂) =
        tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v₁ + tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v₂ :=
      ContinuousLinearMap.map_add (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a) v₁ v₂
    exact (congrArg (fun z : L2GammaVec Ω Γ₃a ↦
      ∫ x, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x) (z x)
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a))
      htr_add).trans_le (clarkeIntegral_tangential_add h3 _ _ _)
  change (f_1 + g_1 - j_1) + (f_2 + g_2 - j_2) ≤ f_12 + g_12 - j_12
  linarith only [h1, h2, hint_le]

private lemma integral_norm_mul_norm_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ 2 μ) {E : Type*} [NormedAddCommGroup E] (g : Lp E 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fLp : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let gLp : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have h1 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ∫ x, fLp x * gLp x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hf hg
    rw [hf, hg]
  have hf_n : ‖fLp‖ = ‖f‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp f).norm, eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable f
  have hg_n : ‖gLp‖ = ‖g‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp g).norm, eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable g
  rw [h1, ← hf_n, ← hg_n]
  exact l2_mul_integral_le fLp gLp

private lemma contactExternalLoad_le_mul_norm (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin m))}
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
      ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ ≤
      (‖f₀‖ * ‖sobolevH1VecValueL (Ω := Ω)‖ + ‖f₂‖ * ‖contactTraceL hm_pos hΩ Γ₁ Γ₂‖) * ‖v‖ := by
  have h1 : ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ ≤
      ‖f₀‖ * ‖sobolevH1VecValueL (Ω := Ω)‖ * ‖v‖ := by
    calc ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ
        ≤ ‖f₀‖ * ‖piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
            (sobolevH1VecValueL (v : SobolevH1Vec Ω))‖ := real_inner_le_norm _ _
      _ = ‖f₀‖ * ‖sobolevH1VecValueL (v : SobolevH1Vec Ω)‖ := by
            rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖f₀‖ * (‖sobolevH1VecValueL (Ω := Ω)‖ * ‖(v : SobolevH1Vec Ω)‖) :=
            mul_le_mul_of_nonneg_left (sobolevH1VecValueL.le_opNorm _) (norm_nonneg _)
      _ = ‖f₀‖ * ‖sobolevH1VecValueL (Ω := Ω)‖ * ‖v‖ := by
            rw [Submodule.norm_coe]; ring
  have h2 : ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ ≤
      ‖f₂‖ * ‖contactTraceL hm_pos hΩ Γ₁ Γ₂‖ * ‖v‖ := by
    calc ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ
        ≤ ‖f₂‖ * ‖contactTraceL hm_pos hΩ Γ₁ Γ₂ v‖ := real_inner_le_norm _ _
      _ ≤ ‖f₂‖ * (‖contactTraceL hm_pos hΩ Γ₁ Γ₂‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              ((contactTraceL hm_pos hΩ Γ₁ Γ₂).le_opNorm v) (norm_nonneg _)
      _ = ‖f₂‖ * ‖contactTraceL hm_pos hΩ Γ₁ Γ₂‖ * ‖v‖ := by ring
  linarith only [h1, h2]

private lemma contactDualFunctional_bound (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ v : MixedDirichletH1Vec hm_pos hΩ Γ₁,
      contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w v ≤ Cq * ‖v‖ := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  let C_F := ‖f₀‖ * ‖sobolevH1VecValueL (Ω := Ω)‖ + ‖f₂‖ * ‖contactTraceL hm_pos hΩ Γ₁ Γ₂‖
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rcases condH3_iff.mp h3 hpos with ⟨hj_meas, _, p, hp⟩
    let T := tangentialTraceL hm_pos hΩ Γ₁ Γ₃a
    refine ⟨C_F + ‖p‖ * ‖T‖, by positivity, fun v ↦ ?_⟩
    have hF_le := contactExternalLoad_le_mul_norm hm_pos f₀ f₂ v
    have hint_le : -(∫ x in Γ₃a, clarkeDirDeriv (j x) (T w x) (T v x)
          ∂euclideanSurfaceMeasure (Ω : Set _)) ≤ ‖p‖ * ‖T‖ * ‖v‖ := by
      change -(∫ x, clarkeDirDeriv (j x) (T w x) (T v x) ∂μΓ) ≤ ‖p‖ * ‖T‖ * ‖v‖
      have hi : Integrable (fun x ↦ clarkeDirDeriv (j x) (T w x) (T v x)) μΓ :=
        integrable_clarkeDirDeriv_comp_lp hj_meas (ae_abs_sub_le_abs_mul_of_le_mul hp) (T w) (T v)
      have h1 : -(∫ x, clarkeDirDeriv (j x) (T w x) (T v x) ∂μΓ) ≤
          ∫ x, |clarkeDirDeriv (j x) (T w x) (T v x)| ∂μΓ := by
        rw [← integral_neg]
        exact integral_mono_ae hi.neg hi.norm (Eventually.of_forall fun x ↦ neg_le_abs _)
      have h2' : ∫ x, |clarkeDirDeriv (j x) (T w x) (T v x)| ∂μΓ ≤
          ∫ x, ‖p x‖ * ‖T v x‖ ∂μΓ := by
        refine integral_mono_ae hi.norm
          ((Lp.memLp p).norm.integrable_mul (Lp.memLp (T v)).norm) ?_
        filter_upwards [hp] with x hpx
        let Kx : ℝ≥0 := ⟨max (p x) 0, le_max_right _ _⟩
        have hlip_x : ∃ U ∈ 𝓝 (T w x), LipschitzOnWith Kx (j x) U :=
          ⟨Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦
            (hpx t₁ t₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
        have habs := abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith hlip_x (T v x)
        have hmax : (Kx : ℝ) ≤ ‖p x‖ := max_le (le_abs_self _) (norm_nonneg _)
        exact habs.trans (mul_le_mul_of_nonneg_right hmax (norm_nonneg _))
      have h3' : ∫ x, ‖p x‖ * ‖T v x‖ ∂μΓ ≤ ‖p‖ * ‖T v‖ :=
        integral_norm_mul_norm_le μΓ p (T v)
      have hTv : ‖p‖ * ‖T v‖ ≤ ‖p‖ * ‖T‖ * ‖v‖ := by
        calc ‖p‖ * ‖T v‖ ≤ ‖p‖ * (‖T‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
          _ = ‖p‖ * ‖T‖ * ‖v‖ := by ring
      linarith only [h1, h2', h3', hTv]
    dsimp only [contactDualFunctional]
    have hmul : (C_F + ‖p‖ * ‖T‖) * ‖v‖ = C_F * ‖v‖ + ‖p‖ * ‖T‖ * ‖v‖ := by ring
    linarith only [hF_le, hint_le, hmul]
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    refine ⟨C_F, by positivity, fun v ↦ ?_⟩
    dsimp only [contactDualFunctional]
    change ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
        ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ - ∫ x, _ ∂μΓ ≤ C_F * ‖v‖
    rw [hμ0, integral_zero_measure, sub_zero]
    exact contactExternalLoad_le_mul_norm hm_pos f₀ f₂ v

private lemma norm_le_div_sqrt_of_korn (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin m))}
    {C_K : ℝ} (hCK : 0 < C_K)
    (hKorn : ∀ u : MixedDirichletH1Vec hm_pos hΩ Γ₁,
      C_K * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ‖v‖ ≤ ‖(symmStrainToL2SymmL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL) v‖ / √C_K := by
  have hε_norm : ‖(symmStrainToL2SymmL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL) v‖ =
      ‖sobolevSymmStrainL (v : SobolevH1Vec Ω)‖ :=
    norm_symmStrainToL2SymmL_eq (v : SobolevH1Vec Ω)
  have hsq : (√C_K * ‖v‖) ^ 2 ≤
      ‖(symmStrainToL2SymmL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL) v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCK.le, hε_norm]; exact hKorn v
  have hv_le : √C_K * ‖v‖ ≤
      ‖(symmStrainToL2SymmL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL) v‖ := by
    nlinarith [norm_nonneg v,
      norm_nonneg ((symmStrainToL2SymmL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL) v),
      Real.sqrt_nonneg C_K]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hCK)).mpr hv_le

private lemma exists_dual_of_sublinear_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K₀ : Set X} (h0K : (0 : X) ∈ K₀) (hK₀_conv : Convex ℝ K₀)
    (hK₀_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ {v : X}, v ∈ K₀ → t • v ∈ K₀)
    (εL : X →L[ℝ] Y) (q : X → ℝ)
    (hq_zero : q 0 = 0)
    (hq_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ v : X, q (t • v) = t * q v)
    (hq_add : ∀ v₁ v₂ : X, q v₁ + q v₂ ≤ q (v₁ + v₂))
    {M : ℝ} (hbound : ∀ v : X, q v ≤ M * ‖εL v‖) :
    ∃ μ : Y, ∀ v ∈ K₀, q v ≤ ⟪μ, εL v⟫_ℝ := by
  let S : Set (Y × ℝ) := {p | ∃ v ∈ K₀, p.1 = εL v ∧ p.2 ≤ q v}
  have hS_zero : (0 : Y × ℝ) ∈ S := ⟨0, h0K, by simp [map_zero], by simp [hq_zero]⟩
  have hS_conv : Convex ℝ S := by
    rintro ⟨y₁, r₁⟩ ⟨v₁, hv₁, rfl, hr₁⟩ ⟨y₂, r₂⟩ ⟨v₂, hv₂, rfl, hr₂⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, hK₀_conv hv₁ hv₂ ha hb hab, by simp [map_add, map_smul], ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    calc a * r₁ + b * r₂ ≤ a * q v₁ + b * q v₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
      _ = q (a • v₁) + q (b • v₂) := by rw [hq_smul ha, hq_smul hb]
      _ ≤ q (a • v₁ + b • v₂) := hq_add _ _
  have hS_nsmul : ∀ (n : ℕ) {p : Y × ℝ}, p ∈ S → (n : ℝ) • p ∈ S := by
    rintro n ⟨y, r⟩ ⟨v, hv, rfl, hr⟩
    refine ⟨(n : ℝ) • v, hK₀_smul (Nat.cast_nonneg n) hv, by simp [map_smul], ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    rw [hq_smul (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)
  have hS_sub : S ⊆ {p : Y × ℝ | p.2 ≤ M * ‖p.1‖} := by
    rintro ⟨y, r⟩ ⟨v, _, rfl, hr⟩
    simp only [Set.mem_ofPred_eq]
    exact hr.trans (hbound v)
  have hcl_sub : closure S ⊆ {p : Y × ℝ | p.2 ≤ M * ‖p.1‖} :=
    (isClosed_le continuous_snd
      (continuous_const.mul continuous_fst.norm)).closure_subset_iff.mpr hS_sub
  have hnot_mem : ((0 : Y), (1 : ℝ)) ∉ closure S := fun hmem ↦ by
    have h1 := hcl_sub hmem
    simp only [Set.mem_ofPred_eq, norm_zero, mul_zero] at h1
    linarith
  obtain ⟨f, u_sep, hf_lt, hf_gt⟩ :=
    geometric_hahn_banach_point_closed (Convex.closure hS_conv) isClosed_closure hnot_mem
  have hu_neg : u_sep < 0 := by
    have h0 := hf_gt (0 : Y × ℝ) (subset_closure hS_zero)
    rwa [map_zero] at h0
  have hf01_neg : f (0, 1) < 0 := lt_trans hf_lt hu_neg
  let α : ℝ := -f (0, 1)
  have hα_pos : 0 < α := neg_pos.mpr hf01_neg
  have hf_nonneg : ∀ p ∈ S, 0 ≤ f p := fun p hp ↦ by
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (u_sep / f p)
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (div_pos_of_neg_of_neg hu_neg hneg).le hn
    have hgt := hf_gt ((n : ℝ) • p) (subset_closure (hS_nsmul n hp))
    rw [map_smul, smul_eq_mul] at hgt
    have hmul : (n : ℝ) * f p < u_sep := (div_lt_iff_of_neg hneg).mp hn
    linarith
  let ξ : StrongDual ℝ Y := f.comp (ContinuousLinearMap.inl ℝ Y ℝ)
  let μ : Y := (1 / α) • (InnerProductSpace.toDual ℝ Y).symm ξ
  refine ⟨μ, fun v hv ↦ ?_⟩
  have hfp := hf_nonneg (εL v, q v) ⟨v, hv, rfl, le_rfl⟩
  have hf_decomp : f (εL v, q v) = ξ (εL v) - α * q v := by
    have hpair : (εL v, q v) =
        ContinuousLinearMap.inl ℝ Y ℝ (εL v) + (q v) • ((0 : Y), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul]
    dsimp [ξ, α]; ring
  rw [hf_decomp] at hfp
  have hinner_eq : ⟪μ, εL v⟫_ℝ = (1 / α) * ξ (εL v) := by
    dsimp [μ]
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  rw [hinner_eq, one_div_mul_eq_div]
  exact (le_div_iff₀' hα_pos).mpr (by linarith)

/-- Nonemptiness of the admissible stress set `\Theta(w)` for every `w ∈ \mathcal{K}_0`
(lines 1145 & 1224), proved via Korn's first clamped inequality and geometric Hahn–Banach
separation on `L²(Ω; \mathcal{S}^m) × ℝ`. -/
theorem nonempty_contactAdmissibleStressSet (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    (contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j w).Nonempty := by
  rcases isContactBoundaryPartition_iff.mp hpart with
    ⟨hΓ₁_meas, _, _, _, _, _, _, _, _, _, hcover, hΓ₁_pos⟩
  have hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [← hcover]; exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨C_K, hCK, hKorn⟩ := korn_first_clamped_inequality hm_pos hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  obtain ⟨Cq, hCq, hq_le⟩ := contactDualFunctional_bound hm_pos f₀ f₂ h3 w
  let εL : MixedDirichletH1Vec hm_pos hΩ Γ₁ →L[ℝ] L2OmegaSymm Ω :=
    symmStrainToL2SymmL.comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL
  obtain ⟨μ, hμ⟩ := exists_dual_of_sublinear_bound
    (zero_mem_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    (convex_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    (fun {t} ht {v} hv ↦ smul_mem_admissibleDispSet hm_pos ht hv)
    εL (contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w)
    (contactDualFunctional_zero hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w)
    (fun ht v ↦ contactDualFunctional_smul hm_pos f₀ f₂ h3 w ht v)
    (fun v₁ v₂ ↦ contactDualFunctional_add hm_pos f₀ f₂ h3 w v₁ v₂)
    (M := Cq / √C_K) fun v ↦ by
      have hv_div := norm_le_div_sqrt_of_korn hm_pos hCK hKorn v
      calc contactDualFunctional hm_pos hΩ Γ₁ Γ₂ Γ₃a f₀ f₂ j w v
          ≤ Cq * ‖v‖ := hq_le v
        _ ≤ Cq * (‖εL v‖ / √C_K) := mul_le_mul_of_nonneg_left hv_div hCq
        _ = (Cq / √C_K) * ‖εL v‖ := by ring
  refine ⟨μ, (mem_contactAdmissibleStressSet_iff hm_pos).mpr fun v hv ↦ ?_⟩
  have h1 := hμ v hv
  dsimp only [contactDualFunctional, εL] at h1
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype] at h1
  linarith only [h1]

private lemma surjective_inclusionInDoubleDual_mixedDirichlet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (MixedDirichletH1Vec hm_pos hΩ Γ₁)) := by
  have : CompleteSpace (MixedDirichletH1Vec hm_pos hΩ Γ₁) :=
    (isClosed_mixedDirichletSubmodule hm_pos hΩ Γ₁).completeSpace_coe
  have : UniformConvexSpace (MixedDirichletH1Vec hm_pos hΩ Γ₁) :=
    ProbabilityTheory.IsUniformlyPConvex.uniformConvexSpace (by norm_num) (by norm_num)
      ProbabilityTheory.isUniformlyPConvex_innerProductSpace
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

private lemma surjective_inclusionInDoubleDual_l2OmegaSymm :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (L2OmegaSymm Ω)) := by
  have : UniformConvexSpace (L2OmegaSymm Ω) :=
    ProbabilityTheory.IsUniformlyPConvex.uniformConvexSpace (by norm_num) (by norm_num)
      ProbabilityTheory.isUniformlyPConvex_innerProductSpace
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

private lemma exists_contact_intermSol1_raw (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (F : StrongDual ℝ (MixedDirichletH1Vec hm_pos hΩ Γ₁))
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (hC : CondC (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) (Set.univ : Set (L2OmegaSymm Ω))
      (contactCouplingB hm_pos hΩ Γ₁ χ)
      ((admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b).indicator 0)
      (fun _ ↦ F) (fun _ ↦ 0)) :
    ∃ u₁ ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
      ∃ σ₁ ∈ (Set.univ : Set (L2OmegaSymm Ω)),
        IsCoupledVHVISolution
          (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) (Set.univ : Set (L2OmegaSymm Ω))
          (contactCouplingB hm_pos hΩ Γ₁ χ)
          ((admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b).indicator 0)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a) (0 : L2OmegaSymm Ω →L[ℝ] ℝ)
          (clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j)
          (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : L2OmegaSymm Ω ↦ (1 : ℝ))
          (fun _ ↦ F) (fun _ ↦ 0)
          u₁ σ₁ :=
  exists_coupledVHVI
    (surjective_inclusionInDoubleDual_mixedDirichlet hm_pos hΩ Γ₁)
    (surjective_inclusionInDoubleDual_l2OmegaSymm (Ω := Ω))
    ⟨0, zero_mem_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b⟩
    (isClosed_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    (convex_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    Set.univ_nonempty isClosed_univ convex_univ
    (Or.inr hC)
    (condH0'_contact hm_pos h3)
    ((condHB_iff (B := contactCouplingB hm_pos hΩ Γ₁ χ)).mpr
      ⟨convexOn_contactCouplingB hm_pos hΩ Γ₁ h2,
        (continuous_contactCouplingB hm_pos hΩ Γ₁ h2).lowerSemicontinuous⟩)
    (Or.inl (condHF1_const F))
    (Or.inl (condHG1_zero (Y := L2OmegaSymm Ω)))

private lemma ereal_coe_le_of_le_add_indicator_zero {α : Type*} {K : Set α}
    {a b : ℝ} {v u : α} (hv : v ∈ K) (hu : u ∈ K)
    (h : (a : EReal) ≤ (b : EReal) + K.indicator 0 v - K.indicator 0 u) :
    a ≤ b := by
  simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hu, Pi.zero_apply,
    add_zero, sub_zero, EReal.coe_le_coe_iff] at h
  exact h

private lemma exists_contact_intermSol2 (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    (u₁ : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∃ σ₂ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u₁,
      ∀ μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u₁,
        0 ≤ contactCouplingB hm_pos hΩ Γ₁ χ u₁ μ - contactCouplingB hm_pos hΩ Γ₁ χ u₁ σ₂ := by
  obtain ⟨τ₁, hτ₁_mem⟩ := nonempty_contactAdmissibleStressSet hm_pos hconn hpart f₀ f₂ h3 u₁
  obtain ⟨u₂, _, σ₂, hσ₂_mem, hsol₂⟩ := exists_coupledVHVI
    (surjective_inclusionInDoubleDual_mixedDirichlet hm_pos hΩ Γ₁)
    (surjective_inclusionInDoubleDual_l2OmegaSymm (Ω := Ω))
    ⟨0, zero_mem_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b⟩
    (isClosed_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    (convex_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    ⟨τ₁, hτ₁_mem⟩
    (isClosed_contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u₁)
    (convex_contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u₁)
    (Or.inr (condC_contact hm_pos hconn hpart f₀ f₂ h2 hτ₁_mem))
    (condH0'_contact hm_pos h3)
    ((condHB_iff (B := contactCouplingB hm_pos hΩ Γ₁ χ)).mpr
      ⟨convexOn_contactCouplingB hm_pos hΩ Γ₁ h2,
        (continuous_contactCouplingB hm_pos hΩ Γ₁ h2).lowerSemicontinuous⟩)
    (Or.inl (condHF1_const (contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂)))
    (Or.inl (condHG1_zero (Y := L2OmegaSymm Ω)))
  rcases isCoupledVHVISolution_iff.mp hsol₂ with ⟨_, _, _, _, _, hvar₂⟩
  refine ⟨σ₂, hσ₂_mem, fun μ hμ ↦ ?_⟩
  have hμ₂ := hvar₂ μ hμ
  have hlip0 : ∃ U ∈ 𝓝 ((0 : L2OmegaSymm Ω →L[ℝ] ℝ) σ₂),
      LipschitzOnWith 0 (fun _ : ℝ ↦ (0 : ℝ)) U :=
    ⟨Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩
  have hL0 : clarkeDirDeriv (fun _ : ℝ ↦ (0 : ℝ)) ((0 : L2OmegaSymm Ω →L[ℝ] ℝ) σ₂)
      ((0 : L2OmegaSymm Ω →L[ℝ] ℝ) (μ - σ₂)) = 0 := by
    have habs := abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith hlip0
      ((0 : L2OmegaSymm Ω →L[ℝ] ℝ) (μ - σ₂))
    simp only [NNReal.coe_zero, zero_mul, abs_nonpos_iff] at habs
    exact habs
  rw [hL0, mul_zero, add_zero] at hμ₂
  simp only [zero_apply] at hμ₂
  have hB2 := contactCouplingB_sep hm_pos hΩ Γ₁ h2 u₂ u₁ μ σ₂
  let b1 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u₂ μ
  let b2 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u₂ σ₂
  let b3 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u₁ μ
  let b4 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u₁ σ₂
  change 0 ≤ b1 - b2 at hμ₂
  change b1 - b3 = b2 - b4 at hB2
  change 0 ≤ b3 - b4
  linarith only [hμ₂, hB2]

/-- **Existence of weak solutions for the contact mechanics problem**
(`Theorem \ref{ExistenceWeakSol}`, lines 1182–1251). -/
theorem exists_weakContactSolution (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j) :
    ∃ u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
      ∃ σ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u,
        IsWeakContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ := by
  obtain ⟨u₁, hu₁K, σ₁, _, hsol₁⟩ :=
    exists_contact_intermSol1_raw hm_pos (contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂) h2 h3
      (condC_contact hm_pos hconn hpart f₀ f₂ h2 (Set.mem_univ 0))
  rcases isCoupledVHVISolution_iff.mp hsol₁ with ⟨_, _, _, _, hvar₁, _⟩
  obtain ⟨σ₂, hσ₂_mem, hvar₂⟩ :=
    exists_contact_intermSol2 hm_pos hconn hpart f₀ f₂ h2 h3 u₁
  refine ⟨u₁, hu₁K, σ₂, hσ₂_mem, (isWeakContactSolution_iff hm_pos).mpr ⟨hu₁K, hσ₂_mem, ?_, hvar₂⟩⟩
  intro v hv
  have haub := aubin_clarke_contact_estimate hm_pos h3 u₁ v
  have hB1 := contactCouplingB_sep hm_pos hΩ Γ₁ h2 v u₁ σ₁ σ₂
  let aF : ℝ := contactExternalLoad hm_pos hΩ Γ₁ Γ₂ f₀ f₂ (v - u₁)
  let aB1 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ v σ₁
  let aB2 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u₁ σ₁
  let aB3 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ v σ₂
  let aB4 : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u₁ σ₂
  let aJ1 : ℝ := clarkeDirDeriv
    (clarkeIntegralFunctional ((euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a) j)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u₁)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u₁))
  let aJ2 : ℝ := ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u₁ x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u₁) x)
    ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hv₁ : aF ≤ aB1 - aB2 + aJ1 :=
    ereal_coe_le_of_le_add_indicator_zero hv hu₁K (hvar₁ v hv)
  change aJ1 ≤ aJ2 at haub
  change aB1 - aB2 = aB3 - aB4 at hB1
  change aF ≤ aB3 - aB4 + aJ2
  linarith only [hv₁, haub, hB1]

/-- Errata counterexample for Section 3 (`ERVHIS.tex` line 1187): for any `0 < m` and nonempty
open domain `Ω ⊆ ℝ^m`, the identity operator on `L²(Ω; \mathcal{S}^m)` is not compact. -/
theorem not_isCompactOperator_id_l2OmegaSymm (hm_pos : 0 < m)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (L2OmegaSymm Ω)) := by
  intro hcomp
  have hball : IsCompact (Metric.closedBall (0 : L2OmegaSymm Ω) 1) := by
    have h1 := hcomp.isCompact_closure_image_closedBall 1
    simpa [ContinuousLinearMap.coe_id', Set.image_id,
      Metric.isClosed_closedBall.closure_eq] using h1
  have : FiniteDimensional ℝ (L2OmegaSymm Ω) :=
    FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one hball
  let N : ℕ := Module.finrank ℝ (L2OmegaSymm Ω) + 1
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let idx0 : Fin m := ⟨0, hm_pos⟩
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single idx0 1
  let step : ℝ := r / ((N : ℝ) + 1)
  let rad : ℝ := r / (3 * ((N : ℝ) + 1))
  have hstep_pos : 0 < step := div_pos hr_pos (by positivity)
  have hrad_pos : 0 < rad := div_pos hr_pos (by positivity)
  let c : Fin N → EuclideanSpace ℝ (Fin m) := fun k ↦ x₀ + (((k : ℝ) + 1 / 2) * step) • e₀
  let B : Fin N → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦ Metric.ball (c k) rad
  have hB_sub : ∀ k : Fin N, B k ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m))) := fun k x hx ↦ by
    apply hr_sub
    rw [Metric.mem_ball] at hx ⊢
    have hck_dist : dist (c k) x₀ ≤ ((N : ℝ) - 1 / 2) * step := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      rw [he₀_norm, mul_one]
      have hk_lt : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      exact mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le
    calc dist x x₀ ≤ dist x (c k) + dist (c k) x₀ := dist_triangle _ _ _
      _ < rad + ((N : ℝ) - 1 / 2) * step := add_lt_add_of_lt_of_le hx hck_dist
      _ < r := by
        dsimp only [rad, step]
        rw [mul_div_assoc', div_add_div _ _ (by positivity) (by positivity),
          div_lt_iff₀ (by positivity)]
        nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.succ_pos _]
  have hB_disj : Pairwise fun j k ↦ Disjoint (B j) (B k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rw [Metric.mem_ball] at hxj hxk
    have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have hne' : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hjk
      have habs : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne')
      exact_mod_cast habs
    have hdist : dist (c j) (c k) = |(j : ℝ) - (k : ℝ)| * step := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      rw [he₀_norm, mul_one]
      have hsub : (((j : ℝ) + 1 / 2) * step) - (((k : ℝ) + 1 / 2) * step) =
          ((j : ℝ) - (k : ℝ)) * step := by ring
      rw [hsub, abs_mul, abs_of_pos hstep_pos]
    have h1 : step ≤ |(j : ℝ) - (k : ℝ)| * step := by nlinarith
    have h2 : rad + rad < step := by
      dsimp only [rad, step]
      rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htri : dist (c j) (c k) ≤ dist x (c j) + dist x (c k) := dist_triangle_left _ _ _
    linarith
  let μvol := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hμB_eq : ∀ k : Fin N, μvol (B k) = volume (B k) := fun k ↦ by
    dsimp only [μvol, B]
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr (hB_sub k)]
  have hμB_fin : ∀ k : Fin N, μvol (B k) ≠ ⊤ := fun k ↦ by
    rw [hμB_eq k]; exact measure_ball_lt_top.ne
  have hμB_pos : ∀ k : Fin N, 0 < μvol (B k) := fun k ↦ by
    rw [hμB_eq k]; exact Metric.measure_ball_pos volume (c k) hrad_pos
  let S₀ : SymmMat m := symmetricEntry idx0 idx0
  have hS₀_ne : S₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : SymmMat m ↦ (M : Matrix (Fin m) (Fin m) ℝ) idx0 idx0) h0
    simp [S₀, coe_symmetricEntry] at h1
  let f : Fin N → L2OmegaSymm Ω := fun k ↦ indicatorConstLp 2 measurableSet_ball (hμB_fin k) S₀
  have hf_ne : ∀ k : Fin N, f k ≠ 0 := fun k h0 ↦ by
    have hnorm : ‖f k‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)] at hnorm
    have hpos1 : (0 : ℝ) < (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).real
        (Metric.ball (c k) rad) ^ (1 / ENNReal.toReal 2) :=
      Real.rpow_pos_of_pos (ENNReal.toReal_pos (hμB_pos k).ne' (hμB_fin k)) _
    have hpos2 : (0 : ℝ) < ‖S₀‖ := norm_pos_iff.mpr hS₀_ne
    exact mul_ne_zero hpos2.ne' hpos1.ne' hnorm
  have hf_orth : Pairwise fun j k ↦ ⟪f j, f k⟫_ℝ = 0 := by
    intro j k hjk
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μvol) (s := B j)
        (hs := measurableSet_ball) (hμs := hμB_fin j) (c := S₀),
      indicatorConstLp_coeFn (p := 2) (μ := μvol) (s := B k)
        (hs := measurableSet_ball) (hμs := hμB_fin k) (c := S₀)] with x hxj hxk
    change ⟪f j x, f k x⟫_ℝ = 0
    rw [hxj, hxk]
    by_cases hx : x ∈ B j
    · have hxk_not : x ∉ B k := Set.disjoint_left.mp (hB_disj hjk) hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hxk_not]
    · simp [Set.indicator_of_notMem hx]
  have hlin : LinearIndependent ℝ f :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hf_ne hf_orth
  have hcard := hlin.fintype_card_le_finrank
  simp [N] at hcard

end WeakExistence

end Papers.arxiv_2207_07076
