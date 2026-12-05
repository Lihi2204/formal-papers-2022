module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fakhr-dine Nhari, Mohamed Rossafi,
   "Continuous relay fusion frame in Hilbert spaces", arXiv:2212.14708v1,
   https://arxiv.org/abs/2212.14708. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GavrutaProjection
public import PaperLib.Analysis.InnerProductSpace.WeakIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_14708.FrameOperators
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2212_14708.Duality

/-!
# Operator Transforms of Continuous Relay Fusion Frames

Invertible domain (`Q : H ≃L[ℂ] H`) and fiber (`Q : ∀ w : Ω, K w ≃L[ℂ] K w`) operator
transforms for continuous relay fusion frames from `main.tex`
(`arXiv:2212.14708v1`):

* Domain transform `domainTransformSubspace Q W` (`w ↦ Q (W w)`), subspace measurability, adapted
  relay operator `domainTransformOp Q W Λ`, frame bounds `(A / ‖Q⁻¹‖^2, B * ‖Q‖^2)`, exact
  conjugation `S_{R_Q} = Q ∘L S_R ∘L Q^*`, normalized `0`-homogeneous Loewner sandwich, unitary
  invariance, and the trivial-relay (`K_w = H`, `V_{w,v} = ⊤`, `Λ_w = id_H`) specialization.
* Fiber transform `fiberTransformSubspace Q V` (`(w, v) ↦ Q_w (V_{w,v})`), joint measurability
  via Găvruță's Neumann series, adapted `fiberTransformOp Q Λ` (`w ↦ (Q_w⁻¹)^* ∘ Λ_w`), uniformly
  bounded permanence `(A / M₁ ^ 2, B * M₂ ^ 2)`, and fiberwise unitary `(A, B)` preservation.
* Genuine-carrier counterexamples on `EuclideanSpace ℂ (Fin 2)` and `lp (fun _ : ℕ ↦ ℂ) 2` for
  unadapted `Λ_w`, the self-referential RHS typo, and non-uniformly bounded `Q_w` / `Q_w⁻¹`.

## Source correspondence

From `main.tex`:

* Section 3, Theorem 3.8 (`main.tex:380-427`): `domainTransformSubspace`, `domainTransformOp`,
  `domainTransformOp_starProjection`, `domainTransform_isContinuousRelayFusionBesselWithBound`,
  `domainTransform_isContinuousRelayFusionFrameWithBounds`,
  `domainTransform_isContinuousRelayFusionFrame`, `domainTransform_relayAnalysisCLM_eq`,
  `domainTransform_relayFrameCLM_eq`, `normalizedDomainTransformOp`,
  `normalizedDomainTransform_loewner`,
  `domainUnitaryTransform_isContinuousRelayFusionFrameWithBounds`,
  `domainTransform_unchanged_id_frame_and_loewner`.
* Section 3, Theorem 3.9 (`main.tex:428-456`): `fiberTransformSubspace`, `fiberTransformOp`,
  `stronglyMeasurableFiberSubspace_fiberTransformSubspace`,
  `isMeasurableSection_fiberTransformOp_apply`,
  `fiberTransform_isContinuousRelayFusionFrameWithBounds`,
  `fiberTransform_isContinuousRelayFusionFrame`,
  `fiberUnitaryTransform_isContinuousRelayFusionFrameWithBounds`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate GavrutaProjection
open scoped Papers.arxiv_2212_14708

namespace Papers.arxiv_2212_14708

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-! ### Internal Helpers -/

section InternalHelpers

private lemma starProjection_congr_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U V : Submodule ℂ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) : U.starProjection = V.starProjection := by
  subst h; rfl

private lemma equiv_norm_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] (Q : E ≃L[ℂ] E) :
    1 ≤ ‖(Q : E →L[ℂ] E)‖ * ‖(Q.symm : E →L[ℂ] E)‖ ∧ 0 < ‖(Q : E →L[ℂ] E)‖ := by
  have h1 : 1 ≤ ‖(Q : E →L[ℂ] E)‖ * ‖(Q.symm : E →L[ℂ] E)‖ := by
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℂ E‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖(Q : E →L[ℂ] E) ∘L (Q.symm : E →L[ℂ] E)‖ := by rw [Q.coe_comp_coe_symm]
      _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
  refine ⟨h1, ?_⟩; by_contra hle
  rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), zero_mul] at h1; linarith

private lemma norm_adjoint_sq_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (Q : E ≃L[ℂ] E) (f : E) :
    ‖f‖ ^ 2 / ‖(Q.symm : E →L[ℂ] E)‖ ^ 2 ≤ ‖(Q : E →L[ℂ] E).adjoint f‖ ^ 2 ∧
      ‖(Q : E →L[ℂ] E).adjoint f‖ ^ 2 ≤ ‖(Q : E →L[ℂ] E)‖ ^ 2 * ‖f‖ ^ 2 := by
  have hcomp : (Q.symm : E →L[ℂ] E).adjoint ∘L (Q : E →L[ℂ] E).adjoint = .id ℂ E := by
    rw [← ContinuousLinearMap.adjoint_comp, Q.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]
  have hlow : ‖f‖ ≤ ‖(Q.symm : E →L[ℂ] E)‖ * ‖(Q : E →L[ℂ] E).adjoint f‖ := by
    calc ‖f‖ = ‖(Q.symm : E →L[ℂ] E).adjoint ((Q : E →L[ℂ] E).adjoint f)‖ := by
          rw [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply]
      _ ≤ ‖(Q.symm : E →L[ℂ] E).adjoint‖ * ‖(Q : E →L[ℂ] E).adjoint f‖ :=
        (Q.symm : E →L[ℂ] E).adjoint.le_opNorm _
      _ = _ := by simp only [LinearIsometryEquiv.norm_map]
  have hup : ‖(Q : E →L[ℂ] E).adjoint f‖ ≤ ‖(Q : E →L[ℂ] E)‖ * ‖f‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using (Q : E →L[ℂ] E).adjoint.le_opNorm f
  refine ⟨(div_le_iff₀' (sq_pos_of_pos (equiv_norm_bounds Q.symm).2)).mpr ?_, ?_⟩
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlow 2
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hup 2

private lemma equiv_norm_sq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] (Q : E ≃L[ℂ] E) :
    1 ≤ ‖(Q : E →L[ℂ] E)‖ ^ 2 * ‖(Q.symm : E →L[ℂ] E)‖ ^ 2 := by
  simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one (equiv_norm_bounds Q).1 2

private lemma isSelfAdjoint_realSmul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (c : ℝ) :
    IsSelfAdjoint (c • T) := by
  change IsSelfAdjoint ((c : ℂ) • T)
  rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, hT.star_eq]

private lemma re_inner_realSmul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (c : ℝ) (x : E) : RCLike.re ⟪(c • T) x, x⟫_ℂ = c * RCLike.re ⟪T x, x⟫_ℂ := by
  change RCLike.re ⟪((c : ℂ) • T) x, x⟫_ℂ = _
  rw [smul_apply, inner_smul_left, Complex.conj_ofReal]; exact RCLike.re_ofReal_mul c ⟪T x, x⟫_ℂ

private lemma loewner_le_of_isSelfAdjoint_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S₁ S₂ : E →L[ℂ] E}
    (h₁ : IsSelfAdjoint S₁) (h₂ : IsSelfAdjoint S₂)
    (hle : ∀ x : E, RCLike.re ⟪S₁ x, x⟫_ℂ ≤ RCLike.re ⟪S₂ x, x⟫_ℂ) : S₁ ≤ S₂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨h₂.sub h₁, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg]
  exact hle x

private lemma starProjection_top_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (x : E) :
    ((⊤ : ClosedSubmodule ℂ E) : Submodule ℂ E).starProjection x = x :=
  DFunLike.congr_fun ((starProjection_congr_aux ClosedSubmodule.toSubmodule_top).trans
    Submodule.starProjection_top) x

private lemma starProjection_spanSingleton_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (v f : E) (hv : v ≠ 0) :
    ‖(InnerProductSpace.spanSingletonClosed ℂ v : Submodule ℂ E).starProjection f‖ ^ 2 =
      ‖⟪v, f⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 := by
  rw [eq_div_iff (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne', mul_comm]
  exact InnerProductSpace.norm_starProjection_spanSingletonClosed_sq v f

private lemma isMeasurableSection_clm_apply {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] {K : Ω → Type*}
    [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)]
    {eK : ℕ → ∀ w : Ω, K w} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    (hΛ : ∀ g : H, IsMeasurableSection eK (fun w ↦ Λ w g))
    {u : Ω → H} (hu : StronglyMeasurable u) : IsMeasurableSection eK (fun w ↦ Λ w (u w)) :=
  fun m ↦ by
  classical
  induction u, hu using StronglyMeasurable.induction' with
  | const c => exact hΛ c m
  | @pcw f g s _ _ hs ihf ihg =>
    have heq : (fun w ↦ ⟪eK m w, Λ w (s.piecewise f g w)⟫_ℂ) =
        s.piecewise (fun w ↦ ⟪eK m w, Λ w (f w)⟫_ℂ) (fun w ↦ ⟪eK m w, Λ w (g w)⟫_ℂ) := by
      ext w; by_cases hw : w ∈ s <;> simp [hw]
    rw [heq]; exact ihf.piecewise hs ihg
  | lim f _ ih hlim =>
    exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr fun w ↦
      ((continuous_const.inner (Λ w).continuous).tendsto _).comp (hlim w))

end InternalHelpers

/-! ### Domain Operator Transform (Theorem 3.8) -/

section DomainTransform

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

omit [CompleteSpace H] [MeasurableSpace Ω] in
/-- Image `Q (W w)` of closed subspaces `W` under `Q : H ≃L[ℂ] H`. -/
def domainTransformSubspace (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H) (w : Ω) :
    ClosedSubmodule ℂ H :=
  ⟨(W w : Submodule ℂ H).map (Q : H →ₗ[ℂ] H), Q.isClosed_map (W w).isClosed'⟩

omit [CompleteSpace H] [MeasurableSpace Ω] in
/-- Definitional unfolding of `domainTransformSubspace`. -/
theorem domainTransformSubspace_def (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H) (w : Ω) :
    domainTransformSubspace Q W w =
      ⟨(W w : Submodule ℂ H).map (Q : H →ₗ[ℂ] H), Q.isClosed_map (W w).isClosed'⟩ := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] in
@[simp, grind =]
theorem coe_domainTransformSubspace (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H) (w : Ω) :
    (domainTransformSubspace Q W w : Submodule ℂ H) = (W w : Submodule ℂ H).map (Q : H →ₗ[ℂ] H) :=
  by rfl

/-- Strong subspace measurability is preserved under `domainTransformSubspace Q`. -/
theorem stronglyMeasurableSubspace_domainTransformSubspace (Q : H ≃L[ℂ] H)
    {W : Ω → ClosedSubmodule ℂ H} (hW : InnerProductSpace.StronglyMeasurableSubspace W) :
    InnerProductSpace.StronglyMeasurableSubspace (domainTransformSubspace Q W) := by
  rw [InnerProductSpace.stronglyMeasurableSubspace_iff] at hW ⊢; intro f
  simpa only [coe_domainTransformSubspace] using
    MeasureTheory.stronglyMeasurable_starProjection_map Q (fun w ↦ (W w : Submodule ℂ H)) hW f

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
/-- Adapted relay operator `Λ_w ∘ π_{W_w} ∘ Q^*` associated with `Q : H ≃L[ℂ] H`. -/
def domainTransformOp (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) : H →L[ℂ] K w :=
  (Λ w).comp ((W w : Submodule ℂ H).starProjection.comp (Q : H →L[ℂ] H).adjoint)

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
/-- Definitional unfolding of `domainTransformOp`. -/
theorem domainTransformOp_def (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) : domainTransformOp Q W Λ w =
    (Λ w).comp ((W w : Submodule ℂ H).starProjection.comp (Q : H →L[ℂ] H).adjoint) := by rfl

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
@[simp, grind =]
theorem domainTransformOp_apply (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) (f : H) : domainTransformOp Q W Λ w f =
    Λ w ((W w : Submodule ℂ H).starProjection ((Q : H →L[ℂ] H).adjoint f)) := by rfl

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
/-- Găvruță projection cancellation for `domainTransformOp`. -/
theorem domainTransformOp_starProjection (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) (f : H) :
    domainTransformOp Q W Λ w ((domainTransformSubspace Q W w : Submodule ℂ H).starProjection f) =
      Λ w ((W w : Submodule ℂ H).starProjection ((Q : H →L[ℂ] H).adjoint f)) := by
  have hgav := DFunLike.congr_fun (Q.starProjection_comp_adjoint_eq (W w : Submodule ℂ H)) f
  simp only [ContinuousLinearMap.comp_apply] at hgav
  rw [domainTransformOp_apply, DFunLike.congr_fun
    (starProjection_congr_aux (coe_domainTransformSubspace Q W w)) f, ← hgav]

omit [∀ w, CompleteSpace (K w)] in
/-- Section measurability of `w ↦ domainTransformOp Q W Λ w f` for every `f : H`. -/
theorem isMeasurableSection_domainTransformOp_apply {eK : ℕ → ∀ w : Ω, K w} (Q : H ≃L[ℂ] H)
    {W : Ω → ClosedSubmodule ℂ H} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    (hΛ : ∀ g : H, IsMeasurableSection eK (fun w ↦ Λ w g))
    (hW : InnerProductSpace.StronglyMeasurableSubspace W) (f : H) :
    IsMeasurableSection eK (fun w ↦ domainTransformOp Q W Λ w f) :=
  isMeasurableSection_clm_apply hΛ (hW.stronglyMeasurable ((Q : H →L[ℂ] H).adjoint f))

/-- Any `B`-Bessel continuous relay fusion family transforms under `Q : H ≃L[ℂ] H` and
`domainTransformOp Q W Λ` into a `(B * ‖Q‖ ^ 2)`-Bessel family. -/
theorem domainTransform_isContinuousRelayFusionBesselWithBound {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (Q : H ≃L[ℂ] H) :
    IsContinuousRelayFusionBesselWithBound eK (domainTransformSubspace Q W) V
      (domainTransformOp Q W Λ) α μ κ (B * ‖(Q : H →L[ℂ] H)‖ ^ 2) := by
  refine isContinuousRelayFusionBesselWithBound_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel,
    isMeasurableSection_domainTransformOp_apply Q hR.isMeasurableSection_apply
      hR.stronglyMeasurableSubspace,
    stronglyMeasurableSubspace_domainTransformSubspace Q hR.stronglyMeasurableSubspace,
    hR.stronglyMeasurableFiberSubspace, hR.measurable_weight, hR.weight_pos,
    mul_nonneg hR.nonneg (sq_nonneg _), fun f ↦ ?_⟩
  simp_rw [domainTransformOp_starProjection]; refine ⟨hR.integrable _, ?_⟩
  have h1 : ‖(Q : H →L[ℂ] H).adjoint f‖ ≤ ‖(Q : H →L[ℂ] H)‖ * ‖f‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using (Q : H →L[ℂ] H).adjoint.le_opNorm f
  have hadj : ‖(Q : H →L[ℂ] H).adjoint f‖ ^ 2 ≤ ‖(Q : H →L[ℂ] H)‖ ^ 2 * ‖f‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact (hR.integral_le _).trans ((mul_le_mul_of_nonneg_left hadj hR.nonneg).trans_eq (by ring))

/-- On nontrivial `H`, transforming an `(A, B)`-frame by `Q` with `domainTransformOp Q W Λ`
yields bounds `A / ‖Q⁻¹‖ ^ 2` and `B * ‖Q‖ ^ 2`. -/
theorem domainTransform_isContinuousRelayFusionFrameWithBounds [Nontrivial H]
    {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (Q : H ≃L[ℂ] H) :
    IsContinuousRelayFusionFrameWithBounds eK (domainTransformSubspace Q W) V
      (domainTransformOp Q W Λ) α μ κ
      (A / ‖(Q.symm : H →L[ℂ] H)‖ ^ 2) (B * ‖(Q : H →L[ℂ] H)‖ ^ 2) := by
  have hBess := domainTransform_isContinuousRelayFusionBesselWithBound hR.toBessel Q
  have hQinv_pos : 0 < ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 := sq_pos_of_pos (equiv_norm_bounds Q.symm).2
  have hBmul := mul_le_mul_of_nonneg_left (equiv_norm_sq_prod Q) hR.upper_pos.le
  refine isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hBess.sfinite, hBess.isSFiniteKernel,
    hBess.isMeasurableSection_apply, hBess.stronglyMeasurableSubspace,
    hBess.stronglyMeasurableFiberSubspace, hBess.measurable_weight, hBess.weight_pos,
    div_pos hR.lower_pos hQinv_pos, (div_le_iff₀ hQinv_pos).mpr (by nlinarith [hR.le, hBmul]),
    fun f ↦ ⟨hBess.integrable f, ?_, hBess.integral_le f⟩⟩
  simp_rw [domainTransformOp_starProjection]
  exact (by ring : A / ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 * ‖f‖ ^ 2 =
    A * (‖f‖ ^ 2 / ‖(Q.symm : H →L[ℂ] H)‖ ^ 2)).trans_le
    ((mul_le_mul_of_nonneg_left (norm_adjoint_sq_bounds Q f).1 hR.lower_pos.le).trans
      (hR.lower_le _))

/-- Unconditional frame permanence under
`(domainTransformSubspace Q W, V, domainTransformOp Q W Λ, α)`. -/
theorem domainTransform_isContinuousRelayFusionFrame {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    (hR : IsContinuousRelayFusionFrame eK W V Λ α μ κ) (Q : H ≃L[ℂ] H) :
    IsContinuousRelayFusionFrame eK (domainTransformSubspace Q W) V (domainTransformOp Q W Λ)
      α μ κ := by
  obtain ⟨A, B, hR⟩ := isContinuousRelayFusionFrame_iff.mp hR
  rcases subsingleton_or_nontrivial H with _ | hnt
  · have hBess := domainTransform_isContinuousRelayFusionBesselWithBound hR.toBessel Q
    exact isContinuousRelayFusionFrame_iff.mpr ⟨A, B,
      isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hBess.sfinite, hBess.isSFiniteKernel,
        hBess.isMeasurableSection_apply, hBess.stronglyMeasurableSubspace,
        hBess.stronglyMeasurableFiberSubspace, hBess.measurable_weight, hBess.weight_pos,
        hR.lower_pos, hR.le, fun f ↦ by rw [Subsingleton.elim f 0]; simp⟩⟩
  · exact isContinuousRelayFusionFrame_iff.mpr
      ⟨_, _, domainTransform_isContinuousRelayFusionFrameWithBounds hR Q⟩

/-- Analysis-operator identity `T_{R_Q} = T_R ∘L Q^*` for the adapted domain transform. -/
theorem domainTransform_relayAnalysisCLM_eq {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (Q : H ≃L[ℂ] H)
    (hRQ : IsContinuousRelayFusionBesselWithBound eK (domainTransformSubspace Q W) V
      (domainTransformOp Q W Λ) α μ κ B') :
    relayAnalysisCLM heK hRQ = (relayAnalysisCLM heK hR).comp (Q : H →L[ℂ] H).adjoint := by
  ext f; rw [ContinuousLinearMap.comp_apply, relayAnalysisCLM_def, relayAnalysisCLM_def,
    genRelayAnalysisCLM_apply, genRelayAnalysisCLM_apply]
  refine Quotient.sound <| Eventually.of_forall fun p ↦ Subtype.ext ?_
  simp only [coe_genRelaySection, domainTransformOp_starProjection]

/-- Exact frame-operator conjugation `S_{R_Q} = Q ∘L S_R ∘L Q^*`. -/
theorem domainTransform_relayFrameCLM_eq {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (Q : H ≃L[ℂ] H)
    (hRQ : IsContinuousRelayFusionBesselWithBound eK (domainTransformSubspace Q W) V
      (domainTransformOp Q W Λ) α μ κ B') :
    relayFrameCLM heK hRQ =
      (Q : H →L[ℂ] H).comp ((relayFrameCLM heK hR).comp (Q : H →L[ℂ] H).adjoint) := by
  ext f; refine ext_inner_right ℂ fun g ↦ ?_
  rw [inner_relayFrameCLM_left, domainTransform_relayAnalysisCLM_eq heK hR Q hRQ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← inner_relayFrameCLM_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
/-- Normalized `0`-homogeneous adapted relay operator `‖Q‖⁻¹ • (Λ_w ∘ π_{W_w} ∘ Q^*)`. -/
def normalizedDomainTransformOp (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) : H →L[ℂ] K w :=
  ((‖(Q : H →L[ℂ] H)‖⁻¹ : ℝ) : ℂ) • domainTransformOp Q W Λ w

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
/-- Definitional unfolding of `normalizedDomainTransformOp`. -/
theorem normalizedDomainTransformOp_def (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) : normalizedDomainTransformOp Q W Λ w =
    ((‖(Q : H →L[ℂ] H)‖⁻¹ : ℝ) : ℂ) • domainTransformOp Q W Λ w := by rfl

omit [MeasurableSpace Ω] [∀ w, CompleteSpace (K w)] in
@[simp, grind =]
theorem normalizedDomainTransformOp_apply (Q : H ≃L[ℂ] H) (W : Ω → ClosedSubmodule ℂ H)
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) (f : H) : normalizedDomainTransformOp Q W Λ w f =
    ((‖(Q : H →L[ℂ] H)‖⁻¹ : ℝ) : ℂ) • domainTransformOp Q W Λ w f := by rfl

/-- On nontrivial `H`, `normalizedDomainTransformOp Q W Λ` has bounds `A / (‖Q‖^2 * ‖Q⁻¹‖^2)`
and `B` and satisfies `(‖Q‖^2)⁻¹ • (Q ∘L S_R ∘L Q^*) ≤ S ≤ ‖Q⁻¹‖^2 • (Q ∘L S_R ∘L Q^*)`. -/
theorem normalizedDomainTransform_loewner [Nontrivial H] {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (Q : H ≃L[ℂ] H) :
    ∃ hRN : IsContinuousRelayFusionFrameWithBounds eK (domainTransformSubspace Q W) V
        (normalizedDomainTransformOp Q W Λ) α μ κ
        (A / (‖(Q : H →L[ℂ] H)‖ ^ 2 * ‖(Q.symm : H →L[ℂ] H)‖ ^ 2)) B,
      (‖(Q : H →L[ℂ] H)‖ ^ 2)⁻¹ •
          ((Q : H →L[ℂ] H).comp
            ((relayFrameCLM heK hR.toBessel).comp (Q : H →L[ℂ] H).adjoint)) ≤
        relayFrameCLM heK hRN.toBessel ∧
      relayFrameCLM heK hRN.toBessel ≤
        ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 •
          ((Q : H →L[ℂ] H).comp
            ((relayFrameCLM heK hR.toBessel).comp (Q : H →L[ℂ] H).adjoint)) := by
  have hRQ := domainTransform_isContinuousRelayFusionFrameWithBounds hR Q
  have hQ_pos : 0 < ‖(Q : H →L[ℂ] H)‖ := (equiv_norm_bounds Q).2
  have hQsq_pos : 0 < ‖(Q : H →L[ℂ] H)‖ ^ 2 := sq_pos_of_pos hQ_pos
  have hprod := equiv_norm_sq_prod Q
  have hRN : IsContinuousRelayFusionFrameWithBounds eK (domainTransformSubspace Q W) V
      (normalizedDomainTransformOp Q W Λ) α μ κ
      (A / (‖(Q : H →L[ℂ] H)‖ ^ 2 * ‖(Q.symm : H →L[ℂ] H)‖ ^ 2)) B := by
    refine isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hRQ.sfinite, hRQ.isSFiniteKernel,
      fun f ↦ (hRQ.isMeasurableSection_apply f).smul measurable_const,
      hRQ.stronglyMeasurableSubspace, hRQ.stronglyMeasurableFiberSubspace, hRQ.measurable_weight,
      hRQ.weight_pos, div_pos hR.lower_pos (mul_pos hQsq_pos (sq_pos_of_pos
        (equiv_norm_bounds Q.symm).2)), (div_le_self hR.lower_pos.le hprod).trans hR.le,
      fun f ↦ ?_⟩
    have hfun : (fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (normalizedDomainTransformOp Q W Λ p.1
            ((domainTransformSubspace Q W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) =
        fun p : Ω × Ω₁ ↦ (‖(Q : H →L[ℂ] H)‖ ^ 2)⁻¹ * (α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (domainTransformOp Q W Λ p.1
            ((domainTransformSubspace Q W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) := by
      ext p; rw [normalizedDomainTransformOp_apply, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le), mul_pow, inv_pow]; ring
    rw [hfun, integral_const_mul]; refine ⟨(hRQ.integrable f).const_mul _,
      ((mul_le_mul_of_nonneg_left (hRQ.lower_le f) (inv_nonneg.mpr hQsq_pos.le)).trans_eq'
        (by ring)),
      (mul_le_mul_of_nonneg_left (hRQ.le_upper f) (inv_nonneg.mpr hQsq_pos.le)).trans_eq
        (by field_simp [hQsq_pos.ne'])⟩
  let Sconj := (Q : H →L[ℂ] H).comp ((relayFrameCLM heK hR.toBessel).comp (Q : H →L[ℂ] H).adjoint)
  have hS_eq : relayFrameCLM heK hRN.toBessel = (‖(Q : H →L[ℂ] H)‖ ^ 2)⁻¹ • Sconj := by
    ext f; refine ext_inner_right ℂ fun g ↦ ?_
    have hT : ∀ x, relayAnalysisCLM heK hRN.toBessel x =
        ((‖(Q : H →L[ℂ] H)‖⁻¹ : ℝ) : ℂ) • relayAnalysisCLM heK hRQ.toBessel x := fun x ↦ by
      rw [relayAnalysisCLM_def, relayAnalysisCLM_def, genRelayAnalysisCLM_apply,
        genRelayAnalysisCLM_apply, DirectIntegralL2.mk_smul]
      refine Quotient.sound <| Eventually.of_forall fun p ↦ Subtype.ext ?_
      change ((genRelaySection _ V (fun w _ ↦ normalizedDomainTransformOp Q W Λ w) α x p : _) :
        K p.1) = _ • ((genRelaySection _ V (fun w _ ↦ domainTransformOp Q W Λ w) α x p : _) : K p.1)
      rw [coe_genRelaySection, coe_genRelaySection, normalizedDomainTransformOp_apply, map_smul,
        smul_comm ((α p.1 p.2 : ℂ))]
    rw [inner_relayFrameCLM_left, hT, hT, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← inner_relayFrameCLM_left, domainTransform_relayFrameCLM_eq heK hR.toBessel Q hRQ.toBessel]
    change _ * (_ * ⟪Sconj f, g⟫_ℂ) = ⟪(((‖(Q : H →L[ℂ] H)‖ ^ 2)⁻¹ : ℝ) : ℂ) • Sconj f, g⟫_ℂ
    rw [inner_smul_left, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_pow]
  have hsa : IsSelfAdjoint Sconj :=
    (isSelfAdjoint_relayFrameCLM heK hR.toBessel).conj_adjoint (Q : H →L[ℂ] H)
  refine ⟨hRN, ?_⟩; rw [hS_eq]
  refine ⟨le_rfl, loewner_le_of_isSelfAdjoint_re_inner (isSelfAdjoint_realSmul hsa _)
    (isSelfAdjoint_realSmul hsa _) fun x ↦ ?_⟩
  rw [re_inner_realSmul, re_inner_realSmul]
  refine mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀' hQsq_pos).mpr hprod) ?_
  rw [show Sconj = relayFrameCLM heK hRQ.toBessel from
    (domainTransform_relayFrameCLM_eq heK hR.toBessel Q hRQ.toBessel).symm]
  exact (isPositive_relayFrameCLM heK hRQ.toBessel).re_inner_nonneg_left x

/-- Domain unitary specialization: `U : H ≃ₗᵢ[ℂ] H` preserves `(A, B)` under `domainTransformOp`. -/
theorem domainUnitaryTransform_isContinuousRelayFusionFrameWithBounds {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (U : H ≃ₗᵢ[ℂ] H) :
    IsContinuousRelayFusionFrameWithBounds eK
      (domainTransformSubspace U.toContinuousLinearEquiv W) V
      (domainTransformOp U.toContinuousLinearEquiv W Λ) α μ κ A B := by
  let Q : H ≃L[ℂ] H := U.toContinuousLinearEquiv
  have hnorm_adj (f : H) : ‖(Q : H →L[ℂ] H).adjoint f‖ = ‖f‖ := by
    rw [show (Q : H →L[ℂ] H) = (U : H →L[ℂ] H) from ContinuousLinearMap.ext fun _ ↦ rfl,
      U.adjoint_eq_symm]; exact U.symm.norm_map f
  refine isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel,
    isMeasurableSection_domainTransformOp_apply Q hR.isMeasurableSection_apply
      hR.stronglyMeasurableSubspace,
    stronglyMeasurableSubspace_domainTransformSubspace Q hR.stronglyMeasurableSubspace,
    hR.stronglyMeasurableFiberSubspace, hR.measurable_weight, hR.weight_pos, hR.lower_pos, hR.le,
    fun f ↦ ?_⟩
  simp_rw [domainTransformOp_starProjection]; refine ⟨hR.integrable _, ?_, ?_⟩
  · simpa only [hnorm_adj f] using hR.lower_le ((Q : H →L[ℂ] H).adjoint f)
  · simpa only [hnorm_adj f] using hR.le_upper ((Q : H →L[ℂ] H).adjoint f)

/-- **Theorem 3.8 (trivial-relay specialization with unchanged `Λ_w = id_H`)**:
for `K_w = H`, `V_{w,v} = ⊤`, `Λ_w = id_H` on nontrivial `H`, `(Q W_w, ⊤, id_H, α_{w,v})`
has bounds `A / (‖Q‖ ^ 2 * ‖Q⁻¹‖ ^ 2)` and `B * ‖Q⁻¹‖ ^ 2 * ‖Q‖ ^ 2` and satisfies
`(‖Q‖ ^ 2)⁻¹ • (Q ∘L S_R ∘L Q^*) ≤ S_{R_Q} ≤ ‖Q⁻¹‖ ^ 2 • (Q ∘L S_R ∘L Q^*)`. -/
theorem domainTransform_unchanged_id_frame_and_loewner [Nontrivial H]
    {eK : ℕ → ∀ _ : Ω, H} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds (K := fun _ ↦ H) eK W (fun _ _ ↦ ⊤)
      (fun _ ↦ ContinuousLinearMap.id ℂ H) α μ κ A B)
    (Q : H ≃L[ℂ] H) :
    ∃ hRQ : IsContinuousRelayFusionFrameWithBounds (K := fun _ ↦ H) eK
        (domainTransformSubspace Q W) (fun _ _ ↦ ⊤) (fun _ ↦ ContinuousLinearMap.id ℂ H)
        α μ κ (A / (‖(Q : H →L[ℂ] H)‖ ^ 2 * ‖(Q.symm : H →L[ℂ] H)‖ ^ 2))
        (B * ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 * ‖(Q : H →L[ℂ] H)‖ ^ 2),
      (‖(Q : H →L[ℂ] H)‖ ^ 2)⁻¹ •
          ((Q : H →L[ℂ] H).comp
            ((relayFrameCLM heK hR.toBessel).comp (Q : H →L[ℂ] H).adjoint)) ≤
        relayFrameCLM heK hRQ.toBessel ∧
      relayFrameCLM heK hRQ.toBessel ≤
        ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 •
          ((Q : H →L[ℂ] H).comp
            ((relayFrameCLM heK hR.toBessel).comp (Q : H →L[ℂ] H).adjoint)) := by
  let _ : SFinite μ := hR.sfinite; let _ : IsSFiniteKernel κ := hR.isSFiniteKernel
  have hQsq_pos : 0 < ‖(Q : H →L[ℂ] H)‖ ^ 2 := sq_pos_of_pos (equiv_norm_bounds Q).2
  have hQinvsq_pos : 0 < ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 := sq_pos_of_pos (equiv_norm_bounds Q.symm).2
  have hprod := equiv_norm_sq_prod Q
  have hW' := stronglyMeasurableSubspace_domainTransformSubspace Q hR.stronglyMeasurableSubspace
  let gQ (f : H) (p : Ω × Ω₁) : ℝ := α p.1 p.2 ^ 2 *
    ‖((⊤ : ClosedSubmodule ℂ H) : Submodule ℂ H).starProjection (ContinuousLinearMap.id ℂ H
      ((domainTransformSubspace Q W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
  let g0 (f : H) (p : Ω × Ω₁) : ℝ := α p.1 p.2 ^ 2 *
    ‖((⊤ : ClosedSubmodule ℂ H) : Submodule ℂ H).starProjection (ContinuousLinearMap.id ℂ H
      ((W p.1 : Submodule ℂ H).starProjection ((Q : H →L[ℂ] H).adjoint f)))‖ ^ 2
  have hpt_low (f : H) (p : Ω × Ω₁) : g0 f p ≤ ‖(Q : H →L[ℂ] H)‖ ^ 2 * gQ f p := by
    dsimp only [g0, gQ]; simp only [starProjection_top_closed, ContinuousLinearMap.id_apply]
    have hnorm := Q.norm_starProjection_adjoint_apply_le (W p.1 : Submodule ℂ H) f
    rw [DFunLike.congr_fun (starProjection_congr_aux (coe_domainTransformSubspace Q W p.1).symm)
      f] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; rw [mul_pow] at hsq
    nlinarith [sq_nonneg (α p.1 p.2)]
  have hpt_up (f : H) (p : Ω × Ω₁) : gQ f p ≤ ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 * g0 f p := by
    dsimp only [gQ, g0]; simp only [starProjection_top_closed, ContinuousLinearMap.id_apply]
    have hnorm := Q.norm_starProjection_map_apply_le (W p.1 : Submodule ℂ H) f
    rw [DFunLike.congr_fun (starProjection_congr_aux (coe_domainTransformSubspace Q W p.1).symm)
      f] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; rw [mul_pow] at hsq
    nlinarith [sq_nonneg (α p.1 p.2)]
  have hint_Q (f : H) : Integrable (gQ f) (μ ⊗ₘ κ) := by
    refine ((hR.integrable ((Q : H →L[ℂ] H).adjoint f)).const_mul
        (‖(Q.symm : H →L[ℂ] H)‖ ^ 2)).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · dsimp only [gQ]; simp_rw [starProjection_top_closed, ContinuousLinearMap.id_apply]
      exact ((hR.measurable_weight.pow_const 2).stronglyMeasurable.mul ((continuous_pow 2)
        |>.comp_stronglyMeasurable ((hW'.stronglyMeasurable f).comp_measurable
        measurable_fst).norm)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpt_up f p
  have hint_low (f : H) :
      (∫ p, g0 f p ∂(μ ⊗ₘ κ)) ≤ ‖(Q : H →L[ℂ] H)‖ ^ 2 * ∫ p, gQ f p ∂(μ ⊗ₘ κ) := by
    rw [← integral_const_mul]; exact integral_mono (hR.integrable _) ((hint_Q f).const_mul _)
      (hpt_low f)
  have hint_up (f : H) :
      (∫ p, gQ f p ∂(μ ⊗ₘ κ)) ≤ ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 * ∫ p, g0 f p ∂(μ ⊗ₘ κ) := by
    rw [← integral_const_mul]; exact integral_mono (hint_Q f) ((hR.integrable _).const_mul _)
      (hpt_up f)
  have hRQ : IsContinuousRelayFusionFrameWithBounds (K := fun _ ↦ H) eK
      (domainTransformSubspace Q W) (fun _ _ ↦ ⊤) (fun _ ↦ ContinuousLinearMap.id ℂ H)
      α μ κ (A / (‖(Q : H →L[ℂ] H)‖ ^ 2 * ‖(Q.symm : H →L[ℂ] H)‖ ^ 2))
      (B * ‖(Q.symm : H →L[ℂ] H)‖ ^ 2 * ‖(Q : H →L[ℂ] H)‖ ^ 2) := by
    refine isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel,
      hR.isMeasurableSection_apply, hW', hR.stronglyMeasurableFiberSubspace, hR.measurable_weight,
      hR.weight_pos, div_pos hR.lower_pos (mul_pos hQsq_pos hQinvsq_pos),
      by linarith [hR.le, div_le_self hR.lower_pos.le hprod,
        le_mul_of_one_le_right hR.upper_pos.le hprod], fun f ↦ ⟨hint_Q f,
      ((inv_mul_le_iff₀ hQsq_pos).mpr ((mul_le_mul_of_nonneg_left
        (norm_adjoint_sq_bounds Q f).1 hR.lower_pos.le).trans
        ((hR.lower_le _).trans (hint_low f)))).trans_eq' (by ring),
      ((hint_up f).trans (mul_le_mul_of_nonneg_left ((hR.le_upper _).trans
        (mul_le_mul_of_nonneg_left (norm_adjoint_sq_bounds Q f).2 hR.upper_pos.le))
        hQinvsq_pos.le)).trans_eq (by ring)⟩⟩
  have hsa : IsSelfAdjoint
      ((Q : H →L[ℂ] H).comp ((relayFrameCLM heK hR.toBessel).comp (Q : H →L[ℂ] H).adjoint)) :=
    (isSelfAdjoint_relayFrameCLM heK hR.toBessel).conj_adjoint (Q : H →L[ℂ] H)
  refine ⟨hRQ, loewner_le_of_isSelfAdjoint_re_inner (isSelfAdjoint_realSmul hsa _)
      (isSelfAdjoint_relayFrameCLM heK hRQ.toBessel) fun f ↦ ?_,
      loewner_le_of_isSelfAdjoint_re_inner (isSelfAdjoint_relayFrameCLM heK hRQ.toBessel)
        (isSelfAdjoint_realSmul hsa _) fun f ↦ ?_⟩ <;>
    rw [re_inner_realSmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← (Q : H →L[ℂ] H).adjoint_inner_right, re_inner_relayFrameCLM_self,
      re_inner_relayFrameCLM_self]
  · exact (inv_mul_le_iff₀ hQsq_pos).mpr (hint_low f)
  · exact hint_up f

end DomainTransform

/-! ### Fiber Operator Transform (Theorem 3.9) -/

section FiberTransform

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] [∀ w, CompleteSpace (K w)] in
/-- Fiberwise subspace transform `(w, v) ↦ Q_w (V_{w,v})` for `Q_w : K_w ≃L[ℂ] K_w`. -/
def fiberTransformSubspace (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) : ClosedSubmodule ℂ (K w) :=
  ⟨(V w v : Submodule ℂ (K w)).map (Q w : K w →ₗ[ℂ] K w), (Q w).isClosed_map (V w v).isClosed'⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] [∀ w, CompleteSpace (K w)] in
/-- Definitional unfolding of `fiberTransformSubspace`. -/
theorem fiberTransformSubspace_def (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) :
    fiberTransformSubspace Q V w v =
      ⟨(V w v : Submodule ℂ (K w)).map (Q w : K w →ₗ[ℂ] K w),
        (Q w).isClosed_map (V w v).isClosed'⟩ := by rfl

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] [∀ w, CompleteSpace (K w)] in
@[simp, grind =]
theorem coe_fiberTransformSubspace (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) :
    (fiberTransformSubspace Q V w v : Submodule ℂ (K w)) =
      (V w v : Submodule ℂ (K w)).map (Q w : K w →ₗ[ℂ] K w) := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Adapted relay operator `w ↦ (Q_w⁻¹)^* ∘ Λ_w` associated with `Q_w : K_w ≃L[ℂ] K_w`. -/
def fiberTransformOp (Q : ∀ w : Ω, K w ≃L[ℂ] K w) (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) :
    H →L[ℂ] K w :=
  ((Q w).symm : K w →L[ℂ] K w).adjoint.comp (Λ w)

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Definitional unfolding of `fiberTransformOp`. -/
theorem fiberTransformOp_def (Q : ∀ w : Ω, K w ≃L[ℂ] K w) (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) :
    fiberTransformOp Q Λ w = ((Q w).symm : K w →L[ℂ] K w).adjoint.comp (Λ w) := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
@[simp, grind =]
theorem fiberTransformOp_apply (Q : ∀ w : Ω, K w ≃L[ℂ] K w) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (f : H) :
    fiberTransformOp Q Λ w f = ((Q w).symm : K w →L[ℂ] K w).adjoint (Λ w f) := by rfl

/-- Joint fiber-subspace measurability of `fiberTransformSubspace Q V`. -/
theorem stronglyMeasurableFiberSubspace_fiberTransformSubspace {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w)))
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} (hV : StronglyMeasurableFiberSubspace eK V) :
    StronglyMeasurableFiberSubspace eK (fiberTransformSubspace Q V) :=
  stronglyMeasurableFiberSubspace_map_equiv heK Q hQ hV

omit [CompleteSpace H] [MeasurableSpace Ω₁] in
private lemma isMeasurableSection_equiv_symm_adjoint {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w)))
    {s : ∀ w : Ω, K w} (hs : IsMeasurableSection eK s) :
    IsMeasurableSection eK (fun w ↦ ((Q w).symm : K w →L[ℂ] K w).adjoint (s w)) := by
  let S (w : Ω) : K w →L[ℂ] K w :=
    (Q w : K w →L[ℂ] K w).adjoint.comp (Q w : K w →L[ℂ] K w)
  have hS_sa (w : Ω) : IsSelfAdjoint (S w) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hS_meas (u : ∀ w, K w) (hu : IsMeasurableSection eK u) :
      IsMeasurableSection eK (fun w ↦ S w (u w)) :=
    isMeasurableSection_adjoint_of_isMeasurableSection heK hQ (hQ u hu)
  let c₁ (w : Ω) : ℝ := ((‖((Q w).symm : K w →L[ℂ] K w)‖ + 1) ^ 2)⁻¹
  let c₂ (w : Ω) : ℝ := ‖(Q w : K w →L[ℂ] K w)‖ ^ 2 + 1
  have hc₁ (w : Ω) : 0 < c₁ w := by dsimp only [c₁]; positivity
  have hc₁₂ (w : Ω) : c₁ w ≤ c₂ w := by
    have h1 : 0 ≤ ‖((Q w).symm : K w →L[ℂ] K w)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖(Q w : K w →L[ℂ] K w)‖ ^ 2 := sq_nonneg _
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))).trans (by dsimp only [c₂]; linarith)
  have hc₂_meas : Measurable c₂ :=
    ((measurable_opNorm_of_isMeasurableSection (T := fun w ↦ (Q w : K w →L[ℂ] K w)) heK
      hQ).pow_const 2).add_const 1
  have hS_lo (w : Ω) : c₁ w • (1 : K w →L[ℂ] K w) ≤ S w := by
    rw [show c₁ w • (1 : K w →L[ℂ] K w) = (c₁ w : ℂ) • 1 from by ext y; simp]
    refine (ContinuousLinearMap.ofReal_smul_one_le_iff_re_inner (hS_sa w) (c₁ w)).mpr fun x ↦ ?_
    have hre : RCLike.re ⟪S w x, x⟫_ℂ = ‖Q w x‖ ^ 2 := by
      simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, ContinuousLinearEquiv.coe_coe]
      norm_cast
    have hx : ‖x‖ ≤ (‖((Q w).symm : K w →L[ℂ] K w)‖ + 1) * ‖Q w x‖ := by
      calc ‖x‖ = ‖((Q w).symm : K w →L[ℂ] K w) (Q w x)‖ := by simp
        _ ≤ ‖((Q w).symm : K w →L[ℂ] K w)‖ * ‖Q w x‖ := ((Q w).symm : K w →L[ℂ] K w).le_opNorm _
        _ ≤ _ := by nlinarith [norm_nonneg (Q w x)]
    have hx_sq : ‖x‖ ^ 2 ≤ (‖((Q w).symm : K w →L[ℂ] K w)‖ + 1) ^ 2 * ‖Q w x‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hne : ‖((Q w).symm : K w →L[ℂ] K w)‖ + 1 ≠ 0 := by positivity
    rw [hre]; exact (mul_le_mul_of_nonneg_left hx_sq (hc₁ w).le).trans_eq (by
      dsimp only [c₁]; field_simp [hne])
  have hS_hi (w : Ω) : S w ≤ c₂ w • (1 : K w →L[ℂ] K w) := by
    rw [show c₂ w • (1 : K w →L[ℂ] K w) = (c₂ w : ℂ) • 1 from by ext y; simp]
    refine (ContinuousLinearMap.le_ofReal_smul_one_iff_re_inner (hS_sa w) (c₂ w)).mpr fun x ↦ ?_
    have hre : RCLike.re ⟪S w x, x⟫_ℂ = ‖Q w x‖ ^ 2 := by
      simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, ContinuousLinearEquiv.coe_coe]
      norm_cast
    have hx_sq : ‖Q w x‖ ^ 2 ≤ ‖(Q w : K w →L[ℂ] K w)‖ ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow, ContinuousLinearEquiv.coe_coe] using
        pow_le_pow_left₀ (norm_nonneg _) ((Q w : K w →L[ℂ] K w).le_opNorm x) 2
    rw [hre]; exact hx_sq.trans (by dsimp only [c₂]; nlinarith [sq_nonneg ‖x‖])
  have hsymm (u : ∀ w, K w) (hu : IsMeasurableSection eK u) :
      IsMeasurableSection eK (fun w ↦ (Q w).symm (u w)) := by
    have hinv := isMeasurableSection_ringInverse_of_pointwise_bounds heK hS_sa hS_meas hc₁ hc₁₂
      hc₂_meas hS_lo hS_hi
      (isMeasurableSection_adjoint_of_isMeasurableSection (T := fun w ↦ (Q w : K w →L[ℂ] K w))
        heK (fun v hv ↦ by simpa only [ContinuousLinearEquiv.coe_coe] using hQ v hv) hu)
    have heq : (fun w ↦ Ring.inverse (S w) ((Q w : K w →L[ℂ] K w).adjoint (u w))) =
        fun w ↦ (Q w).symm (u w) := by
      ext w
      let u1 : (K w →L[ℂ] K w)ˣ := ⟨(Q w : K w →L[ℂ] K w), ((Q w).symm : K w →L[ℂ] K w),
        (Q w).coe_comp_coe_symm, (Q w).coe_symm_comp_coe⟩
      let ua : (K w →L[ℂ] K w)ˣ := ⟨(Q w : K w →L[ℂ] K w).adjoint,
        ((Q w).symm : K w →L[ℂ] K w).adjoint,
        by rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          (Q w).coe_symm_comp_coe, ContinuousLinearMap.adjoint_id]; rfl,
        by rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          (Q w).coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]; rfl⟩
      rw [← show (ua * u1 : (K w →L[ℂ] K w)ˣ).val = S w from rfl, Ring.inverse_unit]
      change (((((ua * u1)⁻¹ : (K w →L[ℂ] K w)ˣ) * ua : (K w →L[ℂ] K w)ˣ) : K w →L[ℂ] K w))
        (u w) = (Q w).symm (u w)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; rfl
    rwa [heq] at hinv
  exact isMeasurableSection_adjoint_of_isMeasurableSection
    (T := fun w ↦ ((Q w).symm : K w →L[ℂ] K w)) heK
    (fun v hv ↦ by simpa only [ContinuousLinearEquiv.coe_coe] using hsymm v hv) hs

omit [CompleteSpace H] [MeasurableSpace Ω₁] in
/-- Section measurability of `w ↦ fiberTransformOp Q Λ w f` for every `f : H`. -/
theorem isMeasurableSection_fiberTransformOp_apply {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w)))
    {Λ : ∀ w : Ω, H →L[ℂ] K w} (hΛ : ∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) (f : H) :
    IsMeasurableSection eK (fun w ↦ fiberTransformOp Q Λ w f) := by
  simpa only [fiberTransformOp_apply] using
    isMeasurableSection_equiv_symm_adjoint heK Q hQ (hΛ f)

private lemma adjoint_symm_adjoint_cancel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Q : E ≃L[ℂ] E) (y : E) :
    (Q : E →L[ℂ] E).adjoint (((Q.symm : E →L[ℂ] E).adjoint) y) = y := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, Q.coe_symm_comp_coe,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
private lemma norm_fiberTransform_starProjection_le
    (Q : ∀ w : Ω, K w ≃L[ℂ] K w) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (w : Ω) (v : Ω₁) (y : K w) :
    ‖(fiberTransformSubspace Q V w v : Submodule ℂ (K w)).starProjection
        (((Q w).symm : K w →L[ℂ] K w).adjoint y)‖ ≤
      ‖((Q w).symm : K w →L[ℂ] K w)‖ * ‖(V w v : Submodule ℂ (K w)).starProjection y‖ ∧
    ‖(V w v : Submodule ℂ (K w)).starProjection y‖ ≤
      ‖(Q w : K w →L[ℂ] K w)‖ *
        ‖(fiberTransformSubspace Q V w v : Submodule ℂ (K w)).starProjection
          (((Q w).symm : K w →L[ℂ] K w).adjoint y)‖ := by
  have h1 := (Q w).norm_starProjection_map_apply_le (V w v : Submodule ℂ (K w))
    (((Q w).symm : K w →L[ℂ] K w).adjoint y)
  have h2 := (Q w).norm_starProjection_adjoint_apply_le (V w v : Submodule ℂ (K w))
    (((Q w).symm : K w →L[ℂ] K w).adjoint y)
  rw [DFunLike.congr_fun (starProjection_congr_aux (coe_fiberTransformSubspace Q V w v).symm) _,
    adjoint_symm_adjoint_cancel] at h1 h2
  exact ⟨h1, h2⟩

/-- **Theorem 3.9 (general uniformly bounded fiber operator transform)**: on nontrivial `H`, if
`Q : ∀ w, K w ≃L[ℂ] K w` preserves `eK`-measurable sections with uniform bounds `‖Q_w‖ ≤ M₁` and
`‖Q_w⁻¹‖ ≤ M₂`, then `(W, fiberTransformSubspace Q V, fiberTransformOp Q Λ, α)` has bounds
`(A / M₁ ^ 2, B * M₂ ^ 2)`. -/
theorem fiberTransform_isContinuousRelayFusionFrameWithBounds [Nontrivial H]
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B M₁ M₂ : ℝ} (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hQ_bd : ∀ w : Ω, ‖(Q w : K w →L[ℂ] K w)‖ ≤ M₁)
    (hQinv_bd : ∀ w : Ω, ‖((Q w).symm : K w →L[ℂ] K w)‖ ≤ M₂) :
    IsContinuousRelayFusionFrameWithBounds eK W (fiberTransformSubspace Q V)
      (fiberTransformOp Q Λ) α μ κ (A / M₁ ^ 2) (B * M₂ ^ 2) := by
  let _ : SFinite μ := hR.sfinite; let _ : IsSFiniteKernel κ := hR.isSFiniteKernel
  have hne : ∃ w : Ω, Nontrivial (K w) := by
    by_contra hsub; push Not at hsub; obtain ⟨f, hf⟩ := exists_ne (0 : H)
    have hlo := hR.lower_le f
    have hzero : (fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1))
        |>.starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) =
        fun _ ↦ 0 := by
      ext p; let _ := hsub p.1
      rw [Subsingleton.elim ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection _) 0]; simp
    rw [hzero, integral_zero] at hlo
    linarith [mul_pos hR.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hf))]
  obtain ⟨w₀, _⟩ := hne
  have hM : 1 ≤ M₁ * M₂ :=
    (equiv_norm_bounds (Q w₀)).1.trans (mul_le_mul (hQ_bd w₀) (hQinv_bd w₀) (norm_nonneg _) hM₁.le)
  have hV' := stronglyMeasurableFiberSubspace_fiberTransformSubspace heK Q hQ
    hR.stronglyMeasurableFiberSubspace
  have hΛ' := isMeasurableSection_fiberTransformOp_apply heK Q hQ hR.isMeasurableSection_apply
  have hM₁sq : 0 < M₁ ^ 2 := sq_pos_of_pos hM₁
  have hM_sq : 1 ≤ M₁ ^ 2 * M₂ ^ 2 := by
    simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one hM 2
  refine isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel, hΛ',
    hR.stronglyMeasurableSubspace, hV', hR.measurable_weight, hR.weight_pos,
    div_pos hR.lower_pos hM₁sq,
    (div_le_iff₀ hM₁sq).mpr (by nlinarith [hR.le, mul_le_mul_of_nonneg_left hM_sq hR.upper_pos.le]),
    fun f ↦ ?_⟩
  let g (p : Ω × Ω₁) : ℝ := α p.1 p.2 ^ 2 *
    ‖(fiberTransformSubspace Q V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (fiberTransformOp Q Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
  let g0 (p : Ω × Ω₁) : ℝ := α p.1 p.2 ^ 2 *
    ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
  have hpt_up (p : Ω × Ω₁) : g p ≤ M₂ ^ 2 * g0 p := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (((norm_fiberTransform_starProjection_le Q V
      p.1 p.2 (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))).1).trans
      (mul_le_mul_of_nonneg_right (hQinv_bd p.1) (norm_nonneg _))) 2
    rw [mul_pow] at hsq; dsimp only [g, g0]; rw [fiberTransformOp_apply]
    nlinarith [sq_nonneg (α p.1 p.2)]
  have hpt_low (p : Ω × Ω₁) : g0 p ≤ M₁ ^ 2 * g p := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (((norm_fiberTransform_starProjection_le Q V
      p.1 p.2 (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))).2).trans
      (mul_le_mul_of_nonneg_right (hQ_bd p.1) (norm_nonneg _))) 2
    rw [mul_pow] at hsq; dsimp only [g, g0]; rw [fiberTransformOp_apply]
    nlinarith [sq_nonneg (α p.1 p.2)]
  have hint : Integrable g (μ ⊗ₘ κ) := by
    have hs_meas := hV'.isMeasurableSection_starProjection_lift heK
      (isMeasurableSection_liftFiberSeq_apply (Λ := fun w _ ↦ fiberTransformOp Q Λ w)
        (fun x ↦ isMeasurableSection_liftFiberSeq_comp_fst (hΛ' x))
        ((hR.stronglyMeasurableSubspace.stronglyMeasurable f).comp_measurable measurable_fst))
    refine ((hR.integrable f).const_mul (M₂ ^ 2)).mono'
      ((hR.measurable_weight.pow_const 2).mul (((isFundamentalMeasurableSeq_liftFiberSeq
        heK).measurable_norm hs_meas).pow_const 2)).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpt_up p
  refine ⟨hint, ?_, ?_⟩
  · have hmono := integral_mono (hR.integrable f) (hint.const_mul (M₁ ^ 2)) hpt_low
    rw [integral_const_mul] at hmono
    exact ((inv_mul_le_iff₀ hM₁sq).mpr ((hR.lower_le f).trans hmono)).trans_eq' (by ring)
  · have hmono := integral_mono hint ((hR.integrable f).const_mul (M₂ ^ 2)) hpt_up
    rw [integral_const_mul] at hmono
    exact hmono.trans
      ((mul_le_mul_of_nonneg_left (hR.le_upper f) (pow_nonneg hM₂.le 2)).trans_eq (by ring))

/-- Existential-bound version of `fiberTransform_isContinuousRelayFusionFrameWithBounds`,
unconditional for every Hilbert space `H`. -/
theorem fiberTransform_isContinuousRelayFusionFrame {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    (hR : IsContinuousRelayFusionFrame eK W V Λ α μ κ) (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w)))
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hQ_bd : ∀ w : Ω, ‖(Q w : K w →L[ℂ] K w)‖ ≤ M₁)
    (hQinv_bd : ∀ w : Ω, ‖((Q w).symm : K w →L[ℂ] K w)‖ ≤ M₂) :
    IsContinuousRelayFusionFrame eK W (fiberTransformSubspace Q V)
      (fiberTransformOp Q Λ) α μ κ := by
  obtain ⟨A, B, hR⟩ := isContinuousRelayFusionFrame_iff.mp hR
  rcases subsingleton_or_nontrivial H with _ | _
  · exact isContinuousRelayFusionFrame_iff.mpr ⟨A, B,
      isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel,
        isMeasurableSection_fiberTransformOp_apply heK Q hQ hR.isMeasurableSection_apply,
        hR.stronglyMeasurableSubspace, stronglyMeasurableFiberSubspace_fiberTransformSubspace heK Q
          hQ hR.stronglyMeasurableFiberSubspace, hR.measurable_weight, hR.weight_pos,
        hR.lower_pos, hR.le, fun f ↦ by rw [Subsingleton.elim f 0]; simp⟩⟩
  · exact isContinuousRelayFusionFrame_iff.mpr
      ⟨_, _, fiberTransform_isContinuousRelayFusionFrameWithBounds heK hR Q hQ hM₁ hM₂ hQ_bd
        hQinv_bd⟩

/-- **Theorem 3.9 (fiberwise unitary specialization)**: if `Q : ∀ w, K w ≃ₗᵢ[ℂ] K w` preserves
`eK`-measurable sections, `(Q_w V_{w,v}, Q_w ∘ Λ_w)` preserves `(A, B)`. -/
theorem fiberUnitaryTransform_isContinuousRelayFusionFrameWithBounds {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (Q : ∀ w : Ω, K w ≃ₗᵢ[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w))) :
    IsContinuousRelayFusionFrameWithBounds eK W
      (fiberTransformSubspace (fun w ↦ (Q w).toContinuousLinearEquiv) V)
      (fun w ↦ (Q w).toLinearIsometry.toContinuousLinearMap.comp (Λ w)) α μ κ A B := by
  let Qe (w : Ω) : K w ≃L[ℂ] K w := (Q w).toContinuousLinearEquiv
  have hQe_symm_adj (w : Ω) :
      ((Qe w).symm : K w →L[ℂ] K w).adjoint = (Q w : K w →L[ℂ] K w) := by
    rw [show ((Qe w).symm : K w →L[ℂ] K w) = ((Q w).symm : K w →L[ℂ] K w) from rfl,
      (Q w).symm.adjoint_eq_symm]; ext x; rfl
  have hop_eq : fiberTransformOp Qe Λ =
      fun w ↦ (Q w).toLinearIsometry.toContinuousLinearMap.comp (Λ w) := by
    ext w f; rw [fiberTransformOp_apply, hQe_symm_adj w, ContinuousLinearMap.comp_apply]; rfl
  rcases subsingleton_or_nontrivial H with _ | _
  · exact isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel,
      by simpa only [hop_eq] using
        isMeasurableSection_fiberTransformOp_apply heK Qe hQ hR.isMeasurableSection_apply,
      hR.stronglyMeasurableSubspace,
      stronglyMeasurableFiberSubspace_fiberTransformSubspace heK Qe hQ
        hR.stronglyMeasurableFiberSubspace,
      hR.measurable_weight, hR.weight_pos, hR.lower_pos, hR.le,
      fun f ↦ by rw [Subsingleton.elim f 0]; simp⟩
  · simpa only [one_pow, div_one, mul_one, hop_eq] using
      fiberTransform_isContinuousRelayFusionFrameWithBounds heK hR Qe hQ one_pos one_pos
        (fun w ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul]; exact ((Q w).norm_map x).le)
        (fun w ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul]; exact ((Q w).symm.norm_map x).le)

end FiberTransform

/-! ### Genuine-Carrier Erratum Counterexamples (`main.tex:380-456`) -/

section Counterexamples

private lemma integral_count_fintype {ι E : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ι → E) : (∫ i, f i ∂Measure.count) = ∑ i, f i := by
  rw [MeasureTheory.integral_countable Integrable.of_finite]; simp [Measure.real_def, tsum_fintype]

private lemma isFundamentalMeasurableSeq_fin2_const {ι : Type*} [MeasurableSpace ι] :
    IsFundamentalMeasurableSeq (fun (n : ℕ) (_ : ι) ↦
      if n = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
      else EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ measurable_const⟩
  have htop : Submodule.span ℂ (Set.range fun n : ℕ ↦
      if n = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
      else EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [show x = x 0 • (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
        x 1 • (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) from
      PiLp.ext fun i ↦ by fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  dsimp only; rw [htop]; exact dense_univ

private lemma discrete_frame_of_pointwise {H Ω Ω₁ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [DiscreteMeasurableSpace Ω] [DiscreteMeasurableSpace Ω₁] [Countable Ω] [Countable Ω₁]
    {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)]
    [∀ w, CompleteSpace (K w)] {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    [SFinite μ] [IsSFiniteKernel κ] (hα_pos : ∀ w v, 0 < α w v) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B)
    (hbounds : ∀ f : H,
      let g : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1))
        |>.starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
      (∀ᵐ w ∂μ, Integrable (fun v ↦ g (w, v)) (κ w)) ∧
      Integrable (fun w ↦ ∫ v, g (w, v) ∂(κ w)) μ ∧
      A * ‖f‖ ^ 2 ≤ (∫ w, ∫ v, g (w, v) ∂(κ w) ∂μ) ∧
      (∫ w, ∫ v, g (w, v) ∂(κ w) ∂μ) ≤ B * ‖f‖ ^ 2) :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B :=
  (isContinuousRelayFusionFrameWithBounds_iff_iterated heK).mpr
    ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ StronglyMeasurable.of_discrete,
      (stronglyMeasurableFiberSubspace_iff eK V).mpr fun _ _ ↦ Measurable.of_discrete,
      Measurable.of_discrete, hα_pos, hA, hAB, hbounds⟩

private lemma finTwo_orthonormal_frame :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    let eK : ℕ → ∀ _ : Fin 2, ℂ := fun _ _ ↦ 1
    let W : Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fun i ↦ InnerProductSpace.spanSingletonClosed ℂ (e i)
    let V : ∀ _ : Fin 2, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := fun i ↦ innerSL ℂ (e i)
    let α : Fin 2 → Unit → ℝ := fun _ _ ↦ 1
    ∃ heK : IsFundamentalMeasurableSeq eK,
      ∃ hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α
          Measure.count (Kernel.const (Fin 2) (Measure.dirac ())) 1 1,
        relayFrameCLM heK hR.toBessel =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  intro e eK W V Λ α; have heK := isFundamentalMeasurableSeq_const_complex (Fin 2)
  have hproj_eval (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
      Λ i ((W i : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection x) = x i := by
    have h1 := Submodule.inner_starProjection_left_eq_right
      (W i : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (e i) x
    rw [Submodule.starProjection_eq_self_iff.mpr (by
      rw [InnerProductSpace.toSubmodule_spanSingletonClosed]
      exact Submodule.subset_span (Set.mem_singleton _))] at h1
    simpa only [Λ, innerSL_apply_apply, ← h1] using
      (by simp [e, EuclideanSpace.inner_single_left] : ⟪e i, x⟫_ℂ = x i)
  have hR := discrete_frame_of_pointwise heK (fun _ _ ↦ zero_lt_one) one_pos le_rfl
    (μ := Measure.count) (κ := Kernel.const (Fin 2) (Measure.dirac ()))
    (W := W) (V := V) (Λ := Λ) (α := α) fun f ↦ by
      simp_rw [Kernel.const_apply, integral_dirac, α, V, starProjection_top_closed, hproj_eval f,
        one_pow, one_mul]
      refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩ <;>
        rw [integral_count_fintype, (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℂ) f).symm]
  refine ⟨heK, hR, ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_⟩
  rw [inner_relayFrameCLM_left, relayAnalysisCLM_def, genRelayAnalysisCLM_apply,
    genRelayAnalysisCLM_apply, inner_mk_mk, ContinuousLinearMap.id_apply,
    Measure.integral_compProd Integrable.of_finite]
  have hslice : (fun i : Fin 2 ↦ ∫ u : Unit,
      ⟪(genRelaySection W V (fun w _ ↦ Λ w) α f (i, u) : (V i u : Submodule ℂ ℂ)),
        (genRelaySection W V (fun w _ ↦ Λ w) α g (i, u) : (V i u : Submodule ℂ ℂ))⟫_ℂ
      ∂(Kernel.const (Fin 2) (Measure.dirac ()) i)) = fun i ↦ starRingEnd ℂ (f i) * g i := by
    ext i; rw [Kernel.const_apply, integral_dirac]
    change ⟪(genRelaySection W V (fun w _ ↦ Λ w) α f (i, ()) : ℂ),
      (genRelaySection W V (fun w _ ↦ Λ w) α g (i, ()) : ℂ)⟫_ℂ = _
    simp [coe_genRelaySection, V, α, Submodule.starProjection_top, hproj_eval, RCLike.inner_apply,
      mul_comm]
  rw [hslice, integral_count_fintype, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply]; ring

/-- **Erratum Counterexample 1 to Theorem 3.8 (`main.tex:381, 389`)**: leaving `Λ_w` unchanged
in `R_Q = {Q W_w, V_{w,v}, Λ_w, α_{w,v}}` fails even for a `(1, 1)`-Parseval frame on
`EuclideanSpace ℂ (Fin 2)` under coordinate-swap `Q`: `S_{R_Q} = 0`, violating both frame
existence and `(‖Q‖ ^ 2)⁻¹ • (Q ∘L S_R ∘L Q^*) ≤ S_{R_Q}`. -/
theorem counterexample_thm3_8_unchanged_lambda :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    let eK : ℕ → ∀ _ : Fin 2, ℂ := fun _ _ ↦ 1
    let W : Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fun i ↦ InnerProductSpace.spanSingletonClosed ℂ (e i)
    let V : ∀ _ : Fin 2, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := fun i ↦ innerSL ℂ (e i)
    let α : Fin 2 → Unit → ℝ := fun _ _ ↦ 1
    let Q : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv
    ∃ (heK : IsFundamentalMeasurableSeq eK)
      (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α
        Measure.count (Kernel.const (Fin 2) (Measure.dirac ())) 1 1)
      (hRQ_bess : IsContinuousRelayFusionBesselWithBound eK (domainTransformSubspace Q W) V Λ α
        Measure.count (Kernel.const (Fin 2) (Measure.dirac ())) 0),
      relayFrameCLM heK hR.toBessel = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      ¬ IsContinuousRelayFusionFrame eK (domainTransformSubspace Q W) V Λ α
        Measure.count (Kernel.const (Fin 2) (Measure.dirac ())) ∧
      ¬ ((‖(Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2)⁻¹ •
          ((Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
            ((relayFrameCLM heK hR.toBessel).comp
              (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint)) ≤
          relayFrameCLM heK hRQ_bess) := by
  intro e eK W V Λ α Q; obtain ⟨heK, hR, hSR_id⟩ := finTwo_orthonormal_frame
  have hzero_fn (f : EuclideanSpace ℂ (Fin 2)) :
      (fun p : Fin 2 × Unit ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
        (Λ p.1 ((domainTransformSubspace Q W p.1 : Submodule ℂ _).starProjection f))‖ ^ 2) =
      fun _ ↦ 0 := by
    ext ⟨i, u⟩
    have hmem : (domainTransformSubspace Q W i : Submodule ℂ _).starProjection f ∈
        (W i : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).map (Q : _ →ₗ[ℂ] _) := by
      rw [← coe_domainTransformSubspace Q W i]; exact Submodule.starProjection_apply_mem _ _
    obtain ⟨y, hy, hyQ⟩ := Submodule.mem_map.mp hmem
    rw [InnerProductSpace.toSubmodule_spanSingletonClosed] at hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hkill : Λ i ((domainTransformSubspace Q W i : Submodule ℂ _).starProjection f) = 0 := by
      rw [← hyQ, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, map_smul,
        show Q (e i) = e (Equiv.swap (0 : Fin 2) 1 i) from
          EuclideanSpace.piLpCongrLeft_single (Equiv.swap (0 : Fin 2) 1) i (1 : ℂ)]
      change ⟪e i, c • e (Equiv.swap (0 : Fin 2) 1 i)⟫_ℂ = 0
      rw [inner_smul_right, EuclideanSpace.orthonormal_single.2 (by fin_cases i <;> decide),
        mul_zero]
    dsimp only; rw [hkill]; simp
  have hRQ_bess : IsContinuousRelayFusionBesselWithBound eK (domainTransformSubspace Q W) V Λ α
      Measure.count (Kernel.const (Fin 2) (Measure.dirac ())) 0 :=
    isContinuousRelayFusionBesselWithBound_iff.mpr ⟨hR.sfinite, hR.isSFiniteKernel,
      hR.isMeasurableSection_apply,
      stronglyMeasurableSubspace_domainTransformSubspace Q hR.stronglyMeasurableSubspace,
      hR.stronglyMeasurableFiberSubspace, hR.measurable_weight, hR.weight_pos, le_rfl,
      fun f ↦ by rw [hzero_fn f]; exact ⟨integrable_zero _ _ _, by simp⟩⟩
  refine ⟨heK, hR, hRQ_bess, hSR_id, ?_, fun hle ↦ ?_⟩
  · intro hF; obtain ⟨A, B, hF⟩ := isContinuousRelayFusionFrame_iff.mp hF
    have hlo := hF.lower_le (e 0)
    rw [hzero_fn (e 0), integral_zero, show ‖e 0‖ = 1 by simp [e], one_pow, mul_one] at hlo
    linarith [hF.lower_pos]
  · have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_left (e 0)
    have hSRQ_zero : relayFrameCLM heK hRQ_bess (e 0) = 0 := by
      refine ext_inner_right ℂ fun y ↦ ?_; rw [inner_zero_left, inner_relayFrameCLM_left]
      have h0 : ‖relayAnalysisCLM heK hRQ_bess (e 0)‖ ^ 2 = 0 := by
        rw [norm_relayAnalysisCLM_sq, hzero_fn (e 0), integral_zero]
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h0), inner_zero_left]
    have he0_iso : ‖(Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint
        (e 0)‖ = 1 := by
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
      have hQU : (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = U :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rw [hQU, U.adjoint_eq_symm]; change ‖U.symm (e 0)‖ = 1; rw [U.symm.norm_map]; simp [e]
    rw [sub_apply, hSRQ_zero, zero_sub, inner_neg_left, map_neg, re_inner_realSmul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSR_id,
      ContinuousLinearMap.id_apply, ← ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq, he0_iso, one_pow, mul_one] at hpos
    linarith [inv_pos.mpr (sq_pos_of_pos (equiv_norm_bounds Q).2)]

private def diag21Equiv : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let Qmap := ((2 : ℂ) • (EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)).smulRight e0 +
    (EuclideanSpace.proj 1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).smulRight e1
  let Qinv := ((2⁻¹ : ℂ) • (EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)).smulRight
    e0 + (EuclideanSpace.proj 1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).smulRight e1
  ContinuousLinearEquiv.equivOfInverse Qmap Qinv
    (fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [Qmap, Qinv, e0, e1])
    (fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [Qmap, Qinv, e0, e1])

private lemma diag21Equiv_props :
    (∀ x, diag21Equiv x 0 = 2 * x 0 ∧ diag21Equiv x 1 = x 1) ∧
    (∀ x, diag21Equiv.symm x 0 = 2⁻¹ * x 0 ∧ diag21Equiv.symm x 1 = x 1) ∧
    (diag21Equiv : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint =
      (diag21Equiv : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
    ‖(diag21Equiv.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  have hc (x : EuclideanSpace ℂ (Fin 2)) : diag21Equiv x 0 = 2 * x 0 ∧ diag21Equiv x 1 = x 1 := by
    simp [diag21Equiv, ContinuousLinearMap.smulRight_apply]
  have hs (x : EuclideanSpace ℂ (Fin 2)) :
      diag21Equiv.symm x 0 = 2⁻¹ * x 0 ∧ diag21Equiv.symm x 1 = x 1 := by
    simp [diag21Equiv, ContinuousLinearMap.smulRight_apply]
  refine ⟨hc, hs, ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_,
      le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ContinuousLinearEquiv.coe_coe, (hc x).1, (hc x).2, (hc y).1, (hc y).2,
      RCLike.inner_apply, map_mul, Complex.conj_ofNat]; ring
  · rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℂ) (diag21Equiv.symm x)
    have h2 := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℂ) x
    simp only [Fin.sum_univ_two, (hs x).1, (hs x).2, norm_mul, mul_pow,
      show ‖(2⁻¹ : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by norm_num] at h1
    simp only [Fin.sum_univ_two] at h2; change ‖diag21Equiv.symm x‖ ^ 2 ≤ ‖x‖ ^ 2
    linarith [sq_nonneg ‖x 0‖]
  · let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have h1 := (diag21Equiv.symm :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).le_opNorm e1
    have hQe1 : diag21Equiv.symm e1 = e1 := PiLp.ext fun i ↦ by
      change diag21Equiv.symm e1 i = e1 i; fin_cases i <;> simp [(hs e1).1, (hs e1).2, e1]
    change ‖diag21Equiv.symm e1‖ ≤ _ at h1; rwa [hQe1, show ‖e1‖ = 1 by simp [e1], mul_one] at h1

private lemma domainTransformSubspace_spanSingleton_norm_sq {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Q : E ≃L[ℂ] E) (W : Ω → ClosedSubmodule ℂ E)
    {w : Ω} {v : E} (hW : W w = InnerProductSpace.spanSingletonClosed ℂ v)
    (g : E) (hv : Q v ≠ 0) :
    ‖(domainTransformSubspace Q W w : Submodule ℂ E).starProjection g‖ ^ 2 =
      ‖⟪Q v, g⟫_ℂ‖ ^ 2 / ‖Q v‖ ^ 2 := by
  have hsub : (domainTransformSubspace Q W w : Submodule ℂ E) =
      (InnerProductSpace.spanSingletonClosed ℂ (Q v) : Submodule ℂ E) := by
    rw [coe_domainTransformSubspace, hW, InnerProductSpace.toSubmodule_spanSingletonClosed,
      InnerProductSpace.toSubmodule_spanSingletonClosed, Submodule.map_span, Set.image_singleton]
    rfl
  rw [DFunLike.congr_fun (starProjection_congr_aux hsub) g]
  exact starProjection_spanSingleton_norm_sq (Q v) g hv

/-- **Erratum Counterexample 2 to Theorem 3.8 (`main.tex:425-426`)**: `main.tex:425-426` prints
`S_{R_Q}` instead of `S_R` on the RHS. On `EuclideanSpace ℂ (Fin 2)` with `Q = diag(2, 1)`, the
corrected inequality `S_{R_Q} ≤ ‖Q⁻¹‖^2 Q S_R Q^*` holds while `S_{R_Q} ≤ ‖Q⁻¹‖^2 Q S_{R_Q} Q^*`
fails (`97 > 20` at `f = (1, 4)`). -/
theorem counterexample_thm3_8_printed_rhs_self_ref :
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    let v0 : EuclideanSpace ℂ (Fin 2) := -e0 + e1
    let W : Fin 3 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fun i ↦ if i = 0 then InnerProductSpace.spanSingletonClosed ℂ e0 else
        if i = 1 then InnerProductSpace.spanSingletonClosed ℂ e1 else
        InnerProductSpace.spanSingletonClosed ℂ v0
    let α : Fin 3 → Unit → ℝ := fun i _ ↦ if i = 2 then 10 else 1
    ∃ (Q : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2))
      (eK : ℕ → ∀ _ : Fin 3, EuclideanSpace ℂ (Fin 2))
      (heK : IsFundamentalMeasurableSeq eK)
      (hR : IsContinuousRelayFusionFrameWithBounds (K := fun _ ↦ EuclideanSpace ℂ (Fin 2)) eK W
        (fun _ _ ↦ ⊤) (fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) α
        Measure.count (Kernel.const (Fin 3) (Measure.dirac ())) 1 101)
      (hRQ : IsContinuousRelayFusionFrameWithBounds (K := fun _ ↦ EuclideanSpace ℂ (Fin 2)) eK
        (domainTransformSubspace Q W) (fun _ _ ↦ ⊤)
        (fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) α
        Measure.count (Kernel.const (Fin 3) (Measure.dirac ()))
        (1 / (‖(Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 *
          ‖(Q.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2))
        (101 * ‖(Q.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 *
          ‖(Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2)),
      (∀ x : EuclideanSpace ℂ (Fin 2), Q x 0 = 2 * x 0 ∧ Q x 1 = x 1) ∧
      relayFrameCLM heK hRQ.toBessel ≤
        ‖(Q.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 •
          ((Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
            ((relayFrameCLM heK hR.toBessel).comp
              (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint)) ∧
      ¬ (relayFrameCLM heK hRQ.toBessel ≤
        ‖(Q.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 •
          ((Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
            ((relayFrameCLM heK hRQ.toBessel).comp
              (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint))) := by
  intro e0 e1 v0 W α; obtain ⟨hc, _, hadj, hnorm_symm⟩ := diag21Equiv_props
  let eK : ℕ → ∀ _ : Fin 3, EuclideanSpace ℂ (Fin 2) := fun n _ ↦ if n = 0 then e0 else e1
  have heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_fin2_const
  have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrArg (fun x : _ ↦ x 0) h
  have he1_ne : e1 ≠ 0 := fun h ↦ by simpa [e1] using congrArg (fun x : _ ↦ x 1) h
  have hR : IsContinuousRelayFusionFrameWithBounds (K := fun _ ↦ EuclideanSpace ℂ (Fin 2)) eK W
      (fun _ _ ↦ ⊤) (fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) α
      Measure.count (Kernel.const (Fin 3) (Measure.dirac ())) 1 101 :=
    discrete_frame_of_pointwise heK (fun i _ ↦ by fin_cases i <;> simp [α]) one_pos
      (by norm_num) fun f ↦ by
    have h01 : ‖(W 0 : Submodule ℂ _).starProjection f‖ ^ 2 +
        ‖(W 1 : Submodule ℂ _).starProjection f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [show W 0 = InnerProductSpace.spanSingletonClosed ℂ e0 from rfl,
        show W 1 = InnerProductSpace.spanSingletonClosed ℂ e1 from rfl,
        starProjection_spanSingleton_norm_sq e0 f he0_ne,
        starProjection_spanSingleton_norm_sq e1 f he1_ne]
      simpa only [Fin.sum_univ_two, show ‖e0‖ = 1 by simp [e0], show ‖e1‖ = 1 by simp [e1],
        one_pow, div_one, show ‖⟪e0, f⟫_ℂ‖ = ‖f 0‖ by simp [e0, EuclideanSpace.inner_single_left],
        show ‖⟪e1, f⟫_ℂ‖ = ‖f 1‖ by simp [e1, EuclideanSpace.inner_single_left]] using
        (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℂ) f).symm
    have h2 : ‖(W 2 : Submodule ℂ _).starProjection f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((InnerProductSpace.spanSingletonClosed ℂ v0 : _).norm_starProjection_apply_le f) 2
    have hsum : (∑ i : Fin 3, ∫ u : Unit, α i u ^ 2 *
        ‖((⊤ : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) : Submodule ℂ _).starProjection
          (ContinuousLinearMap.id ℂ _ ((W i : Submodule ℂ _).starProjection f))‖ ^ 2
        ∂(Kernel.const (Fin 3) (Measure.dirac ()) i)) =
        ‖(W 0 : Submodule ℂ _).starProjection f‖ ^ 2 + ‖(W 1 : Submodule ℂ _).starProjection f‖ ^ 2
          + 100 * ‖(W 2 : Submodule ℂ _).starProjection f‖ ^ 2 := by
      rw [Fin.sum_univ_three]
      simp only [Kernel.const_apply, integral_dirac, α, starProjection_top_closed,
        ContinuousLinearMap.id_apply]; norm_num
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩ <;>
      · rw [integral_count_fintype, hsum, h01]
        linarith [sq_nonneg ‖(W 2 : Submodule ℂ _).starProjection f‖]
  obtain ⟨hRQ, _, hcorr⟩ := domainTransform_unchanged_id_frame_and_loewner heK hR diag21Equiv
  refine ⟨diag21Equiv, eK, heK, hR, hRQ, hc, hcorr, fun hwrong ↦ ?_⟩
  have hnorm2 (x : EuclideanSpace ℂ (Fin 2)) : ‖diag21Equiv x‖ ^ 2 = 4 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    have h := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℂ) (diag21Equiv x)
    simp only [Fin.sum_univ_two, (hc x).1, (hc x).2, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow] at h; linarith
  have hn0 : ‖diag21Equiv e0‖ ^ 2 = 4 := by rw [hnorm2]; simp [e0]
  have hn1 : ‖diag21Equiv e1‖ ^ 2 = 1 := by rw [hnorm2]; simp [e1]
  have hn2 : ‖diag21Equiv v0‖ ^ 2 = 5 := by rw [hnorm2]; simp [v0, e0, e1]; norm_num
  have hRQ_quad (g : EuclideanSpace ℂ (Fin 2)) :
      RCLike.re ⟪relayFrameCLM heK hRQ.toBessel g, g⟫_ℂ =
        ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 + 20 * ‖-(2 * g 0) + g 1‖ ^ 2 := by
    let _ : SFinite (Measure.count : Measure (Fin 3)) := inferInstance
    let _ : IsSFiniteKernel (Kernel.const (Fin 3) (Measure.dirac ())) := inferInstance
    have hQ_in (u : EuclideanSpace ℂ (Fin 2)) : ⟪diag21Equiv u, g⟫_ℂ = ⟪u, diag21Equiv g⟫_ℂ := by
      change ⟪(diag21Equiv : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) u, g⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]; rfl
    rw [re_inner_relayFrameCLM_self, Measure.integral_compProd (hRQ.toBessel.integrable g)]
    simp_rw [Kernel.const_apply, integral_dirac, integral_count_fintype, Fin.sum_univ_three,
      starProjection_top_closed, ContinuousLinearMap.id_apply]
    rw [domainTransformSubspace_spanSingleton_norm_sq diag21Equiv W rfl g
          (fun h ↦ by rw [h, norm_zero] at hn0; norm_num at hn0),
      domainTransformSubspace_spanSingleton_norm_sq diag21Equiv W rfl g
          (fun h ↦ by rw [h, norm_zero] at hn1; norm_num at hn1),
      domainTransformSubspace_spanSingleton_norm_sq diag21Equiv W rfl g
          (fun h ↦ by rw [h, norm_zero] at hn2; norm_num at hn2),
      hn0, hn1, hn2, hQ_in e0, hQ_in e1, hQ_in v0,
      show ⟪e0, diag21Equiv g⟫_ℂ = 2 * g 0 by simp [e0, EuclideanSpace.inner_single_left, (hc g).1],
      show ⟪e1, diag21Equiv g⟫_ℂ = g 1 by simp [e1, EuclideanSpace.inner_single_left, (hc g).2],
      show ⟪v0, diag21Equiv g⟫_ℂ = -(2 * g 0) + g 1 by
        simp [v0, e0, e1, inner_add_left, inner_neg_left, EuclideanSpace.inner_single_left,
          (hc g).1, (hc g).2],
      norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]
    simp [α]; ring
  let f : EuclideanSpace ℂ (Fin 2) := e0 + (4 : ℂ) • e1
  have hfc : f 0 = 1 ∧ f 1 = 4 := by simp [f, e0, e1]
  have hle_f := (ContinuousLinearMap.le_def.mp hwrong).re_inner_nonneg_left f
  rw [sub_apply, inner_sub_left, map_sub, sub_nonneg, re_inner_realSmul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← (diag21Equiv : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint_inner_right,
    hadj, ContinuousLinearEquiv.coe_coe, hRQ_quad f, hRQ_quad (diag21Equiv f),
    (hc f).1, (hc f).2, hfc.1, hfc.2, hnorm_symm] at hle_f
  norm_num at hle_f

/-- **Erratum Counterexample 1 to Theorem 3.9 (`main.tex:429, 434`)**: leaving `Λ_w` unchanged
in `(W_w, Q_w V_{w,v}, Λ_w, α_{w,v})` fails even on `H = ℂ`, `Ω = Ω₁ = Unit`, and a single
fiberwise unitary swap `Q ()`: `P_{Q V} (Λ f) = 0`, so `(W, Q V, Λ, α)` is not a frame. -/
theorem counterexample_thm3_9_unchanged_lambda :
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    let eK : ℕ → ∀ _ : Unit, EuclideanSpace ℂ (Fin 2) := fun n _ ↦ if n = 0 then e0 else e1
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fun _ _ ↦ InnerProductSpace.spanSingletonClosed ℂ e0
    let Λ : ∀ _ : Unit, ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ (ContinuousLinearMap.id ℂ ℂ).smulRight e0
    let α : Unit → Unit → ℝ := fun _ _ ↦ 1
    let Q : ∀ _ : Unit, EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv
    IsFundamentalMeasurableSeq eK ∧
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α
          (Measure.dirac ()) (Kernel.const Unit (Measure.dirac ())) 1 1 ∧
      ¬ IsContinuousRelayFusionFrame eK W (fiberTransformSubspace Q V) Λ α
          (Measure.dirac ()) (Kernel.const Unit (Measure.dirac ())) := by
  intro e0 e1 eK W V Λ α Q
  have heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_fin2_const
  refine ⟨heK, discrete_frame_of_pointwise heK (fun _ _ ↦ zero_lt_one) one_pos le_rfl
    (μ := Measure.dirac ()) (κ := Kernel.const Unit (Measure.dirac ()))
    (W := W) (V := V) (Λ := Λ) (α := α) fun f ↦ ?_, fun hF ↦ ?_⟩
  · have hproj : (V () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection
        (Λ () ((W () : Submodule ℂ ℂ).starProjection f)) = f • e0 := by
      rw [starProjection_top_closed, show Λ () f = f • e0 from rfl,
        Submodule.starProjection_eq_self_iff, InnerProductSpace.toSubmodule_spanSingletonClosed]
      exact Submodule.smul_mem _ f (Submodule.subset_span (Set.mem_singleton _))
    simp only [Kernel.const_apply, integral_dirac, α, one_pow, one_mul, hproj, norm_smul,
      show ‖e0‖ = 1 by simp [e0], mul_one]
    exact ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, Integrable.of_finite, le_rfl, le_rfl⟩
  · obtain ⟨A, B, hF⟩ := isContinuousRelayFusionFrame_iff.mp hF; have hlo := hF.lower_le (1 : ℂ)
    have hkill : (fiberTransformSubspace Q V () () : Submodule ℂ _).starProjection
        (Λ () ((W () : Submodule ℂ ℂ).starProjection (1 : ℂ))) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
      rintro y hy; rw [coe_fiberTransformSubspace] at hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
      rw [InnerProductSpace.toSubmodule_spanSingletonClosed] at hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, map_smul,
        show Q () e0 = e1 from
          EuclideanSpace.piLpCongrLeft_single (Equiv.swap (0 : Fin 2) 1) 0 (1 : ℂ),
        starProjection_top_closed]
      simp only [Λ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
        inner_smul_right]
      rw [show ⟪e0, e1⟫_ℂ = 0 from
        EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero]
    have hzero : (fun p : Unit × Unit ↦ α p.1 p.2 ^ 2 *
        ‖(fiberTransformSubspace Q V p.1 p.2 : Submodule ℂ _).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection (1 : ℂ)))‖ ^ 2) = fun _ ↦ 0 := by
      ext ⟨⟨⟩, ⟨⟩⟩; dsimp only [α]; rw [hkill]; simp
    rw [hzero, integral_zero, norm_one, one_pow, mul_one] at hlo; linarith [hF.lower_pos]

private def posScaleEquiv (c : ℝ) (hc : 0 < c) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse ((c : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (((c⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (fun x ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul])
    (fun x ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul])

private lemma posScaleEquiv_props (c : ℝ) (hc : 0 < c) :
    ((posScaleEquiv c hc).symm : ℂ →L[ℂ] ℂ).adjoint = ((posScaleEquiv c hc).symm : ℂ →L[ℂ] ℂ) ∧
    ‖(posScaleEquiv c hc : ℂ →L[ℂ] ℂ)‖ = c ∧ ‖((posScaleEquiv c hc).symm : ℂ →L[ℂ] ℂ)‖ = c⁻¹ := by
  have hnorm (d : ℝ) (hd : 0 < d) : ‖(posScaleEquiv d hd : ℂ →L[ℂ] ℂ)‖ = d := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hd.le fun x ↦ ?_) ?_
    · change ‖(d : ℂ) * x‖ ≤ d * ‖x‖; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    · have h1 : ‖(posScaleEquiv d hd : ℂ →L[ℂ] ℂ) 1‖ = d := by
        change ‖(d : ℂ) * 1‖ = d; rw [mul_one, Complex.norm_real, Real.norm_of_nonneg hd.le]
      have h := (posScaleEquiv d hd : ℂ →L[ℂ] ℂ).le_opNorm 1; rwa [h1, norm_one, mul_one] at h
  refine ⟨ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_, hnorm c hc, ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, ((c⁻¹ : ℝ) : ℂ) * y⟫_ℂ = ⟪((c⁻¹ : ℝ) : ℂ) * x, y⟫_ℂ
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  · rw [show ((posScaleEquiv c hc).symm : ℂ →L[ℂ] ℂ) =
      (posScaleEquiv c⁻¹ (inv_pos.mpr hc) : ℂ →L[ℂ] ℂ) from ContinuousLinearMap.ext fun _ ↦ rfl]
    exact hnorm c⁻¹ (inv_pos.mpr hc)

private lemma natLpTwo_frame :
    IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ)) ∧
      IsContinuousRelayFusionFrameWithBounds (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ))
        (fun _ ↦ ⊤) (fun _ _ ↦ ⊤) (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n)
        (fun _ _ ↦ (1 : ℝ)) Measure.count (Kernel.const ℕ (Measure.dirac ())) 1 1 := by
  have heK := isFundamentalMeasurableSeq_const_complex ℕ
  refine ⟨heK, discrete_frame_of_pointwise heK (fun _ _ ↦ zero_lt_one) one_pos le_rfl
    (μ := Measure.count) (κ := Kernel.const ℕ (Measure.dirac ())) (W := fun _ ↦ ⊤)
    (V := fun _ _ ↦ ⊤) (Λ := fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n)
    (α := fun _ _ ↦ (1 : ℝ)) fun f ↦ ?_⟩
  have hinner_int (n : ℕ) : (∫ u : Unit, (1 : ℝ) ^ 2 *
      ‖((⊤ : ClosedSubmodule ℂ ℂ) : Submodule ℂ ℂ).starProjection
        (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
          (((⊤ : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : Submodule ℂ _).starProjection f))‖
        ^ 2 ∂Kernel.const ℕ (Measure.dirac ()) n) = ‖f n‖ ^ 2 := by
    rw [Kernel.const_apply, integral_dirac, starProjection_top_closed, starProjection_top_closed]
    change (1 : ℝ) ^ 2 * ‖f n‖ ^ 2 = _; simp
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have htsum : (∑' n : ℕ, ‖f n‖ ^ 2) = ‖f‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  have hint_outer : Integrable (fun n : ℕ ↦ ‖f n‖ ^ 2) Measure.count :=
    integrable_count_iff.mpr (by
      simpa [Real.norm_of_nonneg (sq_nonneg _), h2, Real.rpow_two] using
        (lp.memℓp f).summable (by rw [h2]; positivity))
  simp_rw [hinner_int]
  refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, hint_outer, ?_, ?_⟩ <;>
    · rw [MeasureTheory.integral_countable hint_outer]
      simp_rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      rw [htsum, one_mul]

/-- **Erratum Counterexample 2 to Theorem 3.9 (`main.tex:442`)**: over `Ω = ℕ`, even with
`‖Q_n⁻¹‖ ≤ 1` and adapted `fiberTransformOp Q Λ`, unbounded `‖Q_n‖ = n + 1`
(`⨅ n, (‖Q_n‖ ^ 2)⁻¹ = 0`) destroys the lower frame bound. -/
theorem counterexample_thm3_9_unbounded_Q_no_lower_bound :
    ∃ Q : ∀ _ : ℕ, ℂ ≃L[ℂ] ℂ,
      IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ)) ∧
      (∀ (n : ℕ) (x : ℂ), Q n x = (((n : ℝ) + 1 : ℝ) : ℂ) * x) ∧
      IsContinuousRelayFusionFrameWithBounds (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ))
          (fun _ ↦ ⊤) (fun _ _ ↦ ⊤) (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n)
          (fun _ _ ↦ (1 : ℝ)) Measure.count (Kernel.const ℕ (Measure.dirac ())) 1 1 ∧
      (∀ n : ℕ, ‖((Q n).symm : ℂ →L[ℂ] ℂ)‖ ≤ 1) ∧
      (⨅ n : ℕ, (‖(Q n : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹) = 0 ∧
      ¬ IsContinuousRelayFusionFrame (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ)) (fun _ ↦ ⊤)
          (fiberTransformSubspace Q (fun _ _ ↦ ⊤))
          (fiberTransformOp Q (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n))
          (fun _ _ ↦ (1 : ℝ)) Measure.count (Kernel.const ℕ (Measure.dirac ())) := by
  obtain ⟨heK, hR⟩ := natLpTwo_frame
  let Q : ∀ n : ℕ, ℂ ≃L[ℂ] ℂ := fun n ↦ posScaleEquiv ((n : ℝ) + 1) (by positivity)
  have hinv_tend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [one_div, inv_pow, show (0 : ℝ) ^ 2 = 0 by norm_num] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0)).pow 2
  refine ⟨Q, heK, fun _ _ ↦ rfl, hR, fun n ↦ ?_, ?_, fun hF ↦ ?_⟩
  · rw [(posScaleEquiv_props _ _).2.2]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · refine le_antisymm ?_ (le_ciInf fun n ↦ by positivity)
    have ht : Tendsto (fun n : ℕ ↦ (‖(Q n : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹) atTop (𝓝 0) := by
      simp_rw [Q, (posScaleEquiv_props _ _).2.1]; exact hinv_tend
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun n ↦
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ by positivity⟩ n)
  · obtain ⟨A, B, hF⟩ := isContinuousRelayFusionFrame_iff.mp hF
    have hbound_N (N : ℕ) : A ≤ ((N + 1 : ℝ) ^ 2)⁻¹ := by
      let fN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N (1 : ℂ)
      have hlo := hF.lower_le fN; rw [show A * ‖fN‖ ^ 2 = A by simp [fN, lp.norm_single]] at hlo
      let _ : SFinite (Measure.count : Measure ℕ) := inferInstance
      let _ : IsSFiniteKernel (Kernel.const ℕ (Measure.dirac ())) := inferInstance
      rw [Measure.integral_compProd (hF.toBessel.integrable fN)] at hlo
      let g : ℕ → ℝ := fun n ↦ ∫ u : Unit, (1 : ℝ) ^ 2 *
        ‖(fiberTransformSubspace Q (fun _ _ ↦ ⊤) n u : Submodule ℂ ℂ).starProjection
          (fiberTransformOp Q (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n) n
            (((⊤ : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : Submodule ℂ _).starProjection
              fN))‖ ^ 2 ∂Kernel.const ℕ (Measure.dirac ()) n
      have hle_N : g N ≤ ((N + 1 : ℝ) ^ 2)⁻¹ := by
        dsimp only [g, Q]
        rw [Kernel.const_apply, integral_dirac, one_pow, one_mul, starProjection_top_closed,
          fiberTransformOp_apply, (posScaleEquiv_props _ _).1]
        refine (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
          |>.trans_eq ?_)
        rw [show lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 N fN = 1 from
          lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 N 1]
        change ‖((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * 1‖ ^ 2 = _
        rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
      have hslice : g = Set.indicator {N} (fun _ ↦ g N) := by
        ext n; by_cases hn : n = N
        · subst hn; simp
        · dsimp only [g]; rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hn)]
          have hfNn : lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n fN = 0 :=
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 N 1 hn
          simp only [fiberTransformOp_apply, starProjection_top_closed, hfNn, map_zero, norm_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, integral_zero]
      change A ≤ ∫ n, g n ∂Measure.count at hlo
      rw [hslice, integral_indicator_const _ (measurableSet_singleton N), Measure.real_def,
        Measure.count_singleton, ENNReal.toReal_one, one_smul] at hlo; exact hlo.trans hle_N
    linarith [ge_of_tendsto hinv_tend (Eventually.of_forall hbound_N), hF.lower_pos]

/-- **Erratum Counterexample 3 to Theorem 3.9 (`main.tex:450, 454`)**: over `Ω = ℕ`, even with
`‖Q_n‖ ≤ 1`, unbounded `‖Q_n⁻¹‖ = n + 1` makes `fiberTransformOp Q Λ` fail Bessel
(`f = (1 / (n + 1))_n ∈ ℓ²(ℕ)`). -/
theorem counterexample_thm3_9_unbounded_Qinv_not_bessel :
    ∃ Q : ∀ _ : ℕ, ℂ ≃L[ℂ] ℂ,
      IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ)) ∧
      (∀ (n : ℕ) (x : ℂ), Q n x = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x) ∧
      IsContinuousRelayFusionFrameWithBounds (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ))
          (fun _ ↦ ⊤) (fun _ _ ↦ ⊤) (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n)
          (fun _ _ ↦ (1 : ℝ)) Measure.count (Kernel.const ℕ (Measure.dirac ())) 1 1 ∧
      (∀ n : ℕ, ‖(Q n : ℂ →L[ℂ] ℂ)‖ ≤ 1) ∧
      ¬ BddAbove (Set.range fun n : ℕ ↦ ‖((Q n).symm : ℂ →L[ℂ] ℂ)‖) ∧
      ¬ IsContinuousRelayFusionBessel (fun (_ : ℕ) (_ : ℕ) ↦ (1 : ℂ)) (fun _ ↦ ⊤)
          (fiberTransformSubspace Q (fun _ _ ↦ ⊤))
          (fiberTransformOp Q (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n))
          (fun _ _ ↦ (1 : ℝ)) Measure.count (Kernel.const ℕ (Measure.dirac ())) := by
  obtain ⟨heK, hR⟩ := natLpTwo_frame
  let Q : ∀ n : ℕ, ℂ ≃L[ℂ] ℂ := fun n ↦ posScaleEquiv ((n : ℝ) + 1)⁻¹ (by positivity)
  refine ⟨Q, heK, fun _ _ ↦ rfl, hR, fun n ↦ ?_, ?_, fun hB ↦ ?_⟩
  · rw [(posScaleEquiv_props _ _).2.1]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · rintro ⟨M, hM⟩; obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := hM ⟨n, rfl⟩; dsimp only at hle
    rw [(posScaleEquiv_props _ _).2.2, inv_inv] at hle; linarith
  · obtain ⟨B, hB⟩ := isContinuousRelayFusionBessel_iff.mp hB
    let a : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖ ^ (2 : ℝ≥0∞).toReal) := by
      refine ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
        Nat.succ_injective).congr fun n ↦ ?_
      simp only [a, ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹), inv_pow, Function.comp]
      norm_cast
    let f : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨a, (memℓp_gen_iff (by norm_num)).mpr ha_sum⟩
    have hint := ((isContinuousRelayFusionBesselWithBound_iff_iterated heK).mp hB).2.2.2.2.2.2.2.2
      f |>.2.1
    have hconst : (fun n : ℕ ↦ ∫ u : Unit, (1 : ℝ) ^ 2 *
        ‖(fiberTransformSubspace Q (fun _ _ ↦ ⊤) n u : Submodule ℂ ℂ).starProjection
          (fiberTransformOp Q (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n) n
            (((⊤ : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : Submodule ℂ _).starProjection
              f))‖ ^ 2 ∂Kernel.const ℕ (Measure.dirac ()) n) = fun _ ↦ (1 : ℝ) := by
      ext n; rw [Kernel.const_apply, integral_dirac, one_pow, one_mul, starProjection_top_closed,
        fiberTransformOp_apply, (posScaleEquiv_props _ _).1]
      have htop : (fiberTransformSubspace Q (fun _ _ ↦ ⊤) n () : Submodule ℂ ℂ) = ⊤ := by
        rw [coe_fiberTransformSubspace]; exact (Submodule.map_top _).trans (Q n).toLinearEquiv.range
      rw [DFunLike.congr_fun (starProjection_congr_aux htop) _, Submodule.starProjection_top]
      change ‖((((((n : ℝ) + 1)⁻¹)⁻¹ : ℝ) : ℂ)) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1
      rw [inv_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
        norm_one, one_pow]
    rw [hconst, integrable_count_iff] at hint
    have h01 := tendsto_nhds_unique tendsto_const_nhds hint.tendsto_atTop_zero; norm_num at h01

end Counterexamples

end Papers.arxiv_2212_14708
