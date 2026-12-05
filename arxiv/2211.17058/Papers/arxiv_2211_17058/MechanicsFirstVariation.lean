module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.BanachLagrangeMultipliers
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2211_17058.MechanicsDefs

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# First-Variation Formula, Vakonomic Bijection, and Banach Multipliers in Mechanics

Shared variational infrastructure for Sections 2.2 and 2.3 of *The Herglotz variational principle
for dissipative field theories* (`arXiv:2211.17058`) on smooth configuration manifolds `Q`, proved
under standard Lean axioms:

1. Path-space bijection `implicitToVakonomicEquiv` (`Id × 𝒵_{z₀}`), commuting diagram
   `extendedActionFunctional_implicitToVakonomicEquiv`, and criticality equivalence
   `isCriticalVakonomicAction_iff_isCriticalContactAction` (`main.tex:401-407`).
2. Infinite-dimensional Lagrange multiplier Theorem 2.3 (`lagrange_multiplier_banach`,
   `lagrange_multiplier_banach_ker`) and `L²([0, 1] → ℝ)` Riesz duality `riesz_l2_unit_interval`
   (`main.tex:420-430`).
3. Chart-invariant first-variation formulas `first_variation_weighted_lagrangian` and
   `deriv_lagrangianIntegralAction_of_chetaev`, weighted bump-test localization
   `isHerglotzSolution_of_weighted_variation_eq_zero`, and smooth action extension
   `exists_smooth_action_extension`.

## Main declarations

* `Papers.arxiv_2211_17058.constrainedHerglotzPaths_action_eq_herglotzActionODE`,
  `Papers.arxiv_2211_17058.implicitToVakonomicEquiv`,
  `Papers.arxiv_2211_17058.extendedActionFunctional_implicitToVakonomicEquiv`,
  `Papers.arxiv_2211_17058.isCriticalVakonomicAction_iff_isCriticalContactAction`.
* `Papers.arxiv_2211_17058.lagrange_multiplier_banach`,
  `Papers.arxiv_2211_17058.lagrange_multiplier_banach_ker`,
  `Papers.arxiv_2211_17058.riesz_l2_unit_interval`.
* `Papers.arxiv_2211_17058.variationMomentumPairing`,
  `Papers.arxiv_2211_17058.contDiff_variationMomentumPairing`,
  `Papers.arxiv_2211_17058.first_variation_weighted_lagrangian`,
  `Papers.arxiv_2211_17058.deriv_lagrangianIntegralAction_of_chetaev`,
  `Papers.arxiv_2211_17058.isHerglotzSolution_of_weighted_variation_eq_zero`,
  `Papers.arxiv_2211_17058.exists_smooth_action_extension`.

## Source correspondence

* Section 2.2 (`\label{subs:mechanicsLagMult}`, `main.tex:401-407`), Theorem 2.3
  (`\label{thm:Lagrange_multipliers}`, `main.tex:420-430`), and shared first-variation machinery
  for Theorem 2.2 and Theorem 2.5.
-/

public section

namespace Papers.arxiv_2211_17058

open Bundle ContinuousLinearMap Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

/-! ### 1. Bijection `Id × 𝒵_{z₀}` and Commuting Action Diagram (`main.tex:401-407`) -/

section VakonomicBijection

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

private lemma Icc_zero_one_subset_neg_one_two : Icc (0 : ℝ) 1 ⊆ Icc (-1) 2 :=
  fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Every constrained trajectory `w ∈ Ω̃_L(q₀, q₁, z₀)` has action path equal on `[0, 1]` to the
unique Cauchy solution `herglotzActionODE IQ L z₀ w.1.curve.1`. -/
theorem constrainedHerglotzPaths_action_eq_herglotzActionODE
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} {z₀ : ℝ}
    (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀) (t : Icc (0 : ℝ) 1) :
    w.1.action t = herglotzActionODE IQ L z₀ w.1.curve.1 t.1 := by
  obtain ⟨ζ, hζ_cont, hζ_eq, hζ_deriv⟩ := (satisfiesHerglotzConstraint_iff IQ L w.1).mp w.2
  exact (hζ_eq t).trans ((eq_herglotzActionODE_of_hasDerivWithinAt IQ hL hLip w.1.curve.1.contMDiff
    hζ_cont ((hζ_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩).symm.trans w.1.action_zero) hζ_deriv) t.2)

/-- The bijection `Id × 𝒵_{z₀} : Ω(q₀, q₁) ≃ Ω̃_L(q₀, q₁, z₀)` (`main.tex:401-402`). -/
noncomputable def implicitToVakonomicEquiv
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} (z₀ : ℝ) :
    FixedEndpointCurve IQ q₀ q₁ ≃ ConstrainedHerglotzPaths IQ L q₀ q₁ z₀ where
  toFun c :=
    ⟨{ curve := c, action := fun t ↦ herglotzActionODE IQ L z₀ c.1 t.1
       continuous_action := ((continuousOn_herglotzActionODE IQ hL hLip c.1.contMDiff z₀).mono
         Icc_zero_one_subset_neg_one_two).comp_continuous continuous_subtype_val fun t ↦ t.2
       action_zero := herglotzActionODE_zero IQ L z₀ c.1 },
      (satisfiesHerglotzConstraint_iff IQ L _).mpr ⟨herglotzActionODE IQ L z₀ c.1,
        (continuousOn_herglotzActionODE IQ hL hLip c.1.contMDiff z₀).mono
          Icc_zero_one_subset_neg_one_two, fun _ ↦ rfl, fun _ ht ↦
          (hasDerivAt_herglotzActionODE IQ hL hLip c.1.contMDiff z₀ ht).hasDerivWithinAt⟩⟩
  invFun w := w.1.curve
  left_inv _ := rfl
  right_inv w := Subtype.ext <| ExtendedFixedCurve.ext rfl <| funext fun t ↦
    (constrainedHerglotzPaths_action_eq_herglotzActionODE IQ hL hLip w t).symm

@[simp, grind =]
theorem implicitToVakonomicEquiv_apply_curve {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} (z₀ : ℝ)
    (c : FixedEndpointCurve IQ q₀ q₁) :
    (implicitToVakonomicEquiv IQ hL hLip z₀ c).1.curve = c := by rfl

@[simp, grind =]
theorem implicitToVakonomicEquiv_apply_action {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} (z₀ : ℝ)
    (c : FixedEndpointCurve IQ q₀ q₁) (t : Icc (0 : ℝ) 1) :
    (implicitToVakonomicEquiv IQ hL hLip z₀ c).1.action t =
      herglotzActionODE IQ L z₀ c.1 t.1 := by rfl

@[simp, grind =]
theorem implicitToVakonomicEquiv_symm_apply {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} (z₀ : ℝ)
    (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀) :
    (implicitToVakonomicEquiv IQ hL hLip z₀).symm w = w.1.curve := by rfl

/-- **Commuting action diagram (`main.tex:403-406`).** -/
theorem extendedActionFunctional_implicitToVakonomicEquiv
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} (z₀ : ℝ)
    (c : FixedEndpointCurve IQ q₀ q₁) :
    extendedActionFunctional IQ (implicitToVakonomicEquiv IQ hL hLip z₀ c).1 =
      contactActionFunctional IQ L z₀ c.1 := by simp

/-- **Equivalence of vakonomic and implicit criticality (`main.tex:407`).** -/
theorem isCriticalVakonomicAction_iff_isCriticalContactAction
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : Continuous L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L) {q₀ q₁ : Q} {z₀ : ℝ}
    (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀) {ζ : ℝ → ℝ}
    (hζ : ∀ t : Icc (0 : ℝ) 1, w.1.action t = ζ t) :
    IsCriticalVakonomicAction IQ L w.1.curve.1 ζ ↔
      IsCriticalContactAction IQ L z₀ w.1.curve.1 := by
  rw [isCriticalVakonomicAction_iff, isCriticalContactAction_iff]
  have hζ_ode : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = herglotzActionODE IQ L z₀ w.1.curve.1 t := fun t ht ↦
    (hζ ⟨t, ht⟩).symm.trans (constrainedHerglotzPaths_action_eq_herglotzActionODE IQ hL hLip w _)
  have hζ0 : ζ 0 = z₀ :=
    (hζ_ode 0 (left_mem_Icc.mpr zero_le_one)).trans (herglotzActionODE_zero IQ L z₀ w.1.curve.1)
  constructor
  · intro hvak C hC
    let Z : ℝ → ℝ → ℝ := fun s t ↦ herglotzActionODE IQ L z₀ (C s) t
    have hCs (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (C s) :=
      ((isFixedEndpointVariation_iff IQ w.1.curve.1 C).mp hC).1.comp
        (contMDiff_const.prodMk contMDiff_id)
    have hC0 : C 0 = w.1.curve.1 :=
      funext ((isFixedEndpointVariation_iff IQ w.1.curve.1 C).mp hC).2.1
    simp only [contactActionFunctional_apply]
    exact hvak C Z <| (isConstrainedCurveVariation_iff IQ L w.1.curve.1 ζ C Z).mpr
      ⟨hC, fun s ↦ (continuousOn_herglotzActionODE IQ hL hLip (hCs s) z₀).mono
        Icc_zero_one_subset_neg_one_two, fun t ht ↦ by simp only [Z, hC0, hζ_ode t ht],
        fun s ↦ by simp only [Z, herglotzActionODE_zero, hζ0],
        fun s t ht ↦ (hasDerivAt_herglotzActionODE IQ hL hLip (hCs s) z₀ ht).hasDerivWithinAt⟩
  · intro himp C Z hCZ
    rcases (isConstrainedCurveVariation_iff IQ L w.1.curve.1 ζ C Z).mp hCZ with
      ⟨hC, hZ_cont, _, hZ0, hZ_deriv⟩
    have hCs (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (C s) :=
      ((isFixedEndpointVariation_iff IQ w.1.curve.1 C).mp hC).1.comp
        (contMDiff_const.prodMk contMDiff_id)
    rw [show (fun s ↦ Z s 1 - Z s 0) = fun s ↦ contactActionFunctional IQ L z₀ (C s) from
      funext fun s ↦ by
        have heq := eq_herglotzActionODE_of_hasDerivWithinAt IQ hL hLip (hCs s) (hZ_cont s)
          ((hZ0 s).trans hζ0) (hZ_deriv s)
        rw [contactActionFunctional_apply, heq (right_mem_Icc.mpr zero_le_one),
          heq (left_mem_Icc.mpr zero_le_one)]]
    exact himp C hC

end VakonomicBijection

/-! ### 2. Infinite-Dimensional Lagrange Multipliers & `L²` Riesz Duality (`main.tex:420-430`) -/

section BanachMultipliersAndRiesz

private lemma submanifoldTangentSubspace_eq_ker_of_isSubmersionAt
    {EM HM M E : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : M → E} {p : M} (hsub : Manifold.IsSubmersionAt IM 𝓘(ℝ, E) ∞ g p) (hp : p ∈ g ⁻¹' {0}) :
    Manifold.submanifoldTangentSubspace IM (g ⁻¹' {0}) p =
      LinearMap.ker (mfderiv IM 𝓘(ℝ, E) g p).toLinearMap := by
  let F := hsub.complement; let h := hsub.isSubmersionAtOfComplement_complement
  let c₀ : E := h.codChart.extend 𝓘(ℝ, E) (g p)
  let S : EM ≃ₜ F × E := h.equiv.toHomeomorph.trans
    ((Homeomorph.prodComm E F).trans ((Homeomorph.refl F).prodCongr (Homeomorph.subRight c₀)))
  let φM : OpenPartialHomeomorph M EM := h.domChart.transHomeomorph IM.toHomeomorph
  let e : OpenPartialHomeomorph M (F × E) := φM.transHomeomorph S
  have hS_cd : ContDiff ℝ ∞ S :=
    ((ContinuousLinearMap.snd ℝ E F).comp (h.equiv : EM →L[ℝ] E × F)).contDiff.prodMk
      (((ContinuousLinearMap.fst ℝ E F).comp (h.equiv : EM →L[ℝ] E × F)).contDiff.sub
        contDiff_const)
  have hS_symm_cd : ContDiff ℝ ∞ S.symm := (h.equiv.symm : E × F →L[ℝ] EM).contDiff.comp
    ((contDiff_snd.add contDiff_const).prodMk contDiff_fst)
  have hφM_tgt : φM.target = (h.domChart.extend IM).target := by ext w; simp [φM, IM.range_eq_univ]
  have he_src : e.source = h.domChart.source := by simp [e, φM]
  have hp_src : p ∈ e.source := by rw [he_src]; exact h.mem_domChart_source
  have he_cd : ContMDiffOn IM 𝓘(ℝ, F × E) ∞ e e.source := by
    have hfun : EqOn e (S ∘ h.domChart.extend IM) e.source := fun _ _ ↦ rfl
    rw [he_src] at hfun ⊢
    exact (hS_cd.contMDiff.comp_contMDiffOn
      (h.domChart.contMDiffOn_extend h.domChart_mem_maximalAtlas)).congr hfun
  have he_symm_cd : ContMDiffOn 𝓘(ℝ, F × E) IM ∞ e.symm e.target :=
    (((h.domChart.extend_target' (I := IM)).symm ▸
      contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).comp hS_symm_cd.contMDiff.contMDiffOn
        fun q hq ↦ by rw [← hφM_tgt]; simpa [e] using hq).congr fun _ _ ↦ rfl
  have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set E)) (g ⁻¹' {0}) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [he_src] at hz
    have hinj : g z = g p ↔ h.codChart.extend 𝓘(ℝ, E) (g z) = c₀ :=
      ⟨fun hEq ↦ by rw [hEq], fun hEq ↦ (h.codChart.extend 𝓘(ℝ, E)).injOn
        (by rw [OpenPartialHomeomorph.extend_source]; exact h.source_subset_preimage_source hz)
        (by rw [OpenPartialHomeomorph.extend_source]; exact h.mem_codChart_source) hEq⟩
    change g z = 0 ↔ e z ∈ Set.univ ×ˢ ({0} : Set E)
    rw [show (g z = 0) ↔ g z = g p by rw [show g p = 0 from hp], hinj,
      h.codChart_extend_apply hz, h.projection_apply]
    change (h.equiv (h.domChart.extend IM z)).1 = c₀ ↔
      ((h.equiv (h.domChart.extend IM z)).2, (h.equiv (h.domChart.extend IM z)).1 - c₀) ∈
        Set.univ ×ˢ ({0} : Set E)
    simp [sub_eq_zero]
  rw [Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (by simp) hp_src hp hslice he_cd
    he_symm_cd]
  have hdom_mdiff : MDifferentiableAt IM 𝓘(ℝ, EM) (h.domChart.extend IM) p :=
    (h.domChart.contMDiffAt_extend h.domChart_mem_maximalAtlas
      h.mem_domChart_source).mdifferentiableAt (by simp)
  let L_snd : EM →L[ℝ] E := (ContinuousLinearMap.fst ℝ E F).comp (h.equiv : EM →L[ℝ] E × F)
  have he_mdiff : MDifferentiableAt IM 𝓘(ℝ, F × E) e p :=
    (he_cd.contMDiffAt (e.open_source.mem_nhds hp_src)).mdifferentiableAt (by simp)
  have hcomp_mf : ((ContinuousLinearMap.snd ℝ F E).comp (mfderiv IM 𝓘(ℝ, F × E) e p)) =
      L_snd.comp (mfderiv IM 𝓘(ℝ, EM) (h.domChart.extend IM) p) :=
    hasMFDerivAt_unique ((ContinuousLinearMap.snd ℝ F E).hasMFDerivAt.comp p he_mdiff.hasMFDerivAt)
      ((L_snd.hasFDerivAt.sub_const c₀).hasMFDerivAt.comp p hdom_mdiff.hasMFDerivAt)
  ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hcomp_mf, L_snd]
  exact (h.mfderiv_eq_zero_iff (by simp) h.mem_domChart_source v).symm

/-- **Theorem 2.3 (`\label{thm:Lagrange_multipliers}`, `main.tex:420-422`): Infinite-Dimensional
Lagrange Multiplier Theorem.** -/
theorem lagrange_multiplier_banach
    {EM HM M E : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : M → E} {f : M → ℝ} {p : M} (hg : Manifold.IsSubmersion IM 𝓘(ℝ, E) ∞ g)
    (hf : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f) (hp : p ∈ g ⁻¹' {0}) :
    (∀ v ∈ Manifold.submanifoldTangentSubspace IM (g ⁻¹' {0}) p,
      mfderiv IM 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ lamHat : StrongDual ℝ E, mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ f x + lamHat (g x)) p = 0 := by
  rw [submanifoldTangentSubspace_eq_ker_of_isSubmersionAt (hg.isSubmersionAt p) hp]
  exact Variational.mfderiv_add_dual_comp_eq_zero_iff_of_surjective
    (hg.contMDiff.mdifferentiableAt (by simp)) (hg.surjective_mfderiv (by simp) p)
    (hf.mdifferentiableAt (by simp))

/-- Kernel-stationarity form of Theorem 2.3 under surjective differential. -/
theorem lagrange_multiplier_banach_ker
    {EM HM M E : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : M → E} {f : M → ℝ} {p : M} (hg_diff : MDifferentiableAt IM 𝓘(ℝ, E) g p)
    (hg_subm : Function.Surjective (mfderiv IM 𝓘(ℝ, E) g p))
    (hf_diff : MDifferentiableAt IM 𝓘(ℝ, ℝ) f p) :
    (∀ v : TangentSpace IM p, mfderiv IM 𝓘(ℝ, E) g p v = 0 → mfderiv IM 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ lamHat : StrongDual ℝ E, mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ f x + lamHat (g x)) p = 0 :=
  Variational.mfderiv_add_dual_comp_eq_zero_iff_of_surjective hg_diff hg_subm hf_diff

/-- **Riesz representation on `L²([0, 1] → ℝ)` (`main.tex:426-430`).** -/
theorem riesz_l2_unit_interval
    (lamHat : StrongDual ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))) :
    ∃! lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      ∀ β : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
        lamHat β = ∫ t in Icc (0 : ℝ) 1, lam t * β t := by
  let H := Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))
  let lam : H := (InnerProductSpace.toDual ℝ H).symm lamHat
  have hinner (α β : H) : ⟪α, β⟫_ℝ = ∫ t in Icc (0 : ℝ) 1, α t * β t := by
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  refine ⟨lam, fun β ↦ ?_, fun lam' hlam' ↦ (InnerProductSpace.toDual ℝ H).injective ?_⟩
  · rw [← hinner lam β]; exact (InnerProductSpace.toDual_symm_apply (x := β) (y := lamHat)).symm
  · ext β
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, hinner lam' β,
      ← hlam' β]
    exact (InnerProductSpace.toDual_symm_apply (x := β) (y := lamHat)).symm

end BanachMultipliersAndRiesz

/-! ### 3. Chart-Invariant First-Variation Formula and Bump-Test Localization -/

section VariationalFirstVariation

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

/-- Chart-invariant fiberwise Legendre pairing `(∂L / ∂q̇)(c t, ċ t, ζ t)(δc t)` along `C`. -/
noncomputable def variationMomentumPairing (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) (t : ℝ) : ℝ :=
  partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)
    ((trivializationAt EQ (TangentSpace IQ) (c t)
      (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)

theorem variationMomentumPairing_def (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) :
    variationMomentumPairing IQ L c ζ C = fun t ↦
      partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)
        ((trivializationAt EQ (TangentSpace IQ) (c t)
          (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2) := by rfl

@[simp, grind =]
theorem variationMomentumPairing_apply (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) (t : ℝ) :
    variationMomentumPairing IQ L c ζ C t =
      partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)
        ((trivializationAt EQ (TangentSpace IQ) (c t)
          (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2) := by rfl

/-- Vanishing of the trivialized variation vector field at a fixed point `t`. -/
theorem triv_variationField_eq_zero_of_const {c : ℝ → Q} {C : ℝ → ℝ → Q} {t : ℝ}
    (ht : ∀ s : ℝ, C s t = c t) :
    (trivializationAt EQ (TangentSpace IQ) (c t)
      (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2 = 0 := by
  have hmf : mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s t) 0 = 0 := by
    rw [show (fun s : ℝ ↦ C s t) = fun _ ↦ c t from funext ht]
    exact (hasMFDerivAt_const (c t) (0 : ℝ)).mfderiv
  have hvf : variationField IQ C t = 0 := by rw [variationField_apply, hmf]; rfl
  have hbase : C 0 t ∈ (trivializationAt EQ (TangentSpace IQ) (c t)).baseSet := by
    rw [ht 0]; exact FiberBundle.mem_baseSet_trivializationAt' (c t)
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbase, hvf, map_zero]

theorem variationMomentumPairing_eq_zero_of_const
    (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) {t : ℝ}
    (ht : ∀ s : ℝ, C s t = c t) : variationMomentumPairing IQ L c ζ C t = 0 := by
  rw [variationMomentumPairing_apply, triv_variationField_eq_zero_of_const IQ ht, map_zero]

private noncomputable def δqChart (C : ℝ → ℝ → Q) (q₀ : Q) (t : ℝ) : EQ :=
  deriv (fun s ↦ extChartAt IQ q₀ (C s t)) 0

/-- Chart-local Euler–Lagrange covector `(d/dt)(∂L / ∂q̇) - ∂L / ∂q` in the chart at `q₀`. -/
noncomputable def chartEulerLagrangeLHS (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (q₀ : Q) (t : ℝ) : EQ →L[ℝ] ℝ :=
  deriv (fun r ↦ partialV IQ L q₀ (qChart IQ c q₀ r) (vChart IQ c q₀ r) (ζ r)) t -
    partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)

theorem chartEulerLagrangeLHS_def (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (q₀ : Q) :
    chartEulerLagrangeLHS IQ L c ζ q₀ = fun t ↦
      deriv (fun r ↦ partialV IQ L q₀ (qChart IQ c q₀ r) (vChart IQ c q₀ r) (ζ r)) t -
        partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) := by rfl

@[simp, grind =]
theorem chartEulerLagrangeLHS_apply (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (q₀ : Q) (t : ℝ) :
    chartEulerLagrangeLHS IQ L c ζ q₀ t =
      deriv (fun r ↦ partialV IQ L q₀ (qChart IQ c q₀ r) (vChart IQ c q₀ r) (ζ r)) t -
        partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) := by rfl

/-- Chart-local Herglotz covector `(d/dt)(∂L / ∂q̇) - ∂L / ∂q - (∂L / ∂z)(∂L / ∂q̇)` at `q₀`. -/
noncomputable def chartHerglotzOp (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (q₀ : Q) (t : ℝ) : EQ →L[ℝ] ℝ :=
  chartEulerLagrangeLHS IQ L c ζ q₀ t -
    partialZ IQ L (tangentLift IQ c t) (ζ t) •
      partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)

theorem chartHerglotzOp_def (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (q₀ : Q) :
    chartHerglotzOp IQ L c ζ q₀ = fun t ↦
      chartEulerLagrangeLHS IQ L c ζ q₀ t -
        partialZ IQ L (tangentLift IQ c t) (ζ t) •
          partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) := by rfl

@[simp, grind =]
theorem chartHerglotzOp_apply (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (q₀ : Q) (t : ℝ) :
    chartHerglotzOp IQ L c ζ q₀ t =
      chartEulerLagrangeLHS IQ L c ζ q₀ t -
        partialZ IQ L (tangentLift IQ c t) (ζ t) •
          partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) := by rfl

private lemma contMDiff_prod_id :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ ↦ p) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff

private lemma contDiff_L_comp_unc {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {C : ℝ → ℝ → Q} (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    {Z : ℝ → ℝ → ℝ} (hZ : ContDiff ℝ ∞ (uncurry Z)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ L (tangentLift IQ (C p.1) p.2, Z p.1 p.2)) :=
  contMDiff_iff_contDiff.mp
    (hL.comp (((contMDiff_tangentLift_unc IQ hC).comp contMDiff_prod_id).prodMk hZ.contMDiff))

/-- Smoothness of `t ↦ (∂L / ∂z)(c t, ċ t, ζ t)` along smooth `(c, ζ)`. -/
theorem contDiff_partialZ_along {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun t ↦ partialZ IQ L (tangentLift IQ c t) (ζ t)) := by
  let LZ : ℝ × ℝ → ℝ := fun p ↦ L (tangentLift IQ c p.2, p.1)
  have hLZ : ContDiff ℝ ∞ LZ := contMDiff_iff_contDiff.mp (hL.comp
    (((contMDiff_tangentLift IQ hc).comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff).prodMk
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff))
  rw [show (fun t ↦ partialZ IQ L (tangentLift IQ c t) (ζ t)) =
      fun t ↦ fderiv ℝ LZ (ζ t, t) (1, 0) from funext fun t ↦ by
    simpa [LZ, partialZ_apply] using (TauCeti.hasDerivAt_parameterCurve_uncurry (u := curry LZ)
      (hLZ.differentiable (by simp) (ζ t, t))).deriv]
  exact ((hLZ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
    (hζ.prodMk contDiff_id)

/-- Parametric differentiation of a weighted integral `∫₀¹ w(t) H(s, t) dt` at `s = 0`. -/
theorem hasDerivAt_weighted_unit_integral {w : ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hH : ContDiff ℝ 1 H) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..1, w t * H (s, t))
      (∫ t in (0 : ℝ)..1, w t * deriv (fun s ↦ H (s, t)) 0) 0 := by
  let H_s : ℝ → ℝ → ℝ := fun s t ↦ fderiv ℝ H (s, t) (1, 0)
  have hHs_cont : Continuous (uncurry H_s) :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((hw.comp continuousOn_snd fun _ (hp : _ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 1) ↦ hp.2).mul
      hHs_cont.continuousOn).norm
  have hderiv_pt (s t : ℝ) : HasDerivAt (fun r ↦ H (r, t)) (H_s s t) s := by
    simpa [H_s] using TauCeti.hasDerivAt_parameterCurve_uncurry
      (u := curry H) (hH.differentiable one_ne_zero (s, t))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := ball (0 : ℝ) 1)
    (F := fun s t ↦ w t * H (s, t)) (F' := fun s t ↦ w t * H_s s t) (bound := fun _ ↦ M)
    (x₀ := 0) (ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hw.mul (hH.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mono_set
        (by rw [uIoc_of_le zero_le_one]))
    ((hw.mul (hH.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc zero_le_one)
    (((hw.mul (hHs_cont.comp (continuous_const.prodMk continuous_id)).continuousOn).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mono_set
      (by rw [uIoc_of_le zero_le_one]))
    (Eventually.of_forall fun t ht s hs ↦ by
      rw [uIoc_of_le zero_le_one] at ht; rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
      exact hM ⟨(s, t), ⟨⟨hs.1.le, hs.2.le⟩, Ioc_subset_Icc_self ht⟩, rfl⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ ↦ (hderiv_pt s t).const_mul (w t))).2.congr_deriv
      (intervalIntegral.integral_congr fun t _ ↦ by rw [(hderiv_pt 0 t).deriv])

private lemma δqChart_eq_triv_variationField {c : ℝ → Q} {C : ℝ → ℝ → Q}
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    (hC0 : ∀ t, C 0 t = c t) {q₀ : Q} {t : ℝ} (ht : c t ∈ (chartAt HQ q₀).source) :
    δqChart IQ C q₀ t =
      (trivializationAt EQ (TangentSpace IQ) q₀
        (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2 := by
  have hCt : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (fun s ↦ C s t) := hC.comp (contMDiff_id.prodMk contMDiff_const)
  have hv := (vChart_eq_deriv_qChart IQ (c := fun s ↦ C s t)
    (hCt.mdifferentiableAt (by simp)) (by rwa [hC0 t])).symm
  rwa [qChart_def, vChart_apply, tangentLift_def, ← variationField_apply] at hv

private lemma partialV_triv_eq_chart {L : TangentBundle IQ Q × ℝ → ℝ}
    {c : ℝ → Q} {ζ : ℝ → ℝ} {q₀ : Q} {t : ℝ} (ht : c t ∈ (chartAt HQ q₀).source)
    {y : Q} (hy : y = c t) (u : TangentSpace IQ y) :
    partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)
        ((trivializationAt EQ (TangentSpace IQ) (c t) (TotalSpace.mk' EQ y u)).2) =
      partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)
        ((trivializationAt EQ (TangentSpace IQ) q₀ (TotalSpace.mk' EQ y u)).2) := by
  subst hy; let v : EQ := mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ); let w : EQ := u
  have htriv_self : (trivializationAt EQ (TangentSpace IQ) (c t)
      (TotalSpace.mk' EQ (c t) u)).2 = w := by
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
      (FiberBundle.mem_baseSet_trivializationAt' (c t)),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
  have hv_q0 : (trivializationAt EQ (TangentSpace IQ) q₀
      (TotalSpace.mk' EQ (c t) (v : TangentSpace IQ (c t)))).2 = vChart IQ c q₀ t := by
    rw [vChart_apply, tangentLift_def]
  have hinv := partialV_in_chart IQ (L := L) ht v (ζ t) w
  rw [hv_q0, ← qChart_apply IQ c q₀ t, ← qChart_apply IQ c (c t) t] at hinv
  rw [htriv_self, vChart_self IQ c t]; exact hinv.symm

private lemma variationMomentumPairing_eq_chart {L : TangentBundle IQ Q × ℝ → ℝ}
    {c : ℝ → Q} {ζ : ℝ → ℝ} {C : ℝ → ℝ → Q}
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    (hC0 : ∀ t, C 0 t = c t) {q₀ : Q} {t : ℝ} (ht : c t ∈ (chartAt HQ q₀).source) :
    variationMomentumPairing IQ L c ζ C t =
      partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) (δqChart IQ C q₀ t) := by
  rw [variationMomentumPairing_apply, δqChart_eq_triv_variationField IQ hC hC0 ht]
  exact partialV_triv_eq_chart IQ ht (hC0 t) (variationField IQ C t)

private lemma contDiffAt_qChart_vChart_δqChart
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c)
    {C : ℝ → ℝ → Q} (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    (hC0 : ∀ t, C 0 t = c t) {q₀ : Q} {t₀ : ℝ} (ht₀ : c t₀ ∈ (chartAt HQ q₀).source) :
    ContDiffAt ℝ ∞ (qChart IQ c q₀) t₀ ∧ ContDiffAt ℝ ∞ (vChart IQ c q₀) t₀ ∧
      ContDiffAt ℝ ∞ (δqChart IQ C q₀) t₀ ∧
      HasDerivAt (fun s ↦ qChart IQ (C s) q₀ t₀) (δqChart IQ C q₀ t₀) 0 ∧
      HasDerivAt (fun s ↦ vChart IQ (C s) q₀ t₀) (deriv (δqChart IQ C q₀) t₀) 0 := by
  have h0t₀ : C 0 t₀ ∈ (chartAt HQ q₀).source := by rwa [hC0 t₀]
  let Qloc : ℝ × ℝ → EQ := fun p ↦ extChartAt IQ q₀ (C p.1 p.2)
  have hQloc_cd : ContDiffAt ℝ ∞ Qloc (0, t₀) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (I := IQ) h0t₀).comp (0, t₀) ((hC.comp contMDiff_prod_id) (0, t₀)))
  have hq_cd : ContDiffAt ℝ ∞ (qChart IQ c q₀) t₀ := by
    rw [show qChart IQ c q₀ = fun t ↦ Qloc (0, t) by ext t; simp [Qloc, qChart_apply, hC0 t]]
    exact hQloc_cd.comp t₀ ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
  have hv_cd : ContDiffAt ℝ ∞ (vChart IQ c q₀) t₀ :=
    ((hq_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (by filter_upwards [(chartAt HQ q₀).open_source.preimage hc.continuous |>.mem_nhds ht₀]
          with t ht
          rw [vChart_eq_deriv_qChart IQ (hc.mdifferentiableAt (by simp)) ht,
            fderiv_apply_one_eq_deriv])
  have hδq_cd : ContDiffAt ℝ ∞ (δqChart IQ C q₀) t₀ :=
    TauCeti.contDiffAt_deriv_slice_left (n := ∞) (by simpa using hQloc_cd)
  have hq_s : HasDerivAt (fun s ↦ qChart IQ (C s) q₀ t₀) (δqChart IQ C q₀ t₀) 0 :=
    (((hQloc_cd.comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ qChart_apply IQ (C s) q₀ t₀)
  have hopen : IsOpen (uncurry C ⁻¹' (chartAt HQ q₀).source) :=
    (chartAt HQ q₀).open_source.preimage hC.continuous
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds (x := ((0 : ℝ), t₀)) h0t₀)
  have hv_s_eq : (fun s ↦ vChart IQ (C s) q₀ t₀) =ᶠ[𝓝 0]
      fun s ↦ deriv (fun r ↦ Qloc (s, r)) t₀ := by
    filter_upwards [hS] with s hs
    have hCs : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (C s) := hC.comp (contMDiff_const.prodMk contMDiff_id)
    have hv := vChart_eq_deriv_qChart IQ (hCs.mdifferentiableAt (by simp))
      (@hST (s, t₀) ⟨hs, mem_of_mem_nhds hT⟩)
    rwa [qChart_def] at hv
  have hv_s : HasDerivAt (fun s ↦ vChart IQ (C s) q₀ t₀) (deriv (δqChart IQ C q₀) t₀) 0 :=
    ((((hQloc_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiableAt_deriv_snd).hasDerivAt
      ).congr_deriv (deriv_deriv_comm (hQloc_cd.of_le (by simp)))).congr_of_eventuallyEq hv_s_eq
  exact ⟨hq_cd, hv_cd, hδq_cd, hq_s, hv_s⟩

section BoundarylessFirstVariation
variable [IQ.Boundaryless]

private noncomputable def inlQ : EQ →L[ℝ] (EQ × EQ) × ℝ :=
  (ContinuousLinearMap.inl ℝ (EQ × EQ) ℝ).comp (ContinuousLinearMap.inl ℝ EQ EQ)

private noncomputable def inrV : EQ →L[ℝ] (EQ × EQ) × ℝ :=
  (ContinuousLinearMap.inl ℝ (EQ × EQ) ℝ).comp (ContinuousLinearMap.inr ℝ EQ EQ)

private lemma chartL_fderiv_decomp {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) (q₀ : Q)
    {q : EQ} (hq : q ∈ (extChartAt IQ q₀).target) (v : EQ) (z : ℝ) :
    let F : (EQ × EQ) × ℝ → ℝ := fun p ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2
    ContDiffAt ℝ ∞ F ((q, v), z) ∧
      partialQ IQ L q₀ q v z = (fderiv ℝ F ((q, v), z)).comp inlQ ∧
      partialV IQ L q₀ q v z = (fderiv ℝ F ((q, v), z)).comp inrV ∧
      deriv (fun z' ↦ chartL IQ L q₀ q v z') z = fderiv ℝ F ((q, v), z) ((0, 0), 1) := by
  intro F
  have hcd : ContDiffAt ℝ ∞ F ((q, v), z) := (contDiffOn_chartL IQ hL q₀).contDiffAt
    ((((isOpen_extChartAt_target q₀).prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨hq, mem_univ v⟩, mem_univ z⟩)
  have hdiff : DifferentiableAt ℝ F ((q, v), z) := hcd.differentiableAt (by simp)
  have hQ : HasFDerivAt (F ∘ fun q' : EQ ↦ ((q', v), z))
      ((fderiv ℝ F ((q, v), z)).comp (inlQ (EQ := EQ))) q :=
    hdiff.hasFDerivAt.comp q ((((hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)).prodMk
      (hasFDerivAt_const z q)).congr_fderiv (by ext x <;> simp [inlQ]))
  have hV : HasFDerivAt (F ∘ fun v' : EQ ↦ ((q, v'), z))
      ((fderiv ℝ F ((q, v), z)).comp (inrV (EQ := EQ))) v :=
    hdiff.hasFDerivAt.comp v ((((hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)).prodMk
      (hasFDerivAt_const z v)).congr_fderiv (by ext x <;> simp [inrV]))
  have hZ : HasDerivAt (F ∘ fun z' : ℝ ↦ ((q, v), z')) (fderiv ℝ F ((q, v), z) ((0, 0), 1)) z :=
    hdiff.hasFDerivAt.comp_hasDerivAt z
      ((((hasFDerivAt_const (q, v) z).prodMk (hasFDerivAt_id z)).hasDerivAt).congr_deriv
        (by ext <;> simp))
  exact ⟨hcd, by rw [partialQ_apply]; exact hQ.fderiv, by rw [partialV_apply]; exact hV.fderiv,
    hZ.deriv⟩

private lemma contDiffAt_chart_partials {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {q₀ : Q} {t₀ : ℝ} (ht₀ : c t₀ ∈ (chartAt HQ q₀).source) :
    ContDiffAt ℝ ∞ (fun t ↦ partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)) t₀ ∧
      ContDiffAt ℝ ∞ (fun t ↦ partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)) t₀ := by
  obtain ⟨hq_cd, hv_cd, _, _, _⟩ := contDiffAt_qChart_vChart_δqChart IQ hc
    (C := fun _ r ↦ c r) (hc.comp contMDiff_snd) (fun _ ↦ rfl) ht₀
  have hqt₀ : qChart IQ c q₀ t₀ ∈ (extChartAt IQ q₀).target := by
    rw [qChart_apply]; exact (extChartAt IQ q₀).map_source (by rwa [extChartAt_source])
  obtain ⟨hF_cd, _, _, _⟩ := chartL_fderiv_decomp IQ hL q₀ hqt₀ (vChart IQ c q₀ t₀) (ζ t₀)
  let F : (EQ × EQ) × ℝ → ℝ := fun p ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2
  have hdf_cd : ContDiffAt ℝ ∞
      (fun t ↦ fderiv ℝ F ((qChart IQ c q₀ t, vChart IQ c q₀ t), ζ t)) t₀ :=
    (hF_cd.fderiv_right (m := ∞) (by simp)).comp t₀ ((hq_cd.prodMk hv_cd).prodMk hζ.contDiffAt)
  let projQ := (ContinuousLinearMap.compL ℝ EQ ((EQ × EQ) × ℝ) ℝ).flip (inlQ (EQ := EQ))
  let projV := (ContinuousLinearMap.compL ℝ EQ ((EQ × EQ) × ℝ) ℝ).flip (inrV (EQ := EQ))
  have hnhds := ((chartAt HQ q₀).open_source.preimage hc.continuous).mem_nhds ht₀
  refine ⟨(projV.contDiff.contDiffAt.comp t₀ hdf_cd).congr_of_eventuallyEq ?_,
    (projQ.contDiff.contDiffAt.comp t₀ hdf_cd).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hnhds] with t ht
    exact (chartL_fderiv_decomp IQ hL q₀
      (by rw [qChart_apply]; exact (extChartAt IQ q₀).map_source (by rwa [extChartAt_source]))
      (vChart IQ c q₀ t) (ζ t)).2.2.1
  · filter_upwards [hnhds] with t ht
    exact (chartL_fderiv_decomp IQ hL q₀
      (by rw [qChart_apply]; exact (extChartAt IQ q₀).map_source (by rwa [extChartAt_source]))
      (vChart IQ c q₀ t) (ζ t)).2.1

theorem contDiff_variationMomentumPairing {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {C : ℝ → ℝ → Q} (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    (hC0 : ∀ t, C 0 t = c t) : ContDiff ℝ ∞ (variationMomentumPairing IQ L c ζ C) := by
  rw [contDiff_iff_contDiffAt]; intro t₀
  have ht₀ : c t₀ ∈ (chartAt HQ (c t₀)).source := mem_chart_source HQ (c t₀)
  obtain ⟨_, _, hδq_cd, _, _⟩ := contDiffAt_qChart_vChart_δqChart IQ hc hC hC0 ht₀
  obtain ⟨hpV_cd, _⟩ := contDiffAt_chart_partials IQ hL hc hζ ht₀
  refine (hpV_cd.clm_apply hδq_cd).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt HQ (c t₀)).open_source.preimage hc.continuous |>.mem_nhds ht₀] with t ht
  exact variationMomentumPairing_eq_chart IQ hC hC0 ht

private lemma hasDerivAt_L_chart {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {C : ℝ → ℝ → Q} {Z : ℝ → ℝ → ℝ} (hCZ : IsExtendedVariation IQ c ζ C Z)
    {q₀ : Q} {t₀ : ℝ} (ht₀_cc : t₀ ∈ Icc (0 : ℝ) 1) (ht₀ : c t₀ ∈ (chartAt HQ q₀).source) :
    HasDerivAt (fun s ↦ L (tangentLift IQ (C s) t₀, Z s t₀))
      (deriv (variationMomentumPairing IQ L c ζ C) t₀ -
        chartEulerLagrangeLHS IQ L c ζ q₀ t₀ (δqChart IQ C q₀ t₀) +
        partialZ IQ L (tangentLift IQ c t₀) (ζ t₀) * deriv (fun s ↦ Z s t₀) 0) 0 := by
  rcases (isExtendedVariation_iff IQ c ζ C Z).mp hCZ with ⟨hC_fix, hZ, hZ0, _⟩
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨hC, hC0, _, _⟩
  obtain ⟨_, _, hδq_cd, hq_s, hv_s⟩ := contDiffAt_qChart_vChart_δqChart IQ hc hC hC0 ht₀
  have hq_tgt : qChart IQ c q₀ t₀ ∈ (extChartAt IQ q₀).target := by
    rw [qChart_apply]; exact (extChartAt IQ q₀).map_source (by rwa [extChartAt_source])
  obtain ⟨hF_cd, hQ_eq, hV_eq, hZ_eq⟩ :=
    chartL_fderiv_decomp IQ hL q₀ hq_tgt (vChart IQ c q₀ t₀) (ζ t₀)
  let F : (EQ × EQ) × ℝ → ℝ := fun p ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2
  have hZs : HasDerivAt (fun s ↦ Z s t₀) (deriv (fun s ↦ Z s t₀) 0) 0 :=
    ((hZ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  have hL_eq : (fun s ↦ L (tangentLift IQ (C s) t₀, Z s t₀)) =ᶠ[𝓝 0]
      fun s ↦ F ((qChart IQ (C s) q₀ t₀, vChart IQ (C s) q₀ t₀), Z s t₀) := by
    filter_upwards [((chartAt HQ q₀).open_source.preimage
      (hC.continuous.comp (continuous_id.prodMk continuous_const))).mem_nhds
        (by rwa [hC0 t₀] : C 0 t₀ ∈ (chartAt HQ q₀).source)] with s hs
    simp only [F, chartL_apply, chartLift_qChart_vChart IQ (C s) hs]
  have hC0_fun : C 0 = c := funext hC0
  have hF_diff : DifferentiableAt ℝ F ((qChart IQ (C 0) q₀ t₀, vChart IQ (C 0) q₀ t₀), Z 0 t₀) := by
    rw [hC0_fun, hZ0 t₀ ht₀_cc]; exact hF_cd.differentiableAt (by simp)
  have hchain := (hF_diff.hasFDerivAt.comp_hasDerivAt 0 (by
    simpa using (((hq_s.hasFDerivAt.prodMk hv_s.hasFDerivAt).prodMk
      hZs.hasFDerivAt).hasDerivAt) : HasDerivAt
        (fun s ↦ ((qChart IQ (C s) q₀ t₀, vChart IQ (C s) q₀ t₀), Z s t₀))
        ((δqChart IQ C q₀ t₀, deriv (δqChart IQ C q₀) t₀), deriv (fun s ↦ Z s t₀) 0)
        0)).congr_of_eventuallyEq hL_eq
  rw [hC0_fun, hZ0 t₀ ht₀_cc] at hchain
  obtain ⟨hpV_cd, _⟩ := contDiffAt_chart_partials IQ hL hc hζ ht₀
  have hP_deriv : deriv (variationMomentumPairing IQ L c ζ C) t₀ =
      deriv (fun t ↦ partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)) t₀
        (δqChart IQ C q₀ t₀) +
        partialV IQ L q₀ (qChart IQ c q₀ t₀) (vChart IQ c q₀ t₀) (ζ t₀)
          (deriv (δqChart IQ C q₀) t₀) :=
    (((hpV_cd.differentiableAt (by simp)).hasDerivAt.clm_apply
      (hδq_cd.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [(chartAt HQ q₀).open_source.preimage hc.continuous |>.mem_nhds ht₀]
              with t ht; exact variationMomentumPairing_eq_chart IQ hC hC0 ht)).deriv
  have hpZ_eq : partialZ IQ L (tangentLift IQ c t₀) (ζ t₀) =
      fderiv ℝ F ((qChart IQ c q₀ t₀, vChart IQ c q₀ t₀), ζ t₀) ((0, 0), 1) := by
    rw [← hZ_eq, partialZ_apply]; congr 1; ext z'
    rw [chartL_apply, chartLift_qChart_vChart IQ c ht₀]
  have hsplit : ((δqChart IQ C q₀ t₀, deriv (δqChart IQ C q₀) t₀), deriv (fun s ↦ Z s t₀) 0) =
      inlQ (δqChart IQ C q₀ t₀) + inrV (deriv (δqChart IQ C q₀) t₀) +
        deriv (fun s ↦ Z s t₀) 0 • (((0 : EQ), (0 : EQ)), (1 : ℝ)) := by ext <;> simp [inlQ, inrV]
  refine hchain.congr_deriv ?_
  rw [hsplit, map_add, map_add, map_smul, smul_eq_mul, hP_deriv, chartEulerLagrangeLHS_apply,
    sub_apply, hQ_eq, hV_eq, hpZ_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]; ring

/-- **First-variation formula for weighted Lagrangian integrals.** -/
theorem first_variation_weighted_lagrangian {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {C : ℝ → ℝ → Q} {Z : ℝ → ℝ → ℝ} (hCZ : IsExtendedVariation IQ c ζ C Z) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..1, w t * L (tangentLift IQ (C s) t, Z s t))
      ((∫ t in (0 : ℝ)..1,
          -(deriv w t * variationMomentumPairing IQ L c ζ C t +
            w t * (deriv (fun r ↦ partialV IQ L (c t) (qChart IQ c (c t) r)
                (vChart IQ c (c t) r) (ζ r)) t -
              partialQ IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t))
                ((trivializationAt EQ (TangentSpace IQ) (c t)
                  (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2))) +
        ∫ t in (0 : ℝ)..1,
          w t * partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0) 0 := by
  rcases (isExtendedVariation_iff IQ c ζ C Z).mp hCZ with ⟨hC_fix, hZ, _, _⟩
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨hC, hC0, hCs0, hCs1⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ L (tangentLift IQ (C p.1) p.2, Z p.1 p.2)
  have hG_cd : ContDiff ℝ ∞ G := contDiff_L_comp_unc IQ hL hC hZ
  let P := variationMomentumPairing IQ L c ζ C
  have hP_cd : ContDiff ℝ ∞ P := contDiff_variationMomentumPairing IQ hL hc hζ hC hC0
  have hibp : ∫ t in (0 : ℝ)..1, w t * deriv P t = -∫ t in (0 : ℝ)..1, deriv w t * P t := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (fun t _ ↦ (hw.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ ↦ (hP_cd.differentiable (by simp) t).hasDerivAt)
      ((hw.continuous_deriv le_rfl).intervalIntegrable 0 1)
      ((hP_cd.continuous_deriv (by simp)).intervalIntegrable 0 1)]
    dsimp only [P]; rw [variationMomentumPairing_eq_zero_of_const IQ L c ζ C hCs1,
      variationMomentumPairing_eq_zero_of_const IQ L c ζ C hCs0]; ring
  have hpZ_cont := (contDiff_partialZ_along IQ hL hc hζ).continuous
  have hδz_cont : Continuous (fun t ↦ deriv (fun s ↦ Z s t) 0) :=
    (contDiff_iff_contDiffAt.mpr fun t ↦
      TauCeti.contDiffAt_deriv_slice_left (n := ∞) (by simpa using hZ.contDiffAt)).continuous
  have hGs_cont : Continuous (fun t ↦ deriv (fun s ↦ G (s, t)) 0) :=
    (contDiff_iff_contDiffAt.mpr fun t ↦
      TauCeti.contDiffAt_deriv_slice_left (n := ∞) (by simpa using hG_cd.contDiffAt)).continuous
  let E_term : ℝ → ℝ := fun t ↦ w t * (chartEulerLagrangeLHS IQ L c ζ (c t) t)
    ((trivializationAt EQ (TangentSpace IQ) (c t)
      (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)
  have hpt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      w t * deriv (fun s ↦ G (s, t)) 0 = w t * deriv P t - E_term t +
        w t * partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0 := by
    have hd := (hasDerivAt_L_chart IQ hL hc hζ hCZ ht (mem_chart_source HQ (c t))).deriv
    rw [δqChart_eq_triv_variationField IQ hC hC0 (mem_chart_source HQ (c t))] at hd
    dsimp only [G, P, E_term]; rw [hd]; ring
  have hE_eq : EqOn E_term (fun t ↦ w t * deriv P t - w t * deriv (fun s ↦ G (s, t)) 0 +
      w t * partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0) (Icc 0 1) :=
    fun t ht ↦ by dsimp [G, P]; linarith [hpt ht]
  have hE_contOn : ContinuousOn E_term (Icc 0 1) :=
    (((hw.continuous.mul (hP_cd.continuous_deriv (by simp))).sub
      (hw.continuous.mul hGs_cont)).add
      ((hw.continuous.mul hpZ_cont).mul hδz_cont)).continuousOn.congr hE_eq
  have hE_int : IntervalIntegrable E_term volume 0 1 :=
    hE_contOn.intervalIntegrable_of_Icc zero_le_one
  refine (hasDerivAt_weighted_unit_integral hw.continuous.continuousOn
    (hG_cd.of_le (by simp))).congr_deriv ?_
  have h1 : (∫ t in (0 : ℝ)..1, w t * deriv (fun s ↦ G (s, t)) 0) =
      (∫ t in (0 : ℝ)..1, (w t * deriv P t - E_term t)) + ∫ t in (0 : ℝ)..1,
        w t * partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0 := by
    have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
      (f := fun t ↦ w t * deriv P t - E_term t)
      (g := fun t ↦ w t * partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0)
      (((hw.continuous.mul (hP_cd.continuous_deriv (by simp))).intervalIntegrable 0 1).sub hE_int)
      (((hw.continuous.mul hpZ_cont).mul hδz_cont).intervalIntegrable 0 1)
    rw [← hadd]
    exact intervalIntegral.integral_congr fun t ht ↦ hpt (by rwa [uIcc_of_le zero_le_one] at ht)
  have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := volume)
    (f := fun t ↦ w t * deriv P t) (g := E_term)
    ((hw.continuous.mul (hP_cd.continuous_deriv (by simp))).intervalIntegrable 0 1)
    hE_int
  have hadd2 := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
    (f := fun t ↦ deriv w t * P t) (g := E_term)
    (((hw.continuous_deriv le_rfl).mul hP_cd.continuous).intervalIntegrable 0 1)
    hE_int
  rw [h1, hsub, hibp,
    show -(∫ t in (0 : ℝ)..1, deriv w t * P t) - ∫ t in (0 : ℝ)..1, E_term t =
      -((∫ t in (0 : ℝ)..1, deriv w t * P t) + ∫ t in (0 : ℝ)..1, E_term t) by ring,
    ← hadd2, ← intervalIntegral.integral_neg]; rfl

private lemma exists_chart_bump_variation {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c)
    {q₀ : Q} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hsrc : ∀ t ∈ Icc a b, c t ∈ (chartAt HQ q₀).source)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (v : EQ) :
    ∃ C : ℝ → ℝ → Q, IsFixedEndpointVariation IQ c C ∧
      (∀ t ∉ Ioo a b, ∀ s : ℝ, C s t = c t) ∧ (∀ t ∈ Icc a b, δqChart IQ C q₀ t = φ t • v) := by
  let K : Set EQ := (fun t ↦ extChartAt IQ q₀ (c t)) '' Icc a b
  have hK_cpct : IsCompact K := isCompact_Icc.image_of_continuousOn fun t ht ↦
    ((contMDiffAt_extChartAt' (I := IQ) (n := ∞) (hsrc t ht)).continuousAt.comp
      hc.continuous.continuousAt).continuousWithinAt
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_cpct.exists_thickening_subset_open (isOpen_extChartAt_target q₀)
    fun _ ⟨t, ht, hEq⟩ ↦ by
      rw [← hEq]; exact (extChartAt IQ q₀).map_source (by rw [extChartAt_source]; exact hsrc t ht)
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.bddAbove_image hφ.continuous.continuousOn.norm
  let B : ℝ := max 1 Mφ; have hB_pos : 0 < B := lt_max_of_lt_left zero_lt_one
  have hφ_bound (t : ℝ) : |φ t| ≤ B := by
    by_cases ht : t ∈ Icc a b
    · exact le_trans (hMφ ⟨t, ht, rfl⟩) (le_max_right 1 Mφ)
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (Ioo_subset_Icc_self (hsupp hm)),
        hB_pos.le]
  let r : ℝ := δ / (2 * B * (‖v‖ + 1)); have hr_pos : 0 < r := by positivity
  let α : ℝ → ℝ := fun s ↦ r * Real.sin (s / r)
  have hα_cd : ContDiff ℝ ∞ α :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const r))
  have hα_deriv : HasDerivAt α 1 0 :=
    ((((hasDerivAt_id 0).div_const r).sin).const_mul r).congr_deriv
      (by rw [zero_div, Real.cos_zero, one_mul, mul_one_div_cancel hr_pos.ne'])
  have hmem_tgt (s : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
      extChartAt IQ q₀ (c t) + (α s * φ t) • v ∈ (extChartAt IQ q₀).target := by
    apply hthick; rw [Metric.mem_thickening_iff]
    refine ⟨extChartAt IQ q₀ (c t), ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hr_pos]
    have h1 : r * |Real.sin (s / r)| * |φ t| * ‖v‖ ≤ r * 1 * B * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr_pos.le)
          (hφ_bound t) (abs_nonneg _) (mul_nonneg hr_pos.le zero_le_one)) (norm_nonneg _)
    have hv_lt : ‖v‖ < ‖v‖ + 1 := lt_add_one ‖v‖
    exact lt_of_le_of_lt h1 <| calc r * 1 * B * ‖v‖ = r * B * ‖v‖ := by ring
      _ < r * B * (‖v‖ + 1) := by gcongr
      _ = δ / 2 := by dsimp [r]; field_simp [hB_pos.ne', (by positivity : (‖v‖ + 1) ≠ 0)]
      _ < δ := half_lt_self hδ_pos
  let C : ℝ → ℝ → Q := fun s t ↦
    if t ∈ Ioo a b then (extChartAt IQ q₀).symm (extChartAt IQ q₀ (c t) + (α s * φ t) • v) else c t
  have hC_notIoo {t : ℝ} (ht : t ∉ Ioo a b) (s : ℝ) : C s t = c t :=
    ite_eq_right_iff.mpr fun h ↦ (ht h).elim
  have hC_out (s : ℝ) {t : ℝ} (ht : t ∉ tsupport φ) : C s t = c t := by
    by_cases hIoo : t ∈ Ioo a b
    · dsimp only [C]; rw [ite_eq_left_iff.mpr fun h ↦ (h hIoo).elim,
        image_eq_zero_of_notMem_tsupport ht, mul_zero, zero_smul, add_zero]
      exact (extChartAt IQ q₀).left_inv
        (by rw [extChartAt_source]; exact hsrc t (Ioo_subset_Icc_self hIoo))
    · exact hC_notIoo hIoo s
  have hC_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C) := fun p ↦ by
    by_cases hp : p.2 ∈ Ioo a b
    · have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contMDiff_snd
      have h1 :=
        (contMDiffAt_extChartAt' (hsrc p.2 (Ioo_subset_Icc_self hp))).comp p ((hc.comp hsnd) p)
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EQ) ∞
          (fun z : ℝ × ℝ ↦ (α z.1 * φ z.2) • v) :=
        (((hα_cd.comp contDiff_fst).mul (hφ.comp contDiff_snd)).smul
          contDiff_const).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
      have hsymm := (contMDiffOn_extChartAt_symm (I := IQ) (n := ∞) q₀).contMDiffAt
        ((isOpen_extChartAt_target q₀).mem_nhds (hmem_tgt p.1 (Ioo_subset_Icc_self hp)))
      refine (hsymm.comp p (h1.add (h2 p))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ p.1, hp⟩] with z hz
      exact ite_eq_left_iff.mpr fun h ↦ (h hz.2).elim
    · refine ((hc.comp contMDiff_snd) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod (isClosed_tsupport φ).isOpen_compl).mem_nhds
        ⟨mem_univ p.1, fun hm ↦ hp (hsupp hm)⟩] with z hz
      exact hC_out z.1 hz.2
  have hC0 (t : ℝ) : C 0 t = c t := by
    by_cases hIoo : t ∈ Ioo a b
    · dsimp only [C]; rw [ite_eq_left_iff.mpr fun h ↦ (h hIoo).elim, show α 0 = 0 by simp [α],
        zero_mul, zero_smul, add_zero]
      exact (extChartAt IQ q₀).left_inv
        (by rw [extChartAt_source]; exact hsrc t (Ioo_subset_Icc_self hIoo))
    · exact hC_notIoo hIoo 0
  refine ⟨C, (isFixedEndpointVariation_iff IQ c C).mpr ⟨hC_sm, hC0,
      hC_notIoo fun h ↦ (lt_of_le_of_lt ha h.1).false,
      hC_notIoo fun h ↦ (lt_of_lt_of_le h.2 hb).false⟩, fun _ ht ↦ hC_notIoo ht, fun t ht ↦ ?_⟩
  by_cases hIoo : t ∈ Ioo a b
  · have heval (s : ℝ) : extChartAt IQ q₀ (C s t) = extChartAt IQ q₀ (c t) + (α s * φ t) • v := by
      dsimp only [C]; rw [ite_eq_left_iff.mpr fun h ↦ (h hIoo).elim]
      exact (extChartAt IQ q₀).right_inv (hmem_tgt s ht)
    have hd : HasDerivAt (fun s ↦ extChartAt IQ q₀ (c t) + (α s * φ t) • v) (φ t • v) 0 := by
      simpa using (((hα_deriv.mul_const (φ t)).smul_const v).const_add (extChartAt IQ q₀ (c t)))
    rw [δqChart, funext heval, hd.deriv]
  · rw [δqChart, show (fun s ↦ extChartAt IQ q₀ (C s t)) = fun _ ↦ extChartAt IQ q₀ (c t)
      from funext fun s ↦ congrArg _ (hC_notIoo hIoo s), deriv_const,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hIoo (hsupp hm), zero_smul]

/-- **Weighted fundamental variational lemma for the Herglotz operator.** -/
theorem isHerglotzSolution_of_weighted_variation_eq_zero
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 1)) (hw_ne : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0)
    (horth : ∀ C : ℝ → ℝ → Q, IsFixedEndpointVariation IQ c C →
      ∫ t in (0 : ℝ)..1, w t *
        ((deriv (fun r ↦ partialV IQ L (c t) (qChart IQ c (c t) r) (vChart IQ c (c t) r) (ζ r)) t -
          partialQ IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t) -
          partialZ IQ L (tangentLift IQ c t) (ζ t) •
            partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t))
          ((trivializationAt EQ (TangentSpace IQ) (c t)
            (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)) = 0) :
    IsHerglotzSolution IQ L c ζ := by
  rw [isHerglotzSolution_iff]; intro t₀ ht₀; ext v
  simp only [sub_apply, smul_apply, smul_eq_mul]; rw [← sub_eq_zero]
  let q₀ := c t₀
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (((chartAt HQ q₀).open_source.preimage hc.continuous).mem_nhds (mem_chart_source HQ q₀))
  let a : ℝ := max 0 (t₀ - δ₁ / 2); let b : ℝ := min 1 (t₀ + δ₁ / 2)
  have ha : 0 ≤ a := le_max_left _ _; have hb : b ≤ 1 := min_le_left _ _
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have ht₀_ab : t₀ ∈ Icc a b := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsrc : ∀ t ∈ Icc a b, c t ∈ (chartAt HQ q₀).source := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (t₀ - δ₁ / 2), ht.1],
      by linarith [min_le_right 1 (t₀ + δ₁ / 2), ht.2]⟩)
  have hpZ_cd := contDiff_partialZ_along IQ hL hc hζ
  have hg_cont : ContinuousOn (fun t ↦ w t * chartHerglotzOp IQ L c ζ q₀ t v) (Icc a b) := by
    refine (hw_cont.mono (Icc_subset_Icc ha hb)).mul fun t ht ↦ ?_
    obtain ⟨hpV_cd, hpQ_cd⟩ := contDiffAt_chart_partials IQ hL hc hζ (hsrc t ht)
    have hderivV : ContDiffAt ℝ ∞
        (fun r ↦ deriv (fun s ↦ partialV IQ L q₀ (qChart IQ c q₀ s) (vChart IQ c q₀ s) (ζ s)) r)
        t := ((hpV_cd.fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
    exact (((hderivV.sub hpQ_cd).sub (hpZ_cd.contDiffAt.smul hpV_cd)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hvanish := TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hab hg_cont
    fun φ hφ _ htsupp ↦ by
      obtain ⟨C, hC_fix, hC_out, hδq_in⟩ := exists_chart_bump_variation IQ hc ha hb hsrc hφ htsupp v
      rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨hC, hC0, _, _⟩
      have hCZ : IsExtendedVariation IQ c ζ C (fun _ r ↦ ζ r) :=
        (isExtendedVariation_iff IQ c ζ C _).mpr
          ⟨hC_fix, hζ.comp contDiff_snd, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      let f_all : ℝ → ℝ := fun t ↦ w t * chartHerglotzOp IQ L c ζ (c t) t
        ((trivializationAt EQ (TangentSpace IQ) (c t)
          (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)
      have hf_out (t : ℝ) (ht : t ∉ Ioo a b) : f_all t = 0 := by
        dsimp only [f_all]
        rw [triv_variationField_eq_zero_of_const IQ (hC_out t ht), map_zero, mul_zero]
      have hf_ab : EqOn f_all (fun t ↦ w t * chartHerglotzOp IQ L c ζ q₀ t v * φ t) (Icc a b) :=
        fun t ht ↦ by
          have ht01 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb ht
          have hd1 := (hasDerivAt_L_chart IQ hL hc hζ hCZ ht01 (mem_chart_source HQ (c t))).deriv
          have hd2 := (hasDerivAt_L_chart IQ hL hc hζ hCZ ht01 (hsrc t ht)).deriv
          have hpV_eq := variationMomentumPairing_eq_chart IQ (L := L) (ζ := ζ) hC hC0 (hsrc t ht)
          rw [variationMomentumPairing_apply,
            ← δqChart_eq_triv_variationField IQ hC hC0 (mem_chart_source HQ (c t))] at hpV_eq
          dsimp only [f_all]
          rw [← δqChart_eq_triv_variationField IQ hC hC0 (mem_chart_source HQ (c t))]
          simp only [chartHerglotzOp_apply, sub_apply, smul_apply, smul_eq_mul,
            show chartEulerLagrangeLHS IQ L c ζ (c t) t (δqChart IQ C (c t) t) =
              chartEulerLagrangeLHS IQ L c ζ q₀ t (δqChart IQ C q₀ t) by linarith [hd1, hd2],
            hpV_eq, hδq_in t ht, map_smul]; ring
      have h_int_ab : IntervalIntegrable f_all volume a b :=
        ((hg_cont.mul hφ.continuous.continuousOn).intervalIntegrable_of_Icc hab.le).congr
          fun t ht ↦ by rw [uIoc_of_le hab.le] at ht; exact (hf_ab (Ioc_subset_Icc_self ht)).symm
      have h_int_0a : IntervalIntegrable f_all volume 0 a :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
          rw [uIoc_of_le ha] at ht; exact (hf_out t fun hm ↦ by linarith [ht.2, hm.1]).symm
      have h_int_b1 : IntervalIntegrable f_all volume b 1 :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
          rw [uIoc_of_le hb] at ht; exact (hf_out t fun hm ↦ by linarith [ht.1, hm.2]).symm
      have h0a_eq : ∫ t in (0 : ℝ)..a, f_all t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ha] at ht; exact hf_out t fun hm ↦ by linarith [ht.2, hm.1]
      have hb1_eq : ∫ t in b..(1 : ℝ), f_all t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hb] at ht; exact hf_out t fun hm ↦ by linarith [ht.1, hm.2]
      rw [show (∫ t in a..b, w t * chartHerglotzOp IQ L c ζ q₀ t v * φ t) =
          ∫ t in (0 : ℝ)..1, f_all t by
        rw [← intervalIntegral.integral_add_adjacent_intervals (h_int_0a.trans h_int_ab) h_int_b1,
          ← intervalIntegral.integral_add_adjacent_intervals h_int_0a h_int_ab, h0a_eq, hb1_eq,
          zero_add, add_zero]
        exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hab.le] at ht; exact (hf_ab ht).symm]
      exact horth C hC_fix
  simpa [chartHerglotzOp_apply, chartEulerLagrangeLHS_apply, q₀] using
    (mul_eq_zero.mp (hvanish t₀ ht₀_ab)).resolve_left (hw_ne t₀ ht₀)

/-- **First-variation formula for `lagrangianIntegralAction` under Chetaev admissibility**:
for any smooth `(L, c, ζ)` on a boundaryless manifold `Q` and any extended variation `(C, Z)`
satisfying `chetaevAdmissible IQ L c ζ C Z`, the derivative of `s ↦ ∫₀¹ L(C_s, Ċ_s, Z_s) dt` at
`s = 0` equals `-∫₀¹ (chartHerglotzOp IQ L c ζ (c t) t)(δc_triv t) dt`. -/
theorem deriv_lagrangianIntegralAction_of_chetaev {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {C : ℝ → ℝ → Q} {Z : ℝ → ℝ → ℝ} (hCZ : IsExtendedVariation IQ c ζ C Z)
    (hch : chetaevAdmissible IQ L c ζ C Z) :
    deriv (fun s ↦ lagrangianIntegralAction IQ L (C s) (Z s)) 0 =
      -∫ t in (0 : ℝ)..1,
        chartHerglotzOp IQ L c ζ (c t) t
          ((trivializationAt EQ (TangentSpace IQ) (c t)
            (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2) := by
  rcases (isExtendedVariation_iff IQ c ζ C Z).mp hCZ with ⟨hC_fix, hZ, _, _⟩
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨hC, hC0, _, _⟩
  have h1 := first_variation_weighted_lagrangian IQ hL hc hζ (contDiff_const (c := (1 : ℝ))) hCZ
  have hfun : (fun s ↦ ∫ t in (0 : ℝ)..1, (1 : ℝ) * L (tangentLift IQ (C s) t, Z s t)) =
      fun s ↦ lagrangianIntegralAction IQ L (C s) (Z s) := by
    ext s; simp [lagrangianIntegralAction_apply]
  rw [hfun] at h1
  have hd := h1.deriv
  simp only [deriv_const, zero_mul, zero_add, one_mul] at hd
  let G : ℝ × ℝ → ℝ := fun p ↦ L (tangentLift IQ (C p.1) p.2, Z p.1 p.2)
  have hG_cd : ContDiff ℝ ∞ G := contDiff_L_comp_unc IQ hL hC hZ
  let P := variationMomentumPairing IQ L c ζ C
  have hP_cd : ContDiff ℝ ∞ P := contDiff_variationMomentumPairing IQ hL hc hζ hC hC0
  have hpZ_cont := (contDiff_partialZ_along IQ hL hc hζ).continuous
  have hδz_cont : Continuous (fun t ↦ deriv (fun s ↦ Z s t) 0) :=
    (contDiff_iff_contDiffAt.mpr fun t ↦
      TauCeti.contDiffAt_deriv_slice_left (n := ∞) (by simpa using hZ.contDiffAt)).continuous
  have hGs_cont : Continuous (fun t ↦ deriv (fun s ↦ G (s, t)) 0) :=
    (contDiff_iff_contDiffAt.mpr fun t ↦
      TauCeti.contDiffAt_deriv_slice_left (n := ∞) (by simpa using hG_cd.contDiffAt)).continuous
  let E_term : ℝ → ℝ := fun t ↦ chartEulerLagrangeLHS IQ L c ζ (c t) t
    ((trivializationAt EQ (TangentSpace IQ) (c t)
      (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)
  have hpt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      deriv (fun s ↦ G (s, t)) 0 = deriv P t - E_term t +
        partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0 := by
    have hhd := (hasDerivAt_L_chart IQ hL hc hζ hCZ ht (mem_chart_source HQ (c t))).deriv
    rw [δqChart_eq_triv_variationField IQ hC hC0 (mem_chart_source HQ (c t))] at hhd
    dsimp only [G, P, E_term]; rw [hhd]
  have hE_eq : EqOn E_term (fun t ↦ deriv P t - deriv (fun s ↦ G (s, t)) 0 +
      partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0) (Icc 0 1) :=
    fun t ht ↦ by dsimp [G, P]; linarith [hpt ht]
  have hE_contOn : ContinuousOn E_term (Icc 0 1) :=
    (((hP_cd.continuous_deriv (by simp)).sub hGs_cont).add
      (hpZ_cont.mul hδz_cont)).continuousOn.congr hE_eq
  have hE_int : IntervalIntegrable E_term volume 0 1 :=
    hE_contOn.intervalIntegrable_of_Icc zero_le_one
  have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
    (f := fun t ↦ -E_term t)
    (g := fun t ↦ partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0)
    hE_int.neg ((hpZ_cont.mul hδz_cont).intervalIntegrable 0 1)
  have hcongr : (∫ t in (0 : ℝ)..1,
      (-E_term t + partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0)) =
      ∫ t in (0 : ℝ)..1, -chartHerglotzOp IQ L c ζ (c t) t
        ((trivializationAt EQ (TangentSpace IQ) (c t)
          (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hch_t := (chetaevAdmissible_iff IQ L c ζ C Z).mp hch t ht
    dsimp only [E_term]
    rw [chartHerglotzOp_apply, hch_t, sub_apply, smul_apply, smul_eq_mul]; ring
  have hd' : deriv (fun s ↦ lagrangianIntegralAction IQ L (C s) (Z s)) 0 =
      (∫ t in (0 : ℝ)..1, -E_term t) +
        ∫ t in (0 : ℝ)..1, partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z s t) 0 := by
    rw [hd]; congr 1
  rw [hd', ← hadd, hcongr, intervalIntegral.integral_neg]

end BoundarylessFirstVariation

/-- Smooth global extension of `w.1.action` on `[-1/4, 5/4]` for `w ∈ Ω̃_L(q₀, q₁, z₀)`. -/
theorem exists_smooth_action_extension {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {q₀ q₁ : Q} {z₀ : ℝ} (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧
      EqOn ζ (herglotzActionODE IQ L z₀ w.1.curve.1) (Icc (-1 / 4) (5 / 4)) ∧
      (∀ t : Icc (0 : ℝ) 1, w.1.action t = ζ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv ζ t = L (tangentLift IQ w.1.curve.1 t, ζ t)) := by
  let c := w.1.curve.1; let ζ₀ := herglotzActionODE IQ L z₀ c
  let f : ℝ × ℝ → ℝ := fun p ↦ L (tangentLift IQ c p.1, p.2)
  have hf_cd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp (hL.comp
    (((contMDiff_tangentLift IQ c.contMDiff).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff))
  have hζ₀_deriv : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt ζ₀ (f (t, ζ₀ t)) t := fun t ht ↦ by
    have htl : Continuous (tangentLift IQ c) := (contMDiff_tangentLift IQ c.contMDiff).continuous
    obtain ⟨K, hK⟩ := ((locallyUniformlyLipschitzInAction_iff IQ L).mp hLip)
      (tangentLift IQ c '' Icc (-1) 2) (isCompact_Icc.image htl)
    have hcont_f : Continuous (uncurry fun s z ↦ L (tangentLift IQ c s, z)) :=
      hL.continuous.comp ((htl.comp continuous_fst).prodMk continuous_snd)
    dsimp only [ζ₀, f]; rw [herglotzActionODE_def]
    exact ODE.hasDerivAt_nonautFlow ⟨by norm_num, by norm_num⟩ hcont_f.continuousOn
      (fun s hs z₁ z₂ ↦ by simpa only [Real.norm_eq_abs] using hK _ ⟨s, hs, rfl⟩ z₁ z₂) z₀ ht
  have hζ₀_cd : ContDiffOn ℝ ∞ ζ₀ (Ioo (-1) 2) := contDiffOn_infty.mpr fun n ↦ by
    induction n with
    | zero => exact contDiffOn_zero.mpr ((continuousOn_herglotzActionODE IQ hL.continuous hLip
        c.contMDiff z₀).mono Ioo_subset_Icc_self)
    | succ n ih =>
      refine fun t ht ↦ (contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (f (x, ζ₀ x)),
          ⟨Ioo (-1) 2, isOpen_Ioo.mem_nhds ht, fun x hx ↦ (hζ₀_deriv x hx).hasFDerivAt⟩,
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
            (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp t
              ((hf_cd.of_le (by simp)).contDiffAt.comp t
                (contDiffAt_id.prodMk (ih.contDiffAt (isOpen_Ioo.mem_nhds ht))))⟩).contDiffWithinAt
  let χ : ℝ → ℝ := TauCeti.smoothSubintervalBump (-1) 2; let ζ : ℝ → ℝ := fun t ↦ χ t * ζ₀ t
  have hχ_supp : tsupport χ ⊆ Ioo (-1) 2 :=
    TauCeti.tsupport_smoothSubintervalBump_subset_Ioo (by norm_num)
  have hζ_cd : ContDiff ℝ ∞ ζ := contDiff_iff_contDiffAt.mpr fun t ↦ by
    by_cases ht : t ∈ Ioo (-1 : ℝ) 2
    · exact (TauCeti.contDiff_smoothSubintervalBump (-1) 2).contDiffAt.mul
        (hζ₀_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun hm ↦ ht (hχ_supp hm)]
        with s hs; simp [ζ, image_eq_zero_of_notMem_tsupport hs]
  have heq_q : EqOn ζ ζ₀ (Icc (-1 / 4) (5 / 4)) := fun t ht ↦ by
    have hχ1 := @TauCeti.smoothSubintervalBump_eq_one_of_mem_Icc (-1) 2 t (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [ζ, χ, hχ1]
  refine ⟨ζ, hζ_cd, heq_q, fun t ↦ (constrainedHerglotzPaths_action_eq_herglotzActionODE IQ
    hL.continuous hLip w t).trans (heq_q ⟨by linarith [t.2.1], by linarith [t.2.2]⟩).symm,
    fun t ht ↦ ?_⟩
  have hd := (hζ₀_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) heq_q)
  rw [hd.deriv, ← heq_q ⟨by linarith [ht.1], by linarith [ht.2]⟩]

end VariationalFirstVariation

end Papers.arxiv_2211_17058
