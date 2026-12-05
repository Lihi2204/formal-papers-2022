module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Seminorm
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Manifold Embeddings, `C¹_b` Space, and Whitney Openness for Section 4.2

Foundational definitions, open-neighborhood embedding extensions, and elementary `C¹` openness
theorems supporting Section 4.2 (`Embedding the fixed points`,
`elsarticle-template-num.tex:617-690`) of Allen G. Hart, *"Generalised Synchronisations,
Embeddings, and Approximations for Continuous Time Reservoir Computers"*, `arXiv:2211.09515`
(`CC BY 4.0`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsImmersionAt`, `IsEmbeddingOn`, `IsGenericProperty`, `IsGenericOn`, `fixedPoints`: Section 4.2
  definitions (`L617-631`) with bridges to Mathlib's `IsDiffImmersionAt`, `TauCeti.mvfderiv`, and
  compact topological embeddings `Topology.IsEmbedding`.
- `exists_open_isEmbedding_of_isCompact`: open-neighborhood embedding extension for a `C¹`
  embedding on a compact subset (`Remark`, `L625-627`).
- `BoundedC1Map`: normed space `C^1_b(M, F)` of bounded `C¹` maps (`L658-688`), with
  `continuous_toContMDiffMap_manifoldWeakWhitney`, `homeomorph_toContMDiffMap_of_compactSpace`,
  `isOpen_immersionOn_finite`, `isOpen_embeddingOn_manifoldWeakWhitney`, and
  `isOpen_embeddingOn_compact`.

## Source correspondence (`elsarticle-template-num.tex`)

- `L617-623`: `IsImmersionAt`, `IsEmbeddingOn`.
- `L625-627`: `exists_open_isEmbedding_of_isCompact`.
- `L629-631`: `IsGenericProperty`, `IsGenericOn`.
- `L653`, `L658-688`, `L774`: `BoundedC1Map`, `isOpen_immersionOn_finite`,
  `isOpen_embeddingOn_manifoldWeakWhitney`, `isOpen_embeddingOn_compact`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Bundle ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2211_09515

/-! ### 1. Section 4.2 Definitions, Bridges, and Local Injectivity on Compact Sets -/

section Section42Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f : M → F` is an immersion at `m ∈ M` (`L617-619`) if it is differentiable at `m` and
`mfderiv I 𝓘(ℝ, F) f m` is injective. -/
def IsImmersionAt (f : M → F) (m : M) : Prop :=
  MDifferentiableAt I 𝓘(ℝ, F) f m ∧ Function.Injective (mfderiv I 𝓘(ℝ, F) f m)

/-- Defining equivalence for `IsImmersionAt`. -/
theorem isImmersionAt_def (f : M → F) (m : M) :
    IsImmersionAt I f m ↔
      MDifferentiableAt I 𝓘(ℝ, F) f m ∧ Function.Injective (mfderiv I 𝓘(ℝ, F) f m) :=
  Iff.rfl

/-- Characterization of `IsImmersionAt` via `mvfderiv I f m`. -/
theorem isImmersionAt_iff_mvfderiv (f : M → F) (m : M) :
    IsImmersionAt I f m ↔
      MDifferentiableAt I 𝓘(ℝ, F) f m ∧ Function.Injective (mvfderiv I f m) := by
  rw [isImmersionAt_def, TauCeti.injective_mvfderiv_iff]

/-- Equivalence between `IsImmersionAt` and Mathlib's `IsDiffImmersionAt` for finite-dimensional
target space `F`. -/
theorem isImmersionAt_iff_isDiffImmersionAt [FiniteDimensional ℝ F] (f : M → F) (m : M) :
    IsImmersionAt I f m ↔ IsDiffImmersionAt I 𝓘(ℝ, F) f m :=
  ⟨fun h ↦ IsDiffImmersionAt.of_injective_of_finiteDimensional h.2,
    fun h ↦ ⟨h.mdifferentiableAt, h.mfderiv_injective⟩⟩

/-- Every `IsImmersionAt` is continuous at `m`. -/
theorem IsImmersionAt.continuousAt {f : M → F} {m : M} (h : IsImmersionAt I f m) :
    ContinuousAt f m :=
  h.1.continuousAt

/-- Agreement on a neighborhood preserves `IsImmersionAt`. -/
theorem IsImmersionAt.congr_of_eventuallyEq {f g : M → F} {m : M}
    (h : IsImmersionAt I f m) (hfg : g =ᶠ[𝓝 m] f) : IsImmersionAt I g m :=
  (isImmersionAt_iff_mvfderiv I g m).mpr
    ⟨h.1.congr_of_eventuallyEq hfg, by
      rw [hfg.mvfderiv_eq]; exact ((isImmersionAt_iff_mvfderiv I f m).mp h).2⟩

/-- A map `f : M → F` is an embedding on `X : Set M` (`L621-623`) if `f` is an immersion at
every `m ∈ X` and `Set.InjOn f X`. -/
def IsEmbeddingOn (f : M → F) (X : Set M) : Prop :=
  (∀ m ∈ X, IsImmersionAt I f m) ∧ Set.InjOn f X

/-- Defining equivalence for `IsEmbeddingOn`. -/
theorem isEmbeddingOn_def (f : M → F) (X : Set M) :
    IsEmbeddingOn I f X ↔ (∀ m ∈ X, IsImmersionAt I f m) ∧ Set.InjOn f X :=
  Iff.rfl

/-- `IsEmbeddingOn` is antitone with respect to subsets. -/
theorem IsEmbeddingOn.mono {f : M → F} {X Y : Set M} (hXY : X ⊆ Y) (h : IsEmbeddingOn I f Y) :
    IsEmbeddingOn I f X :=
  ⟨fun m hm ↦ h.1 m (hXY hm), h.2.mono hXY⟩

omit [NormedSpace ℝ F] in
/-- On a compact set `X` in a Hausdorff target `F`, a continuous injective map `f` restricts to a
topological embedding `Topology.IsEmbedding (X.domRestrict f)`. -/
theorem isEmbedding_domRestrict_of_isCompact [T2Space F] {f : M → F} {X : Set M}
    (hX : IsCompact X) (hf_cont : ContinuousOn f X) (hf_inj : Set.InjOn f X) :
    Topology.IsEmbedding (X.domRestrict f) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have hcont : Continuous (X.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf_cont
  have hinj : Function.Injective (X.domRestrict f) := fun x y hxy ↦
    Subtype.ext (hf_inj x.2 y.2 hxy)
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont hinj hcont.isClosedMap).isEmbedding

/-- Every `IsEmbeddingOn` on a compact set `X` induces a topological embedding
`X.domRestrict f`. -/
theorem IsEmbeddingOn.isEmbedding_domRestrict [T2Space F] {f : M → F} {X : Set M}
    (hX : IsCompact X) (h : IsEmbeddingOn I f X) :
    Topology.IsEmbedding (X.domRestrict f) :=
  isEmbedding_domRestrict_of_isCompact hX
    (fun m hm ↦ (h.1 m hm).continuousAt.continuousWithinAt) h.2

/-- A property on a topological space `α` is generic if it holds on an open and dense subset
(`L629-631`). -/
def IsGenericProperty {α : Type*} [TopologicalSpace α] (P : α → Prop) : Prop :=
  IsOpen {x | P x} ∧ Dense {x | P x}

/-- Defining equivalence for `IsGenericProperty`. -/
theorem isGenericProperty_def {α : Type*} [TopologicalSpace α] (P : α → Prop) :
    IsGenericProperty P ↔ IsOpen {x | P x} ∧ Dense {x | P x} := Iff.rfl

/-- A property `P` is generic on a subset `S` (`L629-631`) if it holds on a dense open subset
of `S` with the subspace topology. -/
def IsGenericOn {α : Type*} [TopologicalSpace α] (S : Set α) (P : α → Prop) : Prop :=
  IsOpen (Subtype.val ⁻¹' {x | P x} : Set S) ∧ Dense (Subtype.val ⁻¹' {x | P x} : Set S)

/-- Defining equivalence for `IsGenericOn`. -/
theorem isGenericOn_def {α : Type*} [TopologicalSpace α] (S : Set α) (P : α → Prop) :
    IsGenericOn S P ↔
      IsOpen (Subtype.val ⁻¹' {x | P x} : Set S) ∧ Dense (Subtype.val ⁻¹' {x | P x} : Set S) :=
  Iff.rfl

/-- Fixed points of a flow `φ : Flow ℝ M`: points satisfying `φ t m = m` for all `t : ℝ`. -/
def fixedPoints (φ : Flow ℝ M) : Set M := {m : M | ∀ t : ℝ, φ t m = m}

/-- Membership characterization of `fixedPoints`. -/
@[simp] theorem mem_fixedPoints_iff {φ : Flow ℝ M} {m : M} :
    m ∈ fixedPoints φ ↔ ∀ t : ℝ, φ t m = m := Iff.rfl

end Section42Defs

section LocalInjectivity

private lemma exists_pos_mul_norm_le_of_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (hL : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ≤ ‖L v‖ := by
  by_cases hE : Subsingleton E
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
  have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hS_ne L.continuous.norm.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
  have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hc_pos : 0 < ‖L v₀‖ := norm_pos_iff.mpr fun h0 ↦ hv₀_ne (hL (h0.trans (map_zero L).symm))
  refine ⟨‖L v₀‖, hc_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_mem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn_pos.ne']
  have hle : ‖L v₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := hv₀_min hu_mem
  rw [map_smul, norm_smul, norm_inv, norm_norm] at hle
  calc ‖L v₀‖ * ‖v‖
    _ ≤ (‖v‖⁻¹ * ‖L v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle hvn_pos.le
    _ = ‖L v‖ := by rw [mul_comm ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ hvn_pos.ne', mul_one]

private lemma ball_biLipschitz_and_injOn_of_fderiv_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L₀ : E →L[ℝ] F} {c : ℝ} (hc : 0 < c) (hL₀ : ∀ v : E, c * ‖v‖ ≤ ‖L₀ v‖)
    {g : E → F} {x₀ : E} {r : ℝ} (hg_diff : DifferentiableOn ℝ g (Metric.ball x₀ r))
    (hg_close : ∀ z ∈ Metric.ball x₀ r, ‖fderiv ℝ g z - L₀‖ ≤ c / 2) :
    (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, (c / 2) * ‖y - x‖ ≤ ‖g y - g x‖) ∧
      Set.InjOn g (Metric.ball x₀ r) ∧
      (∀ z ∈ Metric.ball x₀ r, Function.Injective (fderiv ℝ g z)) := by
  have h_bilip : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      (c / 2) * ‖y - x‖ ≤ ‖g y - g x‖ := fun x hx y hy ↦ by
    let hfun : E → F := fun w ↦ g w - L₀ w
    have hh_diff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ hfun z := fun z hz ↦
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).sub L₀.differentiableAt
    have hh_bound : ∀ z ∈ Metric.ball x₀ r, ‖fderiv ℝ hfun z‖ ≤ c / 2 := fun z hz ↦ by
      have hfd : fderiv ℝ hfun z = fderiv ℝ g z - L₀ := by
        have hgd : DifferentiableAt ℝ g z :=
          hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
        rw [show hfun = fun w ↦ g w - L₀ w from rfl, fderiv_fun_sub hgd L₀.differentiableAt,
          L₀.fderiv]
      rw [hfd]
      exact hg_close z hz
    have hmv : ‖hfun y - hfun x‖ ≤ (c / 2) * ‖y - x‖ :=
      (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le hh_diff hh_bound hx hy
    have heq : hfun y - hfun x = (g y - g x) - L₀ (y - x) := by
      simp only [hfun, map_sub]; abel
    rw [heq] at hmv
    have htri : ‖L₀ (y - x)‖ ≤ ‖g y - g x‖ + ‖(g y - g x) - L₀ (y - x)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (g y - g x) ((g y - g x) - L₀ (y - x))
    linarith [hL₀ (y - x)]
  refine ⟨h_bilip, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩
  · have hle : (c / 2) * ‖y - x‖ ≤ 0 := by simpa [hxy] using h_bilip x hx y hy
    have hnorm0 : ‖y - x‖ ≤ 0 := nonpos_of_mul_nonpos_right hle (half_pos hc)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm
  · refine (injective_iff_map_eq_zero (fderiv ℝ g z)).mpr fun v hv ↦ ?_
    have h1 : ‖L₀ v‖ ≤ ‖fderiv ℝ g z v‖ + ‖(fderiv ℝ g z - L₀) v‖ := by
      simpa only [FunLike.coe_sub, Pi.sub_apply, sub_sub_cancel] using
        norm_sub_le (fderiv ℝ g z v) ((fderiv ℝ g z - L₀) v)
    have h2 : ‖(fderiv ℝ g z - L₀) v‖ ≤ (c / 2) * ‖v‖ :=
      ((fderiv ℝ g z - L₀).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hg_close z hz) (norm_nonneg v))
    rw [hv, norm_zero, zero_add] at h1
    have hle : (c / 2) * ‖v‖ ≤ 0 := by linarith [hL₀ v]
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (half_pos hc))

private lemma fderiv_comp_extChartAt_symm_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {p : M} {z : E}
    (hz : z ∈ interior (extChartAt I p).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I p).symm z))
    (v : E) :
    fderiv ℝ (f ∘ (extChartAt I p).symm) z v =
      mvfderiv I f ((extChartAt I p).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z (v : TangentSpace 𝓘(ℝ, E) z)) := by
  have h_tgt_mem : (extChartAt I p).target ∈ 𝓝 z := _root_.mem_nhds_iff.mpr
    ⟨interior (extChartAt I p).target, interior_subset, isOpen_interior, hz⟩
  have h_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm z :=
    ((contMDiffOn_extChartAt_symm p).mdifferentiableOn one_ne_zero z
      (interior_subset hz)).mdifferentiableAt h_tgt_mem
  let vT : TangentSpace 𝓘(ℝ, E) z := v
  change fderiv ℝ (f ∘ (extChartAt I p).symm) z vT = _
  rw [← TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (f ∘ (extChartAt I p).symm) z vT,
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp z hf h_symm, ContinuousLinearMap.comp_apply,
    ← mvfderiv_apply_eq_mfderiv_apply]

private lemma isImmersionAt_iff_injective_fderiv_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {p : M} {z : E}
    (hz : z ∈ interior (extChartAt I p).target) :
    IsImmersionAt I f ((extChartAt I p).symm z) ↔
      Function.Injective (fderiv ℝ (f ∘ (extChartAt I p).symm) z) := by
  let m := (extChartAt I p).symm z
  have hm_src : m ∈ (chartAt H p).source := by
    simpa only [← extChartAt_source I] using (extChartAt I p).map_target (interior_subset hz)
  have hm_eq : extChartAt I p m = z := (extChartAt I p).right_inv (interior_subset hz)
  have hmf : MDifferentiableAt I 𝓘(ℝ, F) f m := (hf m).mdifferentiableAt one_ne_zero
  have h_tgt_mem : (extChartAt I p).target ∈ 𝓝 z := _root_.mem_nhds_iff.mpr
    ⟨interior (extChartAt I p).target, interior_subset, isOpen_interior, hz⟩
  have h_range_mem : Set.range I ∈ 𝓝 z :=
    mem_of_superset h_tgt_mem (extChartAt_target_subset_range p)
  have h_symm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm z :=
    ((contMDiffOn_extChartAt_symm p).mdifferentiableOn one_ne_zero z
      (interior_subset hz)).mdifferentiableAt h_tgt_mem
  have h_symm_eq : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z =
      (trivializationAt E (TangentSpace I) p).symmL ℝ m := by
    have h1 : mfderiv[Set.range I] (extChartAt I p).symm z =
        mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z :=
      mfderivWithin_eq_mfderiv
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
          (UniqueDiffWithinAt.mono_nhds uniqueDiffWithinAt_univ (by
            rw [nhdsWithin_univ, nhdsWithin_eq_nhds.mpr h_range_mem])))
        h_symm_mdiff
    rw [← h1, ← hm_eq]
    exact (TangentBundle.symmL_trivializationAt hm_src).symm
  have h_bij : Function.Bijective (fun v : E ↦
      mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z (v : TangentSpace 𝓘(ℝ, E) z)) := by
    have hfun : (fun v : E ↦
        mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z (v : TangentSpace 𝓘(ℝ, E) z)) =
        (trivializationAt E (TangentSpace I) p).symmL ℝ m := by
      ext v
      exact congrArg (fun (L : E →L[ℝ] TangentSpace I m) ↦ L v) h_symm_eq
    rw [hfun]
    exact ⟨Function.LeftInverse.injective (fun v ↦
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hm_src v),
      Function.RightInverse.surjective (fun u ↦
        (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hm_src u)⟩
  have h_fd : (fderiv ℝ (f ∘ (extChartAt I p).symm) z : E → F) =
      (mvfderiv I f m) ∘ (fun v : E ↦
        mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z (v : TangentSpace 𝓘(ℝ, E) z)) :=
    funext fun v ↦ fderiv_comp_extChartAt_symm_apply hz hmf v
  rw [isImmersionAt_iff_mvfderiv, h_fd]
  refine ⟨fun ⟨_, hinj⟩ ↦ hinj.comp h_bij.injective, fun hinj ↦ ⟨hmf, ?_⟩⟩
  intro u₁ u₂ hu
  obtain ⟨v₁, rfl⟩ := h_bij.surjective u₁
  obtain ⟨v₂, rfl⟩ := h_bij.surjective u₂
  exact congrArg _ (hinj hu)

private lemma exists_chart_ball_local_embedding_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ : M → F} (hf₀ : ContMDiff I 𝓘(ℝ, F) 1 f₀)
    {p : M} (hp : IsImmersionAt I f₀ p) :
    ∃ (r c : ℝ), 0 < r ∧ 0 < c ∧
      Metric.closedBall (extChartAt I p p) r ⊆ interior (extChartAt I p).target ∧
      (∀ v : E, c * ‖v‖ ≤ ‖fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p) v‖) ∧
      (∀ z ∈ Metric.ball (extChartAt I p p) r,
        ‖fderiv ℝ (f₀ ∘ (extChartAt I p).symm) z -
          fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p)‖ ≤ c / 4) := by
  let x_p := extChartAt I p p
  let g₀ : E → F := f₀ ∘ (extChartAt I p).symm
  have hx_p : x_p ∈ interior (extChartAt I p).target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  have hp' : IsImmersionAt I f₀ ((extChartAt I p).symm x_p) := by
    simpa only [x_p, extChartAt_to_inv] using hp
  have hinj : Function.Injective (fderiv ℝ g₀ x_p) :=
    (isImmersionAt_iff_injective_fderiv_chart hf₀ hx_p).mp hp'
  obtain ⟨c, hc, hc_bound⟩ := exists_pos_mul_norm_le_of_injective hinj
  have hg₀_c1 : ContDiffAt ℝ 1 g₀ x_p := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g₀ x_p := by
      refine (hf₀ ((extChartAt I p).symm x_p)).comp x_p ?_
      refine ((contMDiffOn_extChartAt_symm p).contMDiffAt ?_)
      rw [_root_.mem_nhds_iff]
      exact ⟨interior (extChartAt I p).target, interior_subset, isOpen_interior, hx_p⟩
    exact h1.contDiffAt
  have hcont_fd : ContinuousAt (fderiv ℝ g₀) x_p := hg₀_c1.continuousAt_fderiv one_ne_zero
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_p)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
    (hcont_fd.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity : 0 < c / 4)))
  let r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := by positivity
  refine ⟨r, c, hr, hc, ?_, hc_bound, fun z hz ↦ ?_⟩
  · exact (Metric.closedBall_subset_ball
      (by dsimp [r]; linarith [min_le_left r₁ r₂, hr₁])).trans hr₁_sub
  · have hz2 : z ∈ Metric.ball x_p r₂ :=
      Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_right r₁ r₂, hr₂]) hz
    have hmem : fderiv ℝ g₀ z ∈ Metric.ball (fderiv ℝ g₀ x_p) (c / 4) := hr₂_sub hz2
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hmem).le

private lemma local_chart_ball_embedding_of_fderiv_diff_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    {p : M} {r c : ℝ} (hc : 0 < c)
    (hball : Metric.closedBall (extChartAt I p p) r ⊆ interior (extChartAt I p).target)
    (hc_bound : ∀ v : E, c * ‖v‖ ≤ ‖fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p) v‖)
    (hf₀_close : ∀ z ∈ Metric.ball (extChartAt I p p) r,
      ‖fderiv ℝ (f₀ ∘ (extChartAt I p).symm) z -
        fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p)‖ ≤ c / 4)
    (hdiff_close : ∀ z ∈ Metric.ball (extChartAt I p p) r,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) z -
        fderiv ℝ (f₀ ∘ (extChartAt I p).symm) z‖ ≤ c / 4) :
    let U := (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) r
    (∀ m ∈ U, IsImmersionAt I f m) ∧ Set.InjOn f U := by
  intro U
  let g : E → F := f ∘ (extChartAt I p).symm
  have hsub_int : Metric.ball (extChartAt I p p) r ⊆ interior (extChartAt I p).target :=
    Metric.ball_subset_closedBall.trans hball
  have hg_c1 : ContDiffOn ℝ 1 g (Metric.ball (extChartAt I p p) r) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g (Metric.ball (extChartAt I p p) r) := by
      refine hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).mono ?_)
      exact hsub_int.trans interior_subset
    exact h1.contDiffOn
  have hg_diff : DifferentiableOn ℝ g (Metric.ball (extChartAt I p p) r) :=
    hg_c1.differentiableOn one_ne_zero
  have hg_close : ∀ z ∈ Metric.ball (extChartAt I p p) r,
      ‖fderiv ℝ g z - fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p)‖ ≤ c / 2 :=
    fun z hz ↦ by
      calc ‖fderiv ℝ g z - fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p)‖
        _ ≤ ‖fderiv ℝ g z - fderiv ℝ (f₀ ∘ (extChartAt I p).symm) z‖ +
              ‖fderiv ℝ (f₀ ∘ (extChartAt I p).symm) z -
                fderiv ℝ (f₀ ∘ (extChartAt I p).symm) (extChartAt I p p)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c / 4 + c / 4 := add_le_add (hdiff_close z hz) (hf₀_close z hz)
        _ = c / 2 := by ring
  obtain ⟨_, hg_inj, hg_fd_inj⟩ := ball_biLipschitz_and_injOn_of_fderiv_sub_le
    hc hc_bound hg_diff hg_close
  refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ hfm ↦ ?_⟩
  · have hzm : extChartAt I p m ∈ interior (extChartAt I p).target := hsub_int hm.2
    have hm_eq : (extChartAt I p).symm (extChartAt I p m) = m := (extChartAt I p).left_inv hm.1
    rw [← hm_eq]
    exact (isImmersionAt_iff_injective_fderiv_chart hf hzm).mpr (hg_fd_inj _ hm.2)
  · have hm_eq1 : g (extChartAt I p m₁) = f m₁ := by
      simp only [g, Function.comp_apply, (extChartAt I p).left_inv hm₁.1]
    have hm_eq2 : g (extChartAt I p m₂) = f m₂ := by
      simp only [g, Function.comp_apply, (extChartAt I p).left_inv hm₂.1]
    have hcoord := hg_inj hm₁.2 hm₂.2 (by rw [hm_eq1, hm_eq2, hfm])
    calc m₁ = (extChartAt I p).symm (extChartAt I p m₁) := ((extChartAt I p).left_inv hm₁.1).symm
      _ = (extChartAt I p).symm (extChartAt I p m₂) := congrArg _ hcoord
      _ = m₂ := (extChartAt I p).left_inv hm₂.1

/-- **Remark (`L625-627`)**: if `X : Set M` is compact and `f : M → F` is `C¹` and an embedding on
`X`, then there exists an open neighborhood `Ω ⊇ X` (precompact in `M`) such that
`IsEmbeddingOn I f Ω` and `Topology.IsEmbedding (Ω.domRestrict f)`. -/
theorem exists_open_isEmbedding_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space F]
    {f : M → F} {X : Set M} (hX : IsCompact X) (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    (hEmb : IsEmbeddingOn I f X) :
    ∃ Ω : Set M, IsOpen Ω ∧ X ⊆ Ω ∧ IsEmbeddingOn I f Ω ∧
      Topology.IsEmbedding (Ω.domRestrict f) := by
  classical
  let U_of : M → Set M := fun p ↦
    if hp : p ∈ X then
      let data := exists_chart_ball_local_embedding_data hf (hEmb.1 p hp)
      (extChartAt I p).source ∩
        extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) data.choose
    else ∅
  have hU_open : ∀ p : M, IsOpen (U_of p) := fun p ↦ by
    dsimp only [U_of]
    split_ifs with hp
    · exact isOpen_extChartAt_preimage' p Metric.isOpen_ball
    · exact isOpen_empty
  have hp_mem : ∀ p ∈ X, p ∈ U_of p := fun p hp ↦ by
    dsimp only [U_of]
    split_ifs
    refine ⟨mem_extChartAt_source p, ?_⟩
    obtain ⟨c, hr, _⟩ := (exists_chart_ball_local_embedding_data hf (hEmb.1 p hp)).choose_spec
    exact Metric.mem_ball_self hr
  have hU_prop : ∀ p ∈ X, (∀ m ∈ U_of p, IsImmersionAt I f m) ∧ Set.InjOn f (U_of p) :=
    fun p hp ↦ by
      dsimp only [U_of]
      split_ifs
      obtain ⟨c, hr, hc, hball, hbound, hclose⟩ :=
        (exists_chart_ball_local_embedding_data hf (hEmb.1 p hp)).choose_spec
      exact local_chart_ball_embedding_of_fderiv_diff_le hf hc hball hbound hclose
        fun z _ ↦ by rw [sub_self, norm_zero]; positivity
  obtain ⟨t, ht_sub, _, ht_cover⟩ := hX.elim_finite_subcover_image
    (fun p _ ↦ hU_open p) (fun p hp ↦ Set.mem_biUnion hp (hp_mem p hp))
  let D : Set (M × M) := ⋃ p ∈ t, U_of p ×ˢ U_of p
  have hD_open : IsOpen D := isOpen_biUnion fun p _ ↦ (hU_open p).prod (hU_open p)
  let G : Set (M × M) := D ∪ {q : M × M | f q.1 ≠ f q.2}
  have hG_open : IsOpen G := by
    refine hD_open.union ?_
    have hdiag : IsClosed (Set.diagonal F) := isClosed_diagonal
    have hmap : Continuous (fun q : M × M ↦ (f q.1, f q.2)) :=
      (hf.continuous.comp continuous_fst).prodMk (hf.continuous.comp continuous_snd)
    exact hdiag.isOpen_compl.preimage hmap
  have hXX_sub : X ×ˢ X ⊆ G := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : f x = f y
    · left
      have hxeq : x = y := hEmb.2 hx hy hxy
      subst hxeq
      obtain ⟨p, hp_t, hxp⟩ := Set.mem_iUnion₂.mp (ht_cover hx)
      exact Set.mem_iUnion₂.mpr ⟨p, hp_t, hxp, hxp⟩
    · exact Or.inr hxy
  obtain ⟨u, v, hu_open, hv_open, hXu, hXv, huv_sub⟩ :=
    generalized_tube_lemma hX hX hG_open hXX_sub
  let W : Set M := u ∩ v ∩ ⋃ p ∈ t, U_of p
  have hW_open : IsOpen W :=
    (hu_open.inter hv_open).inter (isOpen_biUnion fun p _ ↦ hU_open p)
  have hXW : X ⊆ W := fun x hx ↦ ⟨⟨hXu hx, hXv hx⟩, ht_cover hx⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK_comp, hXK, hKW⟩ := exists_compact_between hX hW_open hXW
  let Ω : Set M := interior K
  have hΩ_open : IsOpen Ω := isOpen_interior
  have hXΩ : X ⊆ Ω := hXK
  have hΩK : Ω ⊆ K := interior_subset
  have hK_imm : ∀ m ∈ K, IsImmersionAt I f m := fun m hm ↦ by
    obtain ⟨p, hp_t, hmp⟩ := Set.mem_iUnion₂.mp (hKW hm).2
    exact (hU_prop p (ht_sub hp_t)).1 m hmp
  have hK_inj : Set.InjOn f K := fun x hx y hy hxy ↦ by
    have hxy_uv : (x, y) ∈ u ×ˢ v := ⟨(hKW hx).1.1, (hKW hy).1.2⟩
    rcases huv_sub hxy_uv with hD | hne
    · obtain ⟨p, hp_t, hx_p, hy_p⟩ := Set.mem_iUnion₂.mp hD
      exact (hU_prop p (ht_sub hp_t)).2 hx_p hy_p hxy
    · exact False.elim (hne hxy)
  have hK_emb : Topology.IsEmbedding (K.domRestrict f) :=
    isEmbedding_domRestrict_of_isCompact hK_comp hf.continuous.continuousOn hK_inj
  have hΩ_emb : Topology.IsEmbedding (Ω.domRestrict f) := by
    have h_incl : Topology.IsEmbedding (Set.inclusion hΩK) :=
      Topology.IsEmbedding.subtypeVal.codRestrict _ _
    exact hK_emb.comp h_incl
  refine ⟨Ω, hΩ_open, hXΩ, ⟨fun m hm ↦ hK_imm m (hΩK hm), hK_inj.mono hΩK⟩, hΩ_emb⟩

end LocalInjectivity

/-! ### 2. Bounded `C¹` Space `C^1_b(M, F)` and Openness of Embeddings -/

section BoundedC1Space

/-- The normed space `C^1_b(M, F)` of `C¹` maps `f : M → F` that are uniformly bounded together
with their derivative `mvfderiv I f` (`L658-688`). -/
structure BoundedC1Map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Underlying `C¹` function `M → F`. -/
  toFun : M → F
  /-- Smoothness `ContMDiff I 𝓘(ℝ, F) 1`. -/
  contMDiff' : ContMDiff I 𝓘(ℝ, F) 1 toFun
  /-- Uniform bound on `‖toFun m‖`. -/
  bdd_val' : BddAbove (Set.range fun m : M ↦ ‖toFun m‖)
  /-- Uniform bound on `‖mvfderiv I toFun m‖`. -/
  bdd_deriv' : BddAbove (Set.range fun m : M ↦ ‖mvfderiv I toFun m‖)

namespace BoundedC1Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instFunLike : FunLike (BoundedC1Map I M F) M F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : BoundedC1Map I M F} (h : ∀ m : M, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- Underlying `ContMDiff` regularity of a `BoundedC1Map`. -/
theorem contMDiff (f : BoundedC1Map I M F) : ContMDiff I 𝓘(ℝ, F) 1 (f : M → F) :=
  f.contMDiff'

/-- Underlying continuity of a `BoundedC1Map`. -/
theorem continuous (f : BoundedC1Map I M F) : Continuous (f : M → F) :=
  f.contMDiff'.continuous

/-- Underlying differentiability at every point of a `BoundedC1Map`. -/
theorem mdifferentiableAt (f : BoundedC1Map I M F) (m : M) :
    MDifferentiableAt I 𝓘(ℝ, F) (f : M → F) m :=
  (f.contMDiff' m).mdifferentiableAt one_ne_zero

/-- Uniform `C⁰` seminorm `sup_{m ∈ M} ‖f m‖` (`0` if `M` is empty). -/
def normC0 (f : BoundedC1Map I M F) : ℝ := ⨆ m : M, ‖f m‖

/-- Uniform `C¹` derivative seminorm `sup_{m ∈ M} ‖mvfderiv I f m‖` (`0` if `M` is empty). -/
def normC1 (f : BoundedC1Map I M F) : ℝ := ⨆ m : M, ‖mvfderiv I f m‖

/-- Defining equality for `BoundedC1Map.normC0`. -/
theorem normC0_def (f : BoundedC1Map I M F) : f.normC0 = ⨆ m : M, ‖f m‖ := by rfl

/-- Defining equality for `BoundedC1Map.normC1`. -/
theorem normC1_def (f : BoundedC1Map I M F) : f.normC1 = ⨆ m : M, ‖mvfderiv I f m‖ := by rfl

theorem normC0_nonneg (f : BoundedC1Map I M F) : 0 ≤ f.normC0 :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _
theorem normC1_nonneg (f : BoundedC1Map I M F) : 0 ≤ f.normC1 :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _
theorem norm_apply_le_normC0 (f : BoundedC1Map I M F) (m : M) : ‖f m‖ ≤ f.normC0 :=
  le_ciSup f.bdd_val' m
theorem norm_mvfderiv_le_normC1 (f : BoundedC1Map I M F) (m : M) : ‖mvfderiv I f m‖ ≤ f.normC1 :=
  le_ciSup f.bdd_deriv' m

/-- On an empty manifold `M`, `f.normC0 = 0`. -/
@[simp] theorem normC0_eq_zero_of_isEmpty [IsEmpty M] (f : BoundedC1Map I M F) :
    f.normC0 = 0 := by
  simp [normC0, iSup, Set.range_eq_empty]

/-- On an empty manifold `M`, `f.normC1 = 0`. -/
@[simp] theorem normC1_eq_zero_of_isEmpty [IsEmpty M] (f : BoundedC1Map I M F) :
    f.normC1 = 0 := by
  simp [normC1, iSup, Set.range_eq_empty]

instance instZero : Zero (BoundedC1Map I M F) where
  zero :=
    { toFun := 0
      contMDiff' := contMDiff_const
      bdd_val' := ⟨0, by rintro _ ⟨m, rfl⟩; simp⟩
      bdd_deriv' := ⟨0, by
        rintro _ ⟨m, rfl⟩
        change ‖mvfderiv I (fun _ : M ↦ (0 : F)) m‖ ≤ 0
        rw [show mvfderiv I (fun _ : M ↦ (0 : F)) m = 0 from by
          ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl, norm_zero]⟩ }

instance instAdd : Add (BoundedC1Map I M F) where
  add f g :=
    { toFun := (f : M → F) + (g : M → F)
      contMDiff' := f.contMDiff'.add g.contMDiff'
      bdd_val' := by
        obtain ⟨B₁, hB₁⟩ := f.bdd_val'; obtain ⟨B₂, hB₂⟩ := g.bdd_val'
        refine ⟨B₁ + B₂, ?_⟩; rintro _ ⟨m, rfl⟩
        exact (norm_add_le (f m) (g m)).trans (add_le_add (hB₁ ⟨m, rfl⟩) (hB₂ ⟨m, rfl⟩))
      bdd_deriv' := by
        obtain ⟨B₁, hB₁⟩ := f.bdd_deriv'; obtain ⟨B₂, hB₂⟩ := g.bdd_deriv'
        refine ⟨B₁ + B₂, ?_⟩; rintro _ ⟨m, rfl⟩
        dsimp only
        rw [mvfderiv_add (f.mdifferentiableAt m) (g.mdifferentiableAt m)]
        exact (norm_add_le _ _).trans (add_le_add (hB₁ ⟨m, rfl⟩) (hB₂ ⟨m, rfl⟩)) }

instance instNeg : Neg (BoundedC1Map I M F) where
  neg f :=
    { toFun := -(f : M → F)
      contMDiff' := f.contMDiff'.neg
      bdd_val' := by
        obtain ⟨B, hB⟩ := f.bdd_val'
        refine ⟨B, ?_⟩; rintro _ ⟨m, rfl⟩
        dsimp only; rw [Pi.neg_apply, norm_neg]; exact hB ⟨m, rfl⟩
      bdd_deriv' := by
        obtain ⟨B, hB⟩ := f.bdd_deriv'
        refine ⟨B, ?_⟩; rintro _ ⟨m, rfl⟩
        dsimp only; rw [mvfderiv_neg, norm_neg]; exact hB ⟨m, rfl⟩ }

instance instSub : Sub (BoundedC1Map I M F) where
  sub f g :=
    { toFun := (f : M → F) - (g : M → F)
      contMDiff' := f.contMDiff'.sub g.contMDiff'
      bdd_val' := by
        obtain ⟨B₁, hB₁⟩ := f.bdd_val'; obtain ⟨B₂, hB₂⟩ := g.bdd_val'
        refine ⟨B₁ + B₂, ?_⟩; rintro _ ⟨m, rfl⟩
        exact (norm_sub_le (f m) (g m)).trans (add_le_add (hB₁ ⟨m, rfl⟩) (hB₂ ⟨m, rfl⟩))
      bdd_deriv' := by
        obtain ⟨B₁, hB₁⟩ := f.bdd_deriv'; obtain ⟨B₂, hB₂⟩ := g.bdd_deriv'
        refine ⟨B₁ + B₂, ?_⟩; rintro _ ⟨m, rfl⟩
        dsimp only
        rw [mvfderiv_sub (f.mdifferentiableAt m) (g.mdifferentiableAt m)]
        exact (norm_sub_le _ _).trans (add_le_add (hB₁ ⟨m, rfl⟩) (hB₂ ⟨m, rfl⟩)) }

instance instAddCommGroup : AddCommGroup (BoundedC1Map I M F) where
  add_assoc f g h := by ext m; exact add_assoc (f m) (g m) (h m)
  zero_add f := by ext m; exact zero_add (f m)
  add_zero f := by ext m; exact add_zero (f m)
  neg_add_cancel f := by ext m; exact neg_add_cancel (f m)
  add_comm f g := by ext m; exact add_comm (f m) (g m)
  sub_eq_add_neg f g := by ext m; exact sub_eq_add_neg (f m) (g m)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem coe_zero : ((0 : BoundedC1Map I M F) : M → F) = 0 := rfl
@[simp] theorem coe_add (f g : BoundedC1Map I M F) :
    ((f + g : BoundedC1Map I M F) : M → F) = f + g := rfl
@[simp] theorem coe_neg (f : BoundedC1Map I M F) :
    ((-f : BoundedC1Map I M F) : M → F) = -f := rfl
@[simp] theorem coe_sub (f g : BoundedC1Map I M F) :
    ((f - g : BoundedC1Map I M F) : M → F) = f - g := rfl

instance instSMul : SMul ℝ (BoundedC1Map I M F) where
  smul a f :=
    { toFun := a • (f : M → F)
      contMDiff' :=
        (contMDiff_const : ContMDiff I 𝓘(ℝ) 1 (fun _ : M ↦ a)).smul f.contMDiff'
      bdd_val' := by
        obtain ⟨B, hB⟩ := f.bdd_val'
        refine ⟨|a| * B, ?_⟩; rintro _ ⟨m, rfl⟩
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB ⟨m, rfl⟩) (abs_nonneg a)
      bdd_deriv' := by
        obtain ⟨B, hB⟩ := f.bdd_deriv'
        refine ⟨|a| * B, ?_⟩; rintro _ ⟨m, rfl⟩
        dsimp only
        rw [TauCeti.mvfderiv_const_smul_field, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB ⟨m, rfl⟩) (abs_nonneg a) }

@[simp] theorem coe_smul (a : ℝ) (f : BoundedC1Map I M F) :
    ((a • f : BoundedC1Map I M F) : M → F) = a • f := rfl

instance instModule : Module ℝ (BoundedC1Map I M F) where
  one_smul f := by ext m; exact one_smul ℝ (f m)
  mul_smul a b f := by ext m; exact mul_smul a b (f m)
  smul_zero a := by ext m; exact smul_zero a
  smul_add a f g := by ext m; exact smul_add a (f m) (g m)
  add_smul a b f := by ext m; exact add_smul a b (f m)
  zero_smul f := by ext m; exact zero_smul ℝ (f m)

instance instNorm : Norm (BoundedC1Map I M F) where
  norm f := f.normC0 + f.normC1

theorem norm_def (f : BoundedC1Map I M F) : ‖f‖ = f.normC0 + f.normC1 := rfl
theorem normC0_le_norm (f : BoundedC1Map I M F) : f.normC0 ≤ ‖f‖ :=
  le_add_of_nonneg_right f.normC1_nonneg
theorem normC1_le_norm (f : BoundedC1Map I M F) : f.normC1 ≤ ‖f‖ :=
  le_add_of_nonneg_left f.normC0_nonneg
theorem norm_apply_le_norm (f : BoundedC1Map I M F) (m : M) : ‖f m‖ ≤ ‖f‖ :=
  (f.norm_apply_le_normC0 m).trans f.normC0_le_norm
theorem norm_mvfderiv_le_norm (f : BoundedC1Map I M F) (m : M) : ‖mvfderiv I f m‖ ≤ ‖f‖ :=
  (f.norm_mvfderiv_le_normC1 m).trans f.normC1_le_norm

theorem normC0_smul (a : ℝ) (f : BoundedC1Map I M F) : (a • f).normC0 = ‖a‖ * f.normC0 := by
  simp only [normC0, coe_smul, Pi.smul_apply, norm_smul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm

theorem normC1_smul (a : ℝ) (f : BoundedC1Map I M F) : (a • f).normC1 = ‖a‖ * f.normC1 := by
  simp only [normC1]
  have hfun : (fun m : M ↦ ‖mvfderiv I (a • f) m‖) = fun m : M ↦ ‖a‖ * ‖mvfderiv I f m‖ :=
    funext fun m ↦ by
      rw [coe_smul, TauCeti.mvfderiv_const_smul_field, norm_smul]
  rw [hfun]; exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm

theorem normC0_add_le (f g : BoundedC1Map I M F) : (f + g).normC0 ≤ f.normC0 + g.normC0 := by
  rcases isEmpty_or_nonempty M with _ | _
  · simp [normC0, iSup, Set.range_eq_empty]
  · exact ciSup_le fun m ↦ (norm_add_le (f m) (g m)).trans
      (add_le_add (f.norm_apply_le_normC0 m) (g.norm_apply_le_normC0 m))

theorem normC1_add_le (f g : BoundedC1Map I M F) : (f + g).normC1 ≤ f.normC1 + g.normC1 := by
  rcases isEmpty_or_nonempty M with _ | _
  · simp [normC1, iSup, Set.range_eq_empty]
  · refine ciSup_le fun m ↦ ?_
    rw [coe_add, mvfderiv_add (f.mdifferentiableAt m) (g.mdifferentiableAt m)]
    exact (norm_add_le _ _).trans
      (add_le_add (f.norm_mvfderiv_le_normC1 m) (g.norm_mvfderiv_le_normC1 m))

theorem normedSpaceCore : NormedSpace.Core ℝ (BoundedC1Map I M F) where
  norm_nonneg f := add_nonneg f.normC0_nonneg f.normC1_nonneg
  norm_smul a f := by rw [norm_def, normC0_smul, normC1_smul, ← mul_add, norm_def]
  norm_triangle f g := by
    rw [norm_def]
    calc (f + g).normC0 + (f + g).normC1
      _ ≤ (f.normC0 + g.normC0) + (f.normC1 + g.normC1) :=
          add_le_add (normC0_add_le f g) (normC1_add_le f g)
      _ = ‖f‖ + ‖g‖ := by rw [norm_def, norm_def]; ring
  norm_eq_zero_iff f := by
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · ext m; exact norm_le_zero_iff.mp (hf ▸ f.norm_apply_le_norm m)
    · subst hf
      have h0 : normC0 (0 : BoundedC1Map I M F) = 0 := by
        rcases isEmpty_or_nonempty M with _ | _
        · simp [normC0, iSup, Set.range_eq_empty]
        · simp [normC0]
      have h1 : normC1 (0 : BoundedC1Map I M F) = 0 := by
        rcases isEmpty_or_nonempty M with _ | _
        · simp [normC1, iSup, Set.range_eq_empty]
        · have hz : ∀ m : M, mvfderiv I (0 : M → F) m = 0 := fun m ↦ by
            change mvfderiv I (fun _ : M ↦ (0 : F)) m = 0
            ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
          simp [normC1, coe_zero, hz]
      rw [norm_def, h0, h1, add_zero]

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedC1Map I M F) :=
  NormedAddCommGroup.ofCore normedSpaceCore
instance instNormedSpace : NormedSpace ℝ (BoundedC1Map I M F) :=
  NormedSpace.ofCore normedSpaceCore

/-- Embed a `BoundedC1Map` into `C^1⟮I, M; 𝓘(ℝ, F), F⟯`. -/
@[expose] def toContMDiffMap (f : BoundedC1Map I M F) : C^1⟮I, M; 𝓘(ℝ, F), F⟯ :=
  ⟨f.toFun, f.contMDiff'⟩

@[simp] theorem coe_toContMDiffMap (f : BoundedC1Map I M F) :
    (f.toContMDiffMap : M → F) = f := rfl

theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap (I := I) (M := M) (F := F)) := by
  intro f g h; ext m
  exact congrArg (fun k : C^1⟮I, M; 𝓘(ℝ, F), F⟯ ↦ k m) h

/-- Bundled linear map `toContMDiffMap : BoundedC1Map I M F →ₗ[ℝ] C^1⟮I, M; 𝓘(ℝ, F), F⟯`. -/
@[expose] def toContMDiffMapLM : BoundedC1Map I M F →ₗ[ℝ] C^1⟮I, M; 𝓘(ℝ, F), F⟯ where
  toFun := toContMDiffMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BoundedC1Map

private lemma exists_bound_on_compact_of_local {M : Type*} [TopologicalSpace M] {S : Set M}
    (hS : IsCompact S) (g : M → ℝ)
    (hloc : ∀ m : M, ∃ U : Set M, ∃ C_m : ℝ, IsOpen U ∧
      (m ∈ S → m ∈ U) ∧ 0 ≤ C_m ∧ ∀ y ∈ U, g y ≤ C_m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S, g y ≤ C := by
  choose U C_m hU_open hmU hC_nn hU_bd using hloc
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU_open fun m hm ↦ Set.mem_iUnion.mpr ⟨m, hmU m hm⟩
  refine ⟨∑ m ∈ t, C_m m, Finset.sum_nonneg fun m _ ↦ hC_nn m, fun y hy ↦ ?_⟩
  obtain ⟨m, hm_t, hym⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact (hU_bd m y hym).trans (Finset.single_le_sum (fun i _ ↦ hC_nn i) hm_t)

section WhitneyBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma trivializationAt_symmL_eq_comp_coordChangeL
    (x m y : M) (hyx : y ∈ (trivializationAt E (fun z : M ↦ TangentSpace I z) x).baseSet)
    (hym : y ∈ (trivializationAt E (fun z : M ↦ TangentSpace I z) m).baseSet) :
    (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ y =
      ((trivializationAt E (fun z : M ↦ TangentSpace I z) m).symmL ℝ y).comp
        (((trivializationAt E (fun z : M ↦ TangentSpace I z) x).coordChangeL ℝ
          (trivializationAt E (fun z : M ↦ TangentSpace I z) m) y).toContinuousLinearMap) := by
  let ex := trivializationAt E (fun z : M ↦ TangentSpace I z) x
  let em := trivializationAt E (fun z : M ↦ TangentSpace I z) m
  ext v
  change (ex.symmL ℝ y) v = (em.symmL ℝ y) ((ex.coordChangeL ℝ em y) v)
  rw [ex.symmL_apply hyx, em.symmL_apply hym,
    Bundle.Trivialization.coordChangeL_apply ex em ⟨hyx, hym⟩ v,
    em.symm_apply_apply_mk hym (ex.symm y v)]

omit [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma trivializationAt_continuousLinearMapAt_eq_comp_coordChangeL
    (x m y : M) (hyx : y ∈ (trivializationAt E (fun z : M ↦ TangentSpace I z) x).baseSet)
    (hym : y ∈ (trivializationAt E (fun z : M ↦ TangentSpace I z) m).baseSet) :
    (trivializationAt E (fun z : M ↦ TangentSpace I z) x).continuousLinearMapAt ℝ y =
      (((trivializationAt E (fun z : M ↦ TangentSpace I z) m).coordChangeL ℝ
          (trivializationAt E (fun z : M ↦ TangentSpace I z) x) y).toContinuousLinearMap).comp
        ((trivializationAt E (fun z : M ↦ TangentSpace I z) m).continuousLinearMapAt ℝ y) := by
  let ex := trivializationAt E (fun z : M ↦ TangentSpace I z) x
  let em := trivializationAt E (fun z : M ↦ TangentSpace I z) m
  ext w
  change (ex.continuousLinearMapAt ℝ y) w =
    (em.coordChangeL ℝ ex y) ((em.continuousLinearMapAt ℝ y) w)
  rw [Bundle.Trivialization.coordChangeL_apply em ex ⟨hym, hyx⟩
      ((em.continuousLinearMapAt ℝ y) w),
    Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.coe_linearMapAt_of_mem ex hyx,
    Bundle.Trivialization.coe_linearMapAt_of_mem em hym,
    em.symm_apply_apply_mk hym w]

private lemma exists_bound_symmL_on_compact
    (x : M) {S : Set M} (hS : IsCompact S) (hS_sub : S ⊆ (chartAt H x).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S,
      ‖(trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ y‖ ≤ C := by
  let ex := trivializationAt E (fun z : M ↦ TangentSpace I z) x
  refine exists_bound_on_compact_of_local hS _ fun m ↦ ?_
  by_cases hm : m ∈ S
  · let em := trivializationAt E (fun z : M ↦ TangentSpace I z) m
    have hmx : m ∈ ex.baseSet := hS_sub hm
    have hmm : m ∈ em.baseSet := FiberBundle.mem_baseSet_trivializationAt' m
    obtain ⟨M₁, hM₁, hV₁⟩ :=
      eventually_norm_symmL_trivializationAt_lt E (fun z : M ↦ TangentSpace I z) m
    let M₂ : ℝ := ‖(ex.coordChangeL ℝ em m : E →L[ℝ] E)‖ + 1
    have hV₂ : ∀ᶠ y in 𝓝 m, ‖(ex.coordChangeL ℝ em y : E →L[ℝ] E)‖ < M₂ :=
      ((continuousOn_coordChange ℝ ex em m ⟨hmx, hmm⟩).continuousAt
        ((ex.open_baseSet.inter em.open_baseSet).mem_nhds ⟨hmx, hmm⟩)).norm.eventually_lt
        continuousAt_const (by dsimp [M₂]; linarith)
    obtain ⟨U, hU_sub, hU_open, hmU⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (inter_mem ((ex.open_baseSet.inter em.open_baseSet).mem_nhds ⟨hmx, hmm⟩) hV₁)
        hV₂)
    refine ⟨U, M₁ * M₂, hU_open, fun _ ↦ hmU, mul_nonneg hM₁.le (by dsimp [M₂]; positivity),
      fun y hy ↦ ?_⟩
    obtain ⟨⟨⟨hyx, hym⟩, hy1⟩, hy2⟩ := hU_sub hy
    rw [trivializationAt_symmL_eq_comp_coordChangeL x m y hyx hym]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hy1.le hy2.le (norm_nonneg _) hM₁.le)
  · exact ⟨∅, 0, isOpen_empty, fun h ↦ absurd h hm, le_rfl, fun _ h ↦ False.elim h⟩

theorem exists_bound_continuousLinearMapAt_on_compact
    (x : M) {S : Set M} (hS : IsCompact S) (hS_sub : S ⊆ (chartAt H x).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S,
      ‖(trivializationAt E (fun z : M ↦ TangentSpace I z) x).continuousLinearMapAt ℝ y‖ ≤ C := by
  let ex := trivializationAt E (fun z : M ↦ TangentSpace I z) x
  refine exists_bound_on_compact_of_local hS _ fun m ↦ ?_
  by_cases hm : m ∈ S
  · let em := trivializationAt E (fun z : M ↦ TangentSpace I z) m
    have hmx : m ∈ ex.baseSet := hS_sub hm
    have hmm : m ∈ em.baseSet := FiberBundle.mem_baseSet_trivializationAt' m
    obtain ⟨M₁, hM₁, hV₁⟩ :=
      eventually_norm_trivializationAt_lt E (fun z : M ↦ TangentSpace I z) m
    let M₂ : ℝ := ‖(em.coordChangeL ℝ ex m : E →L[ℝ] E)‖ + 1
    have hV₂ : ∀ᶠ y in 𝓝 m, ‖(em.coordChangeL ℝ ex y : E →L[ℝ] E)‖ < M₂ :=
      ((continuousOn_coordChange ℝ em ex m ⟨hmm, hmx⟩).continuousAt
        ((em.open_baseSet.inter ex.open_baseSet).mem_nhds ⟨hmm, hmx⟩)).norm.eventually_lt
        continuousAt_const (by dsimp [M₂]; linarith)
    obtain ⟨U, hU_sub, hU_open, hmU⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (inter_mem ((ex.open_baseSet.inter em.open_baseSet).mem_nhds ⟨hmx, hmm⟩) hV₁)
        hV₂)
    refine ⟨U, M₂ * M₁, hU_open, fun _ ↦ hmU, mul_nonneg (by dsimp [M₂]; positivity) hM₁.le,
      fun y hy ↦ ?_⟩
    obtain ⟨⟨⟨hyx, hym⟩, hy1⟩, hy2⟩ := hU_sub hy
    rw [trivializationAt_continuousLinearMapAt_eq_comp_coordChangeL x m y hyx hym]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hy2.le hy1.le (norm_nonneg _) (by dsimp [M₂]; positivity))
  · exact ⟨∅, 0, isOpen_empty, fun h ↦ absurd h hm, le_rfl, fun _ h ↦ False.elim h⟩

omit [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem fderivWithin_extChartAt_symm_eq_mvfderiv
    (f : M → F) (hf : MDifferentiable I 𝓘(ℝ, F) f) (x : M)
    {z : E} (hz : z ∈ (extChartAt I x).target) (v : E) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target z v =
      mvfderiv I f ((extChartAt I x).symm z)
        ((trivializationAt E (fun p : M ↦ TangentSpace I p) x).symmL ℝ
          ((extChartAt I x).symm z) v) := by
  let y : M := (extChartAt I x).symm z
  have hy_src : y ∈ (chartAt H x).source := by
    simpa only [← extChartAt_source I] using (extChartAt I x).map_target hz
  have hy_eq : extChartAt I x y = z := (extChartAt I x).right_inv hz
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, E) (extChartAt I x).target z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_extChartAt_target x z hz)
  have h_symm_within : mfderiv[(extChartAt I x).target] (extChartAt I x).symm z =
      mfderiv[Set.range I] (extChartAt I x).symm z :=
    mfderivWithin_subset (extChartAt_target_subset_range x) huniq
      (mdifferentiableWithinAt_extChartAt_symm hz)
  have h_comp : mfderiv[(extChartAt I x).target] (f ∘ (extChartAt I x).symm) z =
      (mfderiv I 𝓘(ℝ, F) f y).comp
        (mfderiv[(extChartAt I x).target] (extChartAt I x).symm z) := by
    rw [← mfderivWithin_univ]
    exact mfderivWithin_comp z (hf y).mdifferentiableWithinAt
      ((mdifferentiableWithinAt_extChartAt_symm hz).mono (extChartAt_target_subset_range x))
      (Set.subset_univ _) huniq
  let vT : TangentSpace 𝓘(ℝ, E) z := v
  have h_lhs : fderivWithin ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target z v =
      mfderiv[(extChartAt I x).target] (f ∘ (extChartAt I x).symm) z vT := by
    have h1 := congrArg (fun (L : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, F) (f y)) ↦
      NormedSpace.fromTangentSpace (f y) (L vT))
      (mfderivWithin_eq_fderivWithin (𝕜 := ℝ) (f := f ∘ (extChartAt I x).symm)
        (s := (extChartAt I x).target) (x := z))
    rw [NormedSpace.fromTangentSpace_apply] at h1
    exact h1.symm
  rw [h_lhs, h_comp, ContinuousLinearMap.comp_apply, h_symm_within,
    mvfderiv_apply_eq_mfderiv_apply]
  congr 1
  have htriv := TangentBundle.symmL_trivializationAt (I := I) hy_src
  have hL0 := congrArg (fun (L : E →L[ℝ] TangentSpace I y) ↦ L v) htriv
  have hcongr : ∀ (a : E), a = z →
      (mfderiv[Set.range I] (extChartAt I x).symm a) (v : TangentSpace 𝓘(ℝ, E) a) =
        (mfderiv[Set.range I] (extChartAt I x).symm z) vT := by
    rintro a rfl; rfl
  exact (hL0.trans (hcongr (extChartAt I x y) hy_eq)).symm

/-- `BoundedC1Map.toContMDiffMap` is continuous for the weak Whitney `C¹` topology on
`C^1⟮I, M; 𝓘(ℝ, F), F⟯`. -/
theorem BoundedC1Map.continuous_toContMDiffMap_manifoldWeakWhitney :
    Continuous (BoundedC1Map.toContMDiffMap (I := I) (M := M) (F := F)) := by
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_compact_chartIteratedFDeriv]
  intro x m hm K
  let S : Set M := (extChartAt I x).symm '' (Subtype.val '' (K : Set (extChartAt I x).target))
  have hS_comp : IsCompact S :=
    (Subtype.isCompact_iff.mp K.isCompact).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono (by rintro z ⟨y, _, rfl⟩; exact y.2))
  have hS_sub : S ⊆ (chartAt H x).source := by
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    simpa only [← extChartAt_source I] using (extChartAt I x).map_target y.2
  obtain ⟨C_K, hC_K_nn, hC_K⟩ := exists_bound_symmL_on_compact (I := I) x hS_comp hS_sub
  let J := (ContMDiffMap.chartIteratedFDerivLinearMap (I := I) (F := F) x m hm).comp
    BoundedC1Map.toContMDiffMapLM
  have hJ_apply : ∀ f : BoundedC1Map I M F, J f = f.toContMDiffMap.chartIteratedFDeriv x m hm :=
    fun f ↦ ContMDiffMap.chartIteratedFDerivLinearMap_apply x m hm f.toContMDiffMap
  let L : BoundedC1Map I M F →ₗ[ℝ] C(K, E [×m]→L[ℝ] F) :=
    { toFun := fun f ↦ (f.toContMDiffMap.chartIteratedFDeriv x m hm).restrict K
      map_add' := fun f g ↦ ContinuousMap.ext fun z ↦ by
        change (f + g).toContMDiffMap.chartIteratedFDeriv x m hm z =
          f.toContMDiffMap.chartIteratedFDeriv x m hm z +
            g.toContMDiffMap.chartIteratedFDeriv x m hm z
        rw [← hJ_apply, ← hJ_apply, ← hJ_apply, J.map_add]; rfl
      map_smul' := fun a f ↦ ContinuousMap.ext fun z ↦ by
        change (a • f).toContMDiffMap.chartIteratedFDeriv x m hm z =
          a • f.toContMDiffMap.chartIteratedFDeriv x m hm z
        rw [← hJ_apply, ← hJ_apply, J.map_smul]; rfl }
  have hm_le : m = 0 ∨ m = 1 := by
    have hm1 : m ≤ 1 := by exact_mod_cast hm
    omega
  let B : ℝ := max 1 C_K
  have hB_nn : 0 ≤ B := le_trans zero_le_one (le_max_left 1 C_K)
  have hbound : ∀ f : BoundedC1Map I M F, ‖L f‖ ≤ B * ‖f‖ := fun f ↦ by
    rw [ContinuousMap.norm_le _ (mul_nonneg hB_nn (norm_nonneg f))]
    rintro ⟨z, hzK⟩
    change ‖(f.toContMDiffMap.chartIteratedFDeriv x m hm) z‖ ≤ B * ‖f‖
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    rcases hm_le with rfl | rfl
    · rw [norm_iteratedFDerivWithin_zero]
      exact (f.norm_apply_le_norm _).trans
        (le_mul_of_one_le_left (norm_nonneg f) (le_max_left 1 C_K))
    · rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_extChartAt_target x z.1 z.2)]
      have hfd : ‖fderivWithin ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target z.1‖ ≤
          C_K * ‖f‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_K_nn (norm_nonneg f))
          fun v ↦ ?_
        rw [fderivWithin_extChartAt_symm_eq_mvfderiv f f.mdifferentiableAt x z.2 v]
        have hy_mem : (extChartAt I x).symm z.1 ∈ S := ⟨z.1, ⟨z, hzK, rfl⟩, rfl⟩
        calc ‖mvfderiv I f ((extChartAt I x).symm z.1)
              ((trivializationAt E (fun p : M ↦ TangentSpace I p) x).symmL ℝ
                ((extChartAt I x).symm z.1) v)‖
          _ ≤ ‖mvfderiv I f ((extChartAt I x).symm z.1)‖ *
                ‖(trivializationAt E (fun p : M ↦ TangentSpace I p) x).symmL ℝ
                  ((extChartAt I x).symm z.1) v‖ := (mvfderiv I f _).le_opNorm _
          _ ≤ ‖f‖ * (C_K * ‖v‖) := mul_le_mul (f.norm_mvfderiv_le_norm _)
                (((trivializationAt E (fun p : M ↦ TangentSpace I p) x).symmL ℝ
                  ((extChartAt I x).symm z.1)).le_opNorm v |>.trans
                  (mul_le_mul_of_nonneg_right (hC_K _ hy_mem) (norm_nonneg v)))
                (norm_nonneg _) (norm_nonneg f)
          _ = C_K * ‖f‖ * ‖v‖ := by ring
      exact hfd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_K) (norm_nonneg f))
  exact (L.mkContinuous B hbound).continuous

/-- Any `C¹` map `g : M → F` has uniformly bounded derivative `mvfderiv I g` on any compact
set. -/
theorem BoundedC1Map.bddAbove_mvfderiv_on_compact
    {g : M → F} (hg_c1 : ContMDiff I 𝓘(ℝ, F) 1 g) {S : Set M} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ S, ‖mvfderiv I g y‖ ≤ B := by
  let gMap : C^1⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨g, hg_c1⟩
  refine exists_bound_on_compact_of_local hS _ fun m ↦ ?_
  by_cases hm : m ∈ S
  · let em := trivializationAt E (fun z : M ↦ TangentSpace I z) m
    obtain ⟨M₁, hM₁, hV₁⟩ :=
      eventually_norm_trivializationAt_lt E (fun z : M ↦ TangentSpace I z) m
    let jet := gMap.chartIteratedFDeriv m 1 (le_of_eq Nat.cast_one)
    let z₀ : (extChartAt I m).target := ⟨extChartAt I m m, mem_extChartAt_target m⟩
    let M₂ : ℝ := ‖jet z₀‖ + 1
    have hjet_cont : ContinuousAt (fun z : (extChartAt I m).target ↦ ‖jet z‖) z₀ :=
      jet.continuous.norm.continuousAt
    have hV₂_tgt : ∀ᶠ z in 𝓝 z₀, ‖jet z‖ < M₂ :=
      hjet_cont.eventually_lt continuousAt_const (by dsimp [M₂]; linarith)
    obtain ⟨O, ⟨hz₀O, hO_open⟩, hO_bd⟩ := (_root_.nhds_basis_opens z₀).mem_iff.mp hV₂_tgt
    have hV₂ : IsOpen {y : M | ∃ hy : y ∈ (extChartAt I m).source,
        (⟨extChartAt I m y, (extChartAt I m).map_source hy⟩ :
          (extChartAt I m).target) ∈ O} :=
      TauCeti.isOpen_setOf_extChartAt_mem m hO_open
    have hmV₂ : m ∈ {y : M | ∃ hy : y ∈ (extChartAt I m).source,
        (⟨extChartAt I m y, (extChartAt I m).map_source hy⟩ :
          (extChartAt I m).target) ∈ O} :=
      ⟨mem_extChartAt_source m, hz₀O⟩
    have hmem : ((chartAt H m).source ∩ {y | ‖em.continuousLinearMapAt ℝ y‖ < M₁} ∩
        {y : M | ∃ hy : y ∈ (extChartAt I m).source,
          (⟨extChartAt I m y, (extChartAt I m).map_source hy⟩ :
            (extChartAt I m).target) ∈ O}) ∈ 𝓝 m :=
      inter_mem (inter_mem (chart_source_mem_nhds H m) hV₁) (hV₂.mem_nhds hmV₂)
    obtain ⟨U, hU_sub, hU_open, hmU⟩ := _root_.mem_nhds_iff.mp hmem
    refine ⟨U, M₂ * M₁, hU_open, fun _ ↦ hmU, mul_nonneg (by dsimp [M₂]; positivity) hM₁.le,
      fun y hy ↦ ?_⟩
    obtain ⟨⟨hy_src, hy1⟩, ⟨hy_ext, hyO⟩⟩ := hU_sub hy
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by dsimp [M₂]; positivity) hM₁.le) fun u ↦ ?_
    let v : E := em.continuousLinearMapAt ℝ y u
    have hv_symm : em.symmL ℝ y v = u := em.symmL_continuousLinearMapAt hy_src u
    let zy : (extChartAt I m).target := ⟨extChartAt I m y, (extChartAt I m).map_source hy_ext⟩
    have hleft : (extChartAt I m).symm zy.1 = y := (extChartAt I m).left_inv hy_ext
    have hfd : mvfderiv I g y u =
        fderivWithin ℝ (g ∘ (extChartAt I m).symm) (extChartAt I m).target zy.1 v := by
      have h1 := fderivWithin_extChartAt_symm_eq_mvfderiv g
        (fun x ↦ (hg_c1 x).mdifferentiableAt one_ne_zero) m zy.2 v
      rw [hleft] at h1
      rw [h1, hv_symm]
    rw [hfd]
    have hnorm_fd : ‖fderivWithin ℝ (g ∘ (extChartAt I m).symm)
        (extChartAt I m).target zy.1‖ = ‖jet zy‖ := by
      have huniq := uniqueDiffOn_extChartAt_target m zy.1 zy.2
      rw [← norm_iteratedFDerivWithin_one _ huniq]
      exact congrArg norm
        (ContMDiffMap.chartIteratedFDeriv_self_target_apply gMap m 1
          (le_of_eq Nat.cast_one) zy).symm
    have hv_le : ‖v‖ ≤ M₁ * ‖u‖ :=
      (em.continuousLinearMapAt ℝ y).le_opNorm u |>.trans
        (mul_le_mul_of_nonneg_right hy1.le (norm_nonneg u))
    calc ‖fderivWithin ℝ (g ∘ (extChartAt I m).symm) (extChartAt I m).target zy.1 v‖
      _ ≤ ‖fderivWithin ℝ (g ∘ (extChartAt I m).symm) (extChartAt I m).target zy.1‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖jet zy‖ * ‖v‖ := by rw [hnorm_fd]
      _ ≤ M₂ * (M₁ * ‖u‖) :=
          mul_le_mul (hO_bd hyO).le hv_le (norm_nonneg _) (by dsimp [M₂]; positivity)
      _ = M₂ * M₁ * ‖u‖ := by ring
  · exact ⟨∅, 0, isOpen_empty, fun h ↦ absurd h hm, le_rfl, fun _ h ↦ False.elim h⟩

/-- A `C¹` map with compact support on a manifold `M` belongs to `BoundedC1Map I M F`. -/
@[expose] def BoundedC1Map.ofHasCompactSupport
    {g : M → F} (hg_c1 : ContMDiff I 𝓘(ℝ, F) 1 g) (hg_supp : HasCompactSupport g) :
    BoundedC1Map I M F where
  toFun := g
  contMDiff' := hg_c1
  bdd_val' := by
    obtain ⟨B, hB⟩ := hg_supp.isCompact.bddAbove_image hg_c1.continuous.norm.continuousOn
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : m ∈ tsupport g
    · exact (hB (Set.mem_image_of_mem _ hm)).trans (le_max_left B 0)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]
      exact le_max_right B 0
  bdd_deriv' := by
    obtain ⟨B, hB_nn, hB⟩ :=
      BoundedC1Map.bddAbove_mvfderiv_on_compact hg_c1 hg_supp.isCompact
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : m ∈ tsupport g
    · exact hB m hm
    · have h0 : g =ᶠ[𝓝 m] (0 : M → F) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hm] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [h0.mvfderiv_eq]
      have hz : mvfderiv I (0 : M → F) m = 0 := by
        change mvfderiv I (fun _ : M ↦ (0 : F)) m = 0
        ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
      rw [hz, norm_zero]
      exact hB_nn

/-- On a compact manifold `M`, `BoundedC1Map I M F` is homeomorphic to
`C^1⟮I, M; 𝓘(ℝ, F), F⟯` equipped with the weak (equivalently strong) Whitney `C¹` topology. -/
def BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace
    [CompactSpace M] [FiniteDimensional ℝ E] :
    BoundedC1Map I M F ≃ₜ C^1⟮I, M; 𝓘(ℝ, F), F⟯ := by
  classical
  have : LocallyCompactSpace H := I.isClosedEmbedding.locallyCompactSpace
  let cov := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  let N : ℕ := cov.choose
  let c : Fin N → M := cov.choose_spec.choose
  let K : ∀ i : Fin N, TopologicalSpace.Compacts (extChartAt I (c i)).target :=
    cov.choose_spec.choose_spec.choose
  have hcov : ∀ y : M, ∃ i : Fin N, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i := fun y ↦
    let ⟨i, hy, hyi⟩ := cov.choose_spec.choose_spec.choose_spec y
    ⟨i, hy, interior_subset hyi⟩
  have hM_comp : IsCompact (Set.univ : Set M) := isCompact_univ
  let toBdd : C^1⟮I, M; 𝓘(ℝ, F), F⟯ → BoundedC1Map I M F := fun f ↦
    { toFun := f
      contMDiff' := f.contMDiff
      bdd_val' := hM_comp.bddAbove_image f.contMDiff.continuous.norm.continuousOn |>.mono <| by
        rintro _ ⟨m, rfl⟩; exact Set.mem_image_of_mem _ (Set.mem_univ m)
      bdd_deriv' := by
        obtain ⟨B, _, hB⟩ := BoundedC1Map.bddAbove_mvfderiv_on_compact f.contMDiff hM_comp
        exact ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m (Set.mem_univ m)⟩ }
  let S_of : ∀ i : Fin N, Set M := fun i ↦
    (extChartAt I (c i)).symm '' (Subtype.val '' (K i : Set (extChartAt I (c i)).target))
  have hCLM_bd : ∀ i : Fin N, ∃ M_i : ℝ, 0 ≤ M_i ∧
      ∀ y ∈ S_of i,
        ‖(trivializationAt E (fun z : M ↦ TangentSpace I z) (c i)).continuousLinearMapAt ℝ y‖ ≤
          M_i := fun i ↦ by
    refine exists_bound_continuousLinearMapAt_on_compact (I := I) (c i) ?_ ?_
    · exact (Subtype.isCompact_iff.mp (K i).isCompact).image_of_continuousOn
        ((continuousOn_extChartAt_symm (c i)).mono fun z ⟨y, _, hyz⟩ ↦ hyz ▸ y.2)
    · rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
      simpa only [← extChartAt_source I] using (extChartAt I (c i)).map_target y.2
  choose M_bd hM_nn hM_le using hCLM_bd
  let hm1 : ((1 : ℕ) : WithTop ℕ∞) ≤ 1 := le_of_eq Nat.cast_one
  let hm0 : ((0 : ℕ) : WithTop ℕ∞) ≤ 1 := by norm_num
  have hnorm_bound : ∀ g : C^1⟮I, M; 𝓘(ℝ, F), F⟯,
      ‖toBdd g‖ ≤ ∑ i : Fin N, (2 + 2 * M_bd i) *
        ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g := by
    intro g
    let S : ℝ := ∑ i : Fin N, (1 + M_bd i) *
      ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (add_nonneg zero_le_one (hM_nn i)) (apply_nonneg _ _)
    have hC0 : (toBdd g).normC0 ≤ S := by
      rcases isEmpty_or_nonempty M with _ | _
      · simp [BoundedC1Map.normC0, iSup, Set.range_eq_empty, hS_nn]
      refine ciSup_le fun y ↦ ?_
      obtain ⟨i, hy_src, hyK⟩ := hcov y
      let zy : (extChartAt I (c i)).target :=
        ⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy_src⟩
      have h0 : ‖g y‖ ≤ ‖g.chartIteratedFDeriv (c i) 0 hm0 zy‖ := by
        rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, norm_iteratedFDerivWithin_zero,
          Function.comp_apply, (extChartAt I (c i)).left_inv hy_src]
      have hsem : ‖g.chartIteratedFDeriv (c i) 0 hm0 zy‖ ≤
          ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g :=
        (ContMDiffMap.chartCkSeminorm_le_iff (c i) (K i) 1 hm1 g
          (apply_nonneg _ _)).mp le_rfl 0 (Nat.zero_le 1) zy hyK
      have h1 : ‖g y‖ ≤ (1 + M_bd i) * ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g :=
        (h0.trans hsem).trans (le_mul_of_one_le_left (apply_nonneg _ _)
          (le_add_of_nonneg_right (hM_nn i)))
      exact h1.trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg (add_nonneg zero_le_one
        (hM_nn j)) (apply_nonneg (ContMDiffMap.chartCkSeminorm (c j) (K j) 1 hm1) g))
        (Finset.mem_univ i))
    have hC1 : (toBdd g).normC1 ≤ S := by
      rcases isEmpty_or_nonempty M with _ | _
      · simp [BoundedC1Map.normC1, iSup, Set.range_eq_empty, hS_nn]
      refine ciSup_le fun y ↦ ?_
      obtain ⟨i, hy_src, hyK⟩ := hcov y
      let zy : (extChartAt I (c i)).target :=
        ⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy_src⟩
      let ei := trivializationAt E (fun z : M ↦ TangentSpace I z) (c i)
      have hy_mem : y ∈ S_of i := ⟨zy.1, ⟨zy, hyK, rfl⟩, (extChartAt I (c i)).left_inv hy_src⟩
      have hy_mvf : ‖mvfderiv I (g : M → F) y‖ ≤
          M_bd i * ‖g.chartIteratedFDeriv (c i) 1 hm1 zy‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hM_nn i) (norm_nonneg _))
          fun u ↦ ?_
        let v : E := ei.continuousLinearMapAt ℝ y u
        have hy_chart : y ∈ (chartAt H (c i)).source := by
          simpa only [← extChartAt_source I] using hy_src
        have hv_symm : ei.symmL ℝ y v = u := ei.symmL_continuousLinearMapAt hy_chart u
        have hfd := fderivWithin_extChartAt_symm_eq_mvfderiv (g : M → F)
          (fun x ↦ (g.contMDiff x).mdifferentiableAt one_ne_zero) (c i) zy.2 v
        rw [show (extChartAt I (c i)).symm zy.1 = y from (extChartAt I (c i)).left_inv hy_src]
          at hfd
        nth_rw 1 [← hv_symm]
        rw [← hfd]
        have hnorm_fd : ‖fderivWithin ℝ (g ∘ (extChartAt I (c i)).symm)
            (extChartAt I (c i)).target zy.1‖ = ‖g.chartIteratedFDeriv (c i) 1 hm1 zy‖ := by
          rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_extChartAt_target (c i) zy.1 zy.2)]
          exact congrArg norm
            (ContMDiffMap.chartIteratedFDeriv_self_target_apply g (c i) 1 hm1 zy).symm
        have hv_le : ‖v‖ ≤ M_bd i * ‖u‖ :=
          (ei.continuousLinearMapAt ℝ y).le_opNorm u |>.trans
            (mul_le_mul_of_nonneg_right (hM_le i y hy_mem) (norm_nonneg u))
        calc ‖fderivWithin ℝ (g ∘ (extChartAt I (c i)).symm)
              (extChartAt I (c i)).target zy.1 v‖
          _ ≤ ‖g.chartIteratedFDeriv (c i) 1 hm1 zy‖ * ‖v‖ := by
              rw [← hnorm_fd]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖g.chartIteratedFDeriv (c i) 1 hm1 zy‖ * (M_bd i * ‖u‖) :=
              mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
          _ = M_bd i * ‖g.chartIteratedFDeriv (c i) 1 hm1 zy‖ * ‖u‖ := by ring
      have hsem : ‖g.chartIteratedFDeriv (c i) 1 hm1 zy‖ ≤
          ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g :=
        (ContMDiffMap.chartCkSeminorm_le_iff (c i) (K i) 1 hm1 g
          (apply_nonneg _ _)).mp le_rfl 1 (le_refl 1) zy hyK
      have h1 : ‖mvfderiv I (g : M → F) y‖ ≤ (1 + M_bd i) *
          ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g :=
        (hy_mvf.trans (mul_le_mul_of_nonneg_left hsem (hM_nn i))).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (apply_nonneg _ _))
      exact h1.trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg (add_nonneg zero_le_one
        (hM_nn j)) (apply_nonneg (ContMDiffMap.chartCkSeminorm (c j) (K j) 1 hm1) g))
        (Finset.mem_univ i))
    have hsum : ‖toBdd g‖ ≤ 2 * S := by rw [BoundedC1Map.norm_def]; linarith
    simpa only [S, Finset.mul_sum, show ∀ i : Fin N, 2 * ((1 + M_bd i) *
        ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g) =
        (2 + 2 * M_bd i) * ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 g from
      fun i ↦ by ring] using hsum
  have hinv_cont : Continuous toBdd := by
    rw [continuous_iff_continuousAt]; intro f₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let M_tot : ℝ := (∑ i : Fin N, (2 + 2 * M_bd i)) + 1
    have hM_tot : 0 < M_tot := by
      have : 0 ≤ ∑ i : Fin N, (2 + 2 * M_bd i) :=
        Finset.sum_nonneg fun i _ ↦ by linarith [hM_nn i]
      linarith
    have hmem : (⋂ i : Fin N, (ContMDiffMap.chartCkSeminorm (c i) (K i) 1
        hm1).ball f₀ (ε / M_tot)) ∈ 𝓝 f₀ :=
      Filter.iInter_mem.mpr fun i ↦ ContMDiffMap.ball_chartCkSeminorm_mem_nhds
        (c i) (K i) 1 hm1 f₀ (div_pos hε hM_tot)
    filter_upwards [hmem] with g hg
    rw [Set.mem_iInter] at hg
    have hsub : toBdd g - toBdd f₀ = toBdd (g - f₀) := by ext m; rfl
    rw [dist_eq_norm, hsub]
    calc ‖toBdd (g - f₀)‖
      _ ≤ ∑ i : Fin N, (2 + 2 * M_bd i) *
            ContMDiffMap.chartCkSeminorm (c i) (K i) 1 hm1 (g - f₀) := hnorm_bound (g - f₀)
      _ ≤ ∑ i : Fin N, (2 + 2 * M_bd i) * (ε / M_tot) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hg i : _).le (by linarith [hM_nn i])
      _ = (∑ i : Fin N, (2 + 2 * M_bd i)) * (ε / M_tot) := by rw [← Finset.sum_mul]
      _ < M_tot * (ε / M_tot) :=
          mul_lt_mul_of_pos_right (by dsimp [M_tot]; linarith) (div_pos hε hM_tot)
      _ = ε := mul_div_cancel₀ ε hM_tot.ne'
  refine ⟨⟨BoundedC1Map.toContMDiffMap, toBdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    BoundedC1Map.continuous_toContMDiffMap_manifoldWeakWhitney, hinv_cont⟩

/-- Forward evaluation of `BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace`. -/
@[simp] theorem BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace_apply
    [CompactSpace M] [FiniteDimensional ℝ E] (f : BoundedC1Map I M F) :
    BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace f = f.toContMDiffMap := by rfl

/-- Underlying function of `BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace.symm`. -/
@[simp] theorem BoundedC1Map.coe_homeomorph_toContMDiffMap_of_compactSpace_symm
    [CompactSpace M] [FiniteDimensional ℝ E] (g : C^1⟮I, M; 𝓘(ℝ, F), F⟯) :
    ((BoundedC1Map.homeomorph_toContMDiffMap_of_compactSpace.symm g :
      BoundedC1Map I M F) : M → F) = g := by rfl

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For any finite set `X`, the set of `BoundedC1Map`s that are immersions at every `m ∈ X` is
open in `BoundedC1Map I M F`. -/
theorem isOpen_immersionOn_finite [FiniteDimensional ℝ E] {X : Set M} (hX : X.Finite) :
    IsOpen {f : BoundedC1Map I M F | ∀ m ∈ X, IsImmersionAt I (f : M → F) m} := by
  rw [Metric.isOpen_iff]; intro f₀ hf₀
  have hm_rad : ∀ m : M, ∃ c : ℝ, 0 < c ∧
      (m ∈ X → ∀ v : TangentSpace I m, c * ‖v‖ ≤ ‖mvfderiv I (f₀ : M → F) m v‖) := fun m ↦ by
    by_cases hm : m ∈ X
    · obtain ⟨c, hc, hbd⟩ := exists_pos_mul_norm_le_of_injective
        ((isImmersionAt_iff_mvfderiv I f₀ m).mp (hf₀ m hm)).2
      exact ⟨c, hc, fun _ ↦ hbd⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hm⟩
  choose c_fn hc_pos hc_bd using hm_rad
  by_cases hne : X.Nonempty
  · have ht_ne : hX.toFinset.Nonempty := hX.toFinset_nonempty.mpr hne
    let r : ℝ := hX.toFinset.inf' ht_ne (fun m ↦ c_fn m / 2)
    have hr : 0 < r := (Finset.lt_inf'_iff ht_ne).mpr fun m _ ↦ half_pos (hc_pos m)
    refine ⟨r, hr, fun f hf m hm ↦ ?_⟩
    have hm_t : m ∈ hX.toFinset := hX.mem_toFinset.mpr hm
    have hnorm : ‖f - f₀‖ < c_fn m / 2 :=
      (mem_ball_iff_norm.mp hf).trans_le (Finset.inf'_le (fun x ↦ c_fn x / 2) hm_t)
    refine (isImmersionAt_iff_mvfderiv I (f : M → F) m).mpr ⟨f.mdifferentiableAt m, ?_⟩
    refine (injective_iff_map_eq_zero (mvfderiv I (f : M → F) m)).mpr fun v hv ↦ ?_
    by_contra hv0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hsub : mvfderiv I (f : M → F) m v - mvfderiv I (f₀ : M → F) m v =
        mvfderiv I ((f - f₀ : BoundedC1Map I M F) : M → F) m v := by
      rw [BoundedC1Map.coe_sub, mvfderiv_sub (f.mdifferentiableAt m) (f₀.mdifferentiableAt m)]
      rfl
    have h1 : c_fn m * ‖v‖ ≤ ‖mvfderiv I ((f - f₀ : BoundedC1Map I M F) : M → F) m v‖ :=
      (hc_bd m hm v).trans_eq (by rw [← hsub, hv, zero_sub, norm_neg])
    have h2 : ‖mvfderiv I ((f - f₀ : BoundedC1Map I M F) : M → F) m v‖ ≤ ‖f - f₀‖ * ‖v‖ :=
      (mvfderiv I _ m).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right ((f - f₀).norm_mvfderiv_le_norm m) (norm_nonneg v))
    have hlt : ‖f - f₀‖ * ‖v‖ < (c_fn m / 2) * ‖v‖ := mul_lt_mul_of_pos_right hnorm hv_pos
    have hlt' : (c_fn m / 2) * ‖v‖ < c_fn m * ‖v‖ :=
      mul_lt_mul_of_pos_right (half_lt_self (hc_pos m)) hv_pos
    linarith
  · refine ⟨1, one_pos, fun _ _ m hm ↦ absurd ⟨m, hm⟩ hne⟩

omit [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For any compact set `X`, `{f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | IsEmbeddingOn I (f : M → F) X}` is
open in the weak Whitney `C¹` topology (`L653`, elementary proof without Hirsch's theorem). -/
theorem isOpen_embeddingOn_manifoldWeakWhitney [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] {X : Set M} (hX : IsCompact X) :
    IsOpen {f : C^1⟮I, M; 𝓘(ℝ, F), F⟯ | IsEmbeddingOn I (f : M → F) X} := by
  classical
  rw [isOpen_iff_forall_mem_open]; intro f₀ hf₀
  let r_of : M → ℝ := fun p ↦ if hp : p ∈ X then
    (exists_chart_ball_local_embedding_data f₀.contMDiff (hf₀.1 p hp)).choose else 1
  let c_of : M → ℝ := fun p ↦ if hp : p ∈ X then
    (exists_chart_ball_local_embedding_data f₀.contMDiff (hf₀.1 p hp)).choose_spec.choose else 1
  let U_of : M → Set M := fun p ↦ if p ∈ X then
    (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r_of p) else ∅
  have hU_open : ∀ p : M, IsOpen (U_of p) := fun p ↦ by
    dsimp only [U_of]; split_ifs
    · exact isOpen_extChartAt_preimage' p Metric.isOpen_ball
    · exact isOpen_empty
  have hp_mem : ∀ p ∈ X, p ∈ U_of p := fun p hp ↦ by
    simp only [U_of, r_of, hp, ↓reduceIte, ↓reduceDIte]
    exact ⟨mem_extChartAt_source p, Metric.mem_ball_self
      (exists_chart_ball_local_embedding_data f₀.contMDiff
        (hf₀.1 p hp)).choose_spec.choose_spec.1⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ := hX.elim_finite_subcover_image
    (fun p _ ↦ hU_open p) (fun p hp ↦ Set.mem_biUnion hp (hp_mem p hp))
  have : Finite t := ht_fin.to_subtype
  let D : Set (M × M) := ⋃ p ∈ t, U_of p ×ˢ U_of p
  have hD_open : IsOpen D := isOpen_biUnion fun p _ ↦ (hU_open p).prod (hU_open p)
  let K_off : Set (M × M) := (X ×ˢ X) \ D
  have hK_off_comp : IsCompact K_off := (hX.prod hX).diff hD_open
  have hK_off_pos : ∀ q ∈ K_off, 0 < ‖f₀ q.1 - f₀ q.2‖ := fun q hq ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hfeq ↦ hq.2 ?_)
    have hqeq : q.1 = q.2 := hf₀.2 hq.1.1 hq.1.2 hfeq
    obtain ⟨p, hp_t, hqp⟩ := Set.mem_iUnion₂.mp (ht_cover hq.1.1)
    exact Set.mem_iUnion₂.mpr ⟨p, hp_t, hqp, hqeq ▸ hqp⟩
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K_off, δ ≤ ‖f₀ q.1 - f₀ q.2‖ := by
    by_cases hne : K_off.Nonempty
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hK_off_comp.exists_isMinOn hne
        ((f₀.contMDiff.continuous.comp continuous_fst).sub
          (f₀.contMDiff.continuous.comp continuous_snd)).norm.continuousOn
      exact ⟨‖f₀ q₀.1 - f₀ q₀.2‖, hK_off_pos q₀ hq₀_mem, fun q hq ↦ hq₀_min hq⟩
    · exact ⟨1, one_pos, fun q hq ↦ absurd ⟨q, hq⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  have hball_sub : ∀ p ∈ X,
      Metric.closedBall (extChartAt I p p) (r_of p) ⊆ interior (extChartAt I p).target :=
    fun p hp ↦ by
      simp only [r_of, hp, ↓reduceDIte]
      exact (exists_chart_ball_local_embedding_data f₀.contMDiff
        (hf₀.1 p hp)).choose_spec.choose_spec.2.2.1
  let K_p : ∀ p : t, TopologicalSpace.Compacts ↑(extChartAt I p.1).target := fun p ↦
    ⟨Subtype.val ⁻¹' Metric.closedBall (extChartAt I p.1 p.1) (r_of p.1),
      Subtype.isCompact_iff.mpr (by
        rw [Subtype.image_preimage_coe, Set.inter_eq_self_of_subset_right
          ((hball_sub p.1 (ht_sub p.2)).trans interior_subset)]
        exact isCompact_closedBall _ _)⟩
  let eps : t → ℝ := fun p ↦ min (c_of p.1 / 4) (δ / 2)
  have heps_pos : ∀ p : t, 0 < eps p := fun p ↦ by
    have hc : 0 < c_of p.1 := by
      simp only [c_of, ht_sub p.2, ↓reduceDIte]
      exact (exists_chart_ball_local_embedding_data f₀.contMDiff
        (hf₀.1 p.1 (ht_sub p.2))).choose_spec.choose_spec.2.1
    exact lt_min (by positivity) (by positivity)
  let hm1 : ((1 : ℕ) : WithTop ℕ∞) ≤ 1 := le_of_eq Nat.cast_one
  let hm0 : ((0 : ℕ) : WithTop ℕ∞) ≤ 1 := by norm_num
  let O : Set C^1⟮I, M; 𝓘(ℝ, F), F⟯ :=
    ⋂ p : t, (ContMDiffMap.chartCkSeminorm p.1 (K_p p) 1 hm1).ball f₀ (eps p)
  refine ⟨O, ?_, ?_, ?_⟩
  · intro g hg; rw [Set.mem_iInter] at hg
    have hU_prop : ∀ p : t, (∀ m ∈ U_of p.1, IsImmersionAt I (g : M → F) m) ∧
        Set.InjOn g (U_of p.1) := fun p ↦ by
      have hpX : p.1 ∈ X := ht_sub p.2
      obtain ⟨hr, hc, hball, hbound, hclose⟩ :=
        (exists_chart_ball_local_embedding_data f₀.contMDiff (hf₀.1 p.1 hpX)).choose_spec
          |>.choose_spec
      have hr_eq : r_of p.1 =
          (exists_chart_ball_local_embedding_data f₀.contMDiff (hf₀.1 p.1 hpX)).choose := by
        simp only [r_of, hpX, ↓reduceDIte]
      have hc_eq : c_of p.1 = (exists_chart_ball_local_embedding_data f₀.contMDiff
          (hf₀.1 p.1 hpX)).choose_spec.choose := by simp only [c_of, hpX, ↓reduceDIte]
      have hU_eq : U_of p.1 = (extChartAt I p.1).source ∩
          extChartAt I p.1 ⁻¹' Metric.ball (extChartAt I p.1 p.1) (r_of p.1) := by
        simp only [U_of, hpX, ↓reduceIte]
      rw [hU_eq, hr_eq]
      refine local_chart_ball_embedding_of_fderiv_diff_le g.contMDiff hc hball hbound hclose
        fun z hz ↦ ?_
      have hz_ball : z ∈ Metric.closedBall (extChartAt I p.1 p.1) (r_of p.1) := by
        rw [hr_eq]; exact Metric.ball_subset_closedBall hz
      have hz_int : z ∈ interior (extChartAt I p.1).target := hball_sub p.1 hpX hz_ball
      have hz_tgt : z ∈ (extChartAt I p.1).target := interior_subset hz_int
      have hsem := (ContMDiffMap.mem_ball_chartCkSeminorm_iff p.1 (K_p p) 1 hm1 f₀ g
        (heps_pos p)).mp (hg p) 1 (le_refl 1) ⟨z, hz_tgt⟩ hz_ball
      have hsub_fd : (g.chartIteratedFDeriv p.1 1 hm1 ⟨z, hz_tgt⟩) -
          (f₀.chartIteratedFDeriv p.1 1 hm1 ⟨z, hz_tgt⟩) =
          (g - f₀).chartIteratedFDeriv p.1 1 hm1 ⟨z, hz_tgt⟩ := by
        rw [ContMDiffMap.chartIteratedFDeriv_sub]; rfl
      have hnorm_fd : ‖(g - f₀).chartIteratedFDeriv p.1 1 hm1 ⟨z, hz_tgt⟩‖ =
          ‖fderiv ℝ (g ∘ (extChartAt I p.1).symm) z -
            fderiv ℝ (f₀ ∘ (extChartAt I p.1).symm) z‖ := by
        rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
          norm_iteratedFDerivWithin_one _ (uniqueDiffOn_extChartAt_target p.1 z hz_tgt),
          fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hz_int)
            interior_subset)]
        have hg_d : DifferentiableAt ℝ (g ∘ (extChartAt I p.1).symm) z :=
          ((g.contMDiff _).comp z ((contMDiffOn_extChartAt_symm p.1).contMDiffAt
            (mem_of_superset (isOpen_interior.mem_nhds hz_int)
              interior_subset))).contDiffAt.differentiableAt one_ne_zero
        have hf₀_d : DifferentiableAt ℝ (f₀ ∘ (extChartAt I p.1).symm) z :=
          ((f₀.contMDiff _).comp z ((contMDiffOn_extChartAt_symm p.1).contMDiffAt
            (mem_of_superset (isOpen_interior.mem_nhds hz_int)
              interior_subset))).contDiffAt.differentiableAt one_ne_zero
        rw [show ((g - f₀ : C^1⟮I, M; 𝓘(ℝ, F), F⟯) : M → F) ∘ (extChartAt I p.1).symm =
            (g ∘ (extChartAt I p.1).symm) - (f₀ ∘ (extChartAt I p.1).symm) from rfl,
          fderiv_sub hg_d hf₀_d]
      rw [hsub_fd, hnorm_fd] at hsem
      exact (hsem.le.trans (min_le_left _ _)).trans_eq (by rw [hc_eq])
    have hc0 : ∀ x ∈ X, ‖g x - f₀ x‖ < δ / 2 := fun x hx ↦ by
      obtain ⟨p, hp_t, hxp⟩ := Set.mem_iUnion₂.mp (ht_cover hx)
      have hxp' : x ∈ (extChartAt I p).source ∩
          extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r_of p) := by
        simpa only [U_of, ht_sub hp_t, ↓reduceIte] using hxp
      let zp : (extChartAt I p).target := ⟨extChartAt I p x, (extChartAt I p).map_source hxp'.1⟩
      have hzK : zp ∈ K_p ⟨p, hp_t⟩ := Metric.ball_subset_closedBall hxp'.2
      have hsem := (ContMDiffMap.mem_ball_chartCkSeminorm_iff p (K_p ⟨p, hp_t⟩) 1 hm1
        f₀ g (heps_pos ⟨p, hp_t⟩)).mp (hg ⟨p, hp_t⟩) 0 (Nat.zero_le 1) zp hzK
      have h0 : ‖(g.chartIteratedFDeriv p 0 hm0 zp) -
          (f₀.chartIteratedFDeriv p 0 hm0 zp)‖ = ‖g x - f₀ x‖ := by
        have hsub : (g.chartIteratedFDeriv p 0 hm0 zp) - (f₀.chartIteratedFDeriv p 0 hm0 zp) =
            (g - f₀).chartIteratedFDeriv p 0 hm0 zp := by
          rw [ContMDiffMap.chartIteratedFDeriv_sub]; rfl
        rw [hsub, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
          norm_iteratedFDerivWithin_zero, Function.comp_apply, (extChartAt I p).left_inv hxp'.1]
        rfl
      rw [h0] at hsem
      exact hsem.trans_le (min_le_right _ _)
    refine ⟨fun m hm ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · obtain ⟨p, hp_t, hmp⟩ := Set.mem_iUnion₂.mp (ht_cover hm)
      exact (hU_prop ⟨p, hp_t⟩).1 m hmp
    · by_cases hD : (x, y) ∈ D
      · obtain ⟨p, hp_t, hxp, hyp⟩ := Set.mem_iUnion₂.mp hD
        exact (hU_prop ⟨p, hp_t⟩).2 hxp hyp hxy
      · have hK : (x, y) ∈ K_off := ⟨⟨hx, hy⟩, hD⟩
        have h1 : δ ≤ ‖f₀ x - f₀ y‖ := hδ_le (x, y) hK
        have h2 : ‖f₀ x - f₀ y‖ ≤ ‖f₀ x - g x‖ + ‖g y - f₀ y‖ := by
          calc ‖f₀ x - f₀ y‖
            _ = ‖(f₀ x - g x) + (g y - f₀ y)‖ := by rw [hxy]; abel_nf
            _ ≤ ‖f₀ x - g x‖ + ‖g y - f₀ y‖ := norm_add_le _ _
        have hx' : ‖f₀ x - g x‖ < δ / 2 := by rw [norm_sub_rev]; exact hc0 x hx
        have hy' : ‖g y - f₀ y‖ < δ / 2 := hc0 y hy
        linarith
  · exact isOpen_iInter_of_finite fun p ↦
      ContMDiffMap.isOpen_ball_chartCkSeminorm p.1 (K_p p) 1 hm1 f₀ (eps p)
  · rw [Set.mem_iInter]; intro p
    rw [Seminorm.mem_ball, sub_self, map_zero]; exact heps_pos p

/-- For any compact set `X`, `{f : BoundedC1Map I M F | IsEmbeddingOn I (f : M → F) X}` is open
in `BoundedC1Map I M F` (`L653`, elementary proof without Hirsch's theorem). -/
theorem isOpen_embeddingOn_compact [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] {X : Set M} (hX : IsCompact X) :
    IsOpen {f : BoundedC1Map I M F | IsEmbeddingOn I (f : M → F) X} :=
  (isOpen_embeddingOn_manifoldWeakWhitney (I := I) (F := F) hX).preimage
    BoundedC1Map.continuous_toContMDiffMap_manifoldWeakWhitney

end WhitneyBridge
end BoundedC1Space
end Papers.arxiv_2211_09515
