module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.BastianiSmoothOps
public import Papers.arxiv_2207_11141.BoundaryDiffeos

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bastiani Fréchet Manifold and Fréchet Lie Group Structure on `Diff_∂(Ω)`

This module formalizes Bastiani $C^\infty$ inversion in displacement coordinates and the
infinite-dimensional Michal–Bastiani Fréchet manifold (`ChartedSpace`,
`FrechetLie.IsSmoothFrechetManifold`) and Fréchet Lie group (`FrechetLie.IsFrechetLieGroup`)
structures on `CompactBoundaryFixingDiff ⊤ Ω` from Section 3.1 of `arXiv:2207.11141v2`:

* `bastiani_contDiffOn_inv_submodule`: Bastiani $C^\infty$ smoothness of diffeomorphism inversion in
  displacement coordinates via the fundamental theorem of calculus on compact convex sets.
* `boundaryChart`, `boundaryChartedSpace`, `isSmoothFrechetManifold_boundaryFixingDiff`,
  `isFrechetLieGroup_boundaryFixingDiff`: global chart $\kappa : \mathrm{Diff}_\partial(\Omega)
  \to C^\infty_\partial(\Omega, E)$ making $\mathrm{Diff}_\partial(\Omega)$ a Fréchet Lie group
  modeled on the Fréchet space $C^\infty_\partial(\Omega, E)$ (Section 3.1, lines 434–449).

Cube diffeomorphism Lie group structures and Lemma 3.3 inclusions live in `BastianiCubeLieGroup`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`): Section 3.1 (lines 432–449).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex OpenPartialHomeomorph Real Set Topology UniformSpace
open scoped ContDiff Manifold NNReal Uniformity

namespace Papers.arxiv_2207_11141

universe u

/-! ### 1. Open-Embedding Charts and Interior Invariance -/

section ChartAndInterior

private def openPartialHomeomorphOfIsOpenEmbedding {M S : Type*} [Nonempty M]
    [TopologicalSpace M] [TopologicalSpace S] (κ : M → S) (hκ : Topology.IsOpenEmbedding κ) :
    OpenPartialHomeomorph M S where
  toFun := κ
  invFun := Function.invFun κ
  source := Set.univ
  target := Set.range κ
  map_source' _ _ := Set.mem_range_self _
  map_target' _ _ := trivial
  left_inv' x _ := Function.leftInverse_invFun hκ.injective x
  right_inv' _ hy := Function.invFun_eq hy
  open_source := isOpen_univ
  open_target := hκ.isOpen_range
  continuousOn_toFun := hκ.continuous.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff]
    intro y hy U hU hyU
    refine ⟨κ '' U, hκ.isOpenMap U hU,
      ⟨Function.invFun κ y, hyU, Function.invFun_eq hy⟩, ?_⟩
    rintro z ⟨⟨x, hxU, rfl⟩, _⟩
    simpa [Function.leftInverse_invFun hκ.injective x] using hxU

/-- Every `C^m` self-diffeomorphism (`1 ≤ m`) of a set `Ω` with `UniqueDiffOn ℝ Ω` in a Banach
space maps `interior Ω` into `interior Ω`. -/
theorem mapsTo_interior_of_compactDiffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ∞} {Ω : Set E} (h1m : (1 : ℕ∞) ≤ m)
    (hΩu : UniqueDiffOn ℝ Ω) (φ : CompactDiffeomorph m Ω) :
    MapsTo φ.toCompactContDiffMap.extend (interior Ω) (interior Ω) := by
  have hcd : ContDiffOn ℝ 1 φ.toCompactContDiffMap.extend Ω :=
    φ.contDiffOn_extend_toFun.of_le (mod_cast h1m)
  have hcd_inv : ContDiffOn ℝ 1 φ⁻¹.toCompactContDiffMap.extend Ω :=
    φ⁻¹.contDiffOn_extend_toFun.of_le (mod_cast h1m)
  have hunit : ∀ x ∈ interior Ω,
      IsUnit (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω x) := by
    intro x hx
    have hxΩ : x ∈ Ω := interior_subset hx
    have hfxΩ : (φ ⟨x, hxΩ⟩).1 ∈ Ω := (φ ⟨x, hxΩ⟩).2
    have hcomp1 : EqOn
        (φ⁻¹.toCompactContDiffMap.extend ∘ φ.toCompactContDiffMap.extend) id Ω :=
      fun y hy ↦ by
        simp only [Function.comp_apply, id_eq, φ.toCompactContDiffMap.extend_apply_of_mem hy]
        change φ⁻¹.toCompactContDiffMap.extend (φ ⟨y, hy⟩).1 = y
        rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem (φ ⟨y, hy⟩).2]
        simp [CompactDiffeomorph.inv_apply]
    have hcomp2 : EqOn
        (φ.toCompactContDiffMap.extend ∘ φ⁻¹.toCompactContDiffMap.extend) id Ω :=
      fun y hy ↦ by
        simp only [Function.comp_apply, id_eq, φ⁻¹.toCompactContDiffMap.extend_apply_of_mem hy]
        change φ.toCompactContDiffMap.extend (φ⁻¹ ⟨y, hy⟩).1 = y
        rw [φ.toCompactContDiffMap.extend_apply_of_mem (φ⁻¹ ⟨y, hy⟩).2]
        simp [CompactDiffeomorph.inv_apply]
    have hmaps : MapsTo φ.toCompactContDiffMap.extend Ω Ω := fun y hy ↦ by
      rw [φ.toCompactContDiffMap.extend_apply_of_mem hy]; exact (φ ⟨y, hy⟩).2
    have hmaps_inv : MapsTo φ⁻¹.toCompactContDiffMap.extend Ω Ω := fun y hy ↦ by
      rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem hy]; exact (φ⁻¹ ⟨y, hy⟩).2
    have hdf := (hcd.differentiableOn (by simp) x hxΩ).hasFDerivWithinAt
    have hdinv := (hcd_inv.differentiableOn (by simp) (φ ⟨x, hxΩ⟩).1 hfxΩ).hasFDerivWithinAt
    have heq_fx : φ.toCompactContDiffMap.extend x = (φ ⟨x, hxΩ⟩).1 :=
      φ.toCompactContDiffMap.extend_apply_of_mem hxΩ
    have heq_invx : φ⁻¹.toCompactContDiffMap.extend (φ ⟨x, hxΩ⟩).1 = x := by
      rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem hfxΩ]
      simp [CompactDiffeomorph.inv_apply]
    have hL : (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω (φ ⟨x, hxΩ⟩).1).comp
        (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω x) = ContinuousLinearMap.id ℝ E := by
      have hid := ((heq_fx ▸ hdinv).comp x hdf hmaps).congr (fun y hy ↦ (hcomp1 hy).symm)
        (hcomp1 hxΩ).symm
      rw [← heq_fx]
      exact (hid.fderivWithin (hΩu x hxΩ)).symm.trans
        (hasFDerivWithinAt_id x Ω |>.fderivWithin (hΩu x hxΩ))
    have hR : (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω x).comp
        (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω (φ ⟨x, hxΩ⟩).1) =
        ContinuousLinearMap.id ℝ E := by
      have hid := ((heq_invx ▸ hdf).comp (φ ⟨x, hxΩ⟩).1 hdinv hmaps_inv).congr
        (fun y hy ↦ (hcomp2 hy).symm) (hcomp2 hfxΩ).symm
      exact (congrArg (fun y ↦ (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω y).comp _)
        heq_invx).symm.trans ((hid.fderivWithin (hΩu _ hfxΩ)).symm.trans
          (hasFDerivWithinAt_id (φ ⟨x, hxΩ⟩).1 Ω |>.fderivWithin (hΩu _ hfxΩ)))
    exact ⟨⟨fderivWithin ℝ φ.toCompactContDiffMap.extend Ω x,
      fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω (φ ⟨x, hxΩ⟩).1, hR, hL⟩,
      rfl⟩
  have hopen := isOpen_image_interior_of_isUnit_fderivWithin hcd hunit
  have himg_sub : φ.toCompactContDiffMap.extend '' interior Ω ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rw [φ.toCompactContDiffMap.extend_apply_of_mem (interior_subset hx)]
    exact (φ ⟨x, interior_subset hx⟩).2
  exact fun x hx ↦ interior_maximal himg_sub hopen ⟨x, hx, rfl⟩

end ChartAndInterior

/-! ### 2. Bastiani Smoothness of Inversion and Linear Shift Operators -/

section SmoothOps

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def compShiftLeftCLM {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (w : CompactSmoothMap Ω E) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    CompactSmoothMap Ω F →L[ℝ] CompactSmoothMap Ω F := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  classical
  refine
    { toFun f := compShiftTotal F Ω (f, w)
      map_add' f₁ f₂ := by
        by_cases hw : MapsTo (fun x ↦ x + w.extend x) Ω Ω
        · simp only [compShiftTotal_eq_compShift _ _ hw]; ext x; simp
        · simp only [compShiftTotal_eq_zero _ _ hw, add_zero]
      map_smul' c f := by
        by_cases hw : MapsTo (fun x ↦ x + w.extend x) Ω Ω
        · simp only [compShiftTotal_eq_compShift _ _ hw]; ext x; simp
        · simp only [compShiftTotal_eq_zero _ _ hw, smul_zero]
      cont := ?_ }
  by_cases hw : MapsTo (fun x ↦ x + w.extend x) Ω Ω
  · exact (continuousOn_compShiftTotal hΩ hΩu).comp_continuous
      ((continuous_id (X := CompactSmoothMap Ω F)).prodMk continuous_const)
      fun _ ↦ ⟨trivial, hw⟩
  · have hzero : (fun f : CompactSmoothMap Ω F ↦ compShiftTotal F Ω (f, w)) = fun _ ↦ 0 := by
      ext1 f; exact compShiftTotal_eq_zero f w hw
    rw [hzero]; exact continuous_const

private theorem compShiftLeftCLM_apply {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (w : CompactSmoothMap Ω E)
    (f : CompactSmoothMap Ω F) : compShiftLeftCLM hΩ hΩu w f = compShiftTotal F Ω (f, w) :=
  rfl

private def evalLeftCLM {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (A : CompactSmoothMap Ω (E →L[ℝ] F)) :
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    CompactSmoothMap Ω E →L[ℝ] CompactSmoothMap Ω F :=
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
    CompactContDiffMap.topology hΩ hΩu
  { toLinearMap := compactSmoothEvalBilin A
    cont := (continuous_compactSmoothEvalBilin (F := F) hΩ hΩu).comp
      (continuous_const.prodMk continuous_id) }

private noncomputable def invDerivCLMVal {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (S : Submodule ℝ (CompactSmoothMap Ω E))
    (invMap : S → S) (g : S) :
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    S →L[ℝ] CompactSmoothMap Ω E :=
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] E)) :=
    CompactContDiffMap.topology hΩ hΩu
  let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id;
  let subCLM : S →L[ℝ] CompactSmoothMap Ω E := ⟨S.subtype, continuous_subtype_val⟩;
  -((evalLeftCLM hΩ hΩu (compactSmoothDerivCLM hΩ hΩu (idMap + (invMap g).1))).comp
    ((compShiftLeftCLM hΩ hΩu (invMap g).1).comp subCLM))

private theorem invDerivCLMVal_apply {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) (invMap : S → S) (g k : S) :
    let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
    invDerivCLMVal hΩ hΩu S invMap g k =
      -compactSmoothEvalBilin (compactSmoothDerivCLM hΩ hΩu (idMap + (invMap g).1))
        (compShiftTotal E Ω (k.1, (invMap g).1)) :=
  rfl

private theorem hasDirectionalDerivAt_invVal_eq [CompleteSpace E] {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {invMap : S → S} (hinv_maps : MapsTo invMap U U)
    (_hinv_cont : let _ : TopologicalSpace (CompactSmoothMap Ω E) :=
        CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)
      ContinuousOn invMap U)
    (hinv_right : ∀ g ∈ U, ∀ x ∈ Ω,
      x + (invMap g).1.extend x + g.1.extend (x + (invMap g).1.extend x) = x)
    (hinv_left : ∀ g ∈ U, ∀ x ∈ Ω,
      x + g.1.extend x + (invMap g).1.extend (x + g.1.extend x) = x)
    {g k : S} (hg : g ∈ U) {t δ : ℝ} (ht0 : t ≠ 0) (htδ : t ∈ Metric.ball (0 : ℝ) δ)
    (hδU : ∀ r ∈ Metric.ball (0 : ℝ) δ, g + r • k ∈ U)
    (yMap : ℝ → CompactSmoothMap Ω E) (hy_def : ∀ r, yMap r = (invMap (g + r • k)).1)
    (wMap : ℝ → CompactSmoothMap Ω E)
    (hw_def : ∀ s, wMap s = (1 - s) • (compShiftTotal E Ω
      (CompactContDiffMap.ofContDiff id contDiff_id + g.1, yMap t) -
        CompactContDiffMap.ofContDiff id contDiff_id))
    (hw_maps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun x ↦ x + (wMap s).extend x) Ω Ω)
    (A₀ : CompactSmoothMap Ω E)
    (_hA0_def : A₀ = invDerivCLMVal hΩ (uniqueDiffOn_convex hΩv hΩi) S invMap g k)
    (A : ℝ → CompactSmoothMap Ω E)
    (hA_def : ∀ s, A s = -compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] E) Ω
        (compactSmoothDerivCLM hΩ (uniqueDiffOn_convex hΩv hΩi)
          (CompactContDiffMap.ofContDiff id contDiff_id + (invMap g).1), wMap s))
      (compShiftTotal E Ω (k.1, yMap t)))
    (hA_cont : let hΩu := uniqueDiffOn_convex hΩv hΩi
      let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
      @ContinuousOn ℝ (CompactSmoothMap Ω E) _ (CompactContDiffMap.topology hΩ hΩu)
        (fun s : ℝ ↦ A s - A₀) (Icc (0 : ℝ) 1)) :
    let _hΩu := uniqueDiffOn_convex hΩv hΩi
    let R : CompactSmoothMap Ω E := t⁻¹ • (yMap t - yMap 0) - A₀
    ∀ x ∈ interior Ω, R.extend x = ∫ s in (0 : ℝ)..1, (A s - A₀).extend x := by
  intro hΩu R x hx
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
  have hxΩ : x ∈ Ω := interior_subset hx
  have hgt : g + t • k ∈ U := hδU t htδ
  have hy_t_eq : yMap t = (invMap (g + t • k)).1 := hy_def t
  have hm_inv : MapsTo (fun x ↦ x + (yMap t).extend x) Ω Ω :=
    hy_t_eq ▸ (hU_maps _ (hinv_maps hgt)).1
  have hmi_inv : MapsTo (fun x ↦ x + (yMap t).extend x) (interior Ω) (interior Ω) :=
    hy_t_eq ▸ (hU_maps _ (hinv_maps hgt)).2
  have hmi_g := (hU_maps g hg).2
  have hext : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (u : CompactSmoothMap Ω G), u.extend x = u ⟨x, hxΩ⟩ :=
    fun u ↦ u.extend_apply_of_mem hxΩ
  have hy0_eq : yMap 0 = (invMap g).1 := by rw [hy_def 0, zero_smul, add_zero]
  let y_t : E := x + (yMap t).extend x
  have hy_t_int : y_t ∈ interior Ω := hmi_inv hx
  have hy_t_Ω : y_t ∈ Ω := interior_subset hy_t_int
  let u_t : E := y_t + g.1.extend y_t
  have hu_t_int : u_t ∈ interior Ω := hmi_g hy_t_int
  have hxu : x - u_t = t • k.1.extend y_t := by
    have hr := hinv_right (g + t • k) hgt x hxΩ
    have hy_eq : y_t = x + (invMap (g + t • k)).1.extend x := by
      dsimp only [y_t]; rw [hy_t_eq]
    have hgk : (g + t • k).1.extend y_t = g.1.extend y_t + t • k.1.extend y_t := by
      rw [(g + t • k).1.extend_apply_of_mem hy_t_Ω, g.1.extend_apply_of_mem hy_t_Ω,
        k.1.extend_apply_of_mem hy_t_Ω]
      simp only [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply]
    rw [← hy_eq, hgk] at hr
    exact (eq_sub_of_add_eq' (by simpa only [u_t, add_assoc] using hr)).symm
  let F : CompactSmoothMap Ω E := idMap + (invMap g).1
  let z : ℝ → E := fun s ↦ u_t + s • (t • k.1.extend y_t)
  have hz_conv : ∀ s : ℝ, z s = (1 - s) • u_t + s • x := fun s ↦ by
    have hx' : x = u_t + t • k.1.extend y_t := eq_add_of_sub_eq' hxu
    rw [hx']; dsimp only [z]; module
  have hz_int : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ interior Ω := fun s hs ↦ by
    rw [hz_conv s]
    exact hΩv.interior hu_t_int hx (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hz_w : ∀ s ∈ Icc (0 : ℝ) 1, z s = x + (wMap s).extend x := fun s _ ↦ by
    have hid_x : idMap.extend x = x := by rw [idMap.extend_apply_of_mem hxΩ]; rfl
    have hu_eq : (compShiftTotal E Ω (idMap + g.1, yMap t)).extend x = u_t := by
      have hy_sub : (⟨x + (yMap t) ⟨x, hxΩ⟩,
          by rw [← (yMap t).extend_apply_of_mem hxΩ]; exact hm_inv hxΩ⟩ : Ω) =
          ⟨y_t, hy_t_Ω⟩ :=
        Subtype.ext (by change x + (yMap t) ⟨x, hxΩ⟩ = y_t; rw [← hext (yMap t)])
      rw [hext _, compShiftTotal_eq_compShift (idMap + g.1) (yMap t) hm_inv, compShift_apply,
        hy_sub]
      simp only [add_apply, idMap, CompactContDiffMap.ofContDiff_apply, id_eq,
        ← g.1.extend_apply_of_mem hy_t_Ω]; rfl
    rw [hext (wMap s), hw_def s]
    simp only [smul_apply, sub_apply]
    rw [← (compShiftTotal E Ω (idMap + g.1, yMap t)).extend_apply_of_mem hxΩ,
      ← idMap.extend_apply_of_mem hxΩ, hu_eq, hid_x, hz_conv s]
    module
  have hz_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ F.extend (z r))
        ((compactSmoothDerivCLM hΩ hΩu F).extend (z s) (t • k.1.extend y_t)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hzs := hz_int s hs
    have hΩz : Ω ∈ 𝓝 (z s) :=
      mem_nhds_iff.mpr ⟨interior Ω, interior_subset, isOpen_interior, hzs⟩
    have hfd : HasFDerivAt F.extend ((compactSmoothDerivCLM hΩ hΩu F).extend (z s)) (z s) := by
      have hw := (F.contDiffOn_extend.differentiableOn (by simp) (z s)
        (interior_subset hzs)).hasFDerivWithinAt.hasFDerivAt hΩz
      rwa [extend_compactSmoothDerivCLM hΩ hΩu F (interior_subset hzs)]
    have hzd : HasDerivAt z (t • k.1.extend y_t) s := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id s).smul_const (t • k.1.extend y_t)).const_add u_t
    exact hfd.comp_hasDerivAt s hzd
  have hint_A : IntervalIntegrable (fun s ↦ (A s).extend x) MeasureTheory.volume 0 1 := by
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
    have hAt_cont : ContinuousOn A (Icc (0 : ℝ) 1) :=
      (hA_cont.add (continuousOn_const (c := A₀))).congr
        fun s _ ↦ (sub_add_cancel (A s) A₀).symm
    have hev :=
      (CompactContDiffMap.continuous_eval hΩ hΩu ⟨x, hxΩ⟩).comp_continuousOn hAt_cont
    exact (hev.congr
      fun s _ ↦ (A s).extend_coe ⟨x, hxΩ⟩).intervalIntegrable_of_Icc zero_le_one
  have hderiv_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      (compactSmoothDerivCLM hΩ hΩu F).extend (z s) (t • k.1.extend y_t) =
        -(t • (A s).extend x) := fun s hs ↦ by
    have hmw := hw_maps s hs
    have hAsx : -(A s).extend x =
        (compactSmoothDerivCLM hΩ hΩu F).extend (z s) (k.1.extend y_t) := by
      have hzw : (⟨x + (wMap s) ⟨x, hxΩ⟩,
          by rw [← (wMap s).extend_apply_of_mem hxΩ]; exact hmw hxΩ⟩ : Ω) =
          ⟨z s, interior_subset (hz_int s hs)⟩ :=
        Subtype.ext (by
          change x + (wMap s) ⟨x, hxΩ⟩ = z s; rw [← hext (wMap s), ← hz_w s hs])
      have hzy : (⟨x + (yMap t) ⟨x, hxΩ⟩,
          by rw [← (yMap t).extend_apply_of_mem hxΩ]; exact hm_inv hxΩ⟩ : Ω) =
          ⟨y_t, hy_t_Ω⟩ :=
        Subtype.ext (by change x + (yMap t) ⟨x, hxΩ⟩ = y_t; rw [← hext (yMap t)])
      rw [hext (A s), hA_def s, neg_apply, neg_neg, compactSmoothEvalBilin_apply,
        compShiftTotal_eq_compShift (compactSmoothDerivCLM hΩ hΩu F) (wMap s) hmw,
        compShiftTotal_eq_compShift k.1 (yMap t) hm_inv, compShift_apply, compShift_apply,
        hzw, hzy, ← (compactSmoothDerivCLM hΩ hΩu F).extend_coe, ← k.1.extend_coe]
    rw [map_smul, ← hAsx, smul_neg]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hz_deriv
    (((hint_A.smul t).neg).congr fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      exact (hderiv_eq s (Ioc_subset_Icc_self hs)).symm)
  have hcongr : (∫ s in (0 : ℝ)..1,
      (compactSmoothDerivCLM hΩ hΩu F).extend (z s) (t • k.1.extend y_t)) =
      -(t • ∫ s in (0 : ℝ)..1, (A s).extend x) := by
    calc (∫ s in (0 : ℝ)..1,
          (compactSmoothDerivCLM hΩ hΩu F).extend (z s) (t • k.1.extend y_t))
        = ∫ s in (0 : ℝ)..1, -(t • (A s).extend x) :=
            intervalIntegral.integral_congr fun s hs ↦
              hderiv_eq s ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hs)
      _ = -(t • ∫ s in (0 : ℝ)..1, (A s).extend x) := by
            rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul]
  have hz1 : z 1 = x := by rw [hz_conv 1]; simp
  have hz0 : z 0 = u_t := by rw [hz_conv 0]; simp
  have hFx : F.extend x = x + (yMap 0).extend x := by
    rw [F.extend_apply_of_mem hxΩ]
    simp only [F, add_apply, idMap, CompactContDiffMap.ofContDiff_apply, id_eq, ← hy0_eq,
      ← (yMap 0).extend_apply_of_mem hxΩ]
  have hFu : F.extend u_t = y_t := by
    rw [F.extend_apply_of_mem (interior_subset hu_t_int)]
    simp only [F, add_apply, idMap, CompactContDiffMap.ofContDiff_apply, id_eq,
      ← (invMap g).1.extend_apply_of_mem (interior_subset hu_t_int)]
    exact hinv_left g hg y_t hy_t_Ω
  have hsplit : t⁻¹ • ((yMap t).extend x - (yMap 0).extend x) =
      ∫ s in (0 : ℝ)..1, (A s).extend x := by
    have hlhs : F.extend (z 1) - F.extend (z 0) = -((yMap t).extend x - (yMap 0).extend x) := by
      rw [hz1, hz0, hFx, hFu]; dsimp only [y_t]; abel
    have heq := neg_inj.mp (hlhs.symm.trans (hftc.symm.trans hcongr))
    rw [heq, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hRx : R.extend x = t⁻¹ • ((yMap t).extend x - (yMap 0).extend x) - A₀.extend x := by
    rw [hext R]; dsimp only [R]; simp only [sub_apply, smul_apply]
    rw [← (yMap t).extend_apply_of_mem hxΩ, ← (yMap 0).extend_apply_of_mem hxΩ, ← hext A₀]
  rw [hRx, hsplit]
  have hq_ext (s : ℝ) : (A s - A₀).extend x = (A s).extend x - A₀.extend x := by
    rw [hext (A s - A₀), hext (A s), hext A₀]; simp only [sub_apply]
  simp_rw [hq_ext, intervalIntegral.integral_sub hint_A intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]

private theorem hasDirectionalDerivAt_invVal [CompleteSpace E] {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU : @IsOpen S
      (@instTopologicalSpaceSubtype _ _
        (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))) U)
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {invMap : S → S} (hinv_maps : MapsTo invMap U U)
    (hinv_cont : let _ : TopologicalSpace (CompactSmoothMap Ω E) :=
        CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)
      ContinuousOn invMap U)
    (hinv_right : ∀ g ∈ U, ∀ x ∈ Ω,
      x + (invMap g).1.extend x + g.1.extend (x + (invMap g).1.extend x) = x)
    (hinv_left : ∀ g ∈ U, ∀ x ∈ Ω,
      x + g.1.extend x + (invMap g).1.extend (x + g.1.extend x) = x)
    {g : S} (hg : g ∈ U) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    BastianiDiff.HasDirectionalDerivAt (fun h : S ↦ (invMap h).1)
      (invDerivCLMVal hΩ hΩu S invMap g) g := by
  intro hΩu _
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] E)) :=
    CompactContDiffMap.topology hΩ hΩu
  let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
  rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]
  intro k
  have hcurve_cont : Continuous (fun r : ℝ ↦ g + r • k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδpos, hδU⟩ := (Metric.mem_nhds_iff (x := (0 : ℝ))).mp
    ((hU.preimage hcurve_cont).mem_nhds
      (by simpa only [Set.mem_preimage, zero_smul, add_zero] using hg))
  rw [tendsto_compactSmoothMap_iff hΩ hΩu]
  intro m ε hε
  let yMap : ℝ → CompactSmoothMap Ω E := fun t ↦ (invMap (g + t • k)).1
  let wMap : ℝ → ℝ → CompactSmoothMap Ω E := fun t s ↦
    (1 - s) • (compShiftTotal E Ω (idMap + g.1, yMap t) - idMap)
  have hw_maps : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Icc (0 : ℝ) 1,
      MapsTo (fun x ↦ x + (wMap t s).extend x) Ω Ω := by
    intro t ht s hs x hxΩ
    have hgt : g + t • k ∈ U := hδU (by simpa [Metric.mem_ball] using ht)
    have hm_inv : MapsTo (fun x ↦ x + (yMap t).extend x) Ω Ω := (hU_maps _ (hinv_maps hgt)).1
    let u := (compShiftTotal E Ω (idMap + g.1, yMap t)).extend x
    have hu_eq : u = (x + (yMap t).extend x) + g.1.extend (x + (yMap t).extend x) := by
      dsimp only [u]
      rw [(compShiftTotal E Ω (idMap + g.1, yMap t)).extend_apply_of_mem hxΩ,
        compShiftTotal_eq_compShift _ _ hm_inv, compShift_apply]
      simp only [add_apply, idMap, CompactContDiffMap.ofContDiff_apply, id_eq]
      rw [← g.1.extend_coe]; dsimp only
      rw [← (yMap t).extend_apply_of_mem hxΩ]
    have huΩ : u ∈ Ω := by rw [hu_eq]; exact (hU_maps g hg).1 (hm_inv hxΩ)
    have hwx : x + (wMap t s).extend x = (1 - s) • u + s • x := by
      have hid_x : idMap.extend x = x := by rw [idMap.extend_apply_of_mem hxΩ]; rfl
      rw [(wMap t s).extend_apply_of_mem hxΩ]
      simp only [wMap, smul_apply, sub_apply]
      rw [← (compShiftTotal E Ω (idMap + g.1, yMap t)).extend_apply_of_mem hxΩ,
        ← idMap.extend_apply_of_mem hxΩ, hid_x]
      module
    dsimp only; rw [hwx]
    exact hΩv huΩ hxΩ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let A₀ : CompactSmoothMap Ω E := invDerivCLMVal hΩ hΩu S invMap g k
  let A : ℝ → ℝ → CompactSmoothMap Ω E := fun t s ↦
    -compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] E) Ω
        (compactSmoothDerivCLM hΩ hΩu (idMap + (invMap g).1), wMap t s))
      (compShiftTotal E Ω (k.1, yMap t))
  have hy_cont : ContinuousOn yMap (Metric.ball (0 : ℝ) δ) :=
    continuous_subtype_val.comp_continuousOn
      (hinv_cont.comp hcurve_cont.continuousOn
        fun t ht ↦ hδU (by simpa [Metric.mem_ball] using ht))
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wMap p.1 p.2)
      (Metric.ball (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) := by
    have hcomp1 : ContinuousOn (fun p : ℝ × ℝ ↦ compShiftTotal E Ω (idMap + g.1, yMap p.1))
        (Metric.ball (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) := by
      refine (continuousOn_compShiftTotal hΩ hΩu).comp
        (continuousOn_const.prodMk (hy_cont.comp continuousOn_fst fun p hp ↦ hp.1)) ?_
      intro ⟨t, _⟩ ⟨ht, _⟩
      exact ⟨trivial, (hU_maps _ (hinv_maps (hδU (by simpa [Metric.mem_ball] using ht)))).1⟩
    exact ((continuous_const.sub continuous_snd).continuousOn).smul (hcomp1.sub continuousOn_const)
  have hA_cont : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 - A₀)
      (Metric.ball (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) := by
    have hleft : ContinuousOn
        (fun p : ℝ × ℝ ↦ compShiftTotal (E →L[ℝ] E) Ω
          (compactSmoothDerivCLM hΩ hΩu (idMap + (invMap g).1), wMap p.1 p.2))
        (Metric.ball (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) := by
      refine (continuousOn_compShiftTotal (F := E →L[ℝ] E) hΩ hΩu).comp
        (continuousOn_const.prodMk hw_cont) ?_
      intro ⟨t, s⟩ ⟨ht, hs⟩; exact ⟨trivial, hw_maps t ht s hs⟩
    have hright : ContinuousOn (fun p : ℝ × ℝ ↦ compShiftTotal E Ω (k.1, yMap p.1))
        (Metric.ball (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) := by
      refine (continuousOn_compShiftTotal hΩ hΩu).comp
        (continuousOn_const.prodMk (hy_cont.comp continuousOn_fst fun p hp ↦ hp.1)) ?_
      intro ⟨t, _⟩ ⟨ht, _⟩
      exact ⟨trivial, (hU_maps _ (hinv_maps (hδU (by simpa [Metric.mem_ball] using ht)))).1⟩
    exact (((continuous_compactSmoothEvalBilin hΩ hΩu).comp_continuousOn
      (hleft.prodMk hright)).neg).sub (continuousOn_const (c := A₀))
  have hA0 : ∀ s ∈ Icc (0 : ℝ) 1, A 0 s = A₀ := fun s _ ↦ by
    have hw0 : wMap 0 s = 0 := by
      have hcomp0 : compShiftTotal E Ω (idMap + g.1, yMap 0) = idMap := by
        have hy0 : yMap 0 = (invMap g).1 := by simp [yMap]
        have hm_inv0 := (hU_maps _ (hinv_maps hg)).1
        ext x
        rw [hy0, compShiftTotal_eq_compShift _ _ hm_inv0, compShift_apply]
        simp only [add_apply, idMap, CompactContDiffMap.ofContDiff_apply, id_eq]
        rw [← g.1.extend_coe]; dsimp only
        rw [← (invMap g).1.extend_coe]
        simpa [add_assoc] using hinv_right g hg x.1 x.2
      simp only [wMap, hcomp0, sub_self, smul_zero]
    have hm0 : MapsTo (fun x ↦ x + (0 : CompactSmoothMap Ω E).extend x) Ω Ω := fun x hx ↦ by
      simpa [CompactContDiffMap.extend_apply_of_mem _ hx] using hx
    have hcs0 : compShiftTotal (E →L[ℝ] E) Ω
        (compactSmoothDerivCLM hΩ hΩu (idMap + (invMap g).1), 0) =
        compactSmoothDerivCLM hΩ hΩu (idMap + (invMap g).1) := by
      rw [compShiftTotal_eq_compShift _ _ hm0]; ext x v; simp [compShift_apply]
    have hy0 : yMap 0 = (invMap g).1 := by simp [yMap]
    dsimp only [A, A₀]; rw [hw0, hcs0, hy0, invDerivCLMVal_apply]
  have hev0 := eventually_derivNorm_le_of_continuousOn_ball_Icc hΩ hΩu m hδpos
    (half_pos hε) A A₀ hA_cont hA0
  filter_upwards [nhdsWithin_le_nhds hev0, self_mem_nhdsWithin] with
      t ⟨htδ, hbound⟩ (ht0 : t ≠ 0)
  let R : CompactSmoothMap Ω E := t⁻¹ • (yMap t - yMap 0) - A₀
  let q : ℝ → CompactSmoothMap Ω E := fun s ↦ A t s - A₀
  have hts : ContinuousOn (fun s : ℝ ↦ (t, s)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk continuousOn_id
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) := by
    change ContinuousOn
      ((fun p : ℝ × ℝ ↦ A p.1 p.2 - A₀) ∘ fun s : ℝ ↦ (t, s)) (Icc 0 1)
    exact hA_cont.comp hts fun s hs ↦ ⟨htδ, hs⟩
  have hR_eq := hasDirectionalDerivAt_invVal_eq hΩ hΩv hΩi S hU_maps hinv_maps hinv_cont
    hinv_right hinv_left hg ht0 htδ (fun _ hr ↦ hδU hr) yMap (fun _ ↦ rfl) (wMap t)
    (fun _ ↦ rfl) (hw_maps t htδ) A₀ rfl (A t) (fun _ ↦ rfl) hq_cont
  have hy0 : yMap 0 = (invMap g).1 := by simp [yMap]
  rw [← hy0]
  change CompactContDiffMap.derivNorm m R < ε
  exact (derivNorm_le_of_eq_intervalIntegral_interior (R := R) (q := q) hΩ hΩv hΩi hq_cont
    hbound hR_eq (half_pos hε).le).trans_lt (half_lt_self hε)

private theorem contDiffOnNat_invVal_submodule [CompleteSpace E] {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E))
    (hS : @IsClosed (CompactSmoothMap Ω E)
      (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)) (S : Set _))
    {U : Set S}
    (hU : @IsOpen S
      (@instTopologicalSpaceSubtype _ _
        (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))) U)
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {invMap : S → S} (hinv_maps : MapsTo invMap U U)
    (hinv_cont : let _ : TopologicalSpace (CompactSmoothMap Ω E) :=
        CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)
      ContinuousOn invMap U)
    (hinv_right : ∀ g ∈ U, ∀ x ∈ Ω,
      x + (invMap g).1.extend x + g.1.extend (x + (invMap g).1.extend x) = x)
    (hinv_left : ∀ g ∈ U, ∀ x ∈ Ω,
      x + g.1.extend x + (invMap g).1.extend (x + g.1.extend x) = x) :
    ∀ m : ℕ,
      let hΩu := uniqueDiffOn_convex hΩv hΩi
      let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
      BastianiDiff.ContDiffOnNat m (fun g : S ↦ (invMap g).1) U
  | 0 => by
    intro hΩu _
    rw [BastianiDiff.contDiffOnNat_zero]
    exact continuous_subtype_val.comp_continuousOn hinv_cont
  | m + 1 => by
    intro hΩu _
    let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] E)) :=
      CompactContDiffMap.topology hΩ hΩu
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
    have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) :=
      CompactContDiffMap.continuousSMul hΩ hΩu
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E →L[ℝ] E) hΩ hΩu
    have _ : ContinuousSMul ℝ (CompactSmoothMap Ω (E →L[ℝ] E)) :=
      CompactContDiffMap.continuousSMul hΩ hΩu
    have _ :=
      (isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi).polynormableSpace
    have _ := (isFrechetSpace_compactContDiffMap (m := ⊤) (F := E →L[ℝ] E)
      hΩ hΩv hΩi).polynormableSpace
    rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨continuous_subtype_val.comp_continuousOn hinv_cont, invDerivCLMVal hΩ hΩu S invMap,
      fun g hg ↦ hasDirectionalDerivAt_invVal hΩ hΩv hΩi S hU hU_maps hinv_maps hinv_cont
        hinv_right hinv_left hg, ?_⟩
    have ihVal : BastianiDiff.ContDiffOn (m : ℕ∞) (fun g : S ↦ (invMap g).1) U :=
      BastianiDiff.contDiffOn_nat_iff.mpr (contDiffOnNat_invVal_submodule hΩ hΩv hΩi S hS hU
        hU_maps hinv_maps hinv_cont hinv_right hinv_left m)
    have ihS : BastianiDiff.ContDiffOn (m : ℕ∞) invMap U :=
      (BastianiDiff.contDiffOn_subtypeVal_iff hS hU).mp ihVal
    let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
    have hVal1 : BastianiDiff.ContDiffOn (m : ℕ∞)
        (fun p : S × S ↦ (invMap p.1).1) (U ×ˢ Set.univ) :=
      ihVal.comp_clm (ContinuousLinearMap.fst ℝ S S) fun _ h ↦ h.1
    have hLeft := ((BastianiDiff.ContDiffOn.const idMap).add hVal1).clm_comp
      (compactSmoothDerivCLM hΩ hΩu)
    let Lsnd : S × S →L[ℝ] CompactSmoothMap Ω E :=
      ⟨S.subtype.comp (LinearMap.snd ℝ S S), continuous_subtype_val.comp continuous_snd⟩
    have hPair : BastianiDiff.ContDiffOn (m : ℕ∞)
        (fun p : S × S ↦ (p.2.1, invMap p.1)) (U ×ˢ Set.univ) :=
      (BastianiDiff.ContDiffOn.clm Lsnd).prodMk
        (ihS.comp_clm (ContinuousLinearMap.fst ℝ S S) fun _ h ↦ h.1)
    have hComp := ((contDiffOn_compShiftTotal_submodule hΩ hΩv hΩi S hU hU_maps).of_le
      le_top).comp hPair (hU.prod isOpen_univ) (isOpen_univ.prod hU) fun _ hp ↦
      ⟨trivial, hinv_maps hp.1⟩
    have hEval := (((contDiff_compactSmoothEvalBilin hΩ hΩu).contDiffOn.of_le le_top).comp
      (hLeft.prodMk hComp) (hU.prod isOpen_univ) isOpen_univ (mapsTo_univ _ _)).neg
    exact BastianiDiff.contDiffOn_nat_iff.mp
      (hEval.congr (hU.prod isOpen_univ) fun p _ ↦ invDerivCLMVal_apply hΩ hΩu S invMap p.1 p.2)

/-- **Bastiani $C^\infty$ smoothness of diffeomorphism inversion** in displacement chart
coordinates on an open set `U` of a closed submodule `S ≤ CompactSmoothMap Ω E`. -/
theorem bastiani_contDiffOn_inv_submodule [CompleteSpace E] {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E))
    (hS : @IsClosed (CompactSmoothMap Ω E)
      (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)) (S : Set _))
    {U : Set S}
    (hU : @IsOpen S
      (@instTopologicalSpaceSubtype _ _
        (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))) U)
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {invMap : S → S} (hinv_maps : MapsTo invMap U U)
    (hinv_cont : let _ : TopologicalSpace (CompactSmoothMap Ω E) :=
        CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)
      ContinuousOn invMap U)
    (hinv_right : ∀ g ∈ U, ∀ x ∈ Ω,
      x + (invMap g).1.extend x + g.1.extend (x + (invMap g).1.extend x) = x)
    (hinv_left : ∀ g ∈ U, ∀ x ∈ Ω,
      x + g.1.extend x + (invMap g).1.extend (x + g.1.extend x) = x) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    BastianiDiff.ContDiffOn ⊤ invMap U := by
  intro hΩu _
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  exact (BastianiDiff.contDiffOn_subtypeVal_iff hS hU).mp
    (BastianiDiff.contDiffOn_iff.mpr fun m _ ↦
      contDiffOnNat_invVal_submodule hΩ hΩv hΩi S hS hU hU_maps hinv_maps hinv_cont
        hinv_right hinv_left m)

end SmoothOps

/-! ### 3. Fréchet Lie Group Structure on `Diff_∂(Ω)` -/

section BoundaryFixingGroup

/-- Every manifold covered by a single global `OpenPartialHomeomorph` onto a Fréchet space is a
smooth Fréchet manifold. -/
theorem isSmoothFrechetManifold_of_singletonChart {E M : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [TopologicalSpace M] (c : OpenPartialHomeomorph M E) (hc : c.source = Set.univ) :
    @FrechetLie.IsSmoothFrechetManifold E _ _ _ hE M _ (c.singletonChartedSpace hc) := by
  have _ := hE.isUniformAddGroup
  let _ : ChartedSpace E M := c.singletonChartedSpace hc
  refine ⟨⟨fun {e e'} he he' ↦ ?_⟩⟩
  change e ∈ ({c} : Set _) at he; change e' ∈ ({c} : Set _) at he'
  rw [mem_singleton_iff] at he he'; rw [he, he']
  rw [FrechetLie.mem_bastianiSmoothGroupoid_iff]
  have hsrc : (c.symm ≫ₕ c).source = c.target := by simp [hc]
  have htrg : (c.symm ≫ₕ c).target = c.target := by simp [hc]
  exact ⟨BastianiDiff.ContDiff.id.contDiffOn.congr (hsrc ▸ c.open_target) fun x hx ↦ by
      simp [c.right_inv (hsrc ▸ hx)],
    BastianiDiff.ContDiff.id.contDiffOn.congr (htrg ▸ c.open_target) fun x hx ↦ by
      simp [c.right_inv (htrg ▸ hx)]⟩

/-- Global displacement chart `OpenPartialHomeomorph` on `CompactBoundaryFixingDiff ⊤ Ω`
modeled on the Fréchet space `boundaryVanishingSubmodule ⊤ Ω E`. -/
def boundaryChart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩ hΩv hΩne hΩd
    let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    OpenPartialHomeomorph (CompactBoundaryFixingDiff ⊤ Ω)
      (CompactContDiffMap.boundaryVanishingSubmodule ⊤ Ω E) :=
  let hΩu := uniqueDiffOn_of_denseInterior hΩ hΩv hΩne hΩd
  let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  openPartialHomeomorphOfIsOpenEmbedding (boundaryGlobalChart Ω)
    (isOpenEmbedding_boundaryGlobalChart hΩ hΩv hΩne hΩd).2.2

/-- Smooth Fréchet charted-space structure on `CompactBoundaryFixingDiff ⊤ Ω` induced by
the global displacement chart `boundaryGlobalChart Ω`. -/
@[instance_reducible]
def boundaryChartedSpace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩ hΩv hΩne hΩd
    let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    ChartedSpace (CompactContDiffMap.boundaryVanishingSubmodule ⊤ Ω E)
      (CompactBoundaryFixingDiff ⊤ Ω) :=
  let hΩu := uniqueDiffOn_of_denseInterior hΩ hΩv hΩne hΩd
  let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  (boundaryChart hΩ hΩv hΩne hΩd).singletonChartedSpace rfl

@[simp]
theorem boundaryChart_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (φ : CompactBoundaryFixingDiff ⊤ Ω) :
    boundaryChart hΩ hΩv hΩne hΩd φ = boundaryGlobalChart Ω φ := by rfl

@[simp]
theorem boundaryChart_source {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) :
    (boundaryChart hΩ hΩv hΩne hΩd).source = Set.univ := by rfl

@[simp]
theorem boundaryChart_target {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) :
    (boundaryChart hΩ hΩv hΩne hΩd).target = Set.range (boundaryGlobalChart Ω) := by rfl

theorem boundaryChartedSpace_chartAt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (a : CompactBoundaryFixingDiff ⊤ Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩ hΩv hΩne hΩd
    let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    @chartAt _ _ _ _ (boundaryChartedSpace hΩ hΩv hΩne hΩd) a =
      boundaryChart hΩ hΩv hΩne hΩd := by intro _ _ _; rfl

/-- `CompactBoundaryFixingDiff ⊤ Ω` is a smooth Fréchet manifold modeled on
`boundaryVanishingSubmodule ⊤ Ω E` (`main.tex`, Section 3.1, lines 434–449). -/
theorem isSmoothFrechetManifold_boundaryFixingDiff {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) :
    let hΩi := (denseInterior_iff_interior_nonempty hΩ hΩv).mp ⟨hΩne, hΩd⟩
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
    let _ : UniformSpace (CompactSmoothMap Ω E) := compactContDiffUniformSpace hΩ hΩu
    @FrechetLie.IsSmoothFrechetManifold (CompactContDiffMap.boundaryVanishingSubmodule ⊤ Ω E)
      _ _ _ (isFrechetSpace_boundaryVanishingSubmodule hΩ hΩv hΩi)
      (CompactBoundaryFixingDiff ⊤ Ω) _ (boundaryChartedSpace hΩ hΩv hΩne hΩd) := by
  intro hΩi hΩu _ _
  let _ := isFrechetSpace_boundaryVanishingSubmodule (m := ⊤) (E := E) hΩ hΩv hΩi
  exact isSmoothFrechetManifold_of_singletonChart (boundaryChart hΩ hΩv hΩne hΩd) rfl

/-- Image of `Set.univ` under the product `c.prod c` of a global chart. -/
theorem singletonChart_prod_image {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (c : OpenPartialHomeomorph M E) (hc : c.source = Set.univ) :
    (c.prod c) '' Set.univ = c.target ×ˢ c.target := by
  ext ⟨g₁, g₂⟩; constructor
  · rintro ⟨⟨a, b⟩, _, h⟩; simp only [OpenPartialHomeomorph.prod_apply] at h
    rw [← h]; exact ⟨c.map_source (hc ▸ trivial), c.map_source (hc ▸ trivial)⟩
  · rintro ⟨hg₁, hg₂⟩
    exact ⟨(c.symm g₁, c.symm g₂), trivial, by simp [c.right_inv hg₁, c.right_inv hg₂]⟩

/-- Every element in the range of `boundaryGlobalChart Ω` induces a self-map of `Ω` and of
`interior Ω` via `x ↦ x + g.1.extend x`. -/
theorem boundaryGlobalChart_hU_maps {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩ hΩv hΩne hΩd
    let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    ∀ g ∈ Set.range (boundaryGlobalChart Ω),
      MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
        MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω) := by
  rintro hΩu _ _ g ⟨φ, rfl⟩
  have hφ_ext : EqOn (fun x ↦ x + (boundaryGlobalChart Ω φ).1.extend x)
      φ.1.toCompactContDiffMap.extend Ω := fun x hx ↦ by
    dsimp only
    rw [(boundaryGlobalChart Ω φ).1.extend_apply_of_mem hx,
      φ.1.toCompactContDiffMap.extend_apply_of_mem hx, boundaryGlobalChartCm_apply]; abel
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hφ_ext hx, φ.1.toCompactContDiffMap.extend_apply_of_mem hx]; exact (φ.1 ⟨x, hx⟩).2
  · rw [hφ_ext (interior_subset hx)]
    exact mapsTo_interior_of_compactDiffeomorph le_top hΩu φ.1 hx

/-- `CompactBoundaryFixingDiff ⊤ Ω` is a **Fréchet Lie group** modeled on the closed Fréchet
subspace `boundaryVanishingSubmodule ⊤ Ω E` (`main.tex`, Section 3.1, lines 434–449). -/
theorem isFrechetLieGroup_boundaryFixingDiff {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) :
    let hΩi := (denseInterior_iff_interior_nonempty hΩ hΩv).mp ⟨hΩne, hΩd⟩
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothDiffeomorph Ω) := CompactDiffeomorph.topology hΩ hΩu
    let _ : UniformSpace (CompactSmoothMap Ω E) := compactContDiffUniformSpace hΩ hΩu
    @FrechetLie.IsFrechetLieGroup (CompactContDiffMap.boundaryVanishingSubmodule ⊤ Ω E)
      _ _ _ (isFrechetSpace_boundaryVanishingSubmodule hΩ hΩv hΩi)
      (CompactBoundaryFixingDiff ⊤ Ω) _ _ (boundaryChartedSpace hΩ hΩv hΩne hΩd) := by
  classical
  intro hΩi hΩu _ _
  have _ := isFrechetSpace_boundaryVanishingSubmodule (m := ⊤) (E := E) hΩ hΩv hΩi
  have _ := isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi
  have _ := (isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi).polynormableSpace
  have _ := (isFrechetSpace_compactContDiffMap (m := ⊤) (F := E) hΩ hΩv hΩi).isUniformAddGroup
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ : IsTopologicalGroup (CompactSmoothDiffeomorph Ω) :=
    CompactDiffeomorph.isTopologicalGroup hΩ hΩu
  let S := CompactContDiffMap.boundaryVanishingSubmodule ⊤ Ω E
  have hS : IsClosed (S : Set (CompactSmoothMap Ω E)) :=
    CompactContDiffMap.isClosed_boundaryVanishingSubmodule hΩ hΩu
  let c := boundaryChart hΩ hΩv hΩne hΩd
  let U : Set S := Set.range (boundaryGlobalChart Ω)
  have hU_open : IsOpen U := (isOpenEmbedding_boundaryGlobalChart hΩ hΩv hΩne hΩd).1
  have hκ_emb := (isOpenEmbedding_boundaryGlobalChart hΩ hΩv hΩne hΩd).2.2
  have hU_maps := boundaryGlobalChart_hU_maps hΩ hΩv hΩne hΩd
  have hcr : ∀ y ∈ U, (boundaryGlobalChart Ω (c.symm y)).1 = y.1 := fun y hy ↦
    congrArg Subtype.val (c.right_inv hy)
  let invMap : S → S := fun g ↦ boundaryGlobalChart Ω (c.symm g)⁻¹
  have hinv_maps : MapsTo invMap U U := fun g _ ↦ Set.mem_range_self _
  have hinv_cont : ContinuousOn invMap U :=
    hκ_emb.continuous.comp_continuousOn (continuous_inv.comp_continuousOn c.continuousOn_invFun)
  have hinv_right : ∀ g ∈ U, ∀ x ∈ Ω,
      x + (invMap g).1.extend x + g.1.extend (x + (invMap g).1.extend x) = x := by
    rintro g hg x hxΩ
    have hx_inv : x + (invMap g).1.extend x = ((c.symm g)⁻¹.1 ⟨x, hxΩ⟩ : E) := by
      rw [(invMap g).1.extend_apply_of_mem hxΩ, boundaryGlobalChartCm_apply]; abel
    rw [hx_inv, g.1.extend_apply_of_mem ((c.symm g)⁻¹.1 ⟨x, hxΩ⟩).2, ← hcr g hg,
      boundaryGlobalChartCm_apply]; simp
  have hinv_left : ∀ g ∈ U, ∀ x ∈ Ω,
      x + g.1.extend x + (invMap g).1.extend (x + g.1.extend x) = x := by
    rintro g hg x hxΩ
    have hx_g : x + g.1.extend x = ((c.symm g).1 ⟨x, hxΩ⟩ : E) := by
      rw [g.1.extend_apply_of_mem hxΩ, ← hcr g hg, boundaryGlobalChartCm_apply]; abel
    rw [hx_g, (invMap g).1.extend_apply_of_mem ((c.symm g).1 ⟨x, hxΩ⟩).2,
      boundaryGlobalChartCm_apply]; simp [CompactDiffeomorph.inv_apply]
  have hinv_cd : BastianiDiff.ContDiffOn ⊤ invMap U :=
    bastiani_contDiffOn_inv_submodule hΩ hΩv hΩi S hS hU_open hU_maps hinv_maps hinv_cont
      hinv_right hinv_left
  let cs := boundaryChartedSpace hΩ hΩv hΩne hΩd
  let csProd := FrechetLie.prodChartedSpaceDirect (E := S) (F := S)
    (CompactBoundaryFixingDiff ⊤ Ω) (CompactBoundaryFixingDiff ⊤ Ω)
  have hdiv_cd : BastianiDiff.ContDiffOn ⊤
      (fun p : S × S ↦ boundaryGlobalChart Ω (c.symm p.1 * (c.symm p.2)⁻¹)) (U ×ˢ U) := by
    have hmul_val : ∀ p ∈ U ×ˢ U,
        (boundaryGlobalChart Ω (c.symm p.1 * (c.symm p.2)⁻¹)).1 =
          compShiftTotal E Ω (p.1.1, (invMap p.2).1) + (invMap p.2).1 := by
      intro ⟨g₁, g₂⟩ ⟨hg₁, hg₂⟩
      have hm2 := (hU_maps (invMap g₂) (hinv_maps hg₂)).1
      ext x; rw [boundaryGlobalChartCm_mul_extend_apply, hcr g₁ hg₁]; simp only [add_apply]
      rw [compShiftTotal_eq_compShift g₁.1 (invMap g₂).1 hm2, compShift_apply]
      change (invMap g₂).1 x + g₁.1.extend (x.1 + (invMap g₂).1 x) =
        g₁.1 ⟨x.1 + (invMap g₂).1 x, _⟩ + (invMap g₂).1 x
      rw [← g₁.1.extend_coe]; abel
    have hp1 : BastianiDiff.ContDiffOn ⊤ (fun p : S × S ↦ p.1.1) (U ×ˢ U) :=
      BastianiDiff.ContDiffOn.clm
        ⟨S.subtype.comp (LinearMap.fst ℝ S S), continuous_subtype_val.comp continuous_fst⟩
    have hp2 : BastianiDiff.ContDiffOn ⊤ (fun p : S × S ↦ invMap p.2) (U ×ˢ U) :=
      hinv_cd.comp_clm (ContinuousLinearMap.snd ℝ S S) fun _ h ↦ h.2
    have hcomp : BastianiDiff.ContDiffOn ⊤
        (fun p : S × S ↦ compShiftTotal E Ω (p.1.1, (invMap p.2).1)) (U ×ˢ U) :=
      (contDiffOn_compShiftTotal_submodule hΩ hΩv hΩi S hU_open hU_maps).comp
        (hp1.prodMk hp2) (hU_open.prod hU_open) (isOpen_univ.prod hU_open)
        fun p hp ↦ ⟨trivial, hinv_maps hp.2⟩
    exact (BastianiDiff.contDiffOn_subtypeVal_iff hS (hU_open.prod hU_open)).mp
      ((hcomp.add hp2.subtypeVal).congr (hU_open.prod hU_open) hmul_val)
  have hchart : ∀ a : CompactBoundaryFixingDiff ⊤ Ω,
      @chartAt S _ (CompactBoundaryFixingDiff ⊤ Ω) _
        (boundaryChartedSpace hΩ hΩv hΩne hΩd) a = c := fun _ ↦ rfl
  have hcsrc : c.source = Set.univ := rfl
  refine { toIsSmoothFrechetManifold :=
             isSmoothFrechetManifold_boundaryFixingDiff hΩ hΩv hΩne hΩd
           isSmooth_div := FrechetLie.isSmooth_iff.mpr fun p ↦ ?_ }
  refine ⟨(continuous_fst.mul continuous_snd.inv).continuousAt, Set.univ, isOpen_univ,
    trivial, ?_, ?_⟩
  · rw [FrechetLie.prodChartedSpaceDirect_chartAt]
    simp only [OpenPartialHomeomorph.prod_source, hchart, hcsrc, Set.univ_prod_univ,
      Set.preimage_univ, Set.inter_self]
    exact subset_rfl
  rw [show (@chartAt (S × S) _ _ _ csProd p '' Set.univ) = U ×ˢ U by
    rw [FrechetLie.prodChartedSpaceDirect_chartAt]; exact singletonChart_prod_image c rfl]
  refine hdiv_cd.congr (hU_open.prod hU_open) fun q _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, FrechetLie.prodChartedSpaceDirect_chartAt,
    OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply, hchart, hchart, hchart]
  rfl

end BoundaryFixingGroup

end Papers.arxiv_2207_11141
