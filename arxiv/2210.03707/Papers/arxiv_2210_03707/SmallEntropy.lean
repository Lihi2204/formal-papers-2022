module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Man Shun Ma, Yuan Shyong Ooi, Juncheol
   Pyo, "Rigidity results for mean curvature flow graphical translators moving in non-graphical
   direction", arXiv:2210.03707v1, https://arxiv.org/abs/2210.03707v1, DOI:
   https://doi.org/10.1090/proc/16546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TranslatingSoliton.ParabolicEstimates

import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
import Papers.arxiv_2210_03707.Preliminaries

/-!
# Section 4: Graphical Translators with Small Entropy (`arXiv:2210.03707v1`)

Complete formalization of Section 4 of Ma–Ooi–Pyo
(`arXiv:2210.03707v1`), all inside `namespace Papers.arxiv_2210_03707`:

1. **Connected-component and parabolically rescaled slice geometry**:
   - `isClosed_image_connectedComponentIn`: restricting an extrinsically closed continuous graph
     `X_u(Ω)` to any connected component `Ω₀` of an open domain `Ω` preserves closedness in
     `ℝ^{n+1}`.
   - `horizontalProj_eq_zero_of_normalGraphConvergingToCylinder2D`: 1D intermediate-value theorem
     proof that if graphical slices `S_i` converge as normal graphs to `shrinkerCylinder2D v`
     (`‖v‖ = 1`), then the cylinder axis `v` must be vertical (`horizontalProj v = 0`,
     `main.tex:271-272`).
   - `not_normalGraphConvergingToVerticalCylinder_of_rescaledTranslator`: 1D intermediate-value
     segment-hit plus shrinking-sphere avoidance ruling out vertical cylinder blowdowns for
     non-vertical graphical translators (`main.tex:273-275`).
2. **Main small-entropy rigidity theorem**:
   - `theorem_1_2_small_entropy_rigidity` (`main.tex:106-108, 259-263`): every complete
     (`IsComplete`) graphical translating surface over an open subset `Ω ⊆ ℝ²` moving in a
     non-vertical unit direction `T` with Colding–Minicozzi entropy `λ(Σ) < 2` is an entire affine
     plane (`Ω = Set.univ ∧ IsAffineGraphFun u`), parallel to `T`
     (`theorem_1_2_small_entropy_rigidity_closed` and
     `theorem_1_2_small_entropy_rigidity_proper` record the equivalent closed-graph and
     proper-immersion formulations).
3. **Joint non-vacuity witness**:
   - `section_4_small_entropy_joint_witness`: unconditional non-horizontal tilted plane witness
     satisfying all hypotheses of Theorem 1.2 simultaneously (`λ(Σ) = 1 < 2`).

## Source correspondence
- `main.tex` (`arXiv:2210.03707v1`):
  - Theorem 1.2 / 4.1 (`main.tex:106-108, 259-276`): `theorem_1_2_small_entropy_rigidity`,
    `theorem_1_2_small_entropy_rigidity_closed`, `theorem_1_2_small_entropy_rigidity_proper`.

## Formalization Notes
- Completeness in Theorem 1.2 / 4.1 (`main.tex:106-108, 259-263`) is formalized as extrinsic
  completeness `IsComplete (graphImmersion u '' Ω)` (equivalently `IsClosed` or `IsProperMap`,
  i.e., proper embeddedness), matching the paper's proper-embeddedness convention (`main.tex:146`)
  and blow-down argument; see `README.md#formalization-notes`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
  TranslatingSoliton
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2210_03707

/-! ### Part 1: Connected-component closedness and rescaled translator graph PDE -/

section RescaledSliceGeometry

/-- Restricting an extrinsically closed continuous graph `X_u(Ω)` over a subset `Ω ⊆ ℝⁿ` to any
connected component `connectedComponentIn Ω x₀` preserves closedness in `ℝ^{n+1}`. -/
theorem isClosed_image_connectedComponentIn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hclosed : IsClosed (graphImmersion u '' Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    IsClosed (graphImmersion u '' connectedComponentIn Ω x₀) := by
  let Ω₀ := connectedComponentIn Ω x₀
  have hsub : Ω₀ ⊆ Ω := connectedComponentIn_subset Ω x₀
  refine isSeqClosed_iff_isClosed.mp fun seq p hmem hp ↦ ?_
  have hmem_Ω : ∀ k, seq k ∈ graphImmersion u '' Ω :=
    fun k ↦ Set.image_mono hsub (hmem k)
  obtain ⟨y, hyΩ, hyp⟩ := hclosed.isSeqClosed hmem_Ω hp
  choose x hxΩ₀ hxeq using hmem
  have hx_eq : x = fun k ↦ horizontalProj (seq k) := by
    ext k i; rw [← hxeq k, horizontalProj_graphImmersion]
  have hy_eq : y = horizontalProj p := by
    rw [← hyp, horizontalProj_graphImmersion]
  have hx_lim : Tendsto x atTop (𝓝 y) := by
    rw [hx_eq, hy_eq]
    exact (horizontalProj.continuous.tendsto p).comp hp
  let z : ℕ → Ω := fun k ↦ ⟨x k, hsub (hxΩ₀ k)⟩
  let w : Ω := ⟨y, hyΩ⟩
  have hz_lim : Tendsto z atTop (𝓝 w) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hx_lim
  have hcl_sub : IsClosed (connectedComponent (⟨x₀, hx₀⟩ : Ω)) := isClosed_connectedComponent
  have hz_mem : ∀ k, z k ∈ connectedComponent (⟨x₀, hx₀⟩ : Ω) := fun k ↦ by
    have hxk : x k ∈ (Subtype.val : Ω → _) '' connectedComponent (⟨x₀, hx₀⟩ : Ω) := by
      rw [← connectedComponentIn_eq_image hx₀]
      exact hxΩ₀ k
    exact Subtype.val_injective.mem_set_image.mp hxk
  have hw_mem : w ∈ connectedComponent (⟨x₀, hx₀⟩ : Ω) :=
    hcl_sub.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem)
  have hy_Ω₀ : y ∈ Ω₀ := by
    dsimp [Ω₀]
    rw [connectedComponentIn_eq_image hx₀]
    exact ⟨w, hw_mem, rfl⟩
  exact ⟨y, hy_Ω₀, hyp⟩

private noncomputable def rescaledGraphDomain {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (T : EuclideanSpace ℝ (Fin (n + 1)))
    (δ τ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun x ↦ δ⁻¹ • x - (δ⁻¹ ^ 2 * τ) • horizontalProj T) ⁻¹' Ω₀

private noncomputable def rescaledGraphFun {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (T : EuclideanSpace ℝ (Fin (n + 1)))
    (δ τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  δ * (u (δ⁻¹ • y - (δ⁻¹ ^ 2 * τ) • horizontalProj T) + (δ⁻¹ ^ 2 * τ) * T (Fin.last n))

private lemma image_graphImmersion_rescaledGraphFun {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin (n + 1))) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    graphImmersion (rescaledGraphFun u T δ τ) '' rescaledGraphDomain Ω₀ T δ τ =
      parabolicRescaledTranslatorSlice (graphImmersion u '' Ω₀) T δ τ := by
  have hδ_ne : δ ≠ 0 := hδ.ne'
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    let x := δ⁻¹ • y - (δ⁻¹ ^ 2 * τ) • horizontalProj T
    have hx : x ∈ Ω₀ := hy
    rw [mem_parabolicRescaledTranslatorSlice_iff]
    refine ⟨graphImmersion u x, ⟨x, hx, rfl⟩, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, graphImmersion_last,
        graphImmersion_last, smul_eq_mul, smul_eq_mul]
      rfl
    · simp only [PiLp.smul_apply, PiLp.add_apply, graphImmersion_castSucc,
        horizontalProj_apply_coord, smul_eq_mul, x, PiLp.sub_apply]
      field_simp [hδ_ne]; ring
  · intro hq
    rw [mem_parabolicRescaledTranslatorSlice_iff] at hq
    rcases hq with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let y := δ • (x + (δ⁻¹ ^ 2 * τ) • horizontalProj T)
    have hy_inv : δ⁻¹ • y - (δ⁻¹ ^ 2 * τ) • horizontalProj T = x := by
      ext i
      simp only [y, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hδ_ne]; ring
    have hy : y ∈ rescaledGraphDomain Ω₀ T δ τ := by
      change δ⁻¹ • y - (δ⁻¹ ^ 2 * τ) • horizontalProj T ∈ Ω₀
      rwa [hy_inv]
    refine ⟨y, hy, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [graphImmersion_last, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        graphImmersion_last, smul_eq_mul, smul_eq_mul]
      dsimp only [rescaledGraphFun]
      rw [hy_inv]
    · simp [y, graphImmersion_castSucc]

private lemma injOn_horizontalProj_parabolicRescaledTranslatorSlice {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin (n + 1))) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hq₁ : q₁ ∈ parabolicRescaledTranslatorSlice (graphImmersion u '' Ω₀) T δ τ)
    (hq₂ : q₂ ∈ parabolicRescaledTranslatorSlice (graphImmersion u '' Ω₀) T δ τ)
    (heq : horizontalProj q₁ = horizontalProj q₂) :
    q₁ = q₂ := by
  rw [← image_graphImmersion_rescaledGraphFun Ω₀ u T hδ τ] at hq₁ hq₂
  rcases hq₁ with ⟨y₁, -, rfl⟩
  rcases hq₂ with ⟨y₂, -, rfl⟩
  rw [horizontalProj_graphImmersion, horizontalProj_graphImmersion] at heq
  rw [heq]

private lemma rescaledGraphFun_pde_and_closed {n : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀_open : IsOpen Ω₀)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ (∞ : ℕ∞ω) u Ω₀)
    (hpde : ∀ x ∈ Ω₀, graphMeanCurvature u x = ⟪graphUpwardNormal u x, T⟫_ℝ)
    (hclosed₀ : IsClosed (graphImmersion u '' Ω₀))
    {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsOpen (rescaledGraphDomain Ω₀ T δ τ) ∧
      ContDiffOn ℝ 2 (rescaledGraphFun u T δ τ) (rescaledGraphDomain Ω₀ T δ τ) ∧
      IsClosed (graphImmersion (rescaledGraphFun u T δ τ) '' rescaledGraphDomain Ω₀ T δ τ) ∧
      ∀ y ∈ rescaledGraphDomain Ω₀ T δ τ,
        graphMeanCurvature (rescaledGraphFun u T δ τ) y =
          ⟪graphUpwardNormal (rescaledGraphFun u T δ τ) y, δ⁻¹ • T⟫_ℝ := by
  have hδ_ne : δ ≠ 0 := hδ.ne'
  let aff : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ δ⁻¹ • y - (δ⁻¹ ^ 2 * τ) • horizontalProj T
  have haff_cd : ContDiff ℝ (∞ : ℕ∞ω) aff :=
    (contDiff_id.const_smul δ⁻¹).sub contDiff_const
  have hopen : IsOpen (rescaledGraphDomain Ω₀ T δ τ) :=
    hΩ₀_open.preimage haff_cd.continuous
  have hcd2 : ContDiffOn ℝ 2 (rescaledGraphFun u T δ τ) (rescaledGraphDomain Ω₀ T δ τ) := by
    have hu2 : ContDiffOn ℝ 2 u Ω₀ := hu_cd.of_le (by simp)
    have hcomp : ContDiffOn ℝ 2 (u ∘ aff) (rescaledGraphDomain Ω₀ T δ τ) :=
      hu2.comp (haff_cd.of_le (by simp)).contDiffOn fun _ hy ↦ hy
    have heq : rescaledGraphFun u T δ τ =
        fun y ↦ δ * ((u ∘ aff) y + (δ⁻¹ ^ 2 * τ) * T (Fin.last n)) := rfl
    rw [heq]
    exact contDiffOn_const.mul (hcomp.add contDiffOn_const)
  have hclosed :
      IsClosed (graphImmersion (rescaledGraphFun u T δ τ) '' rescaledGraphDomain Ω₀ T δ τ) := by
    rw [image_graphImmersion_rescaledGraphFun Ω₀ u T hδ τ]
    have hpre : parabolicRescaledTranslatorSlice (graphImmersion u '' Ω₀) T δ τ =
        (fun q ↦ δ⁻¹ • q - (δ⁻¹ ^ 2 * τ) • T) ⁻¹' (graphImmersion u '' Ω₀) := by
      ext q
      rw [mem_parabolicRescaledTranslatorSlice_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have heq_p : δ⁻¹ • (δ • (p + (δ⁻¹ ^ 2 * τ) • T)) - (δ⁻¹ ^ 2 * τ) • T = p := by
          rw [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul, add_sub_cancel_right]
        change δ⁻¹ • (δ • (p + (δ⁻¹ ^ 2 * τ) • T)) - (δ⁻¹ ^ 2 * τ) • T ∈
          graphImmersion u '' Ω₀
        rwa [heq_p]
      · intro hq
        refine ⟨δ⁻¹ • q - (δ⁻¹ ^ 2 * τ) • T, hq, ?_⟩
        rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ hδ_ne, one_smul]
    rw [hpre]
    exact hclosed₀.preimage ((continuous_id.const_smul δ⁻¹).sub continuous_const)
  refine ⟨hopen, hcd2, hclosed, fun y hy ↦ ?_⟩
  let x := aff y
  have hx : x ∈ Ω₀ := hy
  have hf1_eq : ∀ z ∈ rescaledGraphDomain Ω₀ T δ τ,
      fderiv ℝ (rescaledGraphFun u T δ τ) z = fderiv ℝ u (aff z) := by
    intro z hz
    have hu_d : DifferentiableAt ℝ u (aff z) :=
      ((hu_cd.contDiffAt (hΩ₀_open.mem_nhds hz)).differentiableAt (by simp))
    have haff_fd : HasFDerivAt aff (δ⁻¹ • ContinuousLinearMap.id ℝ _) z :=
      ((hasFDerivAt_id z).const_smul δ⁻¹).sub_const ((δ⁻¹ ^ 2 * τ) • horizontalProj T)
    have hcomp := (((hu_d.hasFDerivAt.comp z haff_fd).add_const
      ((δ⁻¹ ^ 2 * τ) * T (Fin.last n))).const_mul δ).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦
        (rfl : rescaledGraphFun u T δ τ w = δ * ((u ∘ aff) w + (δ⁻¹ ^ 2 * τ) * T (Fin.last n))))
    rw [hcomp.fderiv]
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp [hδ_ne]
  have hgrad_eq : ∇ (rescaledGraphFun u T δ τ) y = ∇ u x := by
    ext i
    rw [gradient_euclidean_apply, gradient_euclidean_apply, hf1_eq y hy]
  have harea_eq : graphAreaElement (rescaledGraphFun u T δ τ) y = graphAreaElement u x := by
    simp [graphAreaElement_apply, hgrad_eq]
  have hnorm_eq : graphUpwardNormal (rescaledGraphFun u T δ τ) y = graphUpwardNormal u x := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [graphUpwardNormal_last, graphUpwardNormal_last, harea_eq]
    · rw [graphUpwardNormal_castSucc, graphUpwardNormal_castSucc, harea_eq, hgrad_eq]
  have hf2_eq : fderiv ℝ (fderiv ℝ (rescaledGraphFun u T δ τ)) y =
      δ⁻¹ • fderiv ℝ (fderiv ℝ u) x := by
    have hev : fderiv ℝ (rescaledGraphFun u T δ τ) =ᶠ[𝓝 y] (fderiv ℝ u) ∘ aff :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) hf1_eq
    have hu_fd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (((hu_cd.contDiffAt (hΩ₀_open.mem_nhds hx)).of_le (by simp) :
        ContDiffAt ℝ 2 u x).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have haff_fd : HasFDerivAt aff (δ⁻¹ • ContinuousLinearMap.id ℝ _) y :=
      ((hasFDerivAt_id y).const_smul δ⁻¹).sub_const ((δ⁻¹ ^ 2 * τ) • horizontalProj T)
    have hcomp := hu_fd2.hasFDerivAt.comp y haff_fd
    rw [hev.fderiv_eq, hcomp.fderiv]
    ext v w
    simp [smul_eq_mul]
  have hu2_at : ContDiffAt ℝ 2 u x :=
    (hu_cd.contDiffAt (hΩ₀_open.mem_nhds hx)).of_le (by simp)
  have hy2_at : ContDiffAt ℝ 2 (rescaledGraphFun u T δ τ) y :=
    hcd2.contDiffAt (hopen.mem_nhds hy)
  rw [graphMeanCurvature_eq_sum hy2_at, harea_eq, hgrad_eq, hf2_eq]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j *
        ((δ⁻¹ • fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))) =
      δ⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [smul_eq_mul]; ring
  rw [hsum, ← mul_assoc, mul_comm (graphAreaElement u x)⁻¹ δ⁻¹, mul_assoc,
    ← graphMeanCurvature_eq_sum hu2_at, hpde x hx, hnorm_eq, real_inner_smul_right]

end RescaledSliceGeometry

/-! ### Part 2: Cylinder axis alignment and shrinking-sphere avoidance -/

section CylinderContradiction

private lemma sqrt_two_lt_seven_fourths : Real.sqrt 2 < 7 / 4 := by
  have h1 : (2 : ℝ) < (7 / 4 : ℝ) ^ 2 := by norm_num
  have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
  rwa [Real.sqrt_sq (by norm_num)] at h2

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- **Cylinder axis alignment (`main.tex:271-272`)**: if each slice `S i ⊆ ℝ³` is graphical in the
`e₃` direction (`horizontalProj` is injective on `S i`) and `S` converges as normal graphs on
compact balls to `shrinkerCylinder2D v` (`‖v‖ = 1`), then `v` is parallel to `e₃`
(`horizontalProj v = 0`). -/
theorem horizontalProj_eq_zero_of_normalGraphConvergingToCylinder2D
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : IsNormalGraphConvergingToCylinder2D v S)
    (hgraph : ∀ i, ∀ q₁ ∈ S i, ∀ q₂ ∈ S i, horizontalProj q₁ = horizontalProj q₂ → q₁ = q₂) :
    horizontalProj v = 0 := by
  by_contra hne
  let ρ : ℝ := ‖horizontalProj v‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hne
  let aHat : EuclideanSpace ℝ (Fin 2) := ρ⁻¹ • horizontalProj v
  have haHat_norm : ‖aHat‖ = 1 := norm_smul_inv_norm hne
  have hv_split : v = graphSplitCLE 2 (ρ • aHat, v (Fin.last 2)) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [graphSplitCLE_last]
    · simp only [graphSplitCLE_castSucc, aHat, PiLp.smul_apply, horizontalProj_apply_coord,
        smul_eq_mul]
      field_simp [hρ_pos.ne']
  have hρ_sq : ρ ^ 2 + (v (Fin.last 2)) ^ 2 = 1 := by
    have h := norm_sq_eq_norm_sq_horizontalProj_add_sq_last v
    rwa [hv, one_pow, eq_comm] at h
  have hv2_abs : |v (Fin.last 2)| ≤ 1 := by
    have hsq : (v (Fin.last 2)) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ρ]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  let W : EuclideanSpace ℝ (Fin 3) :=
    graphSplitCLE 2 (-(v (Fin.last 2)) • aHat, ρ)
  have hW_norm_sq : ‖W‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin 2, (W i.castSucc) ^ 2) = (v (Fin.last 2)) ^ 2 * ‖aHat‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hWi : W i.castSucc = -(v (Fin.last 2)) * aHat i := by simp [W]
      rw [hWi]
      ring
    have hlast : W (Fin.last 2) = ρ := graphSplitCLE_last _ _
    rw [hsum, hlast, haHat_norm, one_pow, mul_one]
    linarith [hρ_sq]
  have hW_norm : ‖W‖ = 1 := by nlinarith [norm_nonneg W]
  have hWv_orth : ⟪W, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsum : (∑ i : Fin 2, v i.castSucc * W i.castSucc) =
        -(v (Fin.last 2) * ρ * ∑ i : Fin 2, (aHat i) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvi : v i.castSucc = ρ * aHat i := by
        conv_lhs => rw [hv_split]
        simp
      have hWi : W i.castSucc = -(v (Fin.last 2)) * aHat i := by simp [W]
      rw [hvi, hWi]
      ring
    have ha_sq : (∑ i : Fin 2, (aHat i) ^ 2) = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, haHat_norm, one_pow]
    have hlast : W (Fin.last 2) = ρ := graphSplitCLE_last _ _
    rw [hsum, ha_sq, mul_one, hlast]
    ring
  let pPos : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ s • v + Real.sqrt 2 • W
  let pNeg : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ s • v - Real.sqrt 2 • W
  have hpPos_rad (s : ℝ) : pPos s - ⟪pPos s, v⟫_ℝ • v = Real.sqrt 2 • W := by
    have hin : ⟪pPos s, v⟫_ℝ = s := by
      dsimp [pPos]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, hWv_orth]
      ring
    rw [hin]
    dsimp [pPos]
    abel
  have hpNeg_rad (s : ℝ) : pNeg s - ⟪pNeg s, v⟫_ℝ • v = -(Real.sqrt 2 • W) := by
    have hin : ⟪pNeg s, v⟫_ℝ = s := by
      dsimp [pNeg]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, hWv_orth]
      ring
    rw [hin]
    dsimp [pNeg]
    abel
  have hpPos_cyl (s : ℝ) : pPos s ∈ shrinkerCylinder2D v := by
    rw [mem_shrinkerCylinder2D_iff, hpPos_rad, norm_smul, Real.norm_eq_abs, hW_norm, mul_one,
      sq_abs, Real.sq_sqrt zero_le_two]
  have hpNeg_cyl (s : ℝ) : pNeg s ∈ shrinkerCylinder2D v := by
    rw [mem_shrinkerCylinder2D_iff, hpNeg_rad, norm_neg, norm_smul, Real.norm_eq_abs, hW_norm,
      mul_one, sq_abs, Real.sq_sqrt zero_le_two]
  have hpPos_norm_normal (s : ℝ) : shrinkerCylinder2DNormal v (pPos s) = W := by
    rw [shrinkerCylinder2DNormal_apply, hpPos_rad, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_smul]
  have hpNeg_norm_normal (s : ℝ) : shrinkerCylinder2DNormal v (pNeg s) = -W := by
    rw [shrinkerCylinder2DNormal_apply, hpNeg_rad, smul_neg, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_smul]
  let sMax : ℝ := 3 / ρ
  have hsMax_pos : 0 < sMax := div_pos (by norm_num) hρ_pos
  let R : ℝ := sMax + 2
  have hR_pos : 0 < R := by linarith
  have hpPos_ball {s : ℝ} (hs : s ∈ Set.Icc (-sMax) sMax) :
      pPos s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs : |s| ≤ sMax := abs_le.mpr hs
    calc ‖pPos s‖ ≤ ‖s • v‖ + ‖Real.sqrt 2 • W‖ := norm_add_le _ _
      _ = |s| + Real.sqrt 2 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            hv, hW_norm, mul_one, mul_one]
      _ ≤ sMax + 2 := by linarith [sqrt_two_lt_seven_fourths]
  have hpNeg_ball {s : ℝ} (hs : s ∈ Set.Icc (-sMax) sMax) :
      pNeg s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs : |s| ≤ sMax := abs_le.mpr hs
    calc ‖pNeg s‖ ≤ ‖s • v‖ + ‖Real.sqrt 2 • W‖ := norm_sub_le _ _
      _ = |s| + Real.sqrt 2 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            hv, hW_norm, mul_one, mul_one]
      _ ≤ sMax + 2 := by linarith [sqrt_two_lt_seven_fourths]
  rw [isNormalGraphConvergingToCylinder2D_iff] at hconv
  obtain ⟨N, hN⟩ := hconv R hR_pos (1 / 4) (by norm_num)
  obtain ⟨⟨φ, hφ_cont, hφ_bdd, hφ_mem⟩, -⟩ := hN N le_rfl
  let gPos : ℝ → ℝ := fun s ↦ s * ρ - (Real.sqrt 2 + φ (pPos s)) * v (Fin.last 2)
  let gNeg : ℝ → ℝ := fun s ↦ s * ρ + (Real.sqrt 2 + φ (pNeg s)) * v (Fin.last 2)
  have hpPos_cont : Continuous pPos :=
    (continuous_id.smul continuous_const).add continuous_const
  have hpNeg_cont : Continuous pNeg :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hgPos_cont : ContinuousOn gPos (Set.Icc (-sMax) sMax) :=
    (continuousOn_id.mul continuousOn_const).sub
      ((continuousOn_const.add
        (hφ_cont.comp hpPos_cont.continuousOn fun s hs ↦ ⟨hpPos_cyl s, hpPos_ball hs⟩)).mul
        continuousOn_const)
  have hgNeg_cont : ContinuousOn gNeg (Set.Icc (-sMax) sMax) :=
    (continuousOn_id.mul continuousOn_const).add
      ((continuousOn_const.add
        (hφ_cont.comp hpNeg_cont.continuousOn fun s hs ↦ ⟨hpNeg_cyl s, hpNeg_ball hs⟩)).mul
        continuousOn_const)
  have hs_ends_l : -sMax ∈ Set.Icc (-sMax) sMax := ⟨le_rfl, by linarith⟩
  have hs_ends_r : sMax ∈ Set.Icc (-sMax) sMax := ⟨by linarith, le_rfl⟩
  have hmul_cancel : sMax * ρ = 3 := div_mul_cancel₀ 3 hρ_pos.ne'
  have hterm_pos_bdd {s : ℝ} (hs : s ∈ Set.Icc (-sMax) sMax) :
      |(Real.sqrt 2 + φ (pPos s)) * v (Fin.last 2)| ≤ 2 := by
    have hφs := hφ_bdd (pPos s) ⟨hpPos_cyl s, hpPos_ball hs⟩
    have h1 : |Real.sqrt 2 + φ (pPos s)| ≤ 2 := by
      rw [abs_le]
      rcases abs_lt.mp hφs with ⟨hfl, hfr⟩
      exact ⟨by linarith [one_lt_sqrt_two], by linarith [sqrt_two_lt_seven_fourths]⟩
    calc |(Real.sqrt 2 + φ (pPos s)) * v (Fin.last 2)|
        = |Real.sqrt 2 + φ (pPos s)| * |v (Fin.last 2)| := abs_mul _ _
      _ ≤ 2 * 1 := mul_le_mul h1 hv2_abs (abs_nonneg _) zero_le_two
      _ = 2 := mul_one 2
  have hterm_neg_bdd {s : ℝ} (hs : s ∈ Set.Icc (-sMax) sMax) :
      |(Real.sqrt 2 + φ (pNeg s)) * v (Fin.last 2)| ≤ 2 := by
    have hφs := hφ_bdd (pNeg s) ⟨hpNeg_cyl s, hpNeg_ball hs⟩
    have h1 : |Real.sqrt 2 + φ (pNeg s)| ≤ 2 := by
      rw [abs_le]
      rcases abs_lt.mp hφs with ⟨hfl, hfr⟩
      exact ⟨by linarith [one_lt_sqrt_two], by linarith [sqrt_two_lt_seven_fourths]⟩
    calc |(Real.sqrt 2 + φ (pNeg s)) * v (Fin.last 2)|
        = |Real.sqrt 2 + φ (pNeg s)| * |v (Fin.last 2)| := abs_mul _ _
      _ ≤ 2 * 1 := mul_le_mul h1 hv2_abs (abs_nonneg _) zero_le_two
      _ = 2 := mul_one 2
  have hgPos_zero : ∃ s₁ ∈ Set.Icc (-sMax) sMax, gPos s₁ = 0 := by
    refine intermediate_value_Icc (by linarith) hgPos_cont ⟨?_, ?_⟩
    · dsimp only [gPos]
      have hb := (abs_le.mp (hterm_pos_bdd hs_ends_l)).1
      linarith [hmul_cancel]
    · dsimp only [gPos]
      have hb := (abs_le.mp (hterm_pos_bdd hs_ends_r)).2
      linarith [hmul_cancel]
  have hgNeg_zero : ∃ s₂ ∈ Set.Icc (-sMax) sMax, gNeg s₂ = 0 := by
    refine intermediate_value_Icc (by linarith) hgNeg_cont ⟨?_, ?_⟩
    · dsimp only [gNeg]
      have hb := (abs_le.mp (hterm_neg_bdd hs_ends_l)).2
      linarith [hmul_cancel]
    · dsimp only [gNeg]
      have hb := (abs_le.mp (hterm_neg_bdd hs_ends_r)).1
      linarith [hmul_cancel]
  obtain ⟨s₁, hs₁, hg₁⟩ := hgPos_zero
  obtain ⟨s₂, hs₂, hg₂⟩ := hgNeg_zero
  let q₁ := pPos s₁ + φ (pPos s₁) • shrinkerCylinder2DNormal v (pPos s₁)
  let q₂ := pNeg s₂ + φ (pNeg s₂) • shrinkerCylinder2DNormal v (pNeg s₂)
  have hq₁_mem : q₁ ∈ S N := hφ_mem (pPos s₁) ⟨hpPos_cyl s₁, hpPos_ball hs₁⟩
  have hq₂_mem : q₂ ∈ S N := hφ_mem (pNeg s₂) ⟨hpNeg_cyl s₂, hpNeg_ball hs₂⟩
  have hhp_v : horizontalProj v = ρ • aHat := by
    conv_lhs => rw [hv_split]
    ext j; simp
  have hhp_W : horizontalProj W = -(v (Fin.last 2)) • aHat := by
    ext j; simp [W]
  have hq₁_hp : horizontalProj q₁ = 0 := by
    have heq : horizontalProj q₁ = gPos s₁ • aHat := by
      dsimp [q₁, pPos, gPos]
      rw [hpPos_norm_normal, map_add, map_add, map_smul, map_smul, map_smul, hhp_v, hhp_W]
      ext j; simp; ring
    rw [heq, hg₁, zero_smul]
  have hq₂_hp : horizontalProj q₂ = 0 := by
    have heq : horizontalProj q₂ = gNeg s₂ • aHat := by
      dsimp [q₂, pNeg, gNeg]
      rw [hpNeg_norm_normal, map_add, map_sub, map_smul, map_smul, smul_neg, map_neg, map_smul,
        hhp_v, hhp_W]
      ext j; simp; ring
    rw [heq, hg₂, zero_smul]
  have hq_eq : q₁ = q₂ := hgraph N q₁ hq₁_mem q₂ hq₂_mem (hq₁_hp.trans hq₂_hp.symm)
  have hW_orth_v : ⟪v, W⟫_ℝ = 0 := by rw [real_inner_comm]; exact hWv_orth
  have hin₁ : ⟪q₁, W⟫_ℝ = Real.sqrt 2 + φ (pPos s₁) := by
    dsimp [q₁, pPos]
    rw [hpPos_norm_normal, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hW_orth_v, real_inner_self_eq_norm_sq, hW_norm]
    ring
  have hin₂ : ⟪q₂, W⟫_ℝ = -(Real.sqrt 2 + φ (pNeg s₂)) := by
    dsimp [q₂, pNeg]
    rw [hpNeg_norm_normal, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, smul_neg, inner_neg_left, real_inner_smul_left, hW_orth_v,
      real_inner_self_eq_norm_sq, hW_norm]
    ring
  have hφ₁ := (abs_lt.mp (hφ_bdd (pPos s₁) ⟨hpPos_cyl s₁, hpPos_ball hs₁⟩)).1
  have hφ₂ := (abs_lt.mp (hφ_bdd (pNeg s₂) ⟨hpNeg_cyl s₂, hpNeg_ball hs₂⟩)).1
  have heq_in : ⟪q₁, W⟫_ℝ = ⟪q₂, W⟫_ℝ := congrArg (fun z ↦ ⟪z, W⟫_ℝ) hq_eq
  linarith [one_lt_sqrt_two]

private lemma vertical_cylinder_radial_eq {v : EuclideanSpace ℝ (Fin 3)}
    (hv_norm : ‖v‖ = 1) (hhp : horizontalProj v = 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p - ⟪p, v⟫_ℝ • v = graphSplitCLE 2 (horizontalProj p, 0) := by
  have hv_coord : ∀ j : Fin 2, v j.castSucc = 0 := fun j ↦ by
    have hj := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) hhp
    simpa using hj
  have hv_sq : (v (Fin.last 2)) ^ 2 = 1 := by
    have h := norm_sq_eq_norm_sq_horizontalProj_add_sq_last v
    rw [hv_norm, hhp, norm_zero, zero_pow two_ne_zero, zero_add, one_pow] at h
    exact h.symm
  have hin : ⟪p, v⟫_ℝ = p (Fin.last 2) * v (Fin.last 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [hv_coord, mul_comm]
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hin, graphSplitCLE_last]
    calc p (Fin.last 2) - p (Fin.last 2) * v (Fin.last 2) * v (Fin.last 2)
        = p (Fin.last 2) * (1 - (v (Fin.last 2)) ^ 2) := by ring
      _ = 0 := by rw [hv_sq, sub_self, mul_zero]
  · simp [hv_coord j]

/-- **Exclusion of the vertical cylinder blowdown (`main.tex:273-275`)**: for any extrinsically
closed connected graphical translating soliton `(Ω₀, u)` moving in a non-vertical unit direction
`T`, its parabolically rescaled slices `S_i` (`δ_i → 0⁺`) cannot converge as normal graphs on
compact balls to a round shrinking cylinder. -/
theorem not_normalGraphConvergingToVerticalCylinder_of_rescaledTranslator
    {Ω₀ : Set (EuclideanSpace ℝ (Fin 2))} (hΩ₀_open : IsOpen Ω₀)
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsGraphicalTranslatorOn Ω₀ T u)
    (hclosed₀ : IsClosed (graphImmersion u '' Ω₀))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {δ τ : ℕ → ℝ} (hδ_pos : ∀ i, 0 < δ i) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hconv : IsNormalGraphConvergingToCylinder2D v
      (fun i ↦ parabolicRescaledTranslatorSlice (graphImmersion u '' Ω₀) T (δ i) (τ i))) :
    False := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ parabolicRescaledTranslatorSlice (graphImmersion u '' Ω₀) T (δ i) (τ i)
  rcases isGraphicalTranslatorOn_iff.mp hu with ⟨_, _, hT_norm, hu_cd, hpde⟩
  have hhp_v : horizontalProj v = 0 :=
    horizontalProj_eq_zero_of_normalGraphConvergingToCylinder2D hv hconv fun i q₁ hq₁ q₂ hq₂ ↦
      injOn_horizontalProj_parabolicRescaledTranslatorSlice Ω₀ u T (hδ_pos i) (τ i) hq₁ hq₂
  have hhp_T_ne : horizontalProj T ≠ 0 :=
    isNonVerticalDirection_iff_horizontalProj_ne_zero.mp hT_nv
  let τh : ℝ := ‖horizontalProj T‖
  have hτh_pos : 0 < τh := norm_pos_iff.mpr hhp_T_ne
  let THat : EuclideanSpace ℝ (Fin 2) := τh⁻¹ • horizontalProj T
  have hTHat_norm : ‖THat‖ = 1 := norm_smul_inv_norm hhp_T_ne
  have hT_last_abs : |T (Fin.last 2)| ≤ 1 := by
    have hsq := norm_sq_eq_norm_sq_horizontalProj_add_sq_last T
    rw [hT_norm, one_pow] at hsq
    have hle : (T (Fin.last 2)) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖horizontalProj T‖]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hle zero_le_one)
  let c : ℝ := 3 / τh
  have hc_pos : 0 < c := div_pos (by norm_num) hτh_pos
  let q₀ : EuclideanSpace ℝ (Fin 3) := c • T
  let r₀ : ℝ := 1 / 2
  have hr₀_pos : 0 < r₀ := by norm_num
  let R : ℝ := c + 3
  have hR_pos : 0 < R := by linarith
  have hconv_iff := isNormalGraphConvergingToCylinder2D_iff.mp hconv
  obtain ⟨N₁, hN₁⟩ := hconv_iff R hR_pos (1 / 4) (by norm_num)
  have hev_small : ∀ᶠ i in atTop, (2 * (2 : ℝ) + 1) * (δ i * c) < r₀ ^ 2 := by
    have hlim0 : Tendsto (fun i ↦ (2 * (2 : ℝ) + 1) * (δ i * c)) atTop (𝓝 0) := by
      simpa using (hδ_lim.mul_const c).const_mul (2 * (2 : ℝ) + 1)
    exact hlim0.eventually (Iio_mem_nhds (sq_pos_of_pos hr₀_pos))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_small
  let idx := max N₁ N₂
  obtain ⟨⟨φ, hφ_cont, hφ_bdd, hφ_mem⟩, hrad_bdd⟩ := hN₁ idx (le_max_left N₁ N₂)
  have hδc_lt : (2 * (2 : ℝ) + 1) * (δ idx * c) < r₀ ^ 2 := hN₂ idx (le_max_right N₁ N₂)
  have hdisj : Disjoint (S idx) (Metric.closedBall q₀ r₀) := by
    refine Set.disjoint_left.mpr fun q hqS hqB ↦ ?_
    have hq_norm : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist : ‖q - q₀‖ ≤ r₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hqB
      have hq₀_norm : ‖q₀‖ = c := by
        simp [q₀, norm_smul, Real.norm_of_nonneg hc_pos.le, hT_norm]
      calc ‖q‖ = ‖(q - q₀) + q₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
        _ ≤ r₀ + c := by linarith
        _ ≤ R := by dsimp [r₀, R]; linarith
    have hrad := hrad_bdd q ⟨hqS, hq_norm⟩
    rw [vertical_cylinder_radial_eq hv hhp_v q] at hrad
    have hnorm_split : ‖graphSplitCLE 2 (horizontalProj q, (0 : ℝ))‖ = ‖horizontalProj q‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, graphSplitCLE_last,
        EuclideanSpace.real_norm_sq_eq]
      simp
    rw [hnorm_split] at hrad
    have hq₀_hp : ‖horizontalProj q₀‖ = 3 := by
      dsimp [q₀]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
      change c * τh = 3
      exact div_mul_cancel₀ 3 hτh_pos.ne'
    have hdiff_hp : ‖horizontalProj q - horizontalProj q₀‖ ≤ r₀ := by
      rw [← map_sub]
      exact (norm_horizontalProj_le (q - q₀)).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hqB)
    have hq_hp_ge : 5 / 2 ≤ ‖horizontalProj q‖ := by
      have htri : ‖horizontalProj q₀‖ ≤
          ‖horizontalProj q₀ - horizontalProj q‖ + ‖horizontalProj q‖ := by
        calc ‖horizontalProj q₀‖
            = ‖(horizontalProj q₀ - horizontalProj q) + horizontalProj q‖ := by
              rw [sub_add_cancel]
          _ ≤ ‖horizontalProj q₀ - horizontalProj q‖ + ‖horizontalProj q‖ := norm_add_le _ _
      rw [norm_sub_rev] at htri
      dsimp [r₀] at hdiff_hp
      linarith [hq₀_hp]
    have hrt2 : Real.sqrt 2 < 7 / 4 := sqrt_two_lt_seven_fourths
    linarith [(abs_lt.mp hrad).2]
  let pLine : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ graphSplitCLE 2 (Real.sqrt 2 • THat, z)
  have hpLine_cont : Continuous pLine :=
    (graphSplitCLE 2).continuous.comp (continuous_const.prodMk continuous_id)
  have hpLine_cyl (z : ℝ) : pLine z ∈ shrinkerCylinder2D v := by
    rw [mem_shrinkerCylinder2D_iff, vertical_cylinder_radial_eq hv hhp_v (pLine z)]
    have hhp_p : horizontalProj (pLine z) = Real.sqrt 2 • THat := by
      ext j; simp [pLine]
    rw [hhp_p]
    have hnorm_eq : ‖graphSplitCLE 2 (Real.sqrt 2 • THat, (0 : ℝ))‖ ^ 2 =
        ‖Real.sqrt 2 • THat‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, graphSplitCLE_last,
        EuclideanSpace.real_norm_sq_eq]
      simp
    rw [hnorm_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hTHat_norm, mul_one,
      Real.sq_sqrt zero_le_two]
  have hpLine_ball {z : ℝ} (hz : z ∈ Set.Icc (-c) c) :
      pLine z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖pLine z‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      have hsum : (∑ j : Fin 2, (pLine z j.castSucc) ^ 2) = 2 := by
        simp only [pLine, graphSplitCLE_castSucc]
        rw [← EuclideanSpace.real_norm_sq_eq, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), hTHat_norm, mul_one, Real.sq_sqrt zero_le_two]
      have hlast : pLine z (Fin.last 2) = z := graphSplitCLE_last _ _
      have hz_sq : z ^ 2 ≤ c ^ 2 := sq_le_sq.mpr ((abs_le.mpr hz).trans (le_abs_self c))
      rw [hsum, hlast]
      dsimp [R]
      nlinarith [hc_pos]
    nlinarith [norm_nonneg (pLine z)]
  have hpLine_normal (z : ℝ) :
      shrinkerCylinder2DNormal v (pLine z) = graphSplitCLE 2 (THat, 0) := by
    rw [shrinkerCylinder2DNormal_apply, vertical_cylinder_radial_eq hv hhp_v (pLine z)]
    have hhp_p : horizontalProj (pLine z) = Real.sqrt 2 • THat := by ext j; simp [pLine]
    rw [hhp_p]
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [PiLp.smul_apply, graphSplitCLE_last, graphSplitCLE_last, smul_zero]
    · rw [PiLp.smul_apply, graphSplitCLE_castSucc, graphSplitCLE_castSucc, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos),
        one_mul]
  let sFun : ℝ → ℝ := fun z ↦ (Real.sqrt 2 + φ (pLine z)) / τh
  let hRay : ℝ → ℝ := fun z ↦ z - sFun z * T (Fin.last 2)
  have hhRay_cont : ContinuousOn hRay (Set.Icc (-c) c) :=
    continuousOn_id.sub
      (((continuousOn_const.add
        (hφ_cont.comp hpLine_cont.continuousOn fun z hz ↦
          ⟨hpLine_cyl z, hpLine_ball hz⟩)).div_const τh).mul continuousOn_const)
  have hsFun_bounds {z : ℝ} (hz : z ∈ Set.Icc (-c) c) : 0 < sFun z ∧ sFun z < c := by
    have hφz := abs_lt.mp (hφ_bdd (pLine z) ⟨hpLine_cyl z, hpLine_ball hz⟩)
    have hpos_num : 0 < Real.sqrt 2 + φ (pLine z) := by linarith [one_lt_sqrt_two, hφz.1]
    have hlt_num : Real.sqrt 2 + φ (pLine z) < 3 := by
      linarith [sqrt_two_lt_seven_fourths, hφz.2]
    exact ⟨div_pos hpos_num hτh_pos, div_lt_div_of_pos_right hlt_num hτh_pos⟩
  have hprod_le {z : ℝ} (hz : z ∈ Set.Icc (-c) c) : |sFun z * T (Fin.last 2)| ≤ c := by
    rcases hsFun_bounds hz with ⟨hs_pos, hs_lt⟩
    calc |sFun z * T (Fin.last 2)|
        = |sFun z| * |T (Fin.last 2)| := abs_mul _ _
      _ = sFun z * |T (Fin.last 2)| := by rw [abs_of_pos hs_pos]
      _ ≤ c * 1 := mul_le_mul hs_lt.le hT_last_abs (abs_nonneg _) hc_pos.le
      _ = c := mul_one c
  have hz_hit : ∃ z₀ ∈ Set.Icc (-c) c, hRay z₀ = 0 := by
    refine intermediate_value_Icc (by linarith) hhRay_cont ⟨?_, ?_⟩
    · dsimp only [hRay]
      have hb := (abs_le.mp (hprod_le ⟨le_rfl, by linarith⟩)).1
      linarith
    · dsimp only [hRay]
      have hb := (abs_le.mp (hprod_le ⟨by linarith, le_rfl⟩)).2
      linarith
  obtain ⟨z₀, hz₀, hh₀⟩ := hz_hit
  rcases hsFun_bounds hz₀ with ⟨hs₀_pos, hs₀_lt⟩
  let q_i := pLine z₀ + φ (pLine z₀) • shrinkerCylinder2DNormal v (pLine z₀)
  have hq_i_mem : q_i ∈ S idx := hφ_mem (pLine z₀) ⟨hpLine_cyl z₀, hpLine_ball hz₀⟩
  have hq_i_eq : q_i = sFun z₀ • T := by
    have hz₀_eq : z₀ = sFun z₀ * T (Fin.last 2) := sub_eq_zero.mp hh₀
    dsimp only [q_i]
    rw [hpLine_normal]
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · dsimp only [pLine]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, graphSplitCLE_last,
        graphSplitCLE_last, smul_zero, add_zero, smul_eq_mul]
      exact hz₀_eq
    · simp only [pLine, PiLp.add_apply, PiLp.smul_apply, graphSplitCLE_castSucc, smul_eq_mul,
        THat, horizontalProj_apply_coord, sFun]
      field_simp [hτh_pos.ne']
  let tStar : ℝ := δ idx * (c - sFun z₀)
  have htStar_pos : 0 < tStar := mul_pos (hδ_pos idx) (sub_pos.mpr hs₀_lt)
  have htStar_lt : (2 * (2 : ℝ) + 1) * tStar < r₀ ^ 2 := by
    have hlt1 : tStar < δ idx * c := by
      dsimp [tStar]; nlinarith [hδ_pos idx, hs₀_pos]
    nlinarith
  let V_i : EuclideanSpace ℝ (Fin 3) := (δ idx)⁻¹ • T
  have hq₀_mem : q₀ ∈ (· + tStar • V_i) '' S idx := by
    refine ⟨q_i, hq_i_mem, ?_⟩
    rw [hq_i_eq]
    dsimp only [tStar, V_i, q₀]
    rw [smul_smul, ← add_smul]
    congr 1
    field_simp [(hδ_pos idx).ne']
    ring
  obtain ⟨hopen_res, hcd2_res, hclosed_res, hpde_res⟩ :=
    rescaledGraphFun_pde_and_closed hΩ₀_open hu_cd hpde hclosed₀ (hδ_pos idx) (τ idx)
  have himg_eq :
      graphImmersion (rescaledGraphFun u T (δ idx) (τ idx)) ''
        rescaledGraphDomain Ω₀ T (δ idx) (τ idx) = S idx :=
    image_graphImmersion_rescaledGraphFun Ω₀ u T (hδ_pos idx) (τ idx)
  rw [← himg_eq] at hdisj hq₀_mem
  exact not_disjoint_closedBall_and_mem_translate_of_translator_pde hopen_res hcd2_res
    hclosed_res hpde_res hr₀_pos htStar_pos htStar_lt hdisj hq₀_mem

end CylinderContradiction

/-! ### Part 3: Main Theorem 1.2 / 4.1 -/

section MainTheorem

/-- Closed-graph formulation of **Theorem 1.2 / Theorem 4.1** (`main.tex:106-108, 259-263`):
let `Ω ⊆ ℝ²` be open and let `u` define an extrinsically closed graphical translating soliton on
`Ω` in a non-vertical unit direction `T` with `λ(X_u(Ω)) < 2`. Then `Ω = ℝ²` and `u` is affine
(with graph hyperplane parallel to `T`). -/
theorem theorem_1_2_small_entropy_rigidity_closed
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsGraphicalTranslatorOn Ω T u)
    (hclosed : IsClosed (graphImmersion u '' Ω))
    (hent : hypersurfaceEntropy (graphImmersion u '' Ω) < 2) :
    Ω = Set.univ ∧ IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
  rcases isGraphicalTranslatorOn_iff.mp hu with ⟨⟨x₀, hx₀⟩, hΩ_open, hT_norm, _, _⟩
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨connectedComponentIn Ω x₀, hΩ_open.connectedComponentIn⟩
  have hsub : Ω₀.1 ⊆ Ω := connectedComponentIn_subset Ω x₀
  have hΩ₀_ne : Ω₀.1.Nonempty := ⟨x₀, mem_connectedComponentIn hx₀⟩
  have hΩ₀_conn : IsConnected Ω₀.1 := isConnected_connectedComponentIn_iff.mpr hx₀
  have hu₀ : IsGraphicalTranslatorOn Ω₀.1 T u := hu.mono hsub hΩ₀_ne Ω₀.2
  have hclosed₀ : IsClosed (graphImmersion u '' Ω₀.1) :=
    isClosed_image_connectedComponentIn hclosed hx₀
  have hcomp₀ : IsIntrinsicCompleteGraphOn Ω₀ u (isGraphicalTranslatorOn_iff.mp hu₀).2.2.2.1 :=
    isIntrinsicCompleteGraphOn_of_isClosed_image
      (isGraphicalTranslatorOn_iff.mp hu₀).2.2.2.1 hclosed₀
  have hent₀ : hypersurfaceEntropy (graphImmersion u '' Ω₀.1) < 2 :=
    (hypersurfaceEntropy_mono (Set.image_mono hsub)).trans_lt hent
  rcases ilmanen_white_brendle_small_entropy_blowdown_2d hΩ₀_ne hΩ₀_conn hu₀ hclosed₀ hcomp₀
      hent₀ with ⟨hΩ₀_univ, haff⟩ | ⟨v, δ, τ, hv, hδ_pos, hδ_lim, -, -, hconv⟩
  · have hΩ_univ : Ω = Set.univ :=
      Set.eq_univ_of_univ_subset (hΩ₀_univ ▸ hsub)
    have hu_ent : IsEntireGraphicalTranslator T u :=
      isEntireGraphicalTranslator_iff_on_univ.mpr (hΩ_univ ▸ hu)
    exact ⟨hΩ_univ, haff, (isAffineGraphFun_isEntireGraphicalTranslator_iff hT_norm haff).mp hu_ent⟩
  · exact False.elim (not_normalGraphConvergingToVerticalCylinder_of_rescaledTranslator
      Ω₀.2 hT_nv hu₀ hclosed₀ hv hδ_pos hδ_lim hconv)

/-- **Theorem 1.2 / Theorem 4.1** (`main.tex:106-108, 259-263`): let `Ω ⊆ ℝ²` be open and let
`Σ = X_u(Ω)` be a complete graphical translating soliton in a non-vertical unit direction `T`.
If `λ(Σ) < 2`, then `Ω = ℝ²` and `Σ` is an affine hyperplane parallel to `T`. -/
theorem theorem_1_2_small_entropy_rigidity
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsGraphicalTranslatorOn Ω T u)
    (hcomplete : IsComplete (graphImmersion u '' Ω))
    (hent : hypersurfaceEntropy (graphImmersion u '' Ω) < 2) :
    Ω = Set.univ ∧ IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 :=
  theorem_1_2_small_entropy_rigidity_closed hT_nv hu
    (isComplete_image_graphImmersion_iff_isClosed.mp hcomplete) hent

/-- Proper-immersion (`IsProperMap`) formulation of **Theorem 1.2 / Theorem 4.1**. -/
theorem theorem_1_2_small_entropy_rigidity_proper
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsGraphicalTranslatorOn Ω T u)
    (hproper : IsProperMap (fun x : Ω ↦ graphImmersion u x.1))
    (hent : hypersurfaceEntropy (graphImmersion u '' Ω) < 2) :
    Ω = Set.univ ∧ IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 :=
  theorem_1_2_small_entropy_rigidity_closed hT_nv hu
    ((isProperMap_graphImmersion_iff_isClosed
      (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1.continuousOn).mp hproper) hent

end MainTheorem

/-! ### Part 4: Joint non-vacuity witness for Section 4 -/

section NonVacuityWitness

/-- Unconditional joint-hypothesis witness (under standard Lean axioms) showing that all hypotheses
of Theorem 1.2 / 4.1 hold simultaneously on the non-horizontal tilted plane `u(x) = x₀` over
`Ω = ℝ²` moving in the oblique non-vertical direction `T = (e₁ + e₃) / √2`, with entropy
`λ(Σ) = 1 < 2`. -/
theorem section_4_small_entropy_joint_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let T : EuclideanSpace ℝ (Fin 3) :=
      (Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    IsGraphicalTranslatorOn Ω T u ∧
      IsNonVerticalDirection T ∧
      IsComplete (graphImmersion u '' Ω) ∧
      hypersurfaceEntropy (graphImmersion u '' Ω) < 2 ∧
      IsAffineGraphFun u := by
  intro Ω u T
  have hw := tiltedPlane_oblique_translator_entropy_witness
  dsimp only at hw
  rcases hw with ⟨htrans, hnv, -, hent, -, -, -⟩
  have hon : IsGraphicalTranslatorOn Ω T u :=
    isEntireGraphicalTranslator_iff_on_univ.mp htrans
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u := (isEntireGraphicalTranslator_iff.mp htrans).2.1
  have hcomp : IsComplete (graphImmersion u '' Ω) := by
    rw [isComplete_image_graphImmersion_iff_isClosed, Set.image_univ]
    exact isClosed_range_graphImmersion hcd.continuous
  have hent_lt : hypersurfaceEntropy (graphImmersion u '' Ω) < 2 := by
    rw [Set.image_univ, hent]
    norm_num
  have haff : IsAffineGraphFun u := by
    rw [isAffineGraphFun_iff]
    refine ⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun x ↦ ?_⟩
    simp [u, EuclideanSpace.inner_single_left]
  exact ⟨hon, hnv, hcomp, hent_lt, haff⟩

end NonVacuityWitness

end Papers.arxiv_2210_03707

end
