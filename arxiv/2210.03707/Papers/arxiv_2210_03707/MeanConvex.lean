module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Man Shun Ma, Yuan Shyong Ooi, Juncheol
   Pyo, "Rigidity results for mean curvature flow graphical translators moving in non-graphical
   direction", arXiv:2210.03707, https://arxiv.org/abs/2210.03707, DOI:
   https://doi.org/10.1090/proc/16546. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein
public import PaperLib.Geometry.TranslatingSoliton.VerticalClassification
public import Papers.arxiv_2210_03707.Preliminaries

/-!
# Section 3: Mean-Convex Graphical Translators in `ℝ³` (`arXiv:2210.03707`)

Complete formalization of Section 3 of Ma–Ooi–Pyo
(`arXiv:2210.03707`), all inside `namespace Papers.arxiv_2210_03707`:

1. **Structural equation and minimal / strictly mean-convex branches**:
   - `eq_3_1_meanCurvature_structural_pde`: structural elliptic PDE for `H_u` on graphical
     translating solitons (`main.tex:221-223`).
   - `isAffineGraphFun_and_parallel_of_minimal_translator_2d`: minimal branch `H_u ≡ 0` implies
     `u` is affine and its graph hyperplane is parallel to `T` (`main.tex:226`).
   - `not_pos_graphMeanCurvature_of_nonvertical_entire_translator_2d`: strictly mean-convex branch
     `H_u > 0` cannot occur for an entire non-vertical graphical translator in `ℝ³`
     (`main.tex:228-236`).
2. **Main mean-convex rigidity theorem and corollaries**:
   - `theorem_1_1_mean_convex_rigidity` (, `main.tex:92-96, 215-217`): every
     entire mean-convex graphical translating surface in `ℝ³` moving in a non-vertical unit
     direction `T` is an affine plane parallel to `T`.
   - `corollary_3_2_arbitrary_direction_mean_convex` (`main.tex:240-242`): every entire mean-convex
     graphical translating surface in `ℝ³` with arbitrary unit velocity `T` is either a plane
     parallel to `T` or a 2D bowl soliton translating along `e₃`.
   - `gt_neg_one_graphMeanCurvature_of_nonneg_vertical_velocity` and
     `corollary_3_3_mean_convex_outside_compact` (`main.tex:245-252`): `{H = -1} = ∅` when
     `0 ≤ ⟪T, e₃⟫`, and any entire graphical translator in `ℝ³` with `0 ≤ ⟪T, e₃⟫ < 1` and `H ≥ 0`
     outside a compact set is a plane parallel to `T` (together with its general non-vertical
     extension `corollary_3_3_mean_convex_outside_compact_nonvertical`).
3. **Joint non-vacuity witnesses**:
   - `section_3_oblique_plane_joint_witness` and `section_3_bowl_soliton_corollary_3_2_witness`.

## Source correspondence
- `main.tex` (`arXiv:2210.03707`):
  - Eq. (3.1) (`main.tex:221-223`): `eq_3_1_meanCurvature_structural_pde`.
  - Theorem 1.1 / 3.1 (, `main.tex:92-96, 215-217`):
    `theorem_1_1_mean_convex_rigidity`.
  - Corollary 3.2 (`main.tex:240-242`): `corollary_3_2_arbitrary_direction_mean_convex`.
  - Corollary 3.3 (`main.tex:245-252`):
    `gt_neg_one_graphMeanCurvature_of_nonneg_vertical_velocity`,
    `corollary_3_3_mean_convex_outside_compact`,
    `corollary_3_3_mean_convex_outside_compact_nonvertical`.
-/

public section

open Filter Function InnerProductSpace Metric Set TauCeti TopologicalSpace Topology
  TranslatingSoliton
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2210_03707

/-! ### Part 1: Structural equation, minimal branch, and strictly mean-convex exclusion -/

section ProofIngredients

/-- Structural elliptic PDE for the mean curvature `H_u` of an entire graphical translating
soliton on `ℝⁿ` (`main.tex:221-223`). -/
theorem eq_3_1_meanCurvature_structural_pde {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T)
      (graphSecondFFNormSq u) (graphMeanCurvature u) x = 0 := by
  rcases isEntireGraphicalTranslator_iff.mp hu with ⟨_, hu_cd, hT⟩
  exact nonDivergenceOp_graphMeanCurvature_of_translator isOpen_univ
    ((hu_cd.of_le (by simp) : ContDiff ℝ 3 u).contDiffOn) (fun y _ ↦ hT y) (Set.mem_univ x)

private lemma mem_range_graphImmersion_add_smul_of_isAffineGraphFun {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_aff : IsAffineGraphFun u) (horth : ⟪graphUpwardNormal u 0, T⟫_ℝ = 0)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ Set.range (graphImmersion u)) (s : ℝ) :
    p + s • T ∈ Set.range (graphImmersion u) := by
  rcases hp with ⟨x, rfl⟩
  rcases isAffineGraphFun_iff.mp hu_aff with ⟨a, c, hform⟩
  have hgrad0 : ∇ u 0 = c := by
    have hfun : u = fun y ↦ ⟪c, y⟫_ℝ + a := funext fun y ↦ by rw [hform y, add_comm]
    rw [hfun]
    ext i
    rw [gradient_euclidean_apply]
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ + a) (innerSL ℝ c) 0 :=
      (innerSL ℝ c).hasFDerivAt.add_const a
    rw [hf.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hT_last : T (Fin.last n) = ⟪c, horizontalProj T⟫_ℝ := by
    rw [inner_graphUpwardNormal_eq_div_graphAreaElement, hgrad0,
      div_eq_zero_iff] at horth
    have hnum := horth.resolve_right (graphAreaElement_ne_zero u 0)
    linarith
  refine ⟨x + s • horizontalProj T, ?_⟩
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [graphImmersion_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hform (x + s • horizontalProj T), hform x, inner_add_right, real_inner_smul_right, hT_last]
    ring
  · simp [graphImmersion_castSucc]

/-- Minimal branch (`H_u ≡ 0`) of Theorem 3.1 (`main.tex:226`): an entire minimal graphical
translating surface in `ℝ³` is an affine plane invariant under translations in direction `T`. -/
theorem isAffineGraphFun_and_parallel_of_minimal_translator_2d
    {T : EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin 2), graphMeanCurvature u x = 0) :
    IsAffineGraphFun u ∧
      ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧
      ∀ p ∈ Set.range (graphImmersion u), ∀ s : ℝ, p + s • T ∈ Set.range (graphImmersion u) := by
  rcases isEntireGraphicalTranslator_iff.mp hu with ⟨hT_norm, hu_cd, _⟩
  have hu_aff : IsAffineGraphFun u :=
    isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two (hu_cd.of_le (by simp)) hmin
  have horth : ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 :=
    (isAffineGraphFun_isEntireGraphicalTranslator_iff hT_norm hu_aff).mp hu
  exact ⟨hu_aff, horth,
    fun _ hp s ↦ mem_range_graphImmersion_add_smul_of_isAffineGraphFun hu_aff horth hp s⟩

private lemma isBowlSoliton2DAlong_symm_image
    {O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {T : EuclideanSpace ℝ (Fin 3)} (hT_norm : ‖T‖ = 1)
    (hOT : O T = EuclideanSpace.single (Fin.last 2) (1 : ℝ))
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (himg : O '' Set.range (graphImmersion u) = Set.range (graphImmersion w))
    (hbowl : IsBowlSoliton2DAlong (EuclideanSpace.single (Fin.last 2) (1 : ℝ))
      (Set.range (graphImmersion w))) :
    IsBowlSoliton2DAlong T (Set.range (graphImmersion u)) := by
  rcases isBowlSoliton2DAlong_iff.mp hbowl with ⟨_, O₁, p₀, b, hO₁, hb, hw_eq⟩
  rw [isBowlSoliton2DAlong_iff]
  refine ⟨hT_norm, O₁.trans O.symm, O.symm p₀, b, ?_, hb, ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, hO₁]
    exact O.symm_apply_eq.mpr hOT.symm
  · ext p
    constructor
    · intro hp
      have hOp : O p ∈ Set.range (graphImmersion w) := by
        rw [← himg]; exact ⟨p, hp, rfl⟩
      rw [hw_eq] at hOp
      rcases hOp with ⟨q, hq, hOp_eq⟩
      refine ⟨q, hq, ?_⟩
      simp only [LinearIsometryEquiv.trans_apply]
      calc O.symm (O₁ q) + O.symm p₀
          = O.symm (O₁ q + p₀) := (map_add O.symm (O₁ q) p₀).symm
        _ = O.symm (O p) := congrArg O.symm hOp_eq
        _ = p := O.symm_apply_apply p
    · rintro ⟨q, hq, rfl⟩
      have hmem : O₁ q + p₀ ∈ O '' Set.range (graphImmersion u) := by
        rw [himg, hw_eq]
        exact ⟨q, hq, rfl⟩
      rcases hmem with ⟨p', hp', hp'_eq⟩
      have hpt : (O₁.trans O.symm) q + O.symm p₀ = p' := by
        calc (O₁.trans O.symm) q + O.symm p₀
            = O.symm (O₁ q) + O.symm p₀ := rfl
          _ = O.symm (O₁ q + p₀) := (map_add O.symm (O₁ q) p₀).symm
          _ = O.symm (O p') := congrArg O.symm hp'_eq.symm
          _ = p' := O.symm_apply_apply p'
      dsimp only
      rwa [hpt]

/-- Strictly mean-convex exclusion (`main.tex:228-236`): no entire graphical translating surface
in `ℝ³` moving in a non-vertical unit direction `T` can satisfy `H_u > 0` everywhere. -/
theorem not_pos_graphMeanCurvature_of_nonvertical_entire_translator_2d
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    (hHpos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < graphMeanCurvature u x) :
    False := by
  have hT_norm : ‖T‖ = 1 := (isEntireGraphicalTranslator_iff.mp hu).1
  obtain ⟨O, hOT⟩ := exists_linearIsometryEquiv_map_eq_single_last hT_norm
  obtain ⟨Ω', w, hΩ'_ne, hΩ'_conn, hw_tr, himg, hclosed⟩ :=
    exists_vertical_translator_of_pos_meanCurvature hu hHpos O hOT
  have hw_cd : ContDiffOn ℝ (∞ : ℕ∞ω) w Ω'.1 := (isGraphicalTranslatorOn_iff.mp hw_tr).2.2.2.1
  have hcomp : IsIntrinsicCompleteGraphOn Ω' w hw_cd :=
    isIntrinsicCompleteGraphOn_of_isClosed_image hw_cd hclosed
  have hpsd : ∀ y ∈ Ω'.1, (graphHessianMatrix w y).PosSemidef :=
    spruck_xiao_convexity_vertical_translator_2d hΩ'_ne hΩ'_conn hw_tr hcomp
  rcases shahriyari_wang_himw_vertical_translator_2d hΩ'_ne hΩ'_conn hw_tr hcomp with
    ⟨hΩ'_univ, hbowl⟩ | hslab
  · have himg_univ : O '' Set.range (graphImmersion u) = Set.range (graphImmersion w) := by
      rw [hΩ'_univ, Set.image_univ] at himg
      exact himg
    have hbowl_T : IsBowlSoliton2DAlong T (Set.range (graphImmersion u)) :=
      isBowlSoliton2DAlong_symm_image hT_norm hOT himg_univ hbowl
    exact not_entire_graph_of_bowl_soliton_over_transversal hT_nv hbowl_T u rfl
  · have hw_conv : ConvexOn ℝ Ω'.1 w :=
      convexOn_of_posSemidef_graphHessianMatrix Ω'.2 hslab.convex (hw_cd.of_le (by simp)) hpsd
    exact not_entire_graph_of_convex_slab_over_transversal O hslab (hw_cd.of_le (by simp))
      hw_conv u himg

end ProofIngredients

/-! ### Part 2: Theorem 1.1 / 3.1, Corollary 3.2, and Corollary 3.3 -/

section MainResults

/-- **Theorem 1.1 / Theorem 3.1** (, `main.tex:92-96, 215-217`):
every entire mean-convex (`H_u ≥ 0`) graphical translating surface `u : ℝ² → ℝ` in `ℝ³` moving in
a non-vertical unit direction `T` is an affine plane parallel to the `T` direction. -/
theorem theorem_1_1_mean_convex_rigidity
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ graphMeanCurvature u x) :
    IsAffineGraphFun u ∧
      ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧
      ∀ p ∈ Set.range (graphImmersion u), ∀ s : ℝ, p + s • T ∈ Set.range (graphImmersion u) := by
  rcases graphMeanCurvature_eq_zero_or_pos_of_entire_nonneg hu hH with hmin | hpos
  · exact isAffineGraphFun_and_parallel_of_minimal_translator_2d hu hmin
  · exact False.elim (not_pos_graphMeanCurvature_of_nonvertical_entire_translator_2d hT_nv hu hpos)

/-- **Corollary 3.2** (`main.tex:240-242`): every entire mean-convex (`H_u ≥ 0`) graphical
translating surface `u : ℝ² → ℝ` in `ℝ³` with arbitrary unit velocity `T` is either an affine plane
parallel to `T` or a 2D bowl soliton translating along `e₃`. -/
theorem corollary_3_2_arbitrary_direction_mean_convex
    {T : EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ graphMeanCurvature u x) :
    (IsAffineGraphFun u ∧
        ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧
        ∀ p ∈ Set.range (graphImmersion u), ∀ s : ℝ, p + s • T ∈ Set.range (graphImmersion u)) ∨
      (T = EuclideanSpace.single (Fin.last 2) (1 : ℝ) ∧
        IsBowlSoliton2DAlong T (Set.range (graphImmersion u))) := by
  by_cases hnv : IsNonVerticalDirection T
  · exact Or.inl (theorem_1_1_mean_convex_rigidity hnv hu hH)
  · have hT_norm : ‖T‖ = 1 := (isEntireGraphicalTranslator_iff.mp hu).1
    rw [isNonVerticalDirection_iff_ne_pm_single_last hT_norm] at hnv
    push Not at hnv
    by_cases hpos : T = EuclideanSpace.single (Fin.last 2) (1 : ℝ)
    · subst hpos
      exact Or.inr ⟨rfl, isBowlSoliton2DAlong_of_entire_vertical_translator_2d hu⟩
    · have hneg : T = -EuclideanSpace.single (Fin.last 2) (1 : ℝ) := hnv hpos
      exfalso
      have hpde0 := (isEntireGraphicalTranslator_iff.mp hu).2.2 0
      rw [hneg, inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial,
        graphUpwardNormal_last, one_mul] at hpde0
      have hlt : graphMeanCurvature u 0 < 0 := by
        rw [hpde0]
        exact neg_neg_of_pos (inv_pos.mpr (graphAreaElement_pos u 0))
      linarith [hH 0]

/-- Intermediate step in the proof of Corollary 3.3 (`main.tex:251`): if `u : ℝⁿ → ℝ` is an entire
graphical translator with velocity `T` satisfying `0 ≤ ⟪T, e_{n+1}⟫_ℝ`, then `{H_u = -1} = ∅`
(in fact `-1 < H_u(x)` for every `x ∈ ℝⁿ`). -/
theorem gt_neg_one_graphMeanCurvature_of_nonneg_vertical_velocity {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hT_ge : 0 ≤ ⟪T, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -1 < graphMeanCurvature u x := by
  rcases isEntireGraphicalTranslator_iff.mp hu with ⟨hT_norm, _, hpde⟩
  have hν_norm : ‖graphUpwardNormal u x‖ = 1 := norm_graphUpwardNormal_eq_one u x
  have hge : -1 ≤ graphMeanCurvature u x := by
    rw [hpde x]
    have habs : |⟪graphUpwardNormal u x, T⟫_ℝ| ≤ 1 := by
      calc |⟪graphUpwardNormal u x, T⟫_ℝ|
          ≤ ‖graphUpwardNormal u x‖ * ‖T‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hν_norm, hT_norm, mul_one]
    exact (abs_le.mp habs).1
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have hinner : ⟪graphUpwardNormal u x, T⟫_ℝ = -1 := by linarith [hpde x]
  have hsum_sq : ‖graphUpwardNormal u x + T‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hν_norm, hT_norm, hinner]
    ring
  have hsum_zero : graphUpwardNormal u x + T = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq)
  have hν_eq : graphUpwardNormal u x = -T := eq_neg_of_add_eq_zero_left hsum_zero
  have hν_e : 0 < ⟪graphUpwardNormal u x, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, graphUpwardNormal_last, one_mul]
    exact inv_pos.mpr (graphAreaElement_pos u x)
  rw [hν_eq, inner_neg_left] at hν_e
  linarith

/-- General non-vertical formulation of Corollary 3.3: if `u : ℝ² → ℝ` is an entire graphical
translator moving in a non-vertical unit direction `T` and `H_u ≥ 0` outside a compact subset
`K ⊆ ℝ³` of its graph, then `u` defines an affine plane parallel to `T`. -/
theorem corollary_3_3_mean_convex_outside_compact_nonvertical
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hH_out : ∀ x : EuclideanSpace ℝ (Fin 2),
      graphImmersion u x ∉ K → 0 ≤ graphMeanCurvature u x) :
    IsAffineGraphFun u ∧
      ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧
      ∀ p ∈ Set.range (graphImmersion u), ∀ s : ℝ, p + s • T ∈ Set.range (graphImmersion u) := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := horizontalProj '' K
  have hK₀ : IsCompact K₀ := hK.image horizontalProj.continuous
  have hH_all : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ graphMeanCurvature u x :=
    graphMeanCurvature_nonneg_of_nonneg_outside_compact hu hK₀ fun x hx ↦
      hH_out x fun hmem ↦ hx ⟨graphImmersion u x, hmem, horizontalProj_graphImmersion u x⟩
  exact theorem_1_1_mean_convex_rigidity hT_nv hu hH_all

/-- **Corollary 3.3** (`main.tex:245-247`): let `u : ℝ² → ℝ` define an entire graphical translator
in `ℝ³` whose unit velocity `T` satisfies `0 ≤ ⟪T, e₃⟫_ℝ < 1`. If `H_u ≥ 0` outside a compact
subset `K` of the graph, then `u` defines an affine plane parallel to `T`. -/
theorem corollary_3_3_mean_convex_outside_compact
    {T : EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hT_nonneg : 0 ≤ ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ)
    (hT_lt : ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ < 1)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hH_out : ∀ x : EuclideanSpace ℝ (Fin 2),
      graphImmersion u x ∉ K → 0 ≤ graphMeanCurvature u x) :
    IsAffineGraphFun u ∧
      ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧
      ∀ p ∈ Set.range (graphImmersion u), ∀ s : ℝ, p + s • T ∈ Set.range (graphImmersion u) := by
  have hT_norm : ‖T‖ = 1 := (isEntireGraphicalTranslator_iff.mp hu).1
  have hnv : IsNonVerticalDirection T := by
    rw [isNonVerticalDirection_iff_ne_pm_single_last hT_norm]
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [h1, real_inner_self_eq_norm_sq] at hT_lt
      have he : ‖(EuclideanSpace.single (Fin.last 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        by simp
      rw [he] at hT_lt
      norm_num at hT_lt
    · rw [h2, inner_neg_left, real_inner_self_eq_norm_sq] at hT_nonneg
      have he : ‖(EuclideanSpace.single (Fin.last 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        by simp
      rw [he] at hT_nonneg
      norm_num at hT_nonneg
  exact corollary_3_3_mean_convex_outside_compact_nonvertical hnv hu hK hH_out

end MainResults

/-! ### Part 3: Joint non-vacuity witnesses for Section 3 -/

section NonVacuityWitnesses

/-- Unconditional joint-hypothesis witness (under standard Lean axioms) showing that all hypotheses
of Theorem 1.1, Corollary 3.2 (planar branch), and Corollary 3.3 hold simultaneously on the
non-horizontal tilted plane `u(x) = x₀` with oblique velocity `T = (e₁ + e₃) / √2`. -/
theorem section_3_oblique_plane_joint_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let T : EuclideanSpace ℝ (Fin 3) :=
      (Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    IsEntireGraphicalTranslator T u ∧
      IsNonVerticalDirection T ∧
      0 ≤ ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ ∧
      ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ < 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ graphMeanCurvature u x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), -1 < graphMeanCurvature u x) ∧
      IsAffineGraphFun u ∧
      ¬ (∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), u x = c) := by
  intro u T
  have hw := tiltedPlane_oblique_translator_entropy_witness
  dsimp only at hw
  rcases hw with ⟨htrans, hnv, _, _, _, _, _⟩
  have haff : IsAffineGraphFun u := by
    rw [isAffineGraphFun_iff]
    refine ⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun x ↦ ?_⟩
    simp [u, EuclideanSpace.inner_single_left]
  have hTe₃ : ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ = (Real.sqrt 2)⁻¹ := by
    rw [EuclideanSpace.inner_single_right]
    simp only [T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, conj_trivial, one_mul]
    have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Fin.last 2) = 0 := by simp
    have h2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (Fin.last 2) = 1 := by simp
    rw [h0, h2]; ring
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hnonneg : 0 ≤ ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ := by
    rw [hTe₃]; positivity
  have hlt1 : ⟪T, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ < 1 := by
    rw [hTe₃]
    exact inv_lt_one_of_one_lt₀ hsqrt2_gt_one
  refine ⟨htrans, hnv, hnonneg, hlt1,
    fun x ↦ by rw [haff.graphMeanCurvature_eq_zero x],
    gt_neg_one_graphMeanCurvature_of_nonneg_vertical_velocity htrans hnonneg,
    haff, ?_⟩
  rintro ⟨c, hc⟩
  have h0 : u 0 = c := hc 0
  have h1 : u (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = c :=
    hc (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  simp [u] at h0 h1
  linarith

/-- Non-planar witness for the second branch of Corollary 3.2: the standard 2D bowl soliton is a
non-affine, strictly mean-convex entire graphical translator moving along `e₃`. -/
theorem section_3_bowl_soliton_corollary_3_2_witness :
    ∃ b : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 < graphMeanCurvature b x) ∧
      IsBowlSoliton2DAlong (EuclideanSpace.single (Fin.last 2) (1 : ℝ))
        (Set.range (graphImmersion b)) ∧
      ¬ IsAffineGraphFun b := by
  obtain ⟨b, hb, -⟩ := existsUnique_isStandardBowlSoliton2D
  rcases isStandardBowlSoliton2D_iff.mp hb with ⟨hb_tr, _, _, _, _⟩
  have hb_on : IsGraphicalTranslatorOn Set.univ
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b :=
    isEntireGraphicalTranslator_iff_on_univ.mp hb_tr
  refine ⟨b, hb_tr,
    fun x ↦ graphMeanCurvature_pos_of_isGraphicalTranslatorOn_vertical hb_on (Set.mem_univ x),
    isBowlSoliton2DAlong_iff.mpr ⟨by simp, LinearIsometryEquiv.refl ℝ _, 0, b, rfl, hb, by simp⟩,
    ?_⟩
  intro haff
  exact (not_isEntireGraphicalTranslator_vertical_of_isAffineGraphFun haff).1 hb_tr

end NonVacuityWitnesses

end Papers.arxiv_2210_03707

end
