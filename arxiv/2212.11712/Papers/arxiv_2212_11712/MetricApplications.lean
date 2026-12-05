module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11712.EuclideanEmbedding
public import Papers.arxiv_2212_11712.InducedForm
public import Papers.arxiv_2212_11712.SpanningWitnesses

/-!
# Negative-Type Inequalities, Euclidean Embeddability, and Sturm Nonnegative Curvature

This module formalizes the metric-geometry applications in Sections 6.3–6.4 of Vladimir Zolotov,
*"Scalar product and distance in barycentric coordinates"* (`arXiv:2212.11712`,
`BaryProduct.tex`):

1. **Negative-type inequalities and finite Euclidean embeddability (Section 6.3)**: bridges
   nonnegativity of `Papers.arxiv_2212_11712.inducedBilinForm` to zero-sum negative-type
   inequalities (`Papers.arxiv_2212_11712.inducedBilinForm_nonneg_iff_cnd`), proves Schoenberg's
   finite isometric embeddability theorems (including
`Papers.arxiv_2212_11712.isometry_euclideanSpace_card_sub_one_iff_isConditionallyNegDef_dist_sq`,
   `Papers.arxiv_2212_11712.isometry_euclideanSpace_iff_negType_sqDist`, and
   `Papers.arxiv_2212_11712.isometry_euclideanSpace_iff_isConditionallyNegDef_dist_sq`), and
   contrasts squared vs. unsquared distance matrices on `Papers.arxiv_2212_11712.FourPointStar`
   (`Papers.arxiv_2212_11712.sec63_literal_unsquared_counterexample`,
   `Papers.arxiv_2212_11712.not_sec63_literal_unsquared_iff`).
2. **Sturm nonnegative curvature via vertex-to-opposite-face vectors (Section 6.4)**: proves that
   `Papers.arxiv_2212_11712.IsSturmNonnegCurv` holds on a finite pseudo-metric space if and only
   if every vector from a simplex vertex to the convex hull of the opposite face has nonnegative
   squared norm under `Papers.arxiv_2212_11712.inducedBilinForm`
   (`Papers.arxiv_2212_11712.isSturmNonnegCurv_iff_nonneg_vertex_to_opposite_face`,
   `Papers.arxiv_2212_11712.isSturmNonnegCurv_iff_nonneg_stdSimplex_opposite_face`), alongside
   universal three-point opposite-edge nonnegativity
   (`Papers.arxiv_2212_11712.nonneg_vertex_to_opposite_edge_of_fin_three`) and explicit positive
   (`Papers.arxiv_2212_11712.sturm_euclidTri_opposite_face_nonneg`) and negative
   (`Papers.arxiv_2212_11712.sturm_fourPointStar_opposite_face_neg`, value `-1 / 3`) witnesses.
-/

public section

namespace Papers.arxiv_2212_11712

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Negative-Type Inequalities and Euclidean Embeddability (Section 6.3) -/

section EuclideanEmbeddability

/-- Vanishing diagonal of `sqDistKernelMatrix y`. -/
theorem sqDistKernelMatrix_diag {ι Y : Type*} [PseudoMetricSpace Y] (y : ι → Y) (i : ι) :
    sqDistKernelMatrix y i i = 0 := by
  simp

/-- Symmetry of `sqDistKernelMatrix y`. -/
theorem isSymm_sqDistKernelMatrix {ι Y : Type*} [PseudoMetricSpace Y] (y : ι → Y) :
    (sqDistKernelMatrix y).IsSymm := by
  ext i j
  simp [dist_comm]

/-- **Barycentric negative-type bridge (Section 6.3)**: for any affine basis `b : AffineBasis ι ℝ M`
and family `y : ι → Y` in a pseudo-metric space, every vector in `M` has nonnegative squared norm
under `inducedBilinForm b (sqDistKernelMatrix y)` if and only if every zero-sum `c : ι → ℝ`
satisfies `∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2 ≤ 0`. -/
theorem inducedBilinForm_nonneg_iff_cnd {ι M Y : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [PseudoMetricSpace Y] (b : AffineBasis ι ℝ M) (y : ι → Y) :
    (∀ v : M, 0 ≤ inducedBilinForm b (sqDistKernelMatrix y) v v) ↔
      ∀ c : ι → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2 ≤ 0 := by
  simpa only [sqNorm_apply, sqDistKernelMatrix_apply] using
    inducedBilinForm_sqNorm_nonneg_iff_zero_sum_nonpos b (sqDistKernelMatrix y)

private lemma exists_isometry_stdSimplex_of_zero_sum_sqDist_nonpos {Y : Type*}
    [PseudoMetricSpace Y] [Fintype Y] {k : ℕ} (e : Y ≃ Fin (k + 1))
    (hneg : ∀ c : Y → ℝ, ∑ y, c y = 0 → ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0) :
    ∃ f : Y → EuclideanSpace ℝ (Fin k), Isometry f := by
  let b := stdSimplexBasis k
  let B := inducedBilinForm b (sqDistKernelMatrix e.symm)
  have hB_symm : B.IsSymm := isSymm_inducedBilinForm b (isSymm_sqDistKernelMatrix e.symm)
  have hB_mat : sqDistMatrix B b = sqDistKernelMatrix e.symm :=
    sqDistMatrix_inducedBilinForm b (isSymm_sqDistKernelMatrix e.symm)
      (sqDistKernelMatrix_diag e.symm)
  have hB_nonneg : ∀ v : Fin k → ℝ, 0 ≤ B v v := by
    rw [inducedBilinForm_nonneg_iff_cnd]
    intro c hc
    have hc' : ∑ y : Y, c (e y) = 0 := by
      rw [Fintype.sum_equiv e (fun y ↦ c (e y)) c fun _ ↦ rfl, hc]
    have hsum := hneg (fun y ↦ c (e y)) hc'
    refine le_trans ?_ hsum
    apply le_of_eq
    symm
    exact Fintype.sum_equiv e (fun y₁ ↦ ∑ y₂, c (e y₁) * c (e y₂) * dist y₁ y₂ ^ 2)
      (fun i ↦ ∑ j, c i * c j * dist (e.symm i) (e.symm j) ^ 2) fun y₁ ↦
      Fintype.sum_equiv e (fun y₂ ↦ c (e y₁) * c (e y₂) * dist y₁ y₂ ^ 2)
        (fun j ↦ c (e y₁) * c j * dist (e.symm (e y₁)) (e.symm j) ^ 2) fun y₂ ↦ by simp
  have hB_psd : B.IsPosSemidef := ⟨hB_symm, ⟨hB_nonneg⟩⟩
  obtain ⟨L, hL⟩ := exists_linearMap_euclideanSpace_eq_of_isPosSemidef hB_psd
  refine ⟨fun y ↦ L (b (e y)), Isometry.of_dist_eq fun y₁ y₂ ↦ ?_⟩
  have hdist_sq : dist (L (b (e y₁))) (L (b (e y₂))) ^ 2 = dist y₁ y₂ ^ 2 := by
    rw [dist_eq_norm, ← map_sub, ← real_inner_self_eq_norm_sq, hL]
    have hentry := congrFun (congrFun hB_mat (e y₁)) (e y₂)
    rw [sqDistMatrix_apply, sqDistKernelMatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at hentry
    exact hentry
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hdist_sq

/-- **Schoenberg's Euclidean embeddability theorem for nonempty finite metric spaces in dimension
`card Y - 1`**: a nonempty finite metric space `Y` admits an isometric embedding into
`EuclideanSpace ℝ (Fin (Fintype.card Y - 1))` if and only if `(y₁, y₂) ↦ dist y₁ y₂ ^ 2` is
conditionally negative definite. -/
theorem isometry_euclideanSpace_card_sub_one_iff_isConditionallyNegDef_dist_sq (Y : Type*)
    [MetricSpace Y] [Fintype Y] [Nonempty Y] :
    (∃ f : Y → EuclideanSpace ℝ (Fin (Fintype.card Y - 1)), Isometry f) ↔
      TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2) := by
  constructor
  · rintro ⟨f, hf⟩
    exact isConditionallyNegDef_dist_sq_of_isometry_innerProduct hf
  · intro hcnd
    have hpos : 1 ≤ Fintype.card Y := Fintype.card_pos
    let e : Y ≃ Fin ((Fintype.card Y - 1) + 1) :=
      (Fintype.equivFin Y).trans (finCongr (Nat.sub_add_cancel hpos).symm)
    exact exists_isometry_stdSimplex_of_zero_sum_sqDist_nonpos e
      fun _ hc ↦ hcnd.sum_nonpos id hc

/-- **Repaired Section 6.3 negative-type characterization**: a finite metric space `Y` admits an
isometric embedding into some finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` if and
only if every zero-sum weight `c : Y → ℝ` satisfies
`∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0`. -/
theorem isometry_euclideanSpace_iff_negType_sqDist (Y : Type*) [MetricSpace Y] [Fintype Y] :
    (∃ (d : ℕ) (f : Y → EuclideanSpace ℝ (Fin d)), Isometry f) ↔
      ∀ c : Y → ℝ, ∑ y, c y = 0 → ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0 := by
  constructor
  · rintro ⟨_, _, hf⟩ _ hc
    exact (isConditionallyNegDef_dist_sq_of_isometry_innerProduct hf).sum_nonpos id hc
  · intro hneg
    by_cases hY : Nonempty Y
    · have hpos : 1 ≤ Fintype.card Y := Fintype.card_pos
      let e : Y ≃ Fin ((Fintype.card Y - 1) + 1) :=
        (Fintype.equivFin Y).trans (finCongr (Nat.sub_add_cancel hpos).symm)
      obtain ⟨f, hf⟩ := exists_isometry_stdSimplex_of_zero_sum_sqDist_nonpos e hneg
      exact ⟨Fintype.card Y - 1, f, hf⟩
    · have : IsEmpty Y := not_nonempty_iff.mp hY
      exact ⟨0, isEmptyElim, Isometry.of_dist_eq fun y ↦ isEmptyElim y⟩

/-- Equivalence between finite-dimensional Euclidean isometric embeddability of a finite metric
space `Y` and `TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2)`. -/
theorem isometry_euclideanSpace_iff_isConditionallyNegDef_dist_sq (Y : Type*)
    [MetricSpace Y] [Finite Y] :
    (∃ (d : ℕ) (f : Y → EuclideanSpace ℝ (Fin d)), Isometry f) ↔
      TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2) := by
  cases nonempty_fintype Y
  constructor
  · rintro ⟨_, _, hf⟩
    exact isConditionallyNegDef_dist_sq_of_isometry_innerProduct hf
  · intro hcnd
    exact (isometry_euclideanSpace_iff_negType_sqDist Y).mpr fun _ hc ↦ hcnd.sum_nonpos id hc

/-- **Section 6.3 unsquared-vs-squared distance comparison (`FourPointStar`)**:
1. Isometric embeddability into `EuclideanSpace ℝ (Fin d)` implies conditional negative definiteness
   of both `dist ^ 2` and `dist`;
2. On `FourPointStar` ($K_{1,3}$), the literal unsquared distance matrix
   `D_star = Matrix.of fun i j ↦ dist ⟨i⟩ ⟨j⟩` satisfies `(NEG)` for all zero-sum `c : Fin 4 → ℝ`;
3. The unique symmetric bilinear form `B_star = inducedBilinForm (stdSimplexBasis 3) D_star` on
   `Fin 3 → ℝ` satisfies `sqDistMatrix B_star (stdSimplexVertices 3) = D_star` and is positive
   semidefinite, yielding a Euclidean realization of `√(dist x y)` in `EuclideanSpace ℝ (Fin 3)`;
4. Nevertheless, `FourPointStar` admits no isometric embedding into any
   `EuclideanSpace ℝ (Fin d)` and fails conditional negative definiteness for `dist ^ 2`. -/
theorem sec63_literal_unsquared_counterexample :
    let D_star : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ dist (⟨i⟩ : FourPointStar) ⟨j⟩
    let B_star : LinearMap.BilinForm ℝ (Fin 3 → ℝ) := inducedBilinForm (stdSimplexBasis 3) D_star
    (∀ {Y : Type*} [PseudoMetricSpace Y] {d : ℕ} {f : Y → EuclideanSpace ℝ (Fin d)},
      Isometry f →
        TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2) ∧
          TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂)) ∧
    (∀ c : Fin 4 → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * D_star i j ≤ 0) ∧
    (B_star.IsPosSemidef ∧ sqDistMatrix B_star (stdSimplexVertices 3) = D_star ∧
      ∃ g : FourPointStar → EuclideanSpace ℝ (Fin 3),
        ∀ x y, ‖g x - g y‖ ^ 2 = dist x y) ∧
    (¬ ∃ (d : ℕ) (f : FourPointStar → EuclideanSpace ℝ (Fin d)), Isometry f) ∧
    ¬ TauCeti.IsConditionallyNegDef (fun x y : FourPointStar ↦ dist x y ^ 2) := by
  intro D_star B_star
  have hD_symm : D_star.IsSymm := by
    ext i j
    simp [D_star, dist_comm]
  have hD_diag : ∀ i : Fin 4, D_star i i = 0 := fun i ↦ by simp [D_star]
  have hneg : ∀ c : Fin 4 → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * D_star i j ≤ 0 :=
    fun _ hc ↦ fin_sum_mul_dist_fourPointStar_nonpos hc
  have hB_nonneg : ∀ v : Fin 3 → ℝ, 0 ≤ B_star v v := by
    have hiff := inducedBilinForm_sqNorm_nonneg_iff_zero_sum_nonpos (stdSimplexBasis 3) D_star
    simpa only [sqNorm_apply] using hiff.mpr hneg
  have hB_psd : B_star.IsPosSemidef := ⟨isSymm_inducedBilinForm (stdSimplexBasis 3) hD_symm,
    ⟨hB_nonneg⟩⟩
  have hB_mat : sqDistMatrix B_star (stdSimplexVertices 3) = D_star := by
    have hfun : (⇑(stdSimplexBasis 3) : Fin 4 → Fin 3 → ℝ) = stdSimplexVertices 3 :=
      funext (stdSimplexBasis_apply 3)
    simpa only [hfun] using sqDistMatrix_inducedBilinForm (stdSimplexBasis 3) hD_symm hD_diag
  obtain ⟨L, hL⟩ := exists_linearMap_euclideanSpace_eq_of_isPosSemidef hB_psd
  have hsqrt : ∃ g : FourPointStar → EuclideanSpace ℝ (Fin 3),
      ∀ x y, ‖g x - g y‖ ^ 2 = dist x y := by
    refine ⟨fun x ↦ L (stdSimplexVertices 3 x.val), fun x y ↦ ?_⟩
    rw [← map_sub, ← real_inner_self_eq_norm_sq, hL]
    have hentry := congrFun (congrFun hB_mat x.val) y.val
    rw [sqDistMatrix_apply] at hentry
    exact hentry
  exact ⟨fun hf ↦ isConditionallyNegDef_dist_of_isometry_innerProduct hf, hneg,
    ⟨hB_psd, hB_mat, hsqrt⟩, not_exists_isometry_euclideanSpace_fourPointStar,
    not_isConditionallyNegDef_dist_sq_fourPointStar⟩

/-- Direct disproof of the literal unsquared negative-type equivalence in Section 6.3
(`BaryProduct.tex`, lines 409–414): `FourPointStar` ($K_{1,3}$) satisfies
`∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ≤ 0` for every zero-sum `c`, yet admits no isometric
embedding into any finite-dimensional Euclidean space. -/
theorem not_sec63_literal_unsquared_iff :
    ¬ ∀ (Y : Type) [MetricSpace Y] [Fintype Y],
      (∃ (d : ℕ) (f : Y → EuclideanSpace ℝ (Fin d)), Isometry f) ↔
        ∀ c : Y → ℝ, ∑ y, c y = 0 → ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ≤ 0 := by
  intro h
  exact not_exists_isometry_euclideanSpace_fourPointStar
    ((h FourPointStar).mpr fun _ hc ↦ sum_mul_dist_fourPointStar_nonpos hc)

end EuclideanEmbeddability

/-! ### 2. Sturm Nonnegative Curvature via Vertex-to-Opposite-Face Vectors (Section 6.4) -/

section SturmOppositeFace

/-- **Geometric characterization of Sturm nonnegative curvature via `inducedBilinForm`
(Section 6.4)**: for any finite pseudo-metric space `Y` and any affine basis `b : AffineBasis Y ℝ M`
of a real module `M`, `IsSturmNonnegCurv Y` holds if and only if for every vertex `i₀ : Y`
and every point `p` in the convex hull of the opposite face `{b j | j ≠ i₀}`, the vector `b i₀ - p`
has nonnegative squared norm under `inducedBilinForm b (sqDistKernelMatrix id)`. -/
theorem isSturmNonnegCurv_iff_nonneg_vertex_to_opposite_face {Y M : Type*} [PseudoMetricSpace Y]
    [Fintype Y] [AddCommGroup M] [Module ℝ M] (b : AffineBasis Y ℝ M) :
    IsSturmNonnegCurv Y ↔
      ∀ (i₀ : Y) (p : M),
        p ∈ convexHull ℝ (Set.range fun j : {j : Y // j ≠ i₀} ↦ b j) →
          0 ≤ sqNorm (inducedBilinForm b (sqDistKernelMatrix id)) (b i₀ - p) := by
  classical
  let B := inducedBilinForm b (sqDistKernelMatrix (id : Y → Y))
  have hB_symm : B.IsSymm := isSymm_inducedBilinForm b (isSymm_sqDistKernelMatrix id)
  have hB_mat : sqDistMatrix B b = sqDistKernelMatrix (id : Y → Y) :=
    sqDistMatrix_inducedBilinForm b (isSymm_sqDistKernelMatrix id) (sqDistKernelMatrix_diag id)
  rw [isSturmNonnegCurv_fintype_iff]
  constructor
  · intro hSturm i₀ p hp
    rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at hp
    obtain ⟨s, w, hw₀, hw₁, hp_eq⟩ := hp
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hp_eq
    let t : Y → ℝ := fun y ↦ ∑ j ∈ s, if j.1 = y then w j else 0
    have ht_zero : t i₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
    have ht_nonneg (y : Y) : 0 ≤ t y :=
      Finset.sum_nonneg fun j hj ↦ by split_ifs <;> [exact hw₀ j hj; exact le_rfl]
    have ht_sum : ∑ y, t y = 1 := by
      simp_rw [t]
      rw [Finset.sum_comm]
      simp [hw₁]
    have ht_bary : IsNormBaryCoords b p t := by
      rw [isNormBaryCoords_iff]
      refine ⟨ht_sum, ?_⟩
      rw [← hp_eq]
      simp_rw [t, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hite (y : Y) : (if j.1 = y then w j else 0) • b y =
          if j.1 = y then w j • b y else 0 := by
        split_ifs <;> simp
      simp_rw [hite]
      simp
    let c : Y → ℝ := t - Pi.single i₀ 1
    have hc_disp : IsDispVector b (p - b i₀) c :=
      ht_bary.sub_isDispVector (isNormBaryCoords_single b i₀)
    have hc_sum : ∑ y, c y = 0 := hc_disp.sum_eq_zero
    have hc_uniq : ∃! y₀ : Y, c y₀ < 0 := by
      refine ⟨i₀, by simp [c, ht_zero], fun y hy ↦ ?_⟩
      by_contra hne
      have hcy : 0 ≤ c y := by
        simp only [c, Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero]
        exact ht_nonneg y
      linarith
    have hquad_le := hSturm c hc_sum hc_uniq
    have hbsp := theorem_bsp_eq_neg_half_mul hB_symm hc_disp hc_disp
    rw [hB_mat, dotProduct_mulVec_eq_sum] at hbsp
    simp only [sqDistKernelMatrix_apply, id_eq] at hbsp
    rw [sqNorm_apply, bilin_sub_comm B (b i₀) p, hbsp]
    linarith
  · intro hface c hc_sum ⟨i₀, hi₀_neg, hi₀_uniq⟩
    have : Nonempty Y := ⟨i₀⟩
    have hc_nonneg : ∀ y ≠ i₀, 0 ≤ c y := fun y hy ↦
      not_lt.mp fun hlt ↦ hy (hi₀_uniq y hlt)
    let s : ℝ := -c i₀
    have hs_pos : 0 < s := neg_pos.mpr hi₀_neg
    have hs_ne : s ≠ 0 := hs_pos.ne'
    let w : {j : Y // j ≠ i₀} → ℝ := fun j ↦ c j.1 / s
    have hw₀ (j : {j : Y // j ≠ i₀}) : 0 ≤ w j := div_nonneg (hc_nonneg j.1 j.2) hs_pos.le
    have hrest_sum : ∑ j : {j : Y // j ≠ i₀}, c j.1 = s := by
      have herase : c i₀ + ∑ y ∈ Finset.univ.erase i₀, c y = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hc_sum]
      have hsub : (∑ j : {j : Y // j ≠ i₀}, c j.1) = ∑ y ∈ Finset.univ.erase i₀, c y := by
        rw [← Finset.sum_subtype (Finset.univ.erase i₀)
          (fun y ↦ by simp [Finset.mem_erase]) c]
      linarith
    have hw₁ : ∑ j : {j : Y // j ≠ i₀}, w j = 1 := by
      simp_rw [w, div_eq_mul_inv, ← Finset.sum_mul, hrest_sum, mul_inv_cancel₀ hs_ne]
    let p : M := ∑ j : {j : Y // j ≠ i₀}, w j • b j.1
    have hp_mem : p ∈ convexHull ℝ (Set.range fun j : {j : Y // j ≠ i₀} ↦ b j) := by
      rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
      refine ⟨Finset.univ, w, fun j _ ↦ hw₀ j, hw₁, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁]
    have hnonneg := hface i₀ p hp_mem
    have hc_vec : ∑ y : Y, c y • b y = (-s) • (b i₀ - p) := by
      have hsplit : (∑ y : Y, c y • b y) =
          c i₀ • b i₀ + ∑ y ∈ Finset.univ.erase i₀, c y • b y :=
        (Finset.add_sum_erase _ (fun y ↦ c y • b y) (Finset.mem_univ i₀)).symm
      have hsub : (∑ j : {j : Y // j ≠ i₀}, c j.1 • b j.1) =
          ∑ y ∈ Finset.univ.erase i₀, c y • b y := by
        rw [← Finset.sum_subtype (Finset.univ.erase i₀)
          (fun y ↦ by simp [Finset.mem_erase]) (fun y ↦ c y • b y)]
      have hsp : s • p = ∑ j : {j : Y // j ≠ i₀}, c j.1 • b j.1 := by
        simp_rw [p, Finset.smul_sum, smul_smul, w, mul_div_cancel₀ _ hs_ne]
      rw [hsplit, ← hsub, ← hsp]
      dsimp only [s]
      rw [neg_neg, smul_sub, neg_smul]
      abel
    have hc_disp : IsDispVector b ((-s) • (b i₀ - p)) c :=
      isDispVector_iff_sum_eq_zero_and_sum_smul.mpr ⟨hc_sum, hc_vec⟩
    have hbsp := theorem_bsp_eq_neg_half_mul hB_symm hc_disp hc_disp
    rw [hB_mat, dotProduct_mulVec_eq_sum] at hbsp
    simp only [sqDistKernelMatrix_apply, id_eq] at hbsp
    have hsmul : B ((-s) • (b i₀ - p)) ((-s) • (b i₀ - p)) =
        (-s) ^ 2 * sqNorm B (b i₀ - p) := by
      simpa only [sqNorm_apply] using sqNorm_smul B (-s) (b i₀ - p)
    have hprod_nonneg : 0 ≤ (-s) ^ 2 * sqNorm B (b i₀ - p) :=
      mul_nonneg (sq_nonneg (-s)) hnonneg
    linarith

/-- **Standard-simplex specialization of Section 6.4**: for any pseudo-metric space `Y` equipped
with a bijection `e : Fin (k + 1) ≃ Y`, `IsSturmNonnegCurv Y` holds if and only if every
vector from a vertex `stdSimplexVertices k i₀` to the opposite face in `Fin k → ℝ` has nonnegative
squared norm under `inducedBilinForm (stdSimplexBasis k) (sqDistKernelMatrix e)`. -/
theorem isSturmNonnegCurv_iff_nonneg_stdSimplex_opposite_face {Y : Type*} [PseudoMetricSpace Y]
    {k : ℕ} (e : Fin (k + 1) ≃ Y) :
    IsSturmNonnegCurv Y ↔
      ∀ (i₀ : Fin (k + 1)) (p : Fin k → ℝ),
        p ∈ convexHull ℝ (Set.range fun j : {j : Fin (k + 1) // j ≠ i₀} ↦
            stdSimplexVertices k j) →
          0 ≤ sqNorm (inducedBilinForm (stdSimplexBasis k) (sqDistKernelMatrix e))
            (stdSimplexVertices k i₀ - p) := by
  let instFinY : Fintype Y := Fintype.ofEquiv (Fin (k + 1)) e
  let bY : AffineBasis Y ℝ (Fin k → ℝ) := (stdSimplexBasis k).reindex e
  rw [isSturmNonnegCurv_iff_nonneg_vertex_to_opposite_face bY]
  have hB_eq : inducedBilinForm bY (sqDistKernelMatrix id) =
      inducedBilinForm (stdSimplexBasis k) (sqDistKernelMatrix e) := by
    apply eq_inducedBilinForm_of_sqDistMatrix_eq (stdSimplexBasis k)
      (isSymm_inducedBilinForm bY (isSymm_sqDistKernelMatrix id))
    ext i j
    have hmat := congrFun (congrFun
      (sqDistMatrix_inducedBilinForm bY (isSymm_sqDistKernelMatrix id)
        (sqDistKernelMatrix_diag id)) (e i)) (e j)
    have hbY (r : Fin (k + 1)) : bY (e r) = stdSimplexBasis k r := by simp [bY]
    rw [sqDistMatrix_apply, hbY i, hbY j, sqDistKernelMatrix_apply] at hmat
    rw [sqDistMatrix_apply, sqDistKernelMatrix_apply]
    exact hmat
  have hrange (i₀ : Fin (k + 1)) :
      (Set.range fun j : {j : Fin (k + 1) // j ≠ i₀} ↦ stdSimplexVertices k j) =
        Set.range fun j : {j : Y // j ≠ e i₀} ↦ bY j := by
    ext q
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨e j, fun heq ↦ hj (e.injective heq)⟩, by simp [bY]⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      refine ⟨⟨e.symm y, fun heq ↦ hy ?_⟩, by simp [bY]⟩
      rw [← heq, e.apply_symm_apply]
  rw [hB_eq]
  constructor
  · intro h i₀ p hp
    rw [hrange i₀] at hp
    have hvtx : stdSimplexVertices k i₀ = bY (e i₀) := by simp [bY]
    exact hvtx ▸ h (e i₀) p hp
  · intro h y₀ p hp
    have hy₀ : e (e.symm y₀) = y₀ := e.apply_symm_apply y₀
    rw [← hy₀, ← hrange (e.symm y₀)] at hp
    have hvtx : bY y₀ = stdSimplexVertices k (e.symm y₀) := by simp [bY]
    exact hvtx ▸ h (e.symm y₀) p hp

/-- **Universal three-point opposite-edge nonnegativity**: for any three points `y : Fin 3 → Y` in
any pseudo-metric space `Y`, every vector from a vertex `stdSimplexVertices 2 i₀` to the opposite
edge of `stdSimplexVertices 2` in `Fin 2 → ℝ` has nonnegative squared norm under
`inducedBilinForm (stdSimplexBasis 2) (sqDistKernelMatrix y)`. -/
theorem nonneg_vertex_to_opposite_edge_of_fin_three {Y : Type*} [PseudoMetricSpace Y]
    (y : Fin 3 → Y) (i₀ : Fin 3) (p : Fin 2 → ℝ)
    (hp : p ∈ convexHull ℝ (Set.range fun j : {j : Fin 3 // j ≠ i₀} ↦ stdSimplexVertices 2 j)) :
    0 ≤ sqNorm (inducedBilinForm (stdSimplexBasis 2) (sqDistKernelMatrix y))
      (stdSimplexVertices 2 i₀ - p) := by
  let b := stdSimplexBasis 2
  let B := inducedBilinForm b (sqDistKernelMatrix y)
  have hB_symm : B.IsSymm := isSymm_inducedBilinForm b (isSymm_sqDistKernelMatrix y)
  have hB_mat : sqDistMatrix B b = sqDistKernelMatrix y :=
    sqDistMatrix_inducedBilinForm b (isSymm_sqDistKernelMatrix y) (sqDistKernelMatrix_diag y)
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at hp
  obtain ⟨s, w, _, hw₁, hp_eq⟩ := hp
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hp_eq
  let j₁ : Fin 3 := i₀ + 1
  let j₂ : Fin 3 := i₀ + 2
  have hj_exhaust : ∀ j : {j : Fin 3 // j ≠ i₀}, j.1 = j₁ ∨ j.1 = j₂ := by
    rintro ⟨j, hj⟩
    revert hj
    fin_cases i₀ <;> fin_cases j <;> decide
  let t : ℝ := ∑ j ∈ s, if j.1 = j₁ then w j else 0
  have h1mt : 1 - t = ∑ j ∈ s, if j.1 = j₂ then w j else 0 := by
    have hsplit : ∀ j ∈ s,
        w j = (if j.1 = j₁ then w j else 0) + (if j.1 = j₂ then w j else 0) := by
      intro j _
      rcases hj_exhaust j with h1 | h2
      · have hne12 : j₁ ≠ j₂ := by fin_cases i₀ <;> decide
        simp [h1, hne12]
      · have hne21 : j₂ ≠ j₁ := by fin_cases i₀ <;> decide
        simp [h2, hne21]
    have hsum := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, hw₁] at hsum
    linarith
  have hp_comb : p = t • b j₁ + (1 - t) • b j₂ := by
    rw [← hp_eq, h1mt]
    simp_rw [t, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hj_exhaust j with h1 | h2
    · have hne12 : j₁ ≠ j₂ := by fin_cases i₀ <;> decide
      simp [h1, hne12, b]
    · have hne21 : j₂ ≠ j₁ := by fin_cases i₀ <;> decide
      simp [h2, hne21, b]
  have hvec : b i₀ - p = t • (b i₀ - b j₁) + (1 - t) • (b i₀ - b j₂) := by
    rw [hp_comb, smul_sub, smul_sub]
    have hsum1 : t • b i₀ + (1 - t) • b i₀ = b i₀ := by
      rw [← add_smul, add_sub_cancel, one_smul]
    calc
      b i₀ - (t • b j₁ + (1 - t) • b j₂) =
          (t • b i₀ + (1 - t) • b i₀) - (t • b j₁ + (1 - t) • b j₂) := by rw [hsum1]
      _ = (t • b i₀ - t • b j₁) + ((1 - t) • b i₀ - (1 - t) • b j₂) := by abel
  have hd (k l : Fin 3) : B (b k - b l) (b k - b l) = dist (y k) (y l) ^ 2 := by
    have hentry := congrFun (congrFun hB_mat k) l
    rw [sqDistMatrix_apply, sqDistKernelMatrix_apply] at hentry
    exact hentry
  have hcross : B (b i₀ - b j₁) (b i₀ - b j₂) =
      (dist (y i₀) (y j₁) ^ 2 + dist (y i₀) (y j₂) ^ 2 - dist (y j₁) (y j₂) ^ 2) / 2 := by
    have hpol := two_mul_apply_eq hB_symm (b i₀ - b j₁) (b i₀ - b j₂)
    have hsub : (b i₀ - b j₁) - (b i₀ - b j₂) = b j₂ - b j₁ := by abel
    rw [sqNorm_apply, sqNorm_apply, sqNorm_apply, hsub, hd i₀ j₁, hd i₀ j₂, hd j₂ j₁,
      dist_comm (y j₂) (y j₁)] at hpol
    linarith
  have hexp : sqNorm B (b i₀ - p) =
      t * dist (y i₀) (y j₁) ^ 2 + (1 - t) * dist (y i₀) (y j₂) ^ 2 -
        (1 / 2 : ℝ) * (2 * t * (1 - t) * dist (y j₁) (y j₂) ^ 2) := by
    rw [sqNorm_apply, hvec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB_symm.eq (b i₀ - b j₂) (b i₀ - b j₁), hd i₀ j₁, hd i₀ j₂, hcross]
    ring
  have hsturm := three_point_sturm_of_pseudoMetric (y j₁) (y j₂) (y i₀) t
  simp only [b, stdSimplexBasis_apply] at hexp
  linarith

/-- Positive Section 6.4 witness on `euclidTri`: `euclidTri` forms an affine basis of
`EuclideanSpace ℝ (Fin 2)` whose induced bilinear form from `sqDistKernelMatrix euclidTri` equals
`innerₗ`, every vertex-to-opposite-face vector has nonnegative squared norm, and the vector from
vertex `0` to the midpoint `(1 / 2) • (euclidTri 1 + euclidTri 2)` has squared norm `1 / 2`. -/
theorem sturm_euclidTri_opposite_face_nonneg :
    let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      AffineBasis.mk euclidTri affineIndependent_euclidTri affineSpan_euclidTri_eq_top
    let B := inducedBilinForm b (sqDistKernelMatrix euclidTri)
    let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (euclidTri 1 + euclidTri 2)
    B = innerₗ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ (i₀ : Fin 3) (p : EuclideanSpace ℝ (Fin 2)),
        p ∈ convexHull ℝ (Set.range fun j : {j : Fin 3 // j ≠ i₀} ↦ b j) →
          0 ≤ sqNorm B (b i₀ - p)) ∧
      mid ∈ convexHull ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ b j) ∧
      sqNorm B (b 0 - mid) = 1 / 2 := by
  intro b B mid
  have hB_eq : B = innerₗ (EuclideanSpace ℝ (Fin 2)) := by
    symm
    apply eq_inducedBilinForm_of_sqDistMatrix_eq b
      ⟨fun u v ↦ by simp [real_inner_comm]⟩
    ext i j
    rw [sqDistMatrix_innerₗ_eq_dist_sq, sqDistKernelMatrix_apply]
    rfl
  have hnonneg : ∀ (i₀ : Fin 3) (p : EuclideanSpace ℝ (Fin 2)),
      p ∈ convexHull ℝ (Set.range fun j : {j : Fin 3 // j ≠ i₀} ↦ b j) →
        0 ≤ sqNorm B (b i₀ - p) := by
    intro i₀ p _
    rw [hB_eq, sqNorm_innerₗ]
    exact sq_nonneg _
  have hmid_mem : mid ∈ convexHull ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ b j) := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 2, inferInstance, ![1 / 2, 1 / 2], ![euclidTri 1, euclidTri 2], ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
    · intro r
      fin_cases r
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
    · rw [Fin.sum_univ_two]
      simp [mid, smul_add]
  have hb0 : b 0 = euclidTri 0 := rfl
  have hmid_sq : sqNorm B (b 0 - mid) = 1 / 2 := by
    rw [hB_eq, hb0, sqNorm_apply, innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [mid, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      euclidTri_zero, euclidTri_one, euclidTri_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  exact ⟨hB_eq, hnonneg, hmid_mem, hmid_sq⟩

/-- Negative Section 6.4 witness on `FourPointStar` ($K_{1,3}$): Sturm nonnegative curvature
fails, the face barycenter `p_opp = ![1 / 3, 1 / 3, 1 / 3]` lies in the convex hull of the three
leaf vertices `{stdSimplexVertices 3 j | j ≠ 0}`, and the induced symmetric bilinear form evaluates
on the hub-to-opposite-face vector `stdSimplexVertices 3 0 - p_opp` to `-(1 / 3 : ℝ) < 0`. -/
theorem sturm_fourPointStar_opposite_face_neg :
    let B := inducedBilinForm (stdSimplexBasis 3)
      (sqDistKernelMatrix FourPointStar.equivFin4.symm)
    let p_opp : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    ¬ IsSturmNonnegCurv FourPointStar ∧
      p_opp ∈ convexHull ℝ (Set.range fun j : {j : Fin 4 // j ≠ 0} ↦ stdSimplexVertices 3 j) ∧
      sqNorm B (stdSimplexVertices 3 0 - p_opp) = -(1 / 3 : ℝ) := by
  intro B p_opp
  have hv1 : stdSimplexVertices 3 1 = ![1, 0, 0] := by
    change stdSimplexVertices 3 (Fin.succ 0) = _
    rw [stdSimplexVertices_succ]
    ext k; fin_cases k <;> rfl
  have hv2 : stdSimplexVertices 3 2 = ![0, 1, 0] := by
    change stdSimplexVertices 3 (Fin.succ 1) = _
    rw [stdSimplexVertices_succ]
    ext k; fin_cases k <;> rfl
  have hv3 : stdSimplexVertices 3 3 = ![0, 0, 1] := by
    change stdSimplexVertices 3 (Fin.succ 2) = _
    rw [stdSimplexVertices_succ]
    ext k; fin_cases k <;> rfl
  have hp_mem : p_opp ∈
      convexHull ℝ (Set.range fun j : {j : Fin 4 // j ≠ 0} ↦ stdSimplexVertices 3 j) := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 3, inferInstance, ![1 / 3, 1 / 3, 1 / 3],
      fun r ↦ stdSimplexVertices 3 r.succ, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · intro r; exact ⟨⟨r.succ, Fin.succ_ne_zero r⟩, rfl⟩
    · ext k
      rw [Fin.sum_univ_three]
      change ((![1 / 3, 1 / 3, 1 / 3] 0 • stdSimplexVertices 3 1 +
          ![1 / 3, 1 / 3, 1 / 3] 1 • stdSimplexVertices 3 2 +
          ![1 / 3, 1 / 3, 1 / 3] 2 • stdSimplexVertices 3 3) : Fin 3 → ℝ) k = p_opp k
      rw [hv1, hv2, hv3]
      fin_cases k <;> norm_num [p_opp]
  have hdisp : IsDispVector (stdSimplexBasis 3) (stdSimplexVertices 3 0 - p_opp)
      ![1, -(1 / 3 : ℝ), -(1 / 3 : ℝ), -(1 / 3 : ℝ)] := by
    rw [isDispVector_iff_sum_eq_zero_and_sum_smul]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num, ?_⟩
    ext k
    rw [Fin.sum_univ_four]
    simp only [stdSimplexBasis_apply, stdSimplexVertices_zero, hv1, hv2, hv3, p_opp]
    fin_cases k <;> norm_num
  have hB_symm : B.IsSymm :=
    isSymm_inducedBilinForm (stdSimplexBasis 3)
      (isSymm_sqDistKernelMatrix FourPointStar.equivFin4.symm)
  have hB_mat : sqDistMatrix B (stdSimplexBasis 3) =
      sqDistKernelMatrix FourPointStar.equivFin4.symm :=
    sqDistMatrix_inducedBilinForm (stdSimplexBasis 3)
      (isSymm_sqDistKernelMatrix FourPointStar.equivFin4.symm)
      (sqDistKernelMatrix_diag FourPointStar.equivFin4.symm)
  have hsq : sqNorm B (stdSimplexVertices 3 0 - p_opp) = -(1 / 3 : ℝ) := by
    rw [sqNorm_apply, theorem_bsp_eq_neg_half_mul hB_symm hdisp hdisp, hB_mat,
      dotProduct_mulVec_eq_sum]
    simp only [sqDistKernelMatrix_apply, FourPointStar.equivFin4_symm_apply,
      fourPointStar_dist_def, FourPointStar.ext_iff]
    repeat rw [Fin.sum_univ_four]
    norm_num
  exact ⟨not_isSturmNonnegCurv_fourPointStar, hp_mem, hsq⟩

end SturmOppositeFace

end Papers.arxiv_2212_11712
