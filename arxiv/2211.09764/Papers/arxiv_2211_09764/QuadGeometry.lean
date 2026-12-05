module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rauan Kaldybayev, "A generalization of
   Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem",
   arXiv:2211.09764 (v1), https://arxiv.org/abs/2211.09764v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09764.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadrilateral Geometry, Affine Reduction, and Affine Invariance

Coordinate characterizations, affine invariance, convexity, and simplicity results for planar
quadrilaterals on `Polygon (EuclideanSpace ℝ (Fin 2)) 4` for the formalization of
`arXiv:2211.09764v1`:

* Determinant criterion for collinearity of three planar points and Lemma 4.1
  (`exists_affineEquiv_stdQuad`), reducing any quadrilateral with no three collinear vertices to
  the normalized quadrilateral `stdQuad p`.
* Coordinate equations for the four extended sides of `stdQuad p`, characterizations of
  trapezoids, parallelograms, parallel diagonals, hidden vertices, third diagonal midpoint, and
  diagonal intersection.
* Characterizations of strict convexity (`IsStrictlyConvexQuad`), convex vertex position
  (`VerticesInConvexPosition`), and simplicity (`Polygon.IsSimple`) for `stdQuad p`, together with
  concrete bowtie and dart witnesses.
* Affine invariance of all quadrilateral predicates under invertible affine maps on
  `EuclideanSpace ℝ (Fin 2)`, plus the coordinate-swap affine equivalence `coordSwapEquiv`.

## Main declarations

* `Papers.arxiv_2211_09764.collinear_triple_iff_det_eq_zero`,
  `Papers.arxiv_2211_09764.exists_affineEquiv_stdQuad`.
* `Papers.arxiv_2211_09764.noThreeCollinear_stdQuad_iff`,
  `Papers.arxiv_2211_09764.extSide_stdQuad_zero`,
  `Papers.arxiv_2211_09764.extSide_stdQuad_one`,
  `Papers.arxiv_2211_09764.extSide_stdQuad_two`,
  `Papers.arxiv_2211_09764.extSide_stdQuad_three`,
  `Papers.arxiv_2211_09764.isTrapezoid_stdQuad_iff`,
  `Papers.arxiv_2211_09764.isParallelogram_stdQuad_iff`,
  `Papers.arxiv_2211_09764.hasParallelDiagonals_stdQuad_iff`.
* `Papers.arxiv_2211_09764.isHiddenVertex02_stdQuad_iff`,
  `Papers.arxiv_2211_09764.isHiddenVertex13_stdQuad_iff`,
  `Papers.arxiv_2211_09764.isThirdDiagMidpoint_stdQuad_iff`,
  `Papers.arxiv_2211_09764.diagInter_stdQuad_iff`.
* `Papers.arxiv_2211_09764.isStrictlyConvexQuad_stdQuad_iff`,
  `Papers.arxiv_2211_09764.verticesInConvexPosition_stdQuad_iff`,
  `Papers.arxiv_2211_09764.isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple_stdQuad`,
  `Papers.arxiv_2211_09764.isStrictlyConvexQuad_stdQuad_iff_pos_of_isSimple`,
  `Papers.arxiv_2211_09764.isSimple_stdQuad_of_strictlyConvex`.
* `Papers.arxiv_2211_09764.bowtieCounterexampleQuad`,
  `Papers.arxiv_2211_09764.not_isSimple_stdQuad_bowtie`,
  `Papers.arxiv_2211_09764.not_isStrictlyConvexQuad_stdQuad_bowtie`,
  `Papers.arxiv_2211_09764.verticesInConvexPosition_stdQuad_bowtie`,
  `Papers.arxiv_2211_09764.isSimple_stdQuad_dart`.
* `Papers.arxiv_2211_09764.extSide_map`,
  `Papers.arxiv_2211_09764.noThreeCollinear_map_iff`,
  `Papers.arxiv_2211_09764.isTrapezoid_map_iff`,
  `Papers.arxiv_2211_09764.isParallelogram_map_iff`,
  `Papers.arxiv_2211_09764.hasParallelDiagonals_map_iff`,
  `Papers.arxiv_2211_09764.isStrictlyConvexQuad_map_iff`,
  `Papers.arxiv_2211_09764.verticesInConvexPosition_map_iff`,
  `Papers.arxiv_2211_09764.passesThroughQuad_map_iff`,
  `Papers.arxiv_2211_09764.isHiddenVertex02_map_iff`,
  `Papers.arxiv_2211_09764.isHiddenVertex13_map_iff`,
  `Papers.arxiv_2211_09764.isThirdDiagMidpoint_map_iff`,
  `Papers.arxiv_2211_09764.coordSwapEquiv`.

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{lemma:affine reduction to angle quadrilateral}`: `exists_affineEquiv_stdQuad`.
* Coordinate inequalities and convexity/non-convexity case analysis in Theorems 3.1 and 3.3:
  `noThreeCollinear_stdQuad_iff`, `isTrapezoid_stdQuad_iff`, `hasParallelDiagonals_stdQuad_iff`,
  `isStrictlyConvexQuad_stdQuad_iff`, `verticesInConvexPosition_stdQuad_iff`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the paper-level errata note.
-/

public section

open scoped EuclideanGeometry Affine

namespace Papers.arxiv_2211_09764

/-! ### Private Coordinate and Affine Helpers -/

private lemma vec2_eq_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma finRotate4_0 : finRotate 4 0 = 1 := by decide
private lemma finRotate4_1 : finRotate 4 1 = 2 := by decide
private lemma finRotate4_2 : finRotate 4 2 = 3 := by decide
private lemma finRotate4_3 : finRotate 4 3 = 0 := by decide

private lemma mem_affineSpan_pair_iff_det_eq_zero {a b x : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) :
    x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    by_cases h0 : b 0 - a 0 ≠ 0
    · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      rw [vec2_eq_iff]
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · field_simp [h0]; ring
      · have h1 : (b 0 - a 0) * (x 1 - a 1) = (b 1 - a 1) * (x 0 - a 0) := sub_eq_zero.mp hdet
        field_simp [h0]
        linarith
    · push Not at h0
      have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        rw [vec2_eq_iff]
        constructor <;> linarith
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      rw [vec2_eq_iff]
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · have hx0 : (b 1 - a 1) * (x 0 - a 0) = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
        have hx0' : x 0 = a 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left h1)
        have hb0 : b 0 = a 0 := sub_eq_zero.mp h0
        rw [hb0, hx0']
        ring
      · field_simp [h1]; ring

private lemma vectorSpan_pair_eq_span (a b : EuclideanSpace ℝ (Fin 2)) :
    vectorSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) = Submodule.span ℝ {b - a} := by
  rw [vectorSpan_pair_rev, vsub_eq_sub]

private lemma finrank_direction_affineSpan_pair {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    Module.finrank ℝ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_eq_span]
  exact finrank_span_singleton (sub_ne_zero.mpr hab.symm)

private lemma span_singleton_eq_iff_det_eq_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Submodule.span ℝ {u} = Submodule.span ℝ {v} ↔ u 0 * v 1 - u 1 * v 0 = 0 := by
  constructor
  · intro heq
    have hmem : v ∈ Submodule.span ℝ {u} := heq ▸ Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨t, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    have hmem : v ∈ Submodule.span ℝ {u} := by
      rw [Submodule.mem_span_singleton]
      by_cases hu0 : u 0 ≠ 0
      · refine ⟨v 0 / u 0, ?_⟩
        rw [vec2_eq_iff]
        simp only [PiLp.smul_apply, smul_eq_mul]
        constructor
        · field_simp [hu0]
        · have hmul : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp hdet
          field_simp [hu0]
          linarith
      · push Not at hu0
        have hu1 : u 1 ≠ 0 := by
          intro h1; apply hu; rw [vec2_eq_iff]; exact ⟨hu0, h1⟩
        have hv0 : v 0 = 0 := by
          have : u 1 * v 0 = 0 := by rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
          exact (mul_eq_zero.mp this).resolve_left hu1
        refine ⟨v 1 / u 1, ?_⟩
        rw [vec2_eq_iff]
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨by rw [hu0, hv0, mul_zero], by field_simp [hu1]⟩
    have hle : Submodule.span ℝ {v} ≤ Submodule.span ℝ {u} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hv, finrank_span_singleton hu])).symm

private lemma areParallelLines_affineSpan_pair_iff {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hcd : c ≠ d) :
    AreParallelLines
        (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
        (affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) = 0 := by
  let S₁ := affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))
  let S₂ := affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2)))
  have hne₁ : (S₁ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨a, subset_affineSpan ℝ _ (by simp)⟩
  have hne₂ : (S₂ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨c, subset_affineSpan ℝ _ (by simp)⟩
  rw [areParallelLines_iff]
  constructor
  · rintro ⟨T₁, T₂, -, -, hT₁, hT₂, hpar⟩
    have heq₁ : T₁ = S₁ := SetLike.coe_injective hT₁
    have heq₂ : T₂ = S₂ := SetLike.coe_injective hT₂
    subst heq₁ heq₂
    have hdir : S₁.direction = S₂.direction :=
      (AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mp hpar).1
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_eq_span,
      vectorSpan_pair_eq_span] at hdir
    exact (span_singleton_eq_iff_det_eq_zero (sub_ne_zero.mpr hab.symm)
      (sub_ne_zero.mpr hcd.symm)).mp hdir
  · intro hdet
    refine ⟨S₁, S₂, finrank_direction_affineSpan_pair hab, finrank_direction_affineSpan_pair hcd,
      rfl, rfl, ?_⟩
    rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
    have hnb₁ : S₁ ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot S₁).mp hne₁
    have hnb₂ : S₂ ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot S₂).mp hne₂
    refine ⟨?_, by simp [hnb₁, hnb₂]⟩
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_eq_span,
      vectorSpan_pair_eq_span]
    exact (span_singleton_eq_iff_det_eq_zero (sub_ne_zero.mpr hab.symm)
      (sub_ne_zero.mpr hcd.symm)).mpr hdet

private lemma areParallelLines_image_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    AreParallelLines (φ '' L₁) (φ '' L₂) ↔ AreParallelLines L₁ L₂ := by
  have fwd : ∀ (ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (A B : Set (EuclideanSpace ℝ (Fin 2))),
      AreParallelLines A B → AreParallelLines (ψ '' A) (ψ '' B) := by
    intro ψ A B h
    rcases areParallelLines_iff.mp h with ⟨S₁, S₂, h1, h2, hS₁, hS₂, hpar⟩
    rw [areParallelLines_iff]
    refine ⟨S₁.map ψ.toAffineMap, S₂.map ψ.toAffineMap, ?_, ?_, ?_, ?_, ?_⟩
    · rw [AffineSubspace.map_direction]; exact (ψ.linear.finrank_map_eq S₁.direction).trans h1
    · rw [AffineSubspace.map_direction]; exact (ψ.linear.finrank_map_eq S₂.direction).trans h2
    · rw [AffineSubspace.coe_map, hS₁]; rfl
    · rw [AffineSubspace.coe_map, hS₂]; rfl
    · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot] at hpar ⊢
      refine ⟨by rw [AffineSubspace.map_direction, AffineSubspace.map_direction, hpar.1], ?_⟩
      simp only [AffineSubspace.map_eq_bot_iff]
      exact hpar.2
  refine ⟨fun h ↦ ?_, fwd φ L₁ L₂⟩
  have h' := fwd φ.symm (φ '' L₁) (φ '' L₂) h
  simpa [Set.image_image] using h'

private lemma mem_convexHull_triple_iff {a b c x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r + s + t = 1 ∧ r • a + s • b + t • c = x := by
  constructor
  · intro hx
    rw [convexHull_insert (Set.insert_nonempty b {c}), convexHull_pair, mem_convexJoin] at hx
    rcases hx with ⟨a', ha', y, hy, hxy⟩
    rw [Set.mem_singleton_iff.mp ha'] at hxy
    rcases hy with ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩
    rcases hxy with ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
    refine ⟨r₁, r₂ * s₁, r₂ * s₂, hr₁, mul_nonneg hr₂ hs₁, mul_nonneg hr₂ hs₂, by nlinarith, ?_⟩
    rw [smul_add, smul_smul, smul_smul, add_assoc]
  · rintro ⟨r, s, t, hr, hs, ht, hrst, rfl⟩
    by_cases hst : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      have hr1 : r = 1 := by linarith
      rw [hr1, hs0, ht0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact subset_convexHull ℝ _ (by simp)
    · have hst_pos : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hst)
      rw [convexHull_insert (Set.insert_nonempty b {c}), convexHull_pair, mem_convexJoin]
      refine ⟨a, rfl, (s / (s + t)) • b + (t / (s + t)) • c, ?_, ?_⟩
      · exact ⟨s / (s + t), t / (s + t), div_nonneg hs hst_pos.le, div_nonneg ht hst_pos.le,
          by field_simp [hst], rfl⟩
      · refine ⟨r, s + t, hr, hst_pos.le, by linarith, ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ s hst, mul_div_cancel₀ t hst,
          add_assoc]

/-! ### Collinearity and Affine Reduction (Lemma 4.1) -/

/-- Three planar points are collinear if and only if the $2 \times 2$ determinant of the
displacement vectors vanishes. -/
theorem collinear_triple_iff_det_eq_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rw [← not_iff_not, ← affineIndependent_iff_not_collinear_set,
    ← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
  simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]

/-- **Lemma 4.1** (`lemma:affine reduction to angle quadrilateral`): every quadrilateral with no
three collinear vertices can be mapped by an invertible affine transformation to `stdQuad p` for
some $p \in \mathbb{R}^2$. -/
theorem exists_affineEquiv_stdQuad {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : NoThreeCollinear Q) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2)), Q.map φ.toAffineMap = stdQuad p := by
  let u : EuclideanSpace ℝ (Fin 2) := Q 1 - Q 0
  let v : EuclideanSpace ℝ (Fin 2) := Q 3 - Q 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![u 0, v 0], ![u 1, v 1]]
  have hdet : B.det ≠ 0 := by
    have hnc := (noThreeCollinear_iff.mp hQ) 0 1 3 (by decide) (by decide) (by decide)
    rw [collinear_triple_iff_det_eq_zero] at hnc
    intro hB
    apply hnc
    rw [Matrix.det_fin_two] at hB
    simp only [B, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply] at hB
    linarith
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let lin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofLinearMap B⁻¹.toEuclideanLin B.toEuclideanLin
      (by
        ext x i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
          Matrix.one_mulVec])
      (by
        ext x i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
          Matrix.one_mulVec])
  let φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ (-Q 0)).trans lin.toAffineEquiv
  have hφ_symm : ∀ y : EuclideanSpace ℝ (Fin 2), φ.symm y = B.toEuclideanLin y + Q 0 := by
    intro y
    change (B.toEuclideanLin y) - (-Q 0) = B.toEuclideanLin y + Q 0
    abel
  have h0 : φ (Q 0) = !₂[(0 : ℝ), 0] := by
    apply φ.symm.injective
    rw [φ.symm_apply_apply, hφ_symm, vec2_eq_iff]
    change Q 0 0 = (WithLp.toLp 2 (B.mulVec !₂[(0 : ℝ), 0].ofLp)) 0 + Q 0 0 ∧
      Q 0 1 = (WithLp.toLp 2 (B.mulVec !₂[(0 : ℝ), 0].ofLp)) 1 + Q 0 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : φ (Q 1) = !₂[(1 : ℝ), 0] := by
    apply φ.symm.injective
    rw [φ.symm_apply_apply, hφ_symm, vec2_eq_iff]
    change Q 1 0 = (WithLp.toLp 2 (B.mulVec !₂[(1 : ℝ), 0].ofLp)) 0 + Q 0 0 ∧
      Q 1 1 = (WithLp.toLp 2 (B.mulVec !₂[(1 : ℝ), 0].ofLp)) 1 + Q 0 1
    simp [B, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : φ (Q 3) = !₂[(0 : ℝ), 1] := by
    apply φ.symm.injective
    rw [φ.symm_apply_apply, hφ_symm, vec2_eq_iff]
    change Q 3 0 = (WithLp.toLp 2 (B.mulVec !₂[(0 : ℝ), 1].ofLp)) 0 + Q 0 0 ∧
      Q 3 1 = (WithLp.toLp 2 (B.mulVec !₂[(0 : ℝ), 1].ofLp)) 1 + Q 0 1
    simp [B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨φ, φ (Q 2), ?_⟩
  apply Polygon.ext
  intro i
  rcases fin4_eq i with rfl | rfl | rfl | rfl
  · rw [Polygon.map_apply, stdQuad_zero]; exact h0
  · rw [Polygon.map_apply, stdQuad_one]; exact h1
  · rw [Polygon.map_apply, stdQuad_two]; rfl
  · rw [Polygon.map_apply, stdQuad_three]; exact h3

/-! ### Coordinate Characterizations for `stdQuad p` -/

/-- No three vertices of `stdQuad p` are collinear if and only if $p_0 \ne 0$, $p_1 \ne 0$, and
$p_0 + p_1 \ne 1$. -/
theorem noThreeCollinear_stdQuad_iff (p : EuclideanSpace ℝ (Fin 2)) :
    NoThreeCollinear (stdQuad p) ↔ p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 := by
  rw [noThreeCollinear_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0 2 3 (by decide) (by decide) (by decide)
      rw [collinear_triple_iff_det_eq_zero] at h0
      simp only [stdQuad_zero, stdQuad_two, stdQuad_three, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0
      intro hp0; apply h0; linarith
    · have h1 := h 0 1 2 (by decide) (by decide) (by decide)
      rw [collinear_triple_iff_det_eq_zero] at h1
      simp only [stdQuad_zero, stdQuad_one, stdQuad_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h1
      intro hp1; apply h1; linarith
    · have h2 := h 1 2 3 (by decide) (by decide) (by decide)
      rw [collinear_triple_iff_det_eq_zero] at h2
      simp only [stdQuad_one, stdQuad_two, stdQuad_three, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h2
      intro heq; apply h2; linarith
  · rintro ⟨hp0, hp1, hp01⟩ i j k hij hjk hik
    rw [collinear_triple_iff_det_eq_zero]
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
      first
      | contradiction
      | (simp only [stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
         intro heq
         first | linarith | exact hp0 (by linarith) | exact hp1 (by linarith) |
           exact hp01 (by linarith))

/-- Extended side $0$ of `stdQuad p` is the $x_0$-axis $\{x \mid x_1 = 0\}$. -/
theorem extSide_stdQuad_zero (p : EuclideanSpace ℝ (Fin 2)) :
    extSide (stdQuad p) 0 = {x | x 1 = 0} := by
  ext x
  rw [mem_extSide_iff]
  change x ∈ affineSpan ℝ ({stdQuad p 0, stdQuad p 1} : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [stdQuad_zero, stdQuad_one, mem_affineSpan_pair_iff_det_eq_zero]
  · simp [sub_zero]
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this

/-- Extended side $3$ of `stdQuad p` is the $x_1$-axis $\{x \mid x_0 = 0\}$. -/
theorem extSide_stdQuad_three (p : EuclideanSpace ℝ (Fin 2)) :
    extSide (stdQuad p) 3 = {x | x 0 = 0} := by
  ext x
  rw [mem_extSide_iff]
  change x ∈ affineSpan ℝ ({stdQuad p 3, stdQuad p 0} : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [stdQuad_three, stdQuad_zero, mem_affineSpan_pair_iff_det_eq_zero]
  · simp [sub_zero]
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at this

/-- Extended side $1$ of `stdQuad p` has equation $p_1 x_0 + (1 - p_0) x_1 = p_1$ whenever
$p \ne (1, 0)$. -/
theorem extSide_stdQuad_one {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ !₂[(1 : ℝ), 0]) :
    extSide (stdQuad p) 1 = {x | p 1 * x 0 + (1 - p 0) * x 1 = p 1} := by
  ext x
  rw [mem_extSide_iff]
  change x ∈ affineSpan ℝ ({stdQuad p 1, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [stdQuad_one, stdQuad_two, mem_affineSpan_pair_iff_det_eq_zero hp.symm]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Extended side $2$ of `stdQuad p` has equation $(1 - p_1) x_0 + p_0 x_1 = p_0$ whenever
$p \ne (0, 1)$. -/
theorem extSide_stdQuad_two {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ !₂[(0 : ℝ), 1]) :
    extSide (stdQuad p) 2 = {x | (1 - p 1) * x 0 + p 0 * x 1 = p 0} := by
  ext x
  rw [mem_extSide_iff]
  change x ∈ affineSpan ℝ ({stdQuad p 2, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [stdQuad_two, stdQuad_three, mem_affineSpan_pair_iff_det_eq_zero hp]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

private lemma stdQuad_pair_ne_of_noThreeCollinear {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    p ≠ !₂[(0 : ℝ), 0] ∧ p ≠ !₂[(1 : ℝ), 0] ∧ p ≠ !₂[(0 : ℝ), 1] := by
  rcases (noThreeCollinear_stdQuad_iff p).mp hnc with ⟨hp0, hp1, _⟩
  refine ⟨fun h ↦ hp0 ?_, fun h ↦ hp1 ?_, fun h ↦ hp0 ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h

private lemma extSide02_parallel_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    AreParallelLines (extSide (stdQuad p) 0) (extSide (stdQuad p) 2) ↔ p 1 = 1 := by
  have hp2 : p ≠ !₂[(0 : ℝ), 1] := (stdQuad_pair_ne_of_noThreeCollinear hnc).2.2
  rw [extSide_def, extSide_def]
  change AreParallelLines
    (affineSpan ℝ ({stdQuad p 0, stdQuad p 1} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))
    (affineSpan ℝ ({stdQuad p 2, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ↔ p 1 = 1
  rw [stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
    areParallelLines_affineSpan_pair_iff
      (fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this)
      hp2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

private lemma extSide13_parallel_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    AreParallelLines (extSide (stdQuad p) 1) (extSide (stdQuad p) 3) ↔ p 0 = 1 := by
  have hp1 : p ≠ !₂[(1 : ℝ), 0] := (stdQuad_pair_ne_of_noThreeCollinear hnc).2.1
  rw [extSide_def, extSide_def]
  change AreParallelLines
    (affineSpan ℝ ({stdQuad p 1, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))
    (affineSpan ℝ ({stdQuad p 3, stdQuad p 0} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ↔ p 0 = 1
  rw [stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
    areParallelLines_affineSpan_pair_iff hp1.symm
      (fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at this)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Under `NoThreeCollinear (stdQuad p)`, `stdQuad p` is a trapezoid if and only if $p_0 = 1$ or
$p_1 = 1$. -/
theorem isTrapezoid_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    IsTrapezoid (stdQuad p) ↔ p 0 = 1 ∨ p 1 = 1 := by
  rw [isTrapezoid_iff, extSide02_parallel_stdQuad_iff hnc, extSide13_parallel_stdQuad_iff hnc,
    or_comm]

/-- Under `NoThreeCollinear (stdQuad p)`, `stdQuad p` is a parallelogram if and only if $p_0 = 1$
and $p_1 = 1$. -/
theorem isParallelogram_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    IsParallelogram (stdQuad p) ↔ p 0 = 1 ∧ p 1 = 1 := by
  rw [isParallelogram_iff, extSide02_parallel_stdQuad_iff hnc, extSide13_parallel_stdQuad_iff hnc,
    and_comm]

/-- Under `NoThreeCollinear (stdQuad p)`, the diagonals of `stdQuad p` are parallel if and only if
$p_0 + p_1 = 0$. -/
theorem hasParallelDiagonals_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    HasParallelDiagonals (stdQuad p) ↔ p 0 + p 1 = 0 := by
  have hp0 : p ≠ !₂[(0 : ℝ), 0] := (stdQuad_pair_ne_of_noThreeCollinear hnc).1
  rw [hasParallelDiagonals_iff, stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
    areParallelLines_affineSpan_pair_iff hp0.symm
      (fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-! ### Hidden Vertices, Third Diagonal Midpoint, and Diagonal Intersection -/

/-- For a non-trapezoid `stdQuad p` with no three collinear vertices, the first hidden vertex is
$(p_0 / (1 - p_1), 0)$. -/
theorem isHiddenVertex02_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsHiddenVertex02 (stdQuad p) x ↔ x = !₂[p 0 / (1 - p 1), 0] := by
  have hp2 : p ≠ !₂[(0 : ℝ), 1] := (stdQuad_pair_ne_of_noThreeCollinear hnc).2.2
  have h1p1 : 1 - p 1 ≠ 0 := by
    intro h; exact hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr (by linarith)))
  rw [isHiddenVertex02_iff, extSide_stdQuad_zero, extSide_stdQuad_two hp2, vec2_eq_iff]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨-, hx1, hlin⟩
    refine ⟨?_, hx1⟩
    rw [hx1, mul_zero, add_zero] at hlin
    exact eq_div_iff_mul_eq h1p1 |>.mpr (by linarith)
  · rintro ⟨hx0, hx1⟩
    refine ⟨hnt, hx1, ?_⟩
    rw [hx0, hx1, mul_zero, add_zero, mul_div_cancel₀ _ h1p1]

/-- For a non-trapezoid `stdQuad p` with no three collinear vertices, the second hidden vertex is
$(0, p_1 / (1 - p_0))$. -/
theorem isHiddenVertex13_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsHiddenVertex13 (stdQuad p) x ↔ x = !₂[0, p 1 / (1 - p 0)] := by
  have hp1 : p ≠ !₂[(1 : ℝ), 0] := (stdQuad_pair_ne_of_noThreeCollinear hnc).2.1
  have h1p0 : 1 - p 0 ≠ 0 := by
    intro h; exact hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inl (by linarith)))
  rw [isHiddenVertex13_iff, extSide_stdQuad_one hp1, extSide_stdQuad_three, vec2_eq_iff]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨-, hlin, hx0⟩
    refine ⟨hx0, ?_⟩
    rw [hx0, mul_zero, zero_add] at hlin
    exact eq_div_iff_mul_eq h1p0 |>.mpr (by linarith)
  · rintro ⟨hx0, hx1⟩
    refine ⟨hnt, ?_, hx0⟩
    rw [hx0, hx1, mul_zero, zero_add, mul_div_cancel₀ _ h1p0]

/-- For a non-trapezoid `stdQuad p` with no three collinear vertices, the third diagonal midpoint
is $\left(\frac{1}{2}\frac{p_0}{1 - p_1}, \frac{1}{2}\frac{p_1}{1 - p_0}\right)$. -/
theorem isThirdDiagMidpoint_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (τ : EuclideanSpace ℝ (Fin 2)) :
    IsThirdDiagMidpoint (stdQuad p) τ ↔
      τ = !₂[(1 / 2 : ℝ) * (p 0 / (1 - p 1)), (1 / 2 : ℝ) * (p 1 / (1 - p 0))] := by
  rw [isThirdDiagMidpoint_iff]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    rw [(isHiddenVertex02_stdQuad_iff hnc hnt u).mp hu,
      (isHiddenVertex13_stdQuad_iff hnc hnt v).mp hv, vec2_eq_iff]
    simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  · rintro rfl
    refine ⟨!₂[p 0 / (1 - p 1), 0], !₂[0, p 1 / (1 - p 0)],
      (isHiddenVertex02_stdQuad_iff hnc hnt _).mpr rfl,
      (isHiddenVertex13_stdQuad_iff hnc hnt _).mpr rfl, ?_⟩
    rw [vec2_eq_iff]
    simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring

/-- For `stdQuad p` with no three collinear vertices and non-parallel diagonals, the diagonals
intersect uniquely at $(p_0 / (p_0 + p_1), p_1 / (p_0 + p_1))$. -/
theorem diagInter_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnd : ¬ HasParallelDiagonals (stdQuad p))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ affineSpan ℝ ({(stdQuad p) 0, (stdQuad p) 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      x ∈ affineSpan ℝ ({(stdQuad p) 1, (stdQuad p) 3} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      x = !₂[p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] := by
  have hp0 : p ≠ !₂[(0 : ℝ), 0] := (stdQuad_pair_ne_of_noThreeCollinear hnc).1
  have hsum : p 0 + p 1 ≠ 0 := fun h ↦ hnd ((hasParallelDiagonals_stdQuad_iff hnc).mpr h)
  rw [stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
    mem_affineSpan_pair_iff_det_eq_zero hp0.symm,
    mem_affineSpan_pair_iff_det_eq_zero
      (fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this),
    vec2_eq_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact (eq_div_iff_mul_eq hsum).mpr (by linear_combination -h1 - p 0 * h2)
    · exact (eq_div_iff_mul_eq hsum).mpr (by linear_combination h1 - p 1 * h2)
  · rintro ⟨hx0, hx1⟩
    rw [hx0, hx1]
    constructor <;> field_simp [hsum] <;> ring

/-! ### Strict Convexity, Convex Position, and Simplicity for `stdQuad p` -/

/-- `stdQuad p` is strictly convex if and only if $p_0 > 0$, $p_1 > 0$, and $p_0 + p_1 > 1$. -/
theorem isStrictlyConvexQuad_stdQuad_iff (p : EuclideanSpace ℝ (Fin 2)) :
    IsStrictlyConvexQuad (stdQuad p) ↔ 0 < p 0 ∧ 0 < p 1 ∧ 1 < p 0 + p 1 := by
  rw [isStrictlyConvexQuad_iff, Polygon.isStrictlyPosConvex_iff, Polygon.isStrictlyPosConvex_iff]
  have hneg : ¬ (3 ≤ 4 ∧ ∀ i k : Fin 4, k ≠ i → k ≠ finRotate 4 i →
      stdQuad p k ∈ (stdQuad p).openEdgeHalfPlane (-EuclideanGeometry.stdPlaneOrientation) i) := by
    rintro ⟨-, h⟩
    have h03 := h 0 3 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Orientation.areaForm_neg_orientation,
      LinearMap.neg_apply, LinearMap.neg_apply, Polygon.edgeVec_def] at h03
    change 0 < -EuclideanGeometry.stdPlaneOrientation.areaForm
      (stdQuad p 1 - stdQuad p 0) (stdQuad p 3 - stdQuad p 0) at h03
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at h03
    simp only [stdQuad_zero, stdQuad_one, stdQuad_three, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h03
    linarith
  simp only [hneg, or_false]
  constructor
  · rintro ⟨-, h⟩
    have h02 := h 0 2 (by decide) (by decide)
    have h13 := h 1 3 (by decide) (by decide)
    have h32 := h 3 2 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at h02 h13 h32
    change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (stdQuad p 1 - stdQuad p 0) (stdQuad p 2 - stdQuad p 0) at h02
    change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (stdQuad p 2 - stdQuad p 1) (stdQuad p 3 - stdQuad p 1) at h13
    change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (stdQuad p 0 - stdQuad p 3) (stdQuad p 2 - stdQuad p 3) at h32
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at h02 h13 h32
    simp only [stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h02 h13 h32
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hp0, hp1, hp01⟩
    refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hki
      | exact absurd (by decide) hkr
      | (rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
         simp only [finRotate4_0, finRotate4_1, finRotate4_2, finRotate4_3,
           stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three, vsub_eq_sub, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one]
         linarith)

private lemma stdQuad_image_ne (p : EuclideanSpace ℝ (Fin 2)) :
    (stdQuad p '' {j : Fin 4 | j ≠ 0} = {!₂[(1 : ℝ), 0], p, !₂[(0 : ℝ), 1]}) ∧
    (stdQuad p '' {j : Fin 4 | j ≠ 1} = {!₂[(0 : ℝ), 0], p, !₂[(0 : ℝ), 1]}) ∧
    (stdQuad p '' {j : Fin 4 | j ≠ 2} = {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]}) ∧
    (stdQuad p '' {j : Fin 4 | j ≠ 3} = {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], p}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp_all, ?_⟩
    rintro (rfl | hxp | rfl)
    · exact ⟨1, by decide, stdQuad_one p⟩
    · exact ⟨2, by decide, by rw [stdQuad_two, hxp]⟩
    · exact ⟨3, by decide, stdQuad_three p⟩
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp_all, ?_⟩
    rintro (rfl | hxp | rfl)
    · exact ⟨0, by decide, stdQuad_zero p⟩
    · exact ⟨2, by decide, by rw [stdQuad_two, hxp]⟩
    · exact ⟨3, by decide, stdQuad_three p⟩
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp_all, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, stdQuad_zero p⟩
    · exact ⟨1, by decide, stdQuad_one p⟩
    · exact ⟨3, by decide, stdQuad_three p⟩
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp_all, ?_⟩
    rintro (rfl | rfl | hxp)
    · exact ⟨0, by decide, stdQuad_zero p⟩
    · exact ⟨1, by decide, stdQuad_one p⟩
    · exact ⟨2, by decide, by rw [stdQuad_two, hxp]⟩

/-- Under `NoThreeCollinear (stdQuad p)`, the four vertices of `stdQuad p` are in convex position
if and only if $p_0 p_1 (p_0 + p_1 - 1) > 0$. -/
theorem verticesInConvexPosition_stdQuad_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    VerticesInConvexPosition (stdQuad p) ↔ 0 < p 0 * p 1 * (p 0 + p 1 - 1) := by
  rcases (noThreeCollinear_stdQuad_iff p).mp hnc with ⟨hp0, hp1, hp01⟩
  rcases stdQuad_image_ne p with ⟨him0, him1, him2, him3⟩
  have hmem0 : stdQuad p 0 ∈ convexHull ℝ (stdQuad p '' {j : Fin 4 | j ≠ 0}) ↔
      p 0 < 0 ∧ p 1 < 0 ∧ p 0 + p 1 < 1 := by
    rw [him0, stdQuad_zero, mem_convexHull_triple_iff]
    constructor
    · rintro ⟨r, s, t, hr, hs, ht, hrst, heq⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hsp : s * (1 - p 0 - p 1) = 1 := by nlinarith
      have hs_pos : 0 < s := by
        by_contra hle; have hs0 : s = 0 := by linarith
        rw [hs0, zero_mul] at hsp; norm_num at hsp
      exact ⟨lt_of_le_of_ne (by nlinarith) hp0, lt_of_le_of_ne (by nlinarith) hp1, by nlinarith⟩
    · rintro ⟨h0, h1, hsum⟩
      have hd : 0 < 1 - p 0 - p 1 := by linarith
      refine ⟨-p 0 / (1 - p 0 - p 1), 1 / (1 - p 0 - p 1), -p 1 / (1 - p 0 - p 1),
        div_nonneg (by linarith) hd.le, div_nonneg zero_le_one hd.le,
        div_nonneg (by linarith) hd.le, by field_simp [hd.ne']; ring, ?_⟩
      rw [vec2_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> field_simp [hd.ne'] <;> ring
  have hmem1 : stdQuad p 1 ∈ convexHull ℝ (stdQuad p '' {j : Fin 4 | j ≠ 1}) ↔
      0 < p 0 ∧ p 1 < 0 ∧ 1 < p 0 + p 1 := by
    rw [him1, stdQuad_one, mem_convexHull_triple_iff]
    constructor
    · rintro ⟨r, s, t, hr, hs, ht, hrst, heq⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hs_pos : 0 < s := by
        by_contra hle; have hs0 : s = 0 := by linarith
        rw [hs0] at h0; norm_num at h0
      exact ⟨by nlinarith, lt_of_le_of_ne (by nlinarith) hp1,
        lt_of_le_of_ne (by nlinarith) (Ne.symm hp01)⟩
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨(p 0 + p 1 - 1) / p 0, 1 / p 0, -p 1 / p 0,
        div_nonneg (by linarith) h0.le, div_nonneg zero_le_one h0.le,
        div_nonneg (by linarith) h0.le, by field_simp [h0.ne']; ring, ?_⟩
      rw [vec2_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> field_simp [h0.ne'] <;> ring
  have hmem2 : stdQuad p 2 ∈ convexHull ℝ (stdQuad p '' {j : Fin 4 | j ≠ 2}) ↔
      0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 := by
    rw [him2, stdQuad_two, mem_convexHull_triple_iff]
    constructor
    · rintro ⟨r, s, t, hr, hs, ht, hrst, heq⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨lt_of_le_of_ne (by linarith) hp0.symm, lt_of_le_of_ne (by linarith) hp1.symm,
        lt_of_le_of_ne (by linarith) hp01⟩
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨1 - p 0 - p 1, p 0, p 1, by linarith, h0.le, h1.le, by ring, ?_⟩
      rw [vec2_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
  have hmem3 : stdQuad p 3 ∈ convexHull ℝ (stdQuad p '' {j : Fin 4 | j ≠ 3}) ↔
      p 0 < 0 ∧ 0 < p 1 ∧ 1 < p 0 + p 1 := by
    rw [him3, stdQuad_three, mem_convexHull_triple_iff]
    constructor
    · rintro ⟨r, s, t, hr, hs, ht, hrst, heq⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have ht_pos : 0 < t := by
        by_contra hle; have ht0 : t = 0 := by linarith
        rw [ht0] at h1; norm_num at h1
      exact ⟨lt_of_le_of_ne (by nlinarith) hp0, by nlinarith,
        lt_of_le_of_ne (by nlinarith) (Ne.symm hp01)⟩
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨(p 0 + p 1 - 1) / p 1, -p 0 / p 1, 1 / p 1,
        div_nonneg (by linarith) h1.le, div_nonneg (by linarith) h1.le,
        div_nonneg zero_le_one h1.le, by field_simp [h1.ne']; ring, ?_⟩
      rw [vec2_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> field_simp [h1.ne'] <;> ring
  rw [verticesInConvexPosition_iff]
  have hforall : (∀ i : Fin 4, stdQuad p i ∉ convexHull ℝ (stdQuad p '' {j : Fin 4 | j ≠ i})) ↔
      ¬ (p 0 < 0 ∧ p 1 < 0 ∧ p 0 + p 1 < 1) ∧
      ¬ (0 < p 0 ∧ p 1 < 0 ∧ 1 < p 0 + p 1) ∧
      ¬ (0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1) ∧
      ¬ (p 0 < 0 ∧ 0 < p 1 ∧ 1 < p 0 + p 1) := by
    rw [← hmem0, ← hmem1, ← hmem2, ← hmem3]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by
      rcases fin4_eq i with rfl | rfl | rfl | rfl <;> assumption⟩
  rw [hforall]
  rcases lt_or_gt_of_ne hp0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hp1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hp01 with h2 | h2
  · exact ⟨fun h ↦ absurd ⟨h0, h1, h2⟩ h.1, fun h ↦ absurd h
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0 h1) (by linarith)).not_gt⟩
  · exfalso; linarith
  · exact ⟨fun _ ↦ mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h0 h1) (by linarith),
      fun _ ↦ ⟨fun ⟨_, hb, _⟩ ↦ by linarith, fun ⟨ha, _, _⟩ ↦ by linarith,
        fun ⟨ha, _, _⟩ ↦ by linarith, fun ⟨_, _, hc⟩ ↦ by linarith⟩⟩
  · exact ⟨fun h ↦ absurd ⟨h0, h1, h2⟩ h.2.2.2, fun h ↦ absurd h
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h0 h1) (by linarith)).not_gt⟩
  · exact ⟨fun _ ↦ mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) (by linarith),
      fun _ ↦ ⟨fun ⟨ha, _, _⟩ ↦ by linarith, fun ⟨_, _, hc⟩ ↦ by linarith,
        fun ⟨_, hb, _⟩ ↦ by linarith, fun ⟨ha, _, _⟩ ↦ by linarith⟩⟩
  · exact ⟨fun h ↦ absurd ⟨h0, h1, h2⟩ h.2.1, fun h ↦ absurd h
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 h1) (by linarith)).not_gt⟩
  · exact ⟨fun h ↦ absurd ⟨h0, h1, h2⟩ h.2.2.1, fun h ↦ absurd h
      (mul_neg_of_pos_of_neg (mul_pos h0 h1) (by linarith)).not_gt⟩
  · exact ⟨fun _ ↦ mul_pos (mul_pos h0 h1) (by linarith),
      fun _ ↦ ⟨fun ⟨ha, _, _⟩ ↦ by linarith, fun ⟨_, hb, _⟩ ↦ by linarith,
        fun ⟨_, _, hc⟩ ↦ by linarith, fun ⟨ha, _, _⟩ ↦ by linarith⟩⟩

private lemma not_isSimple_stdQuad_of_pos_neg {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : p 1 < 0) (hp01 : p 0 + p 1 < 1) :
    ¬ (stdQuad p).IsSimple ℝ := by
  intro hsimp
  have hd : 0 < 1 - p 1 := by linarith
  let x : EuclideanSpace ℝ (Fin 2) := !₂[p 0 / (1 - p 1), 0]
  have hx0 : x ∈ (stdQuad p).edgeSet ℝ 0 := by
    have hs : p 0 / (1 - p 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hp0.le hd.le, (div_le_one hd).mpr (by linarith)⟩
    have heq : (stdQuad p).edgePath ℝ 0 (p 0 / (1 - p 1)) = x := by
      rw [vec2_eq_iff]
      change (AffineMap.lineMap (stdQuad p 0) (stdQuad p 1) (p 0 / (1 - p 1))) 0 = x 0 ∧
        (AffineMap.lineMap (stdQuad p 0) (stdQuad p 1) (p 0 / (1 - p 1))) 1 = x 1
      simp only [stdQuad_zero, stdQuad_one, x, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
    rw [← heq]
    exact (stdQuad p).edgePath_mem_edgeSet 0 hs
  have hx2 : x ∈ (stdQuad p).edgeSet ℝ 2 := by
    have ht : -p 1 / (1 - p 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
    have heq : (stdQuad p).edgePath ℝ 2 (-p 1 / (1 - p 1)) = x := by
      rw [vec2_eq_iff]
      change (AffineMap.lineMap (stdQuad p 2) (stdQuad p 3) (-p 1 / (1 - p 1))) 0 = x 0 ∧
        (AffineMap.lineMap (stdQuad p 2) (stdQuad p 3) (-p 1 / (1 - p 1))) 1 = x 1
      simp only [stdQuad_two, stdQuad_three, x, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> field_simp [hd.ne'] <;> ring
    rw [← heq]
    exact (stdQuad p).edgePath_mem_edgeSet 2 ht
  rcases hsimp.eq_vertex_of_mem_edgeSet (by decide : (0 : Fin 4) ≠ 2) hx0 hx2 with
    ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

private lemma not_isSimple_stdQuad_of_neg_pos {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 < 0) (hp1 : 0 < p 1) (hp01 : p 0 + p 1 < 1) :
    ¬ (stdQuad p).IsSimple ℝ := by
  intro hsimp
  have hd : 0 < 1 - p 0 := by linarith
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, p 1 / (1 - p 0)]
  have hx1 : x ∈ (stdQuad p).edgeSet ℝ 1 := by
    have hs : 1 / (1 - p 0) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg zero_le_one hd.le, (div_le_one hd).mpr (by linarith)⟩
    have heq : (stdQuad p).edgePath ℝ 1 (1 / (1 - p 0)) = x := by
      rw [vec2_eq_iff]
      change (AffineMap.lineMap (stdQuad p 1) (stdQuad p 2) (1 / (1 - p 0))) 0 = x 0 ∧
        (AffineMap.lineMap (stdQuad p 1) (stdQuad p 2) (1 / (1 - p 0))) 1 = x 1
      simp only [stdQuad_one, stdQuad_two, x, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> field_simp [hd.ne'] <;> ring
    rw [← heq]
    exact (stdQuad p).edgePath_mem_edgeSet 1 hs
  have hx3 : x ∈ (stdQuad p).edgeSet ℝ 3 := by
    have ht : (1 - p 0 - p 1) / (1 - p 0) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
    have heq : (stdQuad p).edgePath ℝ 3 ((1 - p 0 - p 1) / (1 - p 0)) = x := by
      rw [vec2_eq_iff]
      change (AffineMap.lineMap (stdQuad p 3) (stdQuad p 0) ((1 - p 0 - p 1) / (1 - p 0))) 0 =
        x 0 ∧
        (AffineMap.lineMap (stdQuad p 3) (stdQuad p 0) ((1 - p 0 - p 1) / (1 - p 0))) 1 = x 1
      simp only [stdQuad_three, stdQuad_zero, x, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> field_simp [hd.ne'] <;> ring
    rw [← heq]
    exact (stdQuad p).edgePath_mem_edgeSet 3 ht
  rcases hsimp.eq_vertex_of_mem_edgeSet (by decide : (1 : Fin 4) ≠ 3) hx1 hx3 with
    ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- For a simple `stdQuad p` with no three collinear vertices, strict convexity is equivalent to
convex vertex position. -/
theorem isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple_stdQuad
    {p : EuclideanSpace ℝ (Fin 2)} (hnc : NoThreeCollinear (stdQuad p))
    (hsimp : (stdQuad p).IsSimple ℝ) :
    IsStrictlyConvexQuad (stdQuad p) ↔ VerticesInConvexPosition (stdQuad p) := by
  rw [isStrictlyConvexQuad_stdQuad_iff, verticesInConvexPosition_stdQuad_iff hnc]
  rcases (noThreeCollinear_stdQuad_iff p).mp hnc with ⟨hp0, hp1, hp01⟩
  constructor
  · rintro ⟨h0, h1, h01⟩; exact mul_pos (mul_pos h0 h1) (by linarith)
  · intro hpos
    rcases lt_or_gt_of_ne hp0 with h0 | h0 <;>
      rcases lt_or_gt_of_ne hp1 with h1 | h1 <;>
      rcases lt_or_gt_of_ne hp01 with h2 | h2
    · exact absurd hpos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0 h1) (by linarith)).not_gt
    · exfalso; linarith
    · exact absurd hsimp (not_isSimple_stdQuad_of_neg_pos h0 h1 h2)
    · exact absurd hpos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h0 h1) (by linarith)).not_gt
    · exact absurd hsimp (not_isSimple_stdQuad_of_pos_neg h0 h1 h2)
    · exact absurd hpos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 h1) (by linarith)).not_gt
    · exact absurd hpos (mul_neg_of_pos_of_neg (mul_pos h0 h1) (by linarith)).not_gt
    · exact ⟨h0, h1, h2⟩

/-- For a simple `stdQuad p` with no three collinear vertices, strict convexity is equivalent to
$p_0 p_1 (p_0 + p_1 - 1) > 0$. -/
theorem isStrictlyConvexQuad_stdQuad_iff_pos_of_isSimple {p : EuclideanSpace ℝ (Fin 2)}
    (hsimp : (stdQuad p).IsSimple ℝ) (hnc : NoThreeCollinear (stdQuad p)) :
    IsStrictlyConvexQuad (stdQuad p) ↔ 0 < p 0 * p 1 * (p 0 + p 1 - 1) :=
  (isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple_stdQuad hnc hsimp).trans
    (verticesInConvexPosition_stdQuad_iff hnc)

/-- Every strictly convex `stdQuad p` is a simple polygon. -/
theorem isSimple_stdQuad_of_strictlyConvex {p : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictlyConvexQuad (stdQuad p)) : (stdQuad p).IsSimple ℝ := by
  rcases isStrictlyConvexQuad_iff.mp h with h | h <;> exact h.isSimple

/-! ### Concrete Bowtie and Dart Quadrilateral Witnesses -/

/-- The non-simple self-intersecting bowtie quadrilateral `stdQuad (1/2, -1)` whose vertices are
nevertheless in convex position. -/
noncomputable def bowtieCounterexampleQuad : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  stdQuad !₂[(1 / 2 : ℝ), -1]

/-- Definitional expansion of `bowtieCounterexampleQuad`. -/
theorem bowtieCounterexampleQuad_def :
    bowtieCounterexampleQuad = stdQuad !₂[(1 / 2 : ℝ), -1] := by rfl

/-- The bowtie quadrilateral `stdQuad (1/2, -1)` is not simple. -/
theorem not_isSimple_stdQuad_bowtie : ¬ (stdQuad !₂[(1 / 2 : ℝ), -1]).IsSimple ℝ :=
  not_isSimple_stdQuad_of_pos_neg (by norm_num) (by norm_num) (by norm_num)

/-- The bowtie quadrilateral `stdQuad (1/2, -1)` is not strictly convex. -/
theorem not_isStrictlyConvexQuad_stdQuad_bowtie :
    ¬ IsStrictlyConvexQuad (stdQuad !₂[(1 / 2 : ℝ), -1]) := by
  rw [isStrictlyConvexQuad_stdQuad_iff]
  norm_num

/-- The four vertices of the bowtie quadrilateral `stdQuad (1/2, -1)` are in convex position. -/
theorem verticesInConvexPosition_stdQuad_bowtie :
    VerticesInConvexPosition (stdQuad !₂[(1 / 2 : ℝ), -1]) := by
  have hnc : NoThreeCollinear (stdQuad !₂[(1 / 2 : ℝ), -1]) := by
    rw [noThreeCollinear_stdQuad_iff]; norm_num
  rw [verticesInConvexPosition_stdQuad_iff hnc]
  norm_num

/-- The non-convex dart quadrilateral `stdQuad (1/4, 1/4)` is a simple polygon. -/
theorem isSimple_stdQuad_dart : (stdQuad !₂[(1 / 4 : ℝ), 1 / 4]).IsSimple ℝ := by
  let Q := stdQuad !₂[(1 / 4 : ℝ), 1 / 4]
  have hne : Q.HasNondegenerateEdges := by
    intro i h
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [Q] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [Q] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [Q] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [Q] at this
  refine ⟨hne, fun i j x hij hxi hxj ↦ ?_⟩
  rcases hxi with ⟨s, ⟨hs0, hs1⟩, hxs⟩
  rcases hxj with ⟨t, ⟨ht0, ht1⟩, hxt⟩
  have hxy : AffineMap.lineMap (Q i) (Q (finRotate 4 i)) s =
      AffineMap.lineMap (Q j) (Q (finRotate 4 j)) t := hxs.trans hxt.symm
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | (simp only [Q, finRotate4_0, finRotate4_1, finRotate4_2, finRotate4_3,
        stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
        AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
       first
       | (exfalso; linarith)
       | (left; refine ⟨by decide, ?_⟩
          rw [← hxs, vec2_eq_iff]
          simp only [finRotate4_0, finRotate4_1, finRotate4_2, finRotate4_3,
            stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
            AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          constructor <;> linarith)
       | (right; refine ⟨by decide, ?_⟩
          rw [← hxs, vec2_eq_iff]
          simp only [finRotate4_0, finRotate4_1, finRotate4_2, finRotate4_3,
            stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
            AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          constructor <;> linarith))

/-! ### Affine Invariance of Quadrilateral Predicates and Coordinate Swap -/

/-- The extended sides of an affinely transformed quadrilateral are the images of its extended
sides. -/
theorem extSide_map (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) :
    extSide (Q.map φ.toAffineMap) i = φ '' extSide Q i := by
  rw [extSide_def, extSide_def, Polygon.map_apply, Polygon.map_apply]
  change (affineSpan ℝ ({φ.toAffineMap (Q i), φ.toAffineMap (Q (finRotate 4 i))} :
      Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
    φ.toAffineMap '' (affineSpan ℝ ({Q i, Q (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))
  rw [← AffineSubspace.coe_map, AffineSubspace.map_span]
  simp only [Set.image_pair]

private lemma linearEquiv_det_ne_zero
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det e.toLinearMap ≠ 0 := by
  intro h
  have h1 : LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1 := by
    simp
  rw [LinearMap.det_comp, h, mul_zero] at h1
  exact zero_ne_one h1

/-- Having no three collinear vertices is affine invariant. -/
theorem noThreeCollinear_map_iff (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    NoThreeCollinear (Q.map φ.toAffineMap) ↔ NoThreeCollinear Q := by
  have hcol : ∀ a b c : EuclideanSpace ℝ (Fin 2),
      Collinear ℝ ({φ a, φ b, φ c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
        Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a b c
    rw [← not_iff_not, ← affineIndependent_iff_not_collinear_set,
      ← affineIndependent_iff_not_collinear_set,
      ← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
      ← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    change EuclideanGeometry.stdPlaneOrientation.areaForm
      (φ.toAffineMap b -ᵥ φ.toAffineMap a) (φ.toAffineMap c -ᵥ φ.toAffineMap a) ≠ 0 ↔ _
    rw [← AffineMap.linear_apply_vsub, ← AffineMap.linear_apply_vsub,
      EuclideanGeometry.stdPlaneOrientation.areaForm_comp_linearMap, mul_ne_zero_iff]
    have hdet : LinearMap.det φ.toAffineMap.linear ≠ 0 := by
      simpa using linearEquiv_det_ne_zero φ.linear
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hdet, h⟩⟩
  rw [noThreeCollinear_iff, noThreeCollinear_iff]
  simp only [Polygon.map_apply, AffineEquiv.coe_toAffineMap, hcol]

/-- Being a trapezoid is affine invariant. -/
theorem isTrapezoid_map_iff (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsTrapezoid (Q.map φ.toAffineMap) ↔ IsTrapezoid Q := by
  rw [isTrapezoid_iff, isTrapezoid_iff, extSide_map, extSide_map, extSide_map, extSide_map,
    areParallelLines_image_iff, areParallelLines_image_iff]

/-- Being a parallelogram is affine invariant. -/
theorem isParallelogram_map_iff (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsParallelogram (Q.map φ.toAffineMap) ↔ IsParallelogram Q := by
  rw [isParallelogram_iff, isParallelogram_iff, extSide_map, extSide_map, extSide_map, extSide_map,
    areParallelLines_image_iff, areParallelLines_image_iff]

/-- Having parallel diagonals is affine invariant. -/
theorem hasParallelDiagonals_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    HasParallelDiagonals (Q.map φ.toAffineMap) ↔ HasParallelDiagonals Q := by
  rw [hasParallelDiagonals_iff, hasParallelDiagonals_iff]
  have him : ∀ i j : Fin 4,
      (affineSpan ℝ ({(Q.map φ.toAffineMap) i, (Q.map φ.toAffineMap) j} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      φ '' (affineSpan ℝ ({Q i, Q j} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i j
    rw [Polygon.map_apply, Polygon.map_apply]
    change (affineSpan ℝ ({φ.toAffineMap (Q i), φ.toAffineMap (Q j)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      φ.toAffineMap '' (affineSpan ℝ ({Q i, Q j} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))
    rw [← AffineSubspace.coe_map, AffineSubspace.map_span]
    simp only [Set.image_pair]
  rw [him 0 2, him 1 3, areParallelLines_image_iff]

private lemma isStrictlyPosConvex_map_of_det_neg
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : Q.IsStrictlyPosConvex o)
    {f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hf : LinearMap.det f.linear < 0) :
    (Q.map f).IsStrictlyPosConvex (-o) := by
  rw [Polygon.isStrictlyPosConvex_iff] at h ⊢
  refine ⟨h.1, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Orientation.areaForm_neg_orientation,
    LinearMap.neg_apply, LinearMap.neg_apply, Polygon.edgeVec_map_affineMap, Polygon.map_apply,
    Polygon.map_apply, ← AffineMap.linear_apply_vsub, o.areaForm_comp_linearMap]
  have hpos : 0 < o.areaForm (Q.edgeVec i) (Q k -ᵥ Q i) :=
    Polygon.mem_openEdgeHalfPlane_iff.mp (h.2 i k hki hkr)
  nlinarith

private lemma isStrictlyPosConvex_map_neg_of_det_neg
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : Q.IsStrictlyPosConvex (-o))
    {f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hf : LinearMap.det f.linear < 0) :
    (Q.map f).IsStrictlyPosConvex o := by
  rw [Polygon.isStrictlyPosConvex_iff] at h ⊢
  refine ⟨h.1, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_map_affineMap, Polygon.map_apply,
    Polygon.map_apply, ← AffineMap.linear_apply_vsub, o.areaForm_comp_linearMap]
  have hpos : 0 < (-o).areaForm (Q.edgeVec i) (Q k -ᵥ Q i) :=
    Polygon.mem_openEdgeHalfPlane_iff.mp (h.2 i k hki hkr)
  rw [Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply] at hpos
  nlinarith

/-- Strict convexity of a quadrilateral is affine invariant. -/
theorem isStrictlyConvexQuad_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsStrictlyConvexQuad (Q.map φ.toAffineMap) ↔ IsStrictlyConvexQuad Q := by
  have fwd : ∀ (ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (P : Polygon (EuclideanSpace ℝ (Fin 2)) 4),
      IsStrictlyConvexQuad P → IsStrictlyConvexQuad (P.map ψ.toAffineMap) := by
    intro ψ P hP
    have hdet : LinearMap.det ψ.toAffineMap.linear ≠ 0 := by
      simpa using linearEquiv_det_ne_zero ψ.linear
    rw [isStrictlyConvexQuad_iff] at hP ⊢
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · rcases hP with h | h
      · exact .inr (isStrictlyPosConvex_map_of_det_neg h hneg)
      · exact .inl (isStrictlyPosConvex_map_neg_of_det_neg h hneg)
    · rcases hP with h | h
      · exact .inl (h.isStrictlyPosConvex_map_affineMap hpos)
      · exact .inr (h.isStrictlyPosConvex_map_affineMap hpos)
  refine ⟨fun h ↦ ?_, fwd φ Q⟩
  have h' := fwd φ.symm (Q.map φ.toAffineMap) h
  have hcomp : (Q.map φ.toAffineMap).map φ.symm.toAffineMap = Q := by
    ext i; simp [Polygon.map_apply]
  rwa [hcomp] at h'

/-- Convex vertex position is affine invariant. -/
theorem verticesInConvexPosition_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    VerticesInConvexPosition (Q.map φ.toAffineMap) ↔ VerticesInConvexPosition Q := by
  rw [verticesInConvexPosition_iff, verticesInConvexPosition_iff]
  refine forall_congr' fun i ↦ ?_
  have him : (Q.map φ.toAffineMap) '' {j : Fin 4 | j ≠ i} =
      φ.toAffineMap '' (Q '' {j : Fin 4 | j ≠ i}) := by
    ext x
    simp [Polygon.map_apply]
  rw [him, ← AffineMap.image_convexHull φ.toAffineMap, Polygon.map_apply]
  change (φ (Q i) ∉ φ '' convexHull ℝ (Q '' {j : Fin 4 | j ≠ i})) ↔ _
  rw [φ.injective.mem_set_image]

/-- Passing through all four vertices of a quadrilateral is affine invariant. -/
theorem passesThroughQuad_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (H : Set (EuclideanSpace ℝ (Fin 2))) :
    PassesThroughQuad (Q.map φ.toAffineMap) (φ '' H) ↔ PassesThroughQuad Q H := by
  rw [passesThroughQuad_iff, passesThroughQuad_iff]
  simp [Polygon.map_apply, φ.injective.mem_set_image]

/-- The first hidden vertex predicate is affine equivariant. -/
theorem isHiddenVertex02_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (p : EuclideanSpace ℝ (Fin 2)) :
    IsHiddenVertex02 (Q.map φ.toAffineMap) (φ p) ↔ IsHiddenVertex02 Q p := by
  rw [isHiddenVertex02_iff, isHiddenVertex02_iff, isTrapezoid_map_iff, extSide_map, extSide_map,
    φ.injective.mem_set_image, φ.injective.mem_set_image]

/-- The second hidden vertex predicate is affine equivariant. -/
theorem isHiddenVertex13_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (q : EuclideanSpace ℝ (Fin 2)) :
    IsHiddenVertex13 (Q.map φ.toAffineMap) (φ q) ↔ IsHiddenVertex13 Q q := by
  rw [isHiddenVertex13_iff, isHiddenVertex13_iff, isTrapezoid_map_iff, extSide_map, extSide_map,
    φ.injective.mem_set_image, φ.injective.mem_set_image]

/-- The third diagonal midpoint predicate is affine equivariant. -/
theorem isThirdDiagMidpoint_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (τ : EuclideanSpace ℝ (Fin 2)) :
    IsThirdDiagMidpoint (Q.map φ.toAffineMap) (φ τ) ↔ IsThirdDiagMidpoint Q τ := by
  rw [isThirdDiagMidpoint_iff, isThirdDiagMidpoint_iff]
  constructor
  · rintro ⟨p', q', hp', hq', hmid⟩
    refine ⟨φ.symm p', φ.symm q', ?_, ?_, ?_⟩
    · exact (isHiddenVertex02_map_iff φ Q _).mp (by simpa using hp')
    · exact (isHiddenVertex13_map_iff φ Q _).mp (by simpa using hq')
    · apply φ.injective
      rw [← AffineEquiv.coe_toAffineMap, AffineMap.map_midpoint]
      simpa using hmid
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨φ p, φ q, (isHiddenVertex02_map_iff φ Q p).mpr hp,
      (isHiddenVertex13_map_iff φ Q q).mpr hq, ?_⟩
    rw [← AffineEquiv.coe_toAffineMap, AffineMap.map_midpoint]

/-- The reflection affine equivalence swapping the two coordinates of `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def coordSwapEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap
    (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).toEuclideanLin
    (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).toEuclideanLin
    (by
      ext x i
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two])
    (by
      ext x i
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two])).toAffineEquiv

/-- Coordinate formula for `coordSwapEquiv`. -/
theorem coordSwapEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordSwapEquiv x = !₂[x 1, x 0] := by
  rw [vec2_eq_iff]
  change ((Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).toEuclideanLin x) 0 = x 1 ∧
    ((Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).toEuclideanLin x) 1 = x 0
  simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- First coordinate of `coordSwapEquiv x`. -/
@[simp] theorem coordSwapEquiv_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coordSwapEquiv x 0 = x 1 := by
  rw [coordSwapEquiv_apply]; simp

/-- Second coordinate of `coordSwapEquiv x`. -/
@[simp] theorem coordSwapEquiv_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coordSwapEquiv x 1 = x 0 := by
  rw [coordSwapEquiv_apply]; simp

/-- `coordSwapEquiv` is its own inverse. -/
@[simp] theorem coordSwapEquiv_symm : coordSwapEquiv.symm = coordSwapEquiv := by
  apply AffineEquiv.ext
  intro x
  apply coordSwapEquiv.injective
  rw [coordSwapEquiv.apply_symm_apply, vec2_eq_iff]
  simp

end Papers.arxiv_2211_09764
