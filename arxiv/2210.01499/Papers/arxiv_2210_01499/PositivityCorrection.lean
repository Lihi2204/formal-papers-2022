module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Karjoun, A. Beljadid, "A numerical model
   preserving nontrivial steady-state solutions for predicting waves run-up on coastal areas",
   arXiv:2210.01499 (v1), https://arxiv.org/abs/2210.01499. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01499.LinearReconstruction

/-!
# Positivity-Preserving Water-Depth Reconstruction on Planar Triangles

This module formalizes the vertex-based positivity-preserving correction procedure for piecewise
linear water-surface reconstructions over unstructured planar triangles, following the
Bryson–Kurganov–Levy–Petrova methodology as used in the shallow water central-upwind scheme.

## Main declarations

* Vertex sign classification and indicator weights: `posBeta`, `posVertexSet`, `negVertexSet`,
  `posVertexCount`, `negVertexCount`, `sum_posBeta_eq_posVertexCount`,
  `posVertexCount_add_negVertexCount`, `posVertexCount_pos_of_avg_nonneg`,
  `sum_posBeta_pos_of_avg_nonneg`, `negVertexCount_eq_one_or_two`.
* Corrected vertex values and discrete depth conservation: `correctedDepthVal`,
  `correctedDepthVal_nonneg`, `correctedVertexW`, `correctedVertexH`, `correctedVertexH_nonneg`,
  `avg_correctedVertexH_eq`.
* Affine positivity correction, pointwise nonnegativity on the closed triangle and edge midpoints,
  and exact Lebesgue cell-average conservation: `correctedAffineW`, `correctedAffineH`,
  `positivityCorrectedW`, `positivityCorrectedH`, `correctedAffineH_nonneg_of_mem_closedSimplex`,
  `correctedAffineH_nonneg_edgeMidpoint`, `cellAverage_correctedAffineH_eq`,
  `positivityCorrectedH_nonneg_of_mem_closedSimplex`, `positivityCorrectedH_nonneg_edgeMidpoint`,
  `cellAverage_positivityCorrectedH_eq`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_01499

/-! ### 1. Vertex Sign Classification and Indicator Weights -/

section VertexClassification

/-- Indicator weight `β_k` equal to `1` when the reconstructed water surface lies at or above the
bed (`bVert k ≤ wVert k`) and `0` when it lies strictly below (`wVert k < bVert k`). -/
noncomputable def posBeta (wVert bVert : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  if bVert k ≤ wVert k then 1 else 0

/-- Definitional unfolding of `posBeta`. -/
theorem posBeta_def (wVert bVert : Fin 3 → ℝ) (k : Fin 3) :
    posBeta wVert bVert k = if bVert k ≤ wVert k then 1 else 0 := by rfl

/-- At a vertex with nonnegative reconstructed depth (`bVert k ≤ wVert k`), `posBeta` equals `1`.
-/
@[simp]
theorem posBeta_of_le {wVert bVert : Fin 3 → ℝ} {k : Fin 3} (h : bVert k ≤ wVert k) :
    posBeta wVert bVert k = 1 := by
  rw [posBeta_def]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- At a vertex with negative reconstructed depth (`wVert k < bVert k`), `posBeta` equals `0`. -/
@[simp]
theorem posBeta_of_lt {wVert bVert : Fin 3 → ℝ} {k : Fin 3} (h : wVert k < bVert k) :
    posBeta wVert bVert k = 0 := by
  rw [posBeta_def]
  split_ifs with hle
  · exact absurd h (not_lt_of_ge hle)
  · rfl

/-- The vertex indicator weight `posBeta` is always nonnegative. -/
theorem posBeta_nonneg (wVert bVert : Fin 3 → ℝ) (k : Fin 3) :
    0 ≤ posBeta wVert bVert k := by
  rw [posBeta_def]
  split_ifs <;> norm_num

/-- The set of triangle vertex indices at which the reconstructed water surface is at or above the
bottom topography (`bVert k ≤ wVert k`). -/
noncomputable def posVertexSet (wVert bVert : Fin 3 → ℝ) : Finset (Fin 3) :=
  Finset.univ.filter fun k ↦ bVert k ≤ wVert k

/-- Definitional unfolding of `posVertexSet`. -/
theorem posVertexSet_def (wVert bVert : Fin 3 → ℝ) :
    posVertexSet wVert bVert = Finset.univ.filter fun k ↦ bVert k ≤ wVert k := by rfl

/-- The set of triangle vertex indices at which the reconstructed water surface lies strictly below
the bottom topography (`wVert k < bVert k`). -/
noncomputable def negVertexSet (wVert bVert : Fin 3 → ℝ) : Finset (Fin 3) :=
  Finset.univ.filter fun k ↦ wVert k < bVert k

/-- Definitional unfolding of `negVertexSet`. -/
theorem negVertexSet_def (wVert bVert : Fin 3 → ℝ) :
    negVertexSet wVert bVert = Finset.univ.filter fun k ↦ wVert k < bVert k := by rfl

/-- Membership characterization for `posVertexSet`. -/
@[simp]
theorem mem_posVertexSet_iff {wVert bVert : Fin 3 → ℝ} {k : Fin 3} :
    k ∈ posVertexSet wVert bVert ↔ bVert k ≤ wVert k := by
  rw [posVertexSet_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Membership characterization for `negVertexSet`. -/
@[simp]
theorem mem_negVertexSet_iff {wVert bVert : Fin 3 → ℝ} {k : Fin 3} :
    k ∈ negVertexSet wVert bVert ↔ wVert k < bVert k := by
  rw [negVertexSet_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- The nonnegative-depth and negative-depth vertex index sets are disjoint. -/
theorem disjoint_posVertexSet_negVertexSet (wVert bVert : Fin 3 → ℝ) :
    Disjoint (posVertexSet wVert bVert) (negVertexSet wVert bVert) := by
  refine Finset.disjoint_left.mpr fun k hpos hneg ↦ ?_
  exact not_lt_of_ge (mem_posVertexSet_iff.mp hpos) (mem_negVertexSet_iff.mp hneg)

/-- The nonnegative-depth and negative-depth vertex index sets partition all three vertices of the
triangle. -/
theorem posVertexSet_union_negVertexSet (wVert bVert : Fin 3 → ℝ) :
    posVertexSet wVert bVert ∪ negVertexSet wVert bVert = Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_posVertexSet_iff, mem_negVertexSet_iff, Finset.mem_univ,
    iff_true]
  exact le_or_gt (bVert k) (wVert k)

/-- Number `n⁺` of triangle vertices with nonnegative reconstructed water depth. -/
noncomputable def posVertexCount (wVert bVert : Fin 3 → ℝ) : ℕ :=
  (posVertexSet wVert bVert).card

/-- Definitional unfolding of `posVertexCount`. -/
theorem posVertexCount_def (wVert bVert : Fin 3 → ℝ) :
    posVertexCount wVert bVert = (posVertexSet wVert bVert).card := by rfl

/-- Number `n⁻` of triangle vertices with strictly negative reconstructed water depth. -/
noncomputable def negVertexCount (wVert bVert : Fin 3 → ℝ) : ℕ :=
  (negVertexSet wVert bVert).card

/-- Definitional unfolding of `negVertexCount`. -/
theorem negVertexCount_def (wVert bVert : Fin 3 → ℝ) :
    negVertexCount wVert bVert = (negVertexSet wVert bVert).card := by rfl

/-- The sum of the three vertex indicator weights `posBeta` equals `posVertexCount`. -/
theorem sum_posBeta_eq_posVertexCount (wVert bVert : Fin 3 → ℝ) :
    ∑ k : Fin 3, posBeta wVert bVert k = (posVertexCount wVert bVert : ℝ) := by
  rw [posVertexCount_def, posVertexSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [posBeta_def]
  split_ifs <;> simp

/-- The nonnegative-depth and negative-depth vertex counts sum to `3`. -/
theorem posVertexCount_add_negVertexCount (wVert bVert : Fin 3 → ℝ) :
    posVertexCount wVert bVert + negVertexCount wVert bVert = 3 := by
  rw [posVertexCount_def, negVertexCount_def,
    ← Finset.card_union_of_disjoint (disjoint_posVertexSet_negVertexSet wVert bVert),
    posVertexSet_union_negVertexSet, Finset.card_univ, Fintype.card_fin]

/-- Whenever the arithmetic mean of the three vertex depths `wVert k - bVert k` is nonnegative, at
least one vertex has nonnegative depth (`1 ≤ posVertexCount wVert bVert`). -/
theorem posVertexCount_pos_of_avg_nonneg {wVert bVert : Fin 3 → ℝ}
    (havg : 0 ≤ (1 / 3 : ℝ) * ∑ k : Fin 3, (wVert k - bVert k)) :
    1 ≤ posVertexCount wVert bVert := by
  by_contra hlt
  have hzero : posVertexCount wVert bVert = 0 := by omega
  have hall_lt : ∀ k : Fin 3, wVert k < bVert k := by
    intro k
    by_contra hge
    have hmem : k ∈ posVertexSet wVert bVert := mem_posVertexSet_iff.mpr (not_lt.mp hge)
    have hcard : 1 ≤ posVertexCount wVert bVert := by
      rw [posVertexCount_def]
      exact Finset.one_le_card.mpr ⟨k, hmem⟩
    omega
  rw [Fin.sum_univ_three] at havg
  linarith [hall_lt 0, hall_lt 1, hall_lt 2]

/-- Whenever the average vertex depth is nonnegative, the sum of the indicator weights `posBeta`
is strictly positive. -/
theorem sum_posBeta_pos_of_avg_nonneg {wVert bVert : Fin 3 → ℝ}
    (havg : 0 ≤ (1 / 3 : ℝ) * ∑ k : Fin 3, (wVert k - bVert k)) :
    0 < ∑ k : Fin 3, posBeta wVert bVert k := by
  rw [sum_posBeta_eq_posVertexCount]
  have hpos : 1 ≤ posVertexCount wVert bVert := posVertexCount_pos_of_avg_nonneg havg
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos

/-- Exact classification of cells requiring positivity correction: when the average vertex depth
is nonnegative and at least one vertex has negative depth, strictly one or two vertices have
negative depth. -/
theorem negVertexCount_eq_one_or_two {wVert bVert : Fin 3 → ℝ}
    (havg : 0 ≤ (1 / 3 : ℝ) * ∑ k : Fin 3, (wVert k - bVert k))
    (hneg : ∃ k : Fin 3, wVert k < bVert k) :
    negVertexCount wVert bVert = 1 ∨ negVertexCount wVert bVert = 2 := by
  have hpos : 1 ≤ posVertexCount wVert bVert := posVertexCount_pos_of_avg_nonneg havg
  have hsum : posVertexCount wVert bVert + negVertexCount wVert bVert = 3 :=
    posVertexCount_add_negVertexCount wVert bVert
  obtain ⟨k, hk⟩ := hneg
  have hneg_ge : 1 ≤ negVertexCount wVert bVert := by
    rw [negVertexCount_def]
    exact Finset.one_le_card.mpr ⟨k, mem_negVertexSet_iff.mpr hk⟩
  omega

end VertexClassification

/-! ### 2. Corrected Vertex Values and Discrete Conservation -/

section VertexCorrection

/-- The positive vertex depth value `h̃_j = 3 * hBar / ∑ k, β_k` assigned to all vertices with
`bVert k ≤ wVert k` during positivity correction. -/
noncomputable def correctedDepthVal (wVert bVert : Fin 3 → ℝ) (hBar : ℝ) : ℝ :=
  3 * hBar / ∑ k : Fin 3, posBeta wVert bVert k

/-- Definitional unfolding of `correctedDepthVal`. -/
theorem correctedDepthVal_def (wVert bVert : Fin 3 → ℝ) (hBar : ℝ) :
    correctedDepthVal wVert bVert hBar = 3 * hBar / ∑ k : Fin 3, posBeta wVert bVert k := by rfl

/-- The corrected vertex depth value `correctedDepthVal` is nonnegative whenever `0 ≤ hBar`. -/
theorem correctedDepthVal_nonneg (wVert bVert : Fin 3 → ℝ) {hBar : ℝ} (hh : 0 ≤ hBar) :
    0 ≤ correctedDepthVal wVert bVert hBar := by
  rw [correctedDepthVal_def]
  refine div_nonneg (by linarith) ?_
  exact Finset.sum_nonneg fun k _ ↦ posBeta_nonneg wVert bVert k

/-- When two vertices have negative reconstructed depth (`negVertexCount = 2`), the single
remaining positive vertex receives corrected depth `3 * hBar`. -/
theorem correctedDepthVal_of_negVertexCount_eq_two {wVert bVert : Fin 3 → ℝ} (hBar : ℝ)
    (hneg : negVertexCount wVert bVert = 2) :
    correctedDepthVal wVert bVert hBar = 3 * hBar := by
  have hpos : posVertexCount wVert bVert = 1 := by
    have hsum := posVertexCount_add_negVertexCount wVert bVert
    omega
  rw [correctedDepthVal_def, sum_posBeta_eq_posVertexCount, hpos]
  norm_num

/-- When one vertex has negative reconstructed depth (`negVertexCount = 1`), the two remaining
positive vertices each receive corrected depth `3 * hBar / 2`. -/
theorem correctedDepthVal_of_negVertexCount_eq_one {wVert bVert : Fin 3 → ℝ} (hBar : ℝ)
    (hneg : negVertexCount wVert bVert = 1) :
    correctedDepthVal wVert bVert hBar = 3 * hBar / 2 := by
  have hpos : posVertexCount wVert bVert = 2 := by
    have hsum := posVertexCount_add_negVertexCount wVert bVert
    omega
  rw [correctedDepthVal_def, sum_posBeta_eq_posVertexCount, hpos]
  norm_num

/-- Corrected water-surface elevation at vertex `k`: set to `bVert k` where `wVert k < bVert k`,
and to `correctedDepthVal wVert bVert hBar + bVert k` where `bVert k ≤ wVert k`. -/
noncomputable def correctedVertexW (wVert bVert : Fin 3 → ℝ) (hBar : ℝ) (k : Fin 3) : ℝ :=
  if bVert k ≤ wVert k then correctedDepthVal wVert bVert hBar + bVert k else bVert k

/-- Definitional unfolding of `correctedVertexW`. -/
theorem correctedVertexW_def (wVert bVert : Fin 3 → ℝ) (hBar : ℝ) (k : Fin 3) :
    correctedVertexW wVert bVert hBar k =
      if bVert k ≤ wVert k then correctedDepthVal wVert bVert hBar + bVert k else bVert k := by
  rfl

/-- Corrected water depth `h_{jk}^{corr} = w_{jk}^{corr} - B_{jk}` at vertex `k`. -/
noncomputable def correctedVertexH (wVert bVert : Fin 3 → ℝ) (hBar : ℝ) (k : Fin 3) : ℝ :=
  correctedVertexW wVert bVert hBar k - bVert k

/-- Definitional unfolding of `correctedVertexH`. -/
theorem correctedVertexH_def (wVert bVert : Fin 3 → ℝ) (hBar : ℝ) (k : Fin 3) :
    correctedVertexH wVert bVert hBar k = correctedVertexW wVert bVert hBar k - bVert k := by rfl

/-- Evaluation of `correctedVertexW` at a vertex with `bVert k ≤ wVert k`. -/
@[simp]
theorem correctedVertexW_of_le {wVert bVert : Fin 3 → ℝ} {hBar : ℝ} {k : Fin 3}
    (h : bVert k ≤ wVert k) :
    correctedVertexW wVert bVert hBar k = correctedDepthVal wVert bVert hBar + bVert k := by
  rw [correctedVertexW_def]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- Evaluation of `correctedVertexW` at a vertex with `wVert k < bVert k`. -/
@[simp]
theorem correctedVertexW_of_lt {wVert bVert : Fin 3 → ℝ} {hBar : ℝ} {k : Fin 3}
    (h : wVert k < bVert k) :
    correctedVertexW wVert bVert hBar k = bVert k := by
  rw [correctedVertexW_def]
  split_ifs with hle
  · exact absurd h (not_lt_of_ge hle)
  · rfl

/-- Evaluation of `correctedVertexH` at a vertex with `bVert k ≤ wVert k`. -/
@[simp]
theorem correctedVertexH_of_le {wVert bVert : Fin 3 → ℝ} {hBar : ℝ} {k : Fin 3}
    (h : bVert k ≤ wVert k) :
    correctedVertexH wVert bVert hBar k = correctedDepthVal wVert bVert hBar := by
  rw [correctedVertexH_def, correctedVertexW_of_le h, add_sub_cancel_right]

/-- Evaluation of `correctedVertexH` at a vertex with `wVert k < bVert k`. -/
@[simp]
theorem correctedVertexH_of_lt {wVert bVert : Fin 3 → ℝ} {hBar : ℝ} {k : Fin 3}
    (h : wVert k < bVert k) :
    correctedVertexH wVert bVert hBar k = 0 := by
  rw [correctedVertexH_def, correctedVertexW_of_lt h, sub_self]

/-- Every corrected vertex depth is nonnegative whenever `0 ≤ hBar`. -/
theorem correctedVertexH_nonneg (wVert bVert : Fin 3 → ℝ) {hBar : ℝ} (hh : 0 ≤ hBar) (k : Fin 3) :
    0 ≤ correctedVertexH wVert bVert hBar k := by
  rcases le_or_gt (bVert k) (wVert k) with hle | hlt
  · rw [correctedVertexH_of_le hle]
    exact correctedDepthVal_nonneg wVert bVert hh
  · rw [correctedVertexH_of_lt hlt]

/-- Every corrected vertex water surface lies at or above the bed whenever `0 ≤ hBar`. -/
theorem bVert_le_correctedVertexW (wVert bVert : Fin 3 → ℝ) {hBar : ℝ} (hh : 0 ≤ hBar)
    (k : Fin 3) :
    bVert k ≤ correctedVertexW wVert bVert hBar k := by
  have h := correctedVertexH_nonneg wVert bVert hh k
  rw [correctedVertexH_def] at h
  linarith

/-- Discrete depth conservation across the three triangle vertices: splitting the sum over
`negVertexSet` (where `correctedVertexH = 0`) and `posVertexSet` (where
`correctedVertexH = correctedDepthVal`) yields an arithmetic mean equal to `hBar` whenever at
least one vertex has nonnegative reconstructed depth. -/
theorem avg_correctedVertexH_eq {wVert bVert : Fin 3 → ℝ} (hBar : ℝ)
    (hpos : 1 ≤ posVertexCount wVert bVert) :
    (1 / 3 : ℝ) * ∑ k : Fin 3, correctedVertexH wVert bVert hBar k = hBar := by
  have hunion : negVertexSet wVert bVert ∪ posVertexSet wVert bVert = Finset.univ := by
    rw [Finset.union_comm, posVertexSet_union_negVertexSet]
  have hdisj : Disjoint (negVertexSet wVert bVert) (posVertexSet wVert bVert) :=
    (disjoint_posVertexSet_negVertexSet wVert bVert).symm
  have hsplit : ∑ k : Fin 3, correctedVertexH wVert bVert hBar k =
      ∑ k ∈ negVertexSet wVert bVert, correctedVertexH wVert bVert hBar k +
        ∑ k ∈ posVertexSet wVert bVert, correctedVertexH wVert bVert hBar k := by
    rw [← hunion, Finset.sum_union hdisj]
  have hneg_zero :
      ∑ k ∈ negVertexSet wVert bVert, correctedVertexH wVert bVert hBar k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ correctedVertexH_of_lt (mem_negVertexSet_iff.mp hk)
  have hpos_sum :
      ∑ k ∈ posVertexSet wVert bVert, correctedVertexH wVert bVert hBar k =
        (posVertexCount wVert bVert : ℝ) * correctedDepthVal wVert bVert hBar := by
    rw [Finset.sum_congr rfl fun k hk ↦ correctedVertexH_of_le (mem_posVertexSet_iff.mp hk),
      Finset.sum_const, nsmul_eq_mul, posVertexCount_def]
  have hcard_ne : (posVertexCount wVert bVert : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [hsplit, hneg_zero, zero_add, hpos_sum, correctedDepthVal_def, sum_posBeta_eq_posVertexCount]
  field_simp [hcard_ne]

end VertexCorrection

/-! ### 3. Affine Triangle Positivity Correction, Nonnegativity, and Conservation -/

section AffineTriangleCorrection

/-- The corrected affine water-surface elevation interpolating the positivity-corrected vertex
values on a planar triangle `T`. -/
noncomputable def correctedAffineW (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  affineFromVertices T
    (correctedVertexW (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k))
      (cellAverage T (fun x ↦ wRec x - bAff x)))

/-- Definitional unfolding of `correctedAffineW`. -/
theorem correctedAffineW_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    correctedAffineW T wRec bAff =
      affineFromVertices T
        (correctedVertexW (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k))
          (cellAverage T (fun x ↦ wRec x - bAff x))) := by rfl

/-- Evaluating `correctedAffineW` at triangle vertex `T.points k` recovers `correctedVertexW`. -/
@[simp]
theorem correctedAffineW_apply_point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (k : Fin 3) :
    correctedAffineW T wRec bAff (T.points k) =
      correctedVertexW (fun j ↦ wRec (T.points j)) (fun j ↦ bAff (T.points j))
        (cellAverage T (fun x ↦ wRec x - bAff x)) k := by
  rw [correctedAffineW_def, affineFromVertices_apply_point]

/-- The corrected affine water depth `correctedAffineW T wRec bAff - bAff` on a planar triangle
`T`. -/
noncomputable def correctedAffineH (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  correctedAffineW T wRec bAff - bAff

/-- Definitional unfolding of `correctedAffineH`. -/
theorem correctedAffineH_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    correctedAffineH T wRec bAff = correctedAffineW T wRec bAff - bAff := by rfl

/-- Pointwise evaluation of `correctedAffineH`. -/
@[simp]
theorem correctedAffineH_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    correctedAffineH T wRec bAff x = correctedAffineW T wRec bAff x - bAff x := by rfl

/-- Evaluating `correctedAffineH` at triangle vertex `T.points k` recovers `correctedVertexH`. -/
theorem correctedAffineH_apply_point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (k : Fin 3) :
    correctedAffineH T wRec bAff (T.points k) =
      correctedVertexH (fun j ↦ wRec (T.points j)) (fun j ↦ bAff (T.points j))
        (cellAverage T (fun x ↦ wRec x - bAff x)) k := by
  rw [correctedAffineH_apply, correctedAffineW_apply_point, correctedVertexH_def]

/-- Conditional positivity-preserving water-surface reconstruction on `T`: leaves `wRec` unchanged
when all three vertices satisfy `bAff (T.points k) ≤ wRec (T.points k)`, and otherwise replaces
`wRec` by `correctedAffineW T wRec bAff`. -/
noncomputable def positivityCorrectedW (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  if ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k) then
    wRec
  else
    correctedAffineW T wRec bAff

/-- Definitional unfolding of `positivityCorrectedW`. -/
theorem positivityCorrectedW_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    positivityCorrectedW T wRec bAff =
      if ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k) then
        wRec
      else
        correctedAffineW T wRec bAff := by rfl

/-- Conditional positivity-preserving affine water depth `positivityCorrectedW T wRec bAff - bAff`.
-/
noncomputable def positivityCorrectedH (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  positivityCorrectedW T wRec bAff - bAff

/-- Definitional unfolding of `positivityCorrectedH`. -/
theorem positivityCorrectedH_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    positivityCorrectedH T wRec bAff = positivityCorrectedW T wRec bAff - bAff := by rfl

/-- Pointwise evaluation of `positivityCorrectedH`. -/
@[simp]
theorem positivityCorrectedH_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    positivityCorrectedH T wRec bAff x = positivityCorrectedW T wRec bAff x - bAff x := by rfl

/-- When all three triangle vertices have nonnegative reconstructed depth, `positivityCorrectedW`
leaves `wRec` unchanged. -/
@[simp]
theorem positivityCorrectedW_eq_self_of_nonneg
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h : ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k)) :
    positivityCorrectedW T wRec bAff = wRec := by
  rw [positivityCorrectedW_def]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- When at least one triangle vertex has strictly negative reconstructed depth,
`positivityCorrectedW` applies `correctedAffineW`. -/
theorem positivityCorrectedW_eq_correctedAffineW_of_exists_lt
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h : ∃ k : Fin 3, wRec (T.points k) < bAff (T.points k)) :
    positivityCorrectedW T wRec bAff = correctedAffineW T wRec bAff := by
  rw [positivityCorrectedW_def]
  split_ifs with hall
  · obtain ⟨k, hk⟩ := h
    exact absurd hk (not_lt_of_ge (hall k))
  · rfl

/-- When all three triangle vertices have nonnegative reconstructed depth, `positivityCorrectedH`
reduces to `wRec - bAff`. -/
theorem positivityCorrectedH_eq_sub_of_nonneg
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h : ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k)) :
    positivityCorrectedH T wRec bAff = wRec - bAff := by
  rw [positivityCorrectedH_def, positivityCorrectedW_eq_self_of_nonneg h]

/-- When at least one triangle vertex has strictly negative reconstructed depth,
`positivityCorrectedH` reduces to `correctedAffineH`. -/
theorem positivityCorrectedH_eq_correctedAffineH_of_exists_lt
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h : ∃ k : Fin 3, wRec (T.points k) < bAff (T.points k)) :
    positivityCorrectedH T wRec bAff = correctedAffineH T wRec bAff := by
  rw [positivityCorrectedH_def, positivityCorrectedW_eq_correctedAffineW_of_exists_lt h,
    correctedAffineH_def]

/-- An affine scalar function that is nonnegative at all three vertices of a planar triangle `T`
is nonnegative at every point of `T.closedSimplex`. -/
theorem affine_nonneg_of_mem_closedSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (hvert : ∀ k : Fin 3, 0 ≤ f (T.points k))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    0 ≤ f x := by
  rw [← affineFromVertices_eq_self T f, affineFromVertices_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hvert k) ?_
  exact (FiniteElement.mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg T).mp hx k

/-- Every edge midpoint of a planar triangle `T` belongs to `T.closedSimplex`. -/
theorem edgeMidpoint_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) :
    edgeMidpoint T k ∈ T.closedSimplex := by
  rw [FiniteElement.mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg]
  intro i
  rw [affine_edgeMidpoint_eq_avg, FiniteElement.barycentricCoord_apply_vertex,
    FiniteElement.barycentricCoord_apply_vertex]
  split_ifs <;> norm_num

private lemma cellAverage_sub_eq_sum_vertices
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    cellAverage T (fun x ↦ wRec x - bAff x) =
      (1 / 3 : ℝ) * ∑ k : Fin 3, (wRec (T.points k) - bAff (T.points k)) := by
  have hfun : (fun x ↦ wRec x - bAff x) = ⇑(wRec - bAff) := by
    ext x
    rfl
  rw [hfun, cellAverage_affine_eq_sum_vertices]
  rfl

/-- Whenever the cell-averaged depth over `T` is nonnegative, `correctedAffineH` is nonnegative
at every point of `T.closedSimplex`. -/
theorem correctedAffineH_nonneg_of_mem_closedSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    0 ≤ correctedAffineH T wRec bAff x := by
  refine affine_nonneg_of_mem_closedSimplex (fun k ↦ ?_) hx
  rw [correctedAffineH_apply_point]
  exact correctedVertexH_nonneg _ _ havg k

/-- Whenever the cell-averaged depth over `T` is nonnegative, `correctedAffineH` is nonnegative
at every edge midpoint of `T`. -/
theorem correctedAffineH_nonneg_edgeMidpoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x)) (k : Fin 3) :
    0 ≤ correctedAffineH T wRec bAff (edgeMidpoint T k) :=
  correctedAffineH_nonneg_of_mem_closedSimplex havg (edgeMidpoint_mem_closedSimplex T k)

/-- Exact Lebesgue cell-average depth conservation for `correctedAffineH`: whenever the cell
average of `wRec - bAff` over `T` is nonnegative, `correctedAffineH T wRec bAff` has the same
exact Lebesgue cell average over `T`. -/
theorem cellAverage_correctedAffineH_eq
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x)) :
    cellAverage T (correctedAffineH T wRec bAff) =
      cellAverage T (fun x ↦ wRec x - bAff x) := by
  have hsub : cellAverage T (fun x ↦ wRec x - bAff x) =
      (1 / 3 : ℝ) * ∑ k : Fin 3, (wRec (T.points k) - bAff (T.points k)) :=
    cellAverage_sub_eq_sum_vertices T wRec bAff
  have hpos : 1 ≤ posVertexCount (fun k ↦ wRec (T.points k)) (fun k ↦ bAff (T.points k)) :=
    posVertexCount_pos_of_avg_nonneg (hsub ▸ havg)
  rw [cellAverage_affine_eq_sum_vertices]
  simp_rw [correctedAffineH_apply_point]
  exact avg_correctedVertexH_eq (cellAverage T (fun x ↦ wRec x - bAff x)) hpos

/-- Exact Lebesgue cell-average water-surface conservation for `correctedAffineW`. -/
theorem cellAverage_correctedAffineW_eq
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x)) :
    cellAverage T (correctedAffineW T wRec bAff) = cellAverage T wRec := by
  have hh := cellAverage_correctedAffineH_eq havg
  rw [cellAverage_affine_eq_sum_vertices, cellAverage_sub_eq_sum_vertices] at hh
  rw [cellAverage_affine_eq_sum_vertices, cellAverage_affine_eq_sum_vertices]
  simp_rw [correctedAffineH_apply, Finset.sum_sub_distrib, mul_sub] at hh
  linarith

/-- Whenever the cell-averaged depth over `T` is nonnegative, the conditional positivity-corrected
water depth `positivityCorrectedH` is nonnegative at every point of `T.closedSimplex`. -/
theorem positivityCorrectedH_nonneg_of_mem_closedSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    0 ≤ positivityCorrectedH T wRec bAff x := by
  by_cases hall : ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k)
  · rw [positivityCorrectedH_eq_sub_of_nonneg hall]
    exact affine_nonneg_of_mem_closedSimplex (fun k ↦ sub_nonneg.mpr (hall k)) hx
  · push Not at hall
    rw [positivityCorrectedH_eq_correctedAffineH_of_exists_lt hall]
    exact correctedAffineH_nonneg_of_mem_closedSimplex havg hx

/-- Whenever the cell-averaged depth over `T` is nonnegative, `positivityCorrectedH` is
nonnegative at every edge midpoint of `T`. -/
theorem positivityCorrectedH_nonneg_edgeMidpoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x)) (k : Fin 3) :
    0 ≤ positivityCorrectedH T wRec bAff (edgeMidpoint T k) :=
  positivityCorrectedH_nonneg_of_mem_closedSimplex havg (edgeMidpoint_mem_closedSimplex T k)

/-- Exact Lebesgue cell-average depth conservation for `positivityCorrectedH`: whenever the cell
average of `wRec - bAff` over `T` is nonnegative, `positivityCorrectedH T wRec bAff` preserves
the exact Lebesgue cell average over `T`. -/
theorem cellAverage_positivityCorrectedH_eq
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x)) :
    cellAverage T (positivityCorrectedH T wRec bAff) =
      cellAverage T (fun x ↦ wRec x - bAff x) := by
  by_cases hall : ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k)
  · rw [positivityCorrectedH_eq_sub_of_nonneg hall]
    rfl
  · push Not at hall
    rw [positivityCorrectedH_eq_correctedAffineH_of_exists_lt hall]
    exact cellAverage_correctedAffineH_eq havg

/-- Exact Lebesgue cell-average water-surface conservation for `positivityCorrectedW`. -/
theorem cellAverage_positivityCorrectedW_eq
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {wRec bAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (havg : 0 ≤ cellAverage T (fun x ↦ wRec x - bAff x)) :
    cellAverage T (positivityCorrectedW T wRec bAff) = cellAverage T wRec := by
  by_cases hall : ∀ k : Fin 3, bAff (T.points k) ≤ wRec (T.points k)
  · rw [positivityCorrectedW_eq_self_of_nonneg hall]
  · push Not at hall
    rw [positivityCorrectedW_eq_correctedAffineW_of_exists_lt hall]
    exact cellAverage_correctedAffineW_eq havg

end AffineTriangleCorrection

end Papers.arxiv_2210_01499
