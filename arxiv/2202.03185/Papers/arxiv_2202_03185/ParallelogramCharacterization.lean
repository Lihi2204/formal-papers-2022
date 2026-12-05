module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.DenselyOrdered
public import Papers.arxiv_2202_03185.PlanarL1Intersections
public import Papers.arxiv_2202_03185.PlanarL1Classification

/-!
# Parallelogram Characterization and Last-Ranked Candidate Exclusion

Formalization of the parallelogram characterization in Section 4.2 (,
lines 862–927) and Appendix A.4 (, lines 1998–2209) of `arXiv:2202.03185v2`
under standard Lean axioms:
* Diagonal lines `diagPlusLine` and `diagMinusLine`, parallelogram vertices `paralVertexA` and
  `paralVertexB`, closed parallelogram `paralClosed`, and open interior `paralInterior`.
* Parallelogram dichotomy: if one of three candidates lies inside the
  open parallelogram determined by the other two, all pairwise and triple bisectors are empty
  (unconditionally); otherwise under Footnote 4's non-diagonal condition (and in particular for
  pairwise Type 1 pairs) the three bisectors meet in a unique point.
* Last-ranked exclusion: a candidate lying in `paralInterior` of
  two others is strictly closer in $\ell_1$-distance to at least one of them at every point of the
  plane and is therefore never ranked last.

## Main declarations

- `Papers.arxiv_2202_03185.diagPlusLine`, `Papers.arxiv_2202_03185.diagMinusLine`,
  `Papers.arxiv_2202_03185.paralVertexA`, `Papers.arxiv_2202_03185.paralVertexB`,
  `Papers.arxiv_2202_03185.paralClosed`, `Papers.arxiv_2202_03185.paralInterior`,
  `Papers.arxiv_2202_03185.mem_paralClosed_iff`,
  `Papers.arxiv_2202_03185.mem_paralInterior_iff`,
  `Papers.arxiv_2202_03185.notMem_diagonals_of_isType1Pair`.
- `Papers.arxiv_2202_03185.bisector_pairwise_inter_empty_of_any_mem_paralInterior`,
  `existsUnique_mem_bisector_inter_of_notMem_diagonals_notMem_paralInterior`,
  `Papers.arxiv_2202_03185.existsUnique_mem_bisector_inter_of_isType1Pair_notMem_paralInterior`,
  `Papers.arxiv_2202_03185.bisector_inter_paralInterior_dichotomy`,
  `Papers.arxiv_2202_03185.boundaryHypersurface_inter_paralInterior_dichotomy`.
- `Papers.arxiv_2202_03185.norm_sub_lt_max_of_mem_paralInterior`,
  `Papers.arxiv_2202_03185.not_prefers_and_prefers_of_mem_paralInterior`,
  `Papers.arxiv_2202_03185.not_prefers_and_prefers_of_isCandidateRep_mem_paralInterior`,
  `Papers.arxiv_2202_03185.not_isRankedLast_of_mem_paralInterior`,
  `Papers.arxiv_2202_03185.notMem_voterLastRankedCandidates_of_mem_paralInterior`,
  `Papers.arxiv_2202_03185.notMem_lastRankedCandidates_of_mem_paralInterior`.

## Source correspondence

- `main.tex` (lines 862–927 and 1998–2209):
  - : `diagPlusLine`, `diagMinusLine`, `paralVertexA`, `paralVertexB`,
    `paralClosed`, `paralInterior`, `notMem_diagonals_of_isType1Pair`.
  - , :
    `bisector_pairwise_inter_empty_of_any_mem_paralInterior`,
    `existsUnique_mem_bisector_inter_of_notMem_diagonals_notMem_paralInterior`,
    `existsUnique_mem_bisector_inter_of_isType1Pair_notMem_paralInterior`,
    `bisector_inter_paralInterior_dichotomy`,
    `boundaryHypersurface_inter_paralInterior_dichotomy`.
  - : `norm_sub_lt_max_of_mem_paralInterior`,
    `not_prefers_and_prefers_of_mem_paralInterior`,
    `not_prefers_and_prefers_of_isCandidateRep_mem_paralInterior`,
    `not_isRankedLast_of_mem_paralInterior`,
    `notMem_voterLastRankedCandidates_of_mem_paralInterior`,
    `notMem_lastRankedCandidates_of_mem_paralInterior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Diagonals and Parallelogram -/

/-- The `+` diagonal line through `p : PlaneL1`, consisting of points `z` with
`z 1 = z 0 - p 0 + p 1` (equivalently `z 0 - z 1 = p 0 - p 1`). -/
def diagPlusLine (p : PlaneL1) : Set PlaneL1 :=
  { z : PlaneL1 | z 1 = z 0 - p 0 + p 1 }

/-- Definition unfolding for `diagPlusLine`. -/
theorem diagPlusLine_def (p : PlaneL1) :
    diagPlusLine p = { z : PlaneL1 | z 1 = z 0 - p 0 + p 1 } := by rfl

/-- Membership characterization for `diagPlusLine`. -/
@[simp] theorem mem_diagPlusLine_iff (p z : PlaneL1) :
    z ∈ diagPlusLine p ↔ z 1 = z 0 - p 0 + p 1 := by rfl

/-- The `-` diagonal line through `p : PlaneL1`, consisting of points `z` with
`z 1 = -z 0 + p 0 + p 1` (equivalently `z 0 + z 1 = p 0 + p 1`). -/
def diagMinusLine (p : PlaneL1) : Set PlaneL1 :=
  { z : PlaneL1 | z 1 = -z 0 + p 0 + p 1 }

/-- Definition unfolding for `diagMinusLine`. -/
theorem diagMinusLine_def (p : PlaneL1) :
    diagMinusLine p = { z : PlaneL1 | z 1 = -z 0 + p 0 + p 1 } := by rfl

/-- Membership characterization for `diagMinusLine`. -/
@[simp] theorem mem_diagMinusLine_iff (p z : PlaneL1) :
    z ∈ diagMinusLine p ↔ z 1 = -z 0 + p 0 + p 1 := by rfl

/-- Unique intersection vertex `A` of `diagPlusLine p` and `diagMinusLine q`. -/
noncomputable def paralVertexA (p q : PlaneL1) : PlaneL1 :=
  planeL1Pt ((p 0 - p 1 + q 0 + q 1) / 2) ((-p 0 + p 1 + q 0 + q 1) / 2)

/-- Definition unfolding for `paralVertexA`. -/
theorem paralVertexA_def (p q : PlaneL1) :
    paralVertexA p q =
      planeL1Pt ((p 0 - p 1 + q 0 + q 1) / 2) ((-p 0 + p 1 + q 0 + q 1) / 2) := by rfl

/-- First coordinate of `paralVertexA p q`. -/
@[simp] theorem paralVertexA_zero (p q : PlaneL1) :
    paralVertexA p q 0 = (p 0 - p 1 + q 0 + q 1) / 2 := by rfl

/-- Second coordinate of `paralVertexA p q`. -/
@[simp] theorem paralVertexA_one (p q : PlaneL1) :
    paralVertexA p q 1 = (-p 0 + p 1 + q 0 + q 1) / 2 := by rfl

/-- Unique intersection vertex `B` of `diagMinusLine p` and `diagPlusLine q`. -/
noncomputable def paralVertexB (p q : PlaneL1) : PlaneL1 :=
  planeL1Pt ((p 0 + p 1 + q 0 - q 1) / 2) ((p 0 + p 1 - q 0 + q 1) / 2)

/-- Definition unfolding for `paralVertexB`. -/
theorem paralVertexB_def (p q : PlaneL1) :
    paralVertexB p q =
      planeL1Pt ((p 0 + p 1 + q 0 - q 1) / 2) ((p 0 + p 1 - q 0 + q 1) / 2) := by rfl

/-- First coordinate of `paralVertexB p q`. -/
@[simp] theorem paralVertexB_zero (p q : PlaneL1) :
    paralVertexB p q 0 = (p 0 + p 1 + q 0 - q 1) / 2 := by rfl

/-- Second coordinate of `paralVertexB p q`. -/
@[simp] theorem paralVertexB_one (p q : PlaneL1) :
    paralVertexB p q 1 = (p 0 + p 1 - q 0 + q 1) / 2 := by rfl

/-- Swapping arguments exchanges `paralVertexA` and `paralVertexB`. -/
theorem paralVertexB_eq_paralVertexA_swap (p q : PlaneL1) :
    paralVertexB p q = paralVertexA q p := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [paralVertexB_zero, paralVertexB_one, paralVertexA_zero, paralVertexA_one] <;> ring

/-- Membership characterization of `diagPlusLine p ∩ diagMinusLine q`. -/
theorem mem_diagPlusLine_inter_diagMinusLine_iff (p q z : PlaneL1) :
    z ∈ diagPlusLine p ∩ diagMinusLine q ↔ z = paralVertexA p q := by
  simp only [Set.mem_inter_iff, mem_diagPlusLine_iff, mem_diagMinusLine_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact PiLp.ext (Fin.forall_fin_two.mpr
      ⟨by simp only [paralVertexA_zero]; linarith, by simp only [paralVertexA_one]; linarith⟩)
  · rintro rfl
    simp only [paralVertexA_zero, paralVertexA_one]
    constructor <;> ring

/-- `paralVertexA p q` is the unique intersection point of `diagPlusLine p` and
`diagMinusLine q`. -/
theorem existsUnique_mem_diagPlusLine_inter_diagMinusLine (p q : PlaneL1) :
    ∃! z : PlaneL1, z ∈ diagPlusLine p ∩ diagMinusLine q :=
  ⟨paralVertexA p q, (mem_diagPlusLine_inter_diagMinusLine_iff p q _).mpr rfl,
    fun _ hz ↦ (mem_diagPlusLine_inter_diagMinusLine_iff p q _).mp hz⟩

/-- Membership characterization of `diagMinusLine p ∩ diagPlusLine q`. -/
theorem mem_diagMinusLine_inter_diagPlusLine_iff (p q z : PlaneL1) :
    z ∈ diagMinusLine p ∩ diagPlusLine q ↔ z = paralVertexB p q := by
  rw [Set.inter_comm, mem_diagPlusLine_inter_diagMinusLine_iff, paralVertexB_eq_paralVertexA_swap]

/-- `paralVertexB p q` is the unique intersection point of `diagMinusLine p` and
`diagPlusLine q`. -/
theorem existsUnique_mem_diagMinusLine_inter_diagPlusLine (p q : PlaneL1) :
    ∃! z : PlaneL1, z ∈ diagMinusLine p ∩ diagPlusLine q :=
  ⟨paralVertexB p q, (mem_diagMinusLine_inter_diagPlusLine_iff p q _).mpr rfl,
    fun _ hz ↦ (mem_diagMinusLine_inter_diagPlusLine_iff p q _).mp hz⟩

/-- The closed parallelogram determined by `p, q : PlaneL1`, defined as the convex hull of its
four vertices `p`, `paralVertexA p q`, `q`, and `paralVertexB p q`. -/
noncomputable def paralClosed (p q : PlaneL1) : Set PlaneL1 :=
  convexHull ℝ ({p, paralVertexA p q, q, paralVertexB p q} : Set PlaneL1)

/-- Definition unfolding for `paralClosed`. -/
theorem paralClosed_def (p q : PlaneL1) :
    paralClosed p q =
      convexHull ℝ ({p, paralVertexA p q, q, paralVertexB p q} : Set PlaneL1) := by rfl

/-- The open interior `paral(p, q)` of the parallelogram determined by `p` and `q`. -/
noncomputable def paralInterior (p q : PlaneL1) : Set PlaneL1 :=
  interior (paralClosed p q)

/-- Definition unfolding for `paralInterior`. -/
theorem paralInterior_def (p q : PlaneL1) :
    paralInterior p q = interior (paralClosed p q) := by rfl

private noncomputable def paralDiagCLE : PlaneL1 ≃L[ℝ] ℝ × ℝ where
  toFun z := (z 0 + z 1, z 0 - z 1)
  invFun w := planeL1Pt ((w.1 + w.2) / 2) ((w.1 - w.2) / 2)
  left_inv z := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [planeL1Pt_zero]; ring, by simp only [planeL1Pt_one]; ring⟩)
  right_inv w := Prod.ext
    (by simp only [planeL1Pt_zero, planeL1Pt_one]; ring)
    (by simp only [planeL1Pt_zero, planeL1Pt_one]; ring)
  map_add' z₁ z₂ := Prod.ext
    (by simp only [PiLp.add_apply, Prod.fst_add]; ring)
    (by simp only [PiLp.add_apply, Prod.snd_add]; ring)
  map_smul' c z := Prod.ext
    (by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]; ring)
    (by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring)
  continuous_toFun := by
    have h0 : Continuous (fun z : PlaneL1 ↦ z 0) :=
      (continuous_apply 0).comp (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous
    have h1 : Continuous (fun z : PlaneL1 ↦ z 1) :=
      (continuous_apply 1).comp (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous
    exact (h0.add h1).prodMk (h0.sub h1)
  continuous_invFun := by
    have heq : (fun w : ℝ × ℝ ↦ planeL1Pt ((w.1 + w.2) / 2) ((w.1 - w.2) / 2)) =
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
          fun w : ℝ × ℝ ↦ ![(w.1 + w.2) / 2, (w.1 - w.2) / 2] := by
      ext w i
      fin_cases i <;> rfl
    rw [heq]
    refine (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((continuous_fst.add continuous_snd).div_const 2)
    · exact ((continuous_fst.sub continuous_snd).div_const 2)

private lemma image_paralDiagCLE_vertices (p q : PlaneL1) :
    paralDiagCLE '' ({p, paralVertexA p q, q, paralVertexB p q} : Set PlaneL1) =
      ({min (p 0 + p 1) (q 0 + q 1), max (p 0 + p 1) (q 0 + q 1)} : Set ℝ) ×ˢ
        ({min (p 0 - p 1) (q 0 - q 1), max (p 0 - p 1) (q 0 - q 1)} : Set ℝ) := by
  have hA : paralDiagCLE (paralVertexA p q) = (q 0 + q 1, p 0 - p 1) := Prod.ext
    (by change paralVertexA p q 0 + paralVertexA p q 1 = q 0 + q 1
        simp only [paralVertexA_zero, paralVertexA_one]; ring)
    (by change paralVertexA p q 0 - paralVertexA p q 1 = p 0 - p 1
        simp only [paralVertexA_zero, paralVertexA_one]; ring)
  have hB : paralDiagCLE (paralVertexB p q) = (p 0 + p 1, q 0 - q 1) := Prod.ext
    (by change paralVertexB p q 0 + paralVertexB p q 1 = p 0 + p 1
        simp only [paralVertexB_zero, paralVertexB_one]; ring)
    (by change paralVertexB p q 0 - paralVertexB p q 1 = q 0 - q 1
        simp only [paralVertexB_zero, paralVertexB_one]; ring)
  have hset_pair : ∀ a b : ℝ, ({a, b} : Set ℝ) = {min a b, max a b} := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Set.pair_comm]
  rw [← hset_pair (p 0 + p 1) (q 0 + q 1), ← hset_pair (p 0 - p 1) (q 0 - q 1)]
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_prod]
  constructor
  · rintro ⟨w, hw, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (by simp only [paralVertexA_zero, paralVertexA_one]; ring),
        Or.inl (by simp only [paralVertexA_zero, paralVertexA_one]; ring)⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
    · exact ⟨Or.inl (by simp only [paralVertexB_zero, paralVertexB_one]; ring),
        Or.inr (by simp only [paralVertexB_zero, paralVertexB_one]; ring)⟩
  · rintro ⟨hu | hu, hv | hv⟩
    · exact ⟨p, Or.inl rfl, Prod.ext hu.symm hv.symm⟩
    · exact ⟨paralVertexB p q, Or.inr (Or.inr (Or.inr rfl)), hB.trans (Prod.ext hu.symm hv.symm)⟩
    · exact ⟨paralVertexA p q, Or.inr (Or.inl rfl), hA.trans (Prod.ext hu.symm hv.symm)⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inl rfl)), Prod.ext hu.symm hv.symm⟩

private lemma image_paralDiagCLE_paralClosed (p q : PlaneL1) :
    paralDiagCLE '' paralClosed p q =
      Set.Icc (min (p 0 + p 1) (q 0 + q 1)) (max (p 0 + p 1) (q 0 + q 1)) ×ˢ
        Set.Icc (min (p 0 - p 1) (q 0 - q 1)) (max (p 0 - p 1) (q 0 - q 1)) := by
  have himg := LinearMap.image_convexHull (paralDiagCLE.toLinearMap)
    ({p, paralVertexA p q, q, paralVertexB p q} : Set PlaneL1)
  change paralDiagCLE '' paralClosed p q = convexHull ℝ
    (paralDiagCLE '' ({p, paralVertexA p q, q, paralVertexB p q} : Set PlaneL1)) at himg
  rw [himg, image_paralDiagCLE_vertices, convexHull_prod, convexHull_pair, convexHull_pair,
    segment_eq_Icc min_le_max, segment_eq_Icc min_le_max]

private lemma image_paralDiagCLE_paralInterior (p q : PlaneL1) :
    paralDiagCLE '' paralInterior p q =
      Set.Ioo (min (p 0 + p 1) (q 0 + q 1)) (max (p 0 + p 1) (q 0 + q 1)) ×ˢ
        Set.Ioo (min (p 0 - p 1) (q 0 - q 1)) (max (p 0 - p 1) (q 0 - q 1)) := by
  have himg := paralDiagCLE.toHomeomorph.image_interior (paralClosed p q)
  change paralDiagCLE '' paralInterior p q = interior (paralDiagCLE '' paralClosed p q) at himg
  rw [himg, image_paralDiagCLE_paralClosed, interior_prod_eq, interior_Icc, interior_Icc]

/-- Membership characterization of the closed parallelogram `paralClosed p q`. -/
theorem mem_paralClosed_iff (p q z : PlaneL1) :
    z ∈ paralClosed p q ↔
      (min (p 0 + p 1) (q 0 + q 1) ≤ z 0 + z 1 ∧ z 0 + z 1 ≤ max (p 0 + p 1) (q 0 + q 1)) ∧
      (min (p 0 - p 1) (q 0 - q 1) ≤ z 0 - z 1 ∧ z 0 - z 1 ≤ max (p 0 - p 1) (q 0 - q 1)) := by
  rw [← paralDiagCLE.injective.mem_set_image, image_paralDiagCLE_paralClosed]
  rfl

/-- Membership characterization of the open parallelogram interior `paralInterior p q`. -/
theorem mem_paralInterior_iff (p q z : PlaneL1) :
    z ∈ paralInterior p q ↔
      (min (p 0 + p 1) (q 0 + q 1) < z 0 + z 1 ∧ z 0 + z 1 < max (p 0 + p 1) (q 0 + q 1)) ∧
      (min (p 0 - p 1) (q 0 - q 1) < z 0 - z 1 ∧ z 0 - z 1 < max (p 0 - p 1) (q 0 - q 1)) := by
  rw [← paralDiagCLE.injective.mem_set_image, image_paralDiagCLE_paralInterior]
  rfl

/-- Symmetry of `paralClosed` in its two endpoints. -/
theorem paralClosed_comm (p q : PlaneL1) : paralClosed p q = paralClosed q p := by
  ext z
  simp only [mem_paralClosed_iff, min_comm, max_comm]

/-- Symmetry of `paralInterior` in its two endpoints. -/
theorem paralInterior_comm (p q : PlaneL1) : paralInterior p q = paralInterior q p := by
  rw [paralInterior_def, paralInterior_def, paralClosed_comm]

/-- `paralInterior p q` is contained in `paralClosed p q`. -/
theorem paralInterior_subset_paralClosed (p q : PlaneL1) :
    paralInterior p q ⊆ paralClosed p q := by
  rw [paralInterior_def]
  exact interior_subset

/-- If `(p, q)` is a Type 1 pair, then `q` lies on neither diagonal through `p` (Footnote 4). -/
theorem notMem_diagonals_of_isType1Pair {p q : PlaneL1} (h : IsType1Pair p q) :
    q ∉ diagPlusLine p ∧ q ∉ diagMinusLine p := by
  rw [isType1Pair_iff] at h
  simp only [mem_diagPlusLine_iff, mem_diagMinusLine_iff]
  refine ⟨fun hplus ↦ h.2.2 ?_, fun hminus ↦ h.2.2 ?_⟩
  · have heq : p 0 - q 0 = p 1 - q 1 := by linarith
    rw [heq]
  · have heq : p 0 - q 0 = -(p 1 - q 1) := by linarith
    rw [heq, abs_neg]

/-! ### Parallelogram Characterization of Triple Intersections -/

private lemma isVerticalPair_iff_diag_mul_pos (p q : PlaneL1) :
    IsVerticalPair p q ↔
      0 < ((p 0 + p 1) - (q 0 + q 1)) * ((p 0 - p 1) - (q 0 - q 1)) := by
  rw [isVerticalPair_iff, ← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma isHorizontalPair_iff_diag_mul_neg (p q : PlaneL1) :
    IsHorizontalPair p q ↔
      ((p 0 + p 1) - (q 0 + q 1)) * ((p 0 - p 1) - (q 0 - q 1)) < 0 := by
  rw [isHorizontalPair_iff, ← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma all_vertical_or_horizontal_of_mem_paralInterior {c₁ c₂ c₃ : PlaneL1}
    (hmem : c₂ ∈ paralInterior c₁ c₃) :
    (IsVerticalPair c₁ c₂ ∧ IsVerticalPair c₁ c₃ ∧ IsVerticalPair c₂ c₃) ∨
      (IsHorizontalPair c₁ c₂ ∧ IsHorizontalPair c₁ c₃ ∧ IsHorizontalPair c₂ c₃) := by
  rw [mem_paralInterior_iff] at hmem
  rcases hmem with ⟨⟨hu_min, hu_max⟩, ⟨hv_min, hv_max⟩⟩
  have hu_ne : c₁ 0 + c₁ 1 ≠ c₃ 0 + c₃ 1 := fun h ↦ by
    rw [h, min_self] at hu_min; rw [h, max_self] at hu_max; linarith
  have hv_ne : c₁ 0 - c₁ 1 ≠ c₃ 0 - c₃ 1 := fun h ↦ by
    rw [h, min_self] at hv_min; rw [h, max_self] at hv_max; linarith
  rcases lt_or_gt_of_ne hu_ne with hu | hu <;> rcases lt_or_gt_of_ne hv_ne with hv | hv
  · rw [min_eq_left hu.le] at hu_min; rw [max_eq_right hu.le] at hu_max
    rw [min_eq_left hv.le] at hv_min; rw [max_eq_right hv.le] at hv_max
    refine Or.inl ⟨(isVerticalPair_iff_diag_mul_pos _ _).mpr ?_,
      (isVerticalPair_iff_diag_mul_pos _ _).mpr ?_,
      (isVerticalPair_iff_diag_mul_pos _ _).mpr ?_⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hu_min) (sub_neg.mpr hv_min)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hv)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hu_max) (sub_neg.mpr hv_max)
  · rw [min_eq_left hu.le] at hu_min; rw [max_eq_right hu.le] at hu_max
    rw [min_eq_right hv.le] at hv_min; rw [max_eq_left hv.le] at hv_max
    refine Or.inr ⟨(isHorizontalPair_iff_diag_mul_neg _ _).mpr ?_,
      (isHorizontalPair_iff_diag_mul_neg _ _).mpr ?_,
      (isHorizontalPair_iff_diag_mul_neg _ _).mpr ?_⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hu_min) (sub_pos.mpr hv_max)
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hu) (sub_pos.mpr hv)
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hu_max) (sub_pos.mpr hv_min)
  · rw [min_eq_right hu.le] at hu_min; rw [max_eq_left hu.le] at hu_max
    rw [min_eq_left hv.le] at hv_min; rw [max_eq_right hv.le] at hv_max
    refine Or.inr ⟨(isHorizontalPair_iff_diag_mul_neg _ _).mpr ?_,
      (isHorizontalPair_iff_diag_mul_neg _ _).mpr ?_,
      (isHorizontalPair_iff_diag_mul_neg _ _).mpr ?_⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hu_max) (sub_neg.mpr hv_min)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hu) (sub_neg.mpr hv)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hu_min) (sub_neg.mpr hv_max)
  · rw [min_eq_right hu.le] at hu_min; rw [max_eq_left hu.le] at hu_max
    rw [min_eq_right hv.le] at hv_min; rw [max_eq_left hv.le] at hv_max
    refine Or.inl ⟨(isVerticalPair_iff_diag_mul_pos _ _).mpr ?_,
      (isVerticalPair_iff_diag_mul_pos _ _).mpr ?_,
      (isVerticalPair_iff_diag_mul_pos _ _).mpr ?_⟩
    · exact mul_pos (sub_pos.mpr hu_max) (sub_pos.mpr hv_max)
    · exact mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)
    · exact mul_pos (sub_pos.mpr hu_min) (sub_pos.mpr hv_min)

/-- First part of Proposition 5: if one of `c₁, c₂, c₃ : PlaneL1`
lies in the open parallelogram determined by the other two, then all three pairwise bisectors and
their triple intersection are empty (holds without any Type 1 assumption). -/
theorem bisector_pairwise_inter_empty_of_any_mem_paralInterior {c₁ c₂ c₃ : PlaneL1}
    (hmem : c₁ ∈ paralInterior c₂ c₃ ∨ c₂ ∈ paralInterior c₁ c₃ ∨ c₃ ∈ paralInterior c₁ c₂) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ = ∅ ∧ bisector c₁ c₂ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ := by
  rcases hmem with h1 | h2 | h3
  · rcases all_vertical_or_horizontal_of_mem_paralInterior h1 with
        ⟨hv₂₁, hv₂₃, hv₁₃⟩ | ⟨hh₂₁, hh₂₃, hh₁₃⟩
    · exact bisector_pairwise_inter_empty_of_vertical hv₂₁.symm hv₁₃ hv₂₃
    · exact bisector_pairwise_inter_empty_of_horizontal hh₂₁.symm hh₁₃ hh₂₃
  · exact bisector_pairwise_inter_empty_of_all_vertical_or_horizontal
      (all_vertical_or_horizontal_of_mem_paralInterior h2)
  · rcases all_vertical_or_horizontal_of_mem_paralInterior h3 with
        ⟨hv₁₃, hv₁₂, hv₃₂⟩ | ⟨hh₁₃, hh₁₂, hh₃₂⟩
    · exact bisector_pairwise_inter_empty_of_vertical hv₁₂ hv₁₃ hv₃₂.symm
    · exact bisector_pairwise_inter_empty_of_horizontal hh₁₂ hh₁₃ hh₃₂.symm

private lemma mem_paralInterior_of_all_vertical {a b c : PlaneL1}
    (hab : IsVerticalPair a b) (hbc : IsVerticalPair b c)
    (hu₁ : a 0 + a 1 < b 0 + b 1) (hu₂ : b 0 + b 1 < c 0 + c 1) :
    b ∈ paralInterior a c := by
  have hm1 := (isVerticalPair_iff_diag_mul_pos a b).mp hab
  have hm2 := (isVerticalPair_iff_diag_mul_pos b c).mp hbc
  have hv₁ : a 0 - a 1 < b 0 - b 1 := by nlinarith
  have hv₂ : b 0 - b 1 < c 0 - c 1 := by nlinarith
  have hv₃ : a 0 - a 1 < c 0 - c 1 := hv₁.trans hv₂
  rw [mem_paralInterior_iff, min_eq_left (hu₁.trans hu₂).le, max_eq_right (hu₁.trans hu₂).le,
    min_eq_left hv₃.le, max_eq_right hv₃.le]
  exact ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩⟩

private lemma mem_paralInterior_of_all_horizontal {a b c : PlaneL1}
    (hab : IsHorizontalPair a b) (hbc : IsHorizontalPair b c)
    (hu₁ : a 0 + a 1 < b 0 + b 1) (hu₂ : b 0 + b 1 < c 0 + c 1) :
    b ∈ paralInterior a c := by
  have hm1 := (isHorizontalPair_iff_diag_mul_neg a b).mp hab
  have hm2 := (isHorizontalPair_iff_diag_mul_neg b c).mp hbc
  have hv₁ : b 0 - b 1 < a 0 - a 1 := by nlinarith
  have hv₂ : c 0 - c 1 < b 0 - b 1 := by nlinarith
  have hv₃ : c 0 - c 1 < a 0 - a 1 := hv₂.trans hv₁
  rw [mem_paralInterior_iff, min_eq_left (hu₁.trans hu₂).le, max_eq_right (hu₁.trans hu₂).le,
    min_eq_right hv₃.le, max_eq_left hv₃.le]
  exact ⟨⟨hu₁, hu₂⟩, ⟨hv₂, hv₁⟩⟩

private lemma not_all_vertical_of_notMem_paralInterior {c₁ c₂ c₃ : PlaneL1}
    (h1 : c₁ ∉ paralInterior c₂ c₃) (h2 : c₂ ∉ paralInterior c₁ c₃)
    (h3 : c₃ ∉ paralInterior c₁ c₂)
    (hu₁₂ : c₁ 0 + c₁ 1 ≠ c₂ 0 + c₂ 1) (hu₁₃ : c₁ 0 + c₁ 1 ≠ c₃ 0 + c₃ 1)
    (hu₂₃ : c₂ 0 + c₂ 1 ≠ c₃ 0 + c₃ 1)
    (hv₁₂ : IsVerticalPair c₁ c₂) (hv₁₃ : IsVerticalPair c₁ c₃) (hv₂₃ : IsVerticalPair c₂ c₃) :
    False := by
  rcases lt_or_gt_of_ne hu₁₂ with u12 | u21 <;>
    rcases lt_or_gt_of_ne hu₁₃ with u13 | u31 <;>
    rcases lt_or_gt_of_ne hu₂₃ with u23 | u32
  · exact h2 (mem_paralInterior_of_all_vertical hv₁₂ hv₂₃ u12 u23)
  · exact h3 (mem_paralInterior_of_all_vertical hv₁₃ hv₂₃.symm u13 u32)
  · exact absurd (u12.trans u23) (not_lt.mpr u31.le)
  · exact h1 (paralInterior_comm c₃ c₂ ▸
      mem_paralInterior_of_all_vertical hv₁₃.symm hv₁₂ u31 u12)
  · exact h1 (mem_paralInterior_of_all_vertical hv₁₂.symm hv₁₃ u21 u13)
  · exact absurd (u32.trans u21) (not_lt.mpr u13.le)
  · exact h3 (paralInterior_comm c₂ c₁ ▸
      mem_paralInterior_of_all_vertical hv₂₃ hv₁₃.symm u23 u31)
  · exact h2 (paralInterior_comm c₃ c₁ ▸
      mem_paralInterior_of_all_vertical hv₂₃.symm hv₁₂.symm u32 u21)

private lemma not_all_horizontal_of_notMem_paralInterior {c₁ c₂ c₃ : PlaneL1}
    (h1 : c₁ ∉ paralInterior c₂ c₃) (h2 : c₂ ∉ paralInterior c₁ c₃)
    (h3 : c₃ ∉ paralInterior c₁ c₂)
    (hu₁₂ : c₁ 0 + c₁ 1 ≠ c₂ 0 + c₂ 1) (hu₁₃ : c₁ 0 + c₁ 1 ≠ c₃ 0 + c₃ 1)
    (hu₂₃ : c₂ 0 + c₂ 1 ≠ c₃ 0 + c₃ 1)
    (hh₁₂ : IsHorizontalPair c₁ c₂) (hh₁₃ : IsHorizontalPair c₁ c₃)
    (hh₂₃ : IsHorizontalPair c₂ c₃) : False := by
  rcases lt_or_gt_of_ne hu₁₂ with u12 | u21 <;>
    rcases lt_or_gt_of_ne hu₁₃ with u13 | u31 <;>
    rcases lt_or_gt_of_ne hu₂₃ with u23 | u32
  · exact h2 (mem_paralInterior_of_all_horizontal hh₁₂ hh₂₃ u12 u23)
  · exact h3 (mem_paralInterior_of_all_horizontal hh₁₃ hh₂₃.symm u13 u32)
  · exact absurd (u12.trans u23) (not_lt.mpr u31.le)
  · exact h1 (paralInterior_comm c₃ c₂ ▸
      mem_paralInterior_of_all_horizontal hh₁₃.symm hh₁₂ u31 u12)
  · exact h1 (mem_paralInterior_of_all_horizontal hh₁₂.symm hh₁₃ u21 u13)
  · exact absurd (u32.trans u21) (not_lt.mpr u13.le)
  · exact h3 (paralInterior_comm c₂ c₁ ▸
      mem_paralInterior_of_all_horizontal hh₂₃ hh₁₃.symm u23 u31)
  · exact h2 (paralInterior_comm c₃ c₁ ▸
      mem_paralInterior_of_all_horizontal hh₂₃.symm hh₁₂.symm u32 u21)

private lemma isVerticalPair_or_isHorizontalPair_of_notMem_diagonals {p q : PlaneL1}
    (hp : q ∉ diagPlusLine p) (hm : q ∉ diagMinusLine p) :
    IsVerticalPair p q ∨ IsHorizontalPair p q := by
  simp only [mem_diagPlusLine_iff, mem_diagMinusLine_iff] at hp hm
  rw [isVerticalPair_iff, isHorizontalPair_iff]
  refine (lt_or_gt_of_ne fun heq ↦ ?_).symm
  rcases abs_eq_abs.mp heq with h | h
  · exact hp (by linarith)
  · exact hm (by linarith)

/-- Second part of Proposition 5 under Footnote 4's non-diagonal
condition: if none of `c₁, c₂, c₃` lies on the diagonals through the others and none lies in the
open parallelogram determined by the other two, then the three bisectors intersect in a unique
point. -/
theorem existsUnique_mem_bisector_inter_of_notMem_diagonals_notMem_paralInterior
    {c₁ c₂ c₃ : PlaneL1}
    (hd₁₂ : c₂ ∉ diagPlusLine c₁ ∧ c₂ ∉ diagMinusLine c₁)
    (hd₁₃ : c₃ ∉ diagPlusLine c₁ ∧ c₃ ∉ diagMinusLine c₁)
    (hd₂₃ : c₃ ∉ diagPlusLine c₂ ∧ c₃ ∉ diagMinusLine c₂)
    (h1 : c₁ ∉ paralInterior c₂ c₃) (h2 : c₂ ∉ paralInterior c₁ c₃)
    (h3 : c₃ ∉ paralInterior c₁ c₂) :
    ∃! z : PlaneL1, z ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ := by
  have hu : ∀ {a b : PlaneL1}, b ∉ diagMinusLine a → a 0 + a 1 ≠ b 0 + b 1 := fun hm heq ↦ by
    apply hm; rw [mem_diagMinusLine_iff]; linarith
  have hu₁₂ := hu hd₁₂.2; have hu₁₃ := hu hd₁₃.2; have hu₂₃ := hu hd₂₃.2
  rcases isVerticalPair_or_isHorizontalPair_of_notMem_diagonals hd₁₂.1 hd₁₂.2 with v12 | h12 <;>
    rcases isVerticalPair_or_isHorizontalPair_of_notMem_diagonals hd₁₃.1 hd₁₃.2 with v13 | h13 <;>
    rcases isVerticalPair_or_isHorizontalPair_of_notMem_diagonals hd₂₃.1 hd₂₃.2 with v23 | h23
  · exact absurd v23 (fun v23 ↦
      not_all_vertical_of_notMem_paralInterior h1 h2 h3 hu₁₂ hu₁₃ hu₂₃ v12 v13 v23)
  · exact existsUnique_mem_bisector_inter_of_mixed (Or.inr (Or.inr (Or.inl ⟨v12, v13, h23⟩)))
  · exact existsUnique_mem_bisector_inter_of_mixed (Or.inr (Or.inl ⟨v12, h13, v23⟩))
  · exact existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨v12, h13, h23⟩))))
  · exact existsUnique_mem_bisector_inter_of_mixed (Or.inl ⟨h12, v13, v23⟩)
  · exact existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, v13, h23⟩)))))
  · exact existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h12, h13, v23⟩)))))
  · exact absurd h23 (fun h23 ↦
      not_all_horizontal_of_notMem_paralInterior h1 h2 h3 hu₁₂ hu₁₃ hu₂₃ h12 h13 h23)

/-- Second part of Proposition 5 under the standing Type 1 assumption:
if `c₁, c₂, c₃ : PlaneL1` are pairwise Type 1 and none lies in the open parallelogram determined by
the other two, then the three bisectors intersect in a unique point. -/
theorem existsUnique_mem_bisector_inter_of_isType1Pair_notMem_paralInterior
    {c₁ c₂ c₃ : PlaneL1}
    (h₁₂ : IsType1Pair c₁ c₂) (h₁₃ : IsType1Pair c₁ c₃) (h₂₃ : IsType1Pair c₂ c₃)
    (h1 : c₁ ∉ paralInterior c₂ c₃) (h2 : c₂ ∉ paralInterior c₁ c₃)
    (h3 : c₃ ∉ paralInterior c₁ c₂) :
    ∃! z : PlaneL1, z ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ :=
  existsUnique_mem_bisector_inter_of_notMem_diagonals_notMem_paralInterior
    (notMem_diagonals_of_isType1Pair h₁₂) (notMem_diagonals_of_isType1Pair h₁₃)
    (notMem_diagonals_of_isType1Pair h₂₃) h1 h2 h3

/-- Combined Proposition 5 for pairwise Type 1 points `c₁, c₂, c₃`. -/
theorem bisector_inter_paralInterior_dichotomy {c₁ c₂ c₃ : PlaneL1}
    (h₁₂ : IsType1Pair c₁ c₂) (h₁₃ : IsType1Pair c₁ c₃) (h₂₃ : IsType1Pair c₂ c₃) :
    (c₁ ∈ paralInterior c₂ c₃ ∨ c₂ ∈ paralInterior c₁ c₃ ∨ c₃ ∈ paralInterior c₁ c₂ →
      bisector c₁ c₂ ∩ bisector c₁ c₃ = ∅ ∧ bisector c₁ c₂ ∩ bisector c₂ c₃ = ∅ ∧
        bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ ∧
        bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅) ∧
    (c₁ ∉ paralInterior c₂ c₃ ∧ c₂ ∉ paralInterior c₁ c₃ ∧ c₃ ∉ paralInterior c₁ c₂ →
      ∃! z : PlaneL1, z ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃) :=
  ⟨bisector_pairwise_inter_empty_of_any_mem_paralInterior,
    fun ⟨h1, h2, h3⟩ ↦
      existsUnique_mem_bisector_inter_of_isType1Pair_notMem_paralInterior h₁₂ h₁₃ h₂₃ h1 h2 h3⟩

/-- Boundary-hypersurface formulation of Proposition 5 for three
candidates `c₁, c₂, c₃ : C` under a pairwise Type 1 candidate embedding `f : C → PlaneL1`. -/
theorem boundaryHypersurface_inter_paralInterior_dichotomy {C : Type*} (f : C → PlaneL1)
    {c₁ c₂ c₃ : C} (h₁₂ : IsType1Pair (f c₁) (f c₂))
    (h₁₃ : IsType1Pair (f c₁) (f c₃)) (h₂₃ : IsType1Pair (f c₂) (f c₃)) :
    (f c₁ ∈ paralInterior (f c₂) (f c₃) ∨ f c₂ ∈ paralInterior (f c₁) (f c₃) ∨
        f c₃ ∈ paralInterior (f c₁) (f c₂) →
      boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₁ c₃ = ∅ ∧
        boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₂ c₃ = ∅ ∧
        boundaryHypersurface f c₁ c₃ ∩ boundaryHypersurface f c₂ c₃ = ∅ ∧
        boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₁ c₃ ∩
          boundaryHypersurface f c₂ c₃ = ∅) ∧
    (f c₁ ∉ paralInterior (f c₂) (f c₃) ∧ f c₂ ∉ paralInterior (f c₁) (f c₃) ∧
        f c₃ ∉ paralInterior (f c₁) (f c₂) →
      ∃! z : PlaneL1, z ∈ boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₁ c₃ ∩
        boundaryHypersurface f c₂ c₃) :=
  bisector_inter_paralInterior_dichotomy h₁₂ h₁₃ h₂₃

/-! ### Parallelogram Exclusion for Last-Ranked Candidates -/

private lemma abs_sub_lt_max_abs_of_min_lt_lt_max {a b x y : ℝ}
    (hmin : min a b < x) (hmax : x < max a b) : |y - x| < max |y - a| |y - b| := by
  rcases le_total y x with hy | hy
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub]
    rcases le_max_iff.mp (le_rfl : max a b ≤ max a b) with ha | hb
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      have h1 : x - y < a - y := by linarith
      exact h1.trans_le ((le_abs_self (a - y)).trans_eq (abs_sub_comm a y))
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have h1 : x - y < b - y := by linarith
      exact h1.trans_le ((le_abs_self (b - y)).trans_eq (abs_sub_comm b y))
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    rcases min_le_iff.mp (le_rfl : min a b ≤ min a b) with ha | hb
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      have h1 : y - x < y - a := by linarith
      exact h1.trans_le (le_abs_self _)
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have h1 : y - x < y - b := by linarith
      exact h1.trans_le (le_abs_self _)

/-- Any point `p : PlaneL1` is strictly closer in $\ell_1$-distance to `c₂ ∈ paralInterior c₁ c₃`
than to at least one of `c₁` and `c₃`. -/
theorem norm_sub_lt_max_of_mem_paralInterior {c₁ c₂ c₃ : PlaneL1}
    (hmem : c₂ ∈ paralInterior c₁ c₃) (p : PlaneL1) :
    ‖p - c₂‖ < max ‖p - c₁‖ ‖p - c₃‖ := by
  rw [mem_paralInterior_iff] at hmem
  rcases hmem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  have hnorm : ∀ q : PlaneL1,
      ‖p - q‖ = max |(p 0 + p 1) - (q 0 + q 1)| |(p 0 - p 1) - (q 0 - q 1)| :=
    fun q ↦ by
      rw [← planeL1EquivLInf.norm_map, map_sub, norm_sub_planeLInf, planeL1EquivLInf_apply,
        planeL1EquivLInf_apply, planeLInfPt_zero, planeLInfPt_one, planeLInfPt_zero,
        planeLInfPt_one]
  have hu : |(p 0 + p 1) - (c₂ 0 + c₂ 1)| < max ‖p - c₁‖ ‖p - c₃‖ := by
    refine (abs_sub_lt_max_abs_of_min_lt_lt_max hu1 hu2).trans_le ?_
    rw [hnorm c₁, hnorm c₃]
    exact max_le_max (le_max_left _ _) (le_max_left _ _)
  have hv : |(p 0 - p 1) - (c₂ 0 - c₂ 1)| < max ‖p - c₁‖ ‖p - c₃‖ := by
    refine (abs_sub_lt_max_abs_of_min_lt_lt_max hv1 hv2).trans_le ?_
    rw [hnorm c₁, hnorm c₃]
    exact max_le_max (le_max_right _ _) (le_max_right _ _)
  rw [hnorm c₂]
  exact max_lt hu hv

/-- Corollary 2: if `fC c₂ ∈ paralInterior (fC c₁) (fC c₃)` in a
planar $\ell_1$-Euclidean representation `(fV, fC)` of `P`, no voter prefers both `c₁` and `c₃` to
`c₂`. -/
theorem not_prefers_and_prefers_of_mem_paralInterior {V C : Type*}
    {P : V → StrictRanking C} {fV : V → PlaneL1} {fC : C → PlaneL1}
    (hrep : IsVoterEuclideanRep PlaneL1 P fV fC) {c₁ c₂ c₃ : C}
    (hmem : fC c₂ ∈ paralInterior (fC c₁) (fC c₃)) (v : V) :
    ¬ ((P v).prefers c₁ c₂ ∧ (P v).prefers c₃ c₂) := by
  rintro ⟨h12, h32⟩
  have hlt := norm_sub_lt_max_of_mem_paralInterior hmem (fV v)
  have hd1 := hrep v c₁ c₂ h12
  have hd3 := hrep v c₃ c₂ h32
  rcases lt_max_iff.mp hlt with h | h <;> linarith

/-- Candidate-representation form of Corollary 2: no realized ranking
`r ∈ R` prefers both `c₁` and `c₃` to `c₂` when `f c₂ ∈ paralInterior (f c₁) (f c₃)`. -/
theorem not_prefers_and_prefers_of_isCandidateRep_mem_paralInterior {C : Type*}
    {R : Finset (StrictRanking C)} {f : C → PlaneL1}
    (hrep : IsCandidateRep PlaneL1 R f) {c₁ c₂ c₃ : C}
    (hmem : f c₂ ∈ paralInterior (f c₁) (f c₃)) {r : StrictRanking C} (hr : r ∈ R) :
    ¬ (r.prefers c₁ c₂ ∧ r.prefers c₃ c₂) := by
  rintro ⟨h12, h32⟩
  obtain ⟨p, hp⟩ := hrep r hr
  have hlt := norm_sub_lt_max_of_mem_paralInterior hmem p
  have hd1 := hp c₁ c₂ h12
  have hd3 := hp c₃ c₂ h32
  rcases lt_max_iff.mp hlt with h | h <;> linarith

/-- A candidate lying in `paralInterior (fC c₁) (fC c₃)` is never ranked last by any voter, nor in
`voterLastRankedCandidates P` or `lastRankedCandidates R`. -/
theorem not_isRankedLast_of_mem_paralInterior {V C : Type*}
    {P : V → StrictRanking C} {fV : V → PlaneL1} {fC : C → PlaneL1}
    (hrep : IsVoterEuclideanRep PlaneL1 P fV fC) {c₁ c₂ c₃ : C}
    (hmem : fC c₂ ∈ paralInterior (fC c₁) (fC c₃)) (v : V) :
    ¬ (P v).IsRankedLast c₂ := by
  intro hlast
  have hne1 : c₁ ≠ c₂ := fun h ↦ by
    rw [mem_paralInterior_iff, congrArg fC h] at hmem
    rcases le_total (fC c₂ 0 + fC c₂ 1) (fC c₃ 0 + fC c₃ 1) with hle | hle
    · rw [min_eq_left hle] at hmem; linarith [hmem.1.1]
    · rw [max_eq_left hle] at hmem; linarith [hmem.1.2]
  have hne3 : c₃ ≠ c₂ := fun h ↦ by
    rw [mem_paralInterior_iff, congrArg fC h] at hmem
    rcases le_total (fC c₁ 0 + fC c₁ 1) (fC c₂ 0 + fC c₂ 1) with hle | hle
    · rw [max_eq_right hle] at hmem; linarith [hmem.1.2]
    · rw [min_eq_right hle] at hmem; linarith [hmem.1.1]
  exact not_prefers_and_prefers_of_mem_paralInterior hrep hmem v
    ⟨hlast c₁ hne1, hlast c₃ hne3⟩

/-- No candidate lying in the open parallelogram of two other candidates belongs to
`voterLastRankedCandidates P`. -/
theorem notMem_voterLastRankedCandidates_of_mem_paralInterior {V C : Type*}
    [Fintype V] [Fintype C] {P : V → StrictRanking C} {fV : V → PlaneL1} {fC : C → PlaneL1}
    (hrep : IsVoterEuclideanRep PlaneL1 P fV fC) {c₁ c₂ c₃ : C}
    (hmem : fC c₂ ∈ paralInterior (fC c₁) (fC c₃)) :
    c₂ ∉ voterLastRankedCandidates P := by
  rw [mem_voterLastRankedCandidates_iff]
  rintro ⟨v, hv⟩
  exact not_isRankedLast_of_mem_paralInterior hrep hmem v hv

/-- No candidate lying in the open parallelogram of two other candidates belongs to
`lastRankedCandidates R`. -/
theorem notMem_lastRankedCandidates_of_mem_paralInterior {C : Type*} [Fintype C]
    {R : Finset (StrictRanking C)} {f : C → PlaneL1}
    (hrep : IsCandidateRep PlaneL1 R f) {c₁ c₂ c₃ : C}
    (hmem : f c₂ ∈ paralInterior (f c₁) (f c₃)) :
    c₂ ∉ lastRankedCandidates R := by
  rw [mem_lastRankedCandidates_iff]
  rintro ⟨r, hr, hlast⟩
  have hne1 : c₁ ≠ c₂ := fun h ↦ by
    rw [mem_paralInterior_iff, congrArg f h] at hmem
    rcases le_total (f c₂ 0 + f c₂ 1) (f c₃ 0 + f c₃ 1) with hle | hle
    · rw [min_eq_left hle] at hmem; linarith [hmem.1.1]
    · rw [max_eq_left hle] at hmem; linarith [hmem.1.2]
  have hne3 : c₃ ≠ c₂ := fun h ↦ by
    rw [mem_paralInterior_iff, congrArg f h] at hmem
    rcases le_total (f c₁ 0 + f c₁ 1) (f c₂ 0 + f c₂ 1) with hle | hle
    · rw [max_eq_right hle] at hmem; linarith [hmem.1.2]
    · rw [min_eq_right hle] at hmem; linarith [hmem.1.1]
  exact not_prefers_and_prefers_of_isCandidateRep_mem_paralInterior hrep hmem hr
    ⟨hlast c₁ hne1, hlast c₃ hne3⟩


end Papers.arxiv_2202_03185
