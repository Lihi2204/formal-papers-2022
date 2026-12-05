module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussin Albahboh, Harry Gingold, Jocelyn
   Quaintance, "Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry",
   arXiv:2201.09991, https://arxiv.org/abs/2201.09991. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2201_09991.VectorSpace
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Applications of Arrow Spaces to Affine Geometry

This module formalizes Section 8 of Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance,
*Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`),
developing three affine-geometric applications of arrow spaces: orthogonal projection of a point
onto a line together with the induced Pythagorean identity, the geometric proof of the arrow
Cauchy–Schwarz inequality and its equality characterizations, and coordinate-free barycentric
combinations of finite point families together with their origin independence and equivalence with
Mathlib's `Finset.affineCombination` on `ArrowAffineSpace P`.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09991».lineProjCoeff` and `Papers.«arxiv-2201.09991».lineOrthProj`:
  projection scalar and orthogonal projection point of `P_pt` onto `lineThrough O G`.
* `Papers.«arxiv-2201.09991».existsUnique_mem_lineThrough_inner_dir_eq_zero` and
  `Papers.«arxiv-2201.09991».arrowInner_pythagorean_lineOrthProj`: unique orthogonal foot on
  `lineThrough O G` with respect to the line direction `mkArrow O G` and the right-triangle
  Pythagorean identity.
* `Papers.«arxiv-2201.09991».mem_lineThrough_inner_origin_eq_zero_iff`,
  `Papers.«arxiv-2201.09991».existsUnique_mem_lineThrough_ne_origin_inner_eq_zero`,
  `Papers.«arxiv-2201.09991».existsUnique_mem_lineThrough_inner_origin_eq_zero_iff`, and
  `Papers.«arxiv-2201.09991».exists_counterexample_thm59_uniqueness`: two-root analysis, repaired
  uniqueness theorems, and explicit `ℝ²` counterexample for the origin-anchored orthogonality
  equation `arrowInner (mkArrow W O) (mkArrow W P_pt) = 0`.
* `Papers.«arxiv-2201.09991».arrowInner_sq_le_mul_self`,
  `Papers.«arxiv-2201.09991».abs_arrowInner_le_mul_arrowNorm`,
  `Papers.«arxiv-2201.09991».arrowInner_sq_eq_mul_self_iff`,
  `Papers.«arxiv-2201.09991».arrowInner_sq_eq_mul_self_iff_arrowEquiv_smul`, and
  `Papers.«arxiv-2201.09991».arrowInner_sq_eq_mul_self_same_tail_iff`: arrow Cauchy–Schwarz
  inequality and sharp equality conditions, paired with `ℝ²` counterexamples
  `Papers.«arxiv-2201.09991».exists_counterexample_thm60_distinct_tails` and
  `Papers.«arxiv-2201.09991».exists_counterexample_thm60_degenerate_first`.
* `Papers.«arxiv-2201.09991».existsUnique_barycenter_at_origin`,
  `Papers.«arxiv-2201.09991».barycenter_eq_of_sum_eq_one`,
  `Papers.«arxiv-2201.09991».barycenter`, `Papers.«arxiv-2201.09991».IsBarycentricCoords`,
  `Papers.«arxiv-2201.09991».toArrowAffine_barycenter_eq_affineCombination`, and
  `Papers.«arxiv-2201.09991».innerModel_barycenter_eq_sum`: existence, uniqueness, and origin
  independence of affine/barycentric combinations, equivalence with `Finset.affineCombination`,
  and evaluation on real inner product spaces.

## Source correspondence

* Section 8, Theorem 59 (`thm:POINT.LINE`, Eqs. (8.1)–(8.4)): `lineProjCoeff`, `lineOrthProj`,
  `mkArrow_lineOrthProj`, `lineOrthProj_mem_lineThrough`, `arrowInner_dir_of_mkArrow_eq_smul`,
  `existsUnique_mem_lineThrough_inner_dir_eq_zero`, `arrowInner_origin_of_mkArrow_eq_smul`,
  `arrowInner_lineOrthProj_origin_eq_zero`, `arrowInner_pythagorean_lineOrthProj`,
  `mem_lineThrough_inner_origin_eq_zero_iff`,
  `existsUnique_mem_lineThrough_ne_origin_inner_eq_zero`,
  `existsUnique_mem_lineThrough_inner_origin_eq_zero_iff`,
  `exists_counterexample_thm59_uniqueness`.
* Section 8, Theorem 60 (`csarrow`, Eqs. (8.5)–(8.6)): `arrowInner_lineOrthProj_self`,
  `arrowInner_mul_self_sub_sq_same_tail`, `arrowInner_sq_le_mul_self_same_tail`,
  `arrowInner_sq_le_mul_self`, `arrowInner_sq_le_mul_self_arrow`, `abs_arrowInner_le_mul_arrowNorm`,
  `arrowInner_sq_eq_mul_self_same_tail_iff`, `arrowInner_sq_eq_mul_self_iff_arrowEquiv_smul`,
  `arrowInner_sq_eq_mul_self_iff`, `arrowInner_sq_eq_mul_self_iff_vector`,
  `exists_counterexample_thm60_distinct_tails`, `exists_counterexample_thm60_degenerate_first`.
* Section 8, Definition 61 (`defbar`) & Theorem 62 (`thm:unq.end.poont`, Eqs. (8.7)–(8.10)):
  `sum_mk_smul_cons_eq_mk_add`, `existsUnique_barycenter_at_origin`, `sum_smul_mk_change_origin`,
  `barycenter_eq_of_sum_eq_one`, `existsUnique_barycenter_fin`, `barycenter_fin_eq_of_sum_eq_one`,
  `barycenter`, `mk_barycenter_of_sum_eq_one`, `barycenter_eq_iff`, `IsBarycentricCoords`,
  `isBarycentricCoords_iff_at_origin`, `toArrowAffine_barycenter_eq_affineCombination`,
  `innerModel_barycenter_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09991

/-! ### Orthogonal projection of a point onto a line -/

/-- Scalar coordinate of the orthogonal projection of `P_pt` onto `lineThrough O G` relative to
the generating arrow `mkArrow O G`. -/
noncomputable def lineProjCoeff {P : Type*} [PreArrowSpace P] (O G P_pt : P) : ℝ :=
  arrowInner (mkArrow O G) (mkArrow O P_pt) / arrowInner (mkArrow O G) (mkArrow O G)
/-- Explicit ratio formula for `lineProjCoeff`. -/
theorem lineProjCoeff_def {P : Type*} [PreArrowSpace P] (O G P_pt : P) :
    lineProjCoeff O G P_pt =
      arrowInner (mkArrow O G) (mkArrow O P_pt) / arrowInner (mkArrow O G) (mkArrow O G) := rfl
/-- Multiplying `lineProjCoeff O G P_pt` by `arrowInner (mkArrow O G) (mkArrow O G)` when `O ≠ G`
recovers `arrowInner (mkArrow O G) (mkArrow O P_pt)`. -/
theorem lineProjCoeff_mul_self_inner {P : Type*} [PreArrowSpace P] {O G : P} (hOG : O ≠ G)
    (P_pt : P) :
    lineProjCoeff O G P_pt * arrowInner (mkArrow O G) (mkArrow O G) =
      arrowInner (mkArrow O G) (mkArrow O P_pt) :=
  div_mul_cancel₀ _ ((arrowInner_self_eq_zero_iff O G).not.mpr hOG)
/-- The projection scalar of the origin `O` onto `lineThrough O G` is `0`. -/
@[simp] theorem lineProjCoeff_origin {P : Type*} [PreArrowSpace P] (O G : P) :
    lineProjCoeff O G O = 0 := by simp [lineProjCoeff_def]
/-- When `O ≠ G`, the projection scalar of `G` onto `lineThrough O G` is `1`. -/
theorem lineProjCoeff_generator {P : Type*} [PreArrowSpace P] {O G : P} (hOG : O ≠ G) :
    lineProjCoeff O G G = 1 := div_self ((arrowInner_self_eq_zero_iff O G).not.mpr hOG)
/-- When `O ≠ G`, `lineProjCoeff O G P_pt` vanishes iff `mkArrow O G` and `mkArrow O P_pt` have
zero pre-inner product. -/
theorem lineProjCoeff_eq_zero_iff {P : Type*} [PreArrowSpace P] {O G : P} (hOG : O ≠ G)
    (P_pt : P) :
    lineProjCoeff O G P_pt = 0 ↔ arrowInner (mkArrow O G) (mkArrow O P_pt) = 0 := by
  rw [lineProjCoeff_def, div_eq_zero_iff]
  exact or_iff_left ((arrowInner_self_eq_zero_iff O G).not.mpr hOG)

/-- Orthogonal projection point of `P_pt` onto `lineThrough O G`, defined as the head of
`lineProjCoeff O G P_pt • mkArrow O G`. -/
noncomputable def lineOrthProj {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) : P :=
  (lineProjCoeff O G P_pt • mkArrow O G).head
/-- Explicit definition of `lineOrthProj`. -/
theorem lineOrthProj_def {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    lineOrthProj O G P_pt = (lineProjCoeff O G P_pt • mkArrow O G).head := rfl
/-- The arrow from `O` to `lineOrthProj O G P_pt` equals `lineProjCoeff O G P_pt • mkArrow O G`. -/
theorem mkArrow_lineOrthProj {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    mkArrow O (lineOrthProj O G P_pt) = lineProjCoeff O G P_pt • mkArrow O G :=
  (smul_eq_mkArrow_head (lineProjCoeff O G P_pt) O G).symm
/-- `lineOrthProj O G P_pt` always belongs to `lineThrough O G`. -/
theorem lineOrthProj_mem_lineThrough {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    lineOrthProj O G P_pt ∈ lineThrough O G :=
  smul_head_mem_lineThrough (lineProjCoeff O G P_pt) O G
/-- Projecting the origin `O` onto `lineThrough O G` returns `O`. -/
@[simp] theorem lineOrthProj_origin {P : Type*} [ScalarArrowSpace P] (O G : P) :
    lineOrthProj O G O = O := by simp [lineOrthProj_def]
/-- When `O ≠ G`, `lineOrthProj O G P_pt = O` holds iff
`arrowInner (mkArrow O G) (mkArrow O P_pt) = 0`. -/
theorem lineOrthProj_eq_origin_iff {P : Type*} [ScalarArrowSpace P] {O G : P} (hOG : O ≠ G)
    (P_pt : P) :
    lineOrthProj O G P_pt = O ↔ arrowInner (mkArrow O G) (mkArrow O P_pt) = 0 := by
  rw [lineOrthProj_def, smul_head_eq_tail_iff hOG, lineProjCoeff_eq_zero_iff hOG]

/-- Every point already lying on `lineThrough O G` (`O ≠ G`) is fixed by `lineOrthProj O G`. -/
theorem lineOrthProj_eq_self_of_mem_lineThrough {P : Type*} [ScalarArrowSpace P] {O G P_pt : P}
    (hOG : O ≠ G) (hP : P_pt ∈ lineThrough O G) : lineOrthProj O G P_pt = P_pt := by
  obtain ⟨t, ht⟩ := hP
  have hcoeff : lineProjCoeff O G P_pt = t := by
    rw [lineProjCoeff_def, ht, arrowInner_smul_right,
      mul_div_cancel_right₀ _ ((arrowInner_self_eq_zero_iff O G).not.mpr hOG)]
  have hmk : mkArrow O (lineOrthProj O G P_pt) = mkArrow O P_pt := by
    rw [mkArrow_lineOrthProj, hcoeff, ← ht]
  exact ((mkArrow_inj O (lineOrthProj O G P_pt) O P_pt).mp hmk).2

/-- Orthogonal projection onto `lineThrough O G` is idempotent. -/
@[simp] theorem lineOrthProj_idem {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    lineOrthProj O G (lineOrthProj O G P_pt) = lineOrthProj O G P_pt := by
  by_cases hOG : O = G
  · subst hOG; simp [lineOrthProj_def]
  · exact lineOrthProj_eq_self_of_mem_lineThrough hOG (lineOrthProj_mem_lineThrough O G P_pt)
/-- On any real inner product space `E`, `lineOrthProj O G P_pt` evaluates to the standard
orthogonal projection onto the affine line through `O` and `G`. -/
theorem innerModel_lineOrthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O G P_pt : E) :
    lineOrthProj O G P_pt =
      O + (inner ℝ (G - O) (P_pt - O) / inner ℝ (G - O) (G - O)) • (G - O) := rfl

/-- Expansion of `arrowInner (mkArrow O G) (mkArrow W P_pt)` for a point `W` satisfying
`mkArrow O W = t • mkArrow O G`. -/
theorem arrowInner_dir_of_mkArrow_eq_smul {P : Type*} [ScalarArrowSpace P] {O G W : P} {t : ℝ}
    (hW : mkArrow O W = t • mkArrow O G) (P_pt : P) :
    arrowInner (mkArrow O G) (mkArrow W P_pt) =
      arrowInner (mkArrow O G) (mkArrow O P_pt) -
        t * arrowInner (mkArrow O G) (mkArrow O G) := by
  have hWP : mkArrow W P_pt = Arrow.add (mkArrow W O) (mkArrow O P_pt) rfl := rfl
  rw [hWP, arrowInner_add_right, ← neg_mkArrow O W, hW, arrowInner_neg_right,
    arrowInner_smul_right]; ring
/-- The arrow from `lineOrthProj O G P_pt` to `P_pt` is perpendicular to `mkArrow O G`. -/
theorem arrowInner_dir_lineOrthProj_eq_zero {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    arrowInner (mkArrow O G) (mkArrow (lineOrthProj O G P_pt) P_pt) = 0 := by
  by_cases hOG : O = G
  · subst hOG; exact arrowInner_self_left O _
  · rw [arrowInner_dir_of_mkArrow_eq_smul (mkArrow_lineOrthProj O G P_pt) P_pt,
      lineProjCoeff_mul_self_inner hOG P_pt, sub_self]

/-- For `O ≠ G` and `W ∈ lineThrough O G`, `mkArrow W P_pt` is perpendicular to `mkArrow O G`
if and only if `W = lineOrthProj O G P_pt`. -/
theorem mem_lineThrough_inner_dir_eq_zero_iff {P : Type*} [ScalarArrowSpace P] {O G W : P}
    (hOG : O ≠ G) (hW : W ∈ lineThrough O G) (P_pt : P) :
    arrowInner (mkArrow O G) (mkArrow W P_pt) = 0 ↔ W = lineOrthProj O G P_pt := by
  obtain ⟨t, ht⟩ := hW
  have hne : arrowInner (mkArrow O G) (mkArrow O G) ≠ 0 :=
    (arrowInner_self_eq_zero_iff O G).not.mpr hOG
  rw [arrowInner_dir_of_mkArrow_eq_smul ht P_pt, sub_eq_zero, eq_comm, ← eq_div_iff hne,
    ← lineProjCoeff_def]
  refine ⟨fun ht_eq => ?_, ?_⟩
  · have hmk : mkArrow O W = mkArrow O (lineOrthProj O G P_pt) := by
      rw [ht, ht_eq, mkArrow_lineOrthProj]
    exact ((mkArrow_inj O W O (lineOrthProj O G P_pt)).mp hmk).2
  · rintro rfl
    exact eq_of_smul_eq_smul hOG (ht.symm.trans (mkArrow_lineOrthProj O G P_pt))

/-- For any `O ≠ G` and any point `P_pt` (whether on or off `lineThrough O G`), there exists a
unique point `W ∈ lineThrough O G` such that `arrowInner (mkArrow O G) (mkArrow W P_pt) = 0`,
namely `lineOrthProj O G P_pt`. -/
theorem existsUnique_mem_lineThrough_inner_dir_eq_zero {P : Type*} [ScalarArrowSpace P]
    {O G : P} (hOG : O ≠ G) (P_pt : P) :
    ∃! W : P, W ∈ lineThrough O G ∧ arrowInner (mkArrow O G) (mkArrow W P_pt) = 0 :=
  ⟨lineOrthProj O G P_pt,
    ⟨lineOrthProj_mem_lineThrough O G P_pt, arrowInner_dir_lineOrthProj_eq_zero O G P_pt⟩,
    fun _ ⟨hW, h0⟩ => (mem_lineThrough_inner_dir_eq_zero_iff hOG hW P_pt).mp h0⟩

/-- Quadratic expansion of `arrowInner (mkArrow W O) (mkArrow W P_pt)` for a point `W` satisfying
`mkArrow O W = t • mkArrow O G`. -/
theorem arrowInner_origin_of_mkArrow_eq_smul {P : Type*} [ScalarArrowSpace P] {O G W : P} {t : ℝ}
    (hW : mkArrow O W = t • mkArrow O G) (P_pt : P) :
    arrowInner (mkArrow W O) (mkArrow W P_pt) =
      t ^ 2 * arrowInner (mkArrow O G) (mkArrow O G) -
        t * arrowInner (mkArrow O G) (mkArrow O P_pt) := by
  rw [← neg_mkArrow O W, hW, arrowInner_neg_left, arrowInner_smul_left,
    arrowInner_dir_of_mkArrow_eq_smul hW P_pt]; ring
/-- At `W = lineOrthProj O G P_pt`, `mkArrow W O` and `mkArrow W P_pt` have zero pre-inner
product. -/
theorem arrowInner_lineOrthProj_origin_eq_zero {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    arrowInner (mkArrow (lineOrthProj O G P_pt) O)
      (mkArrow (lineOrthProj O G P_pt) P_pt) = 0 := by
  rw [← neg_mkArrow O (lineOrthProj O G P_pt), mkArrow_lineOrthProj, arrowInner_neg_left,
    arrowInner_smul_left, arrowInner_dir_lineOrthProj_eq_zero, mul_zero, neg_zero]

/-- Pythagorean identity for orthogonal projection onto a line: the self pre-inner product of
`mkArrow O P_pt` decomposes as the sum of the self pre-inner products of
`mkArrow O (lineOrthProj O G P_pt)` and `mkArrow (lineOrthProj O G P_pt) P_pt`. -/
theorem arrowInner_pythagorean_lineOrthProj {P : Type*} [ScalarArrowSpace P] (O G P_pt : P) :
    arrowInner (mkArrow O P_pt) (mkArrow O P_pt) =
      arrowInner (mkArrow O (lineOrthProj O G P_pt))
        (mkArrow O (lineOrthProj O G P_pt)) +
      arrowInner (mkArrow (lineOrthProj O G P_pt) P_pt)
        (mkArrow (lineOrthProj O G P_pt) P_pt) := by
  set W : P := lineOrthProj O G P_pt
  have hOP : mkArrow O P_pt = Arrow.add (mkArrow O W) (mkArrow W P_pt) rfl := rfl
  have horth : arrowInner (mkArrow O W) (mkArrow W P_pt) = 0 := by
    rw [← neg_mkArrow W O, arrowInner_neg_left, arrowInner_lineOrthProj_origin_eq_zero, neg_zero]
  rw [hOP, arrowInner_add_add, arrowInner_symm (mkArrow W P_pt) (mkArrow O W), horth]; ring

/-- Self pre-inner product of `mkArrow O (lineOrthProj O G P_pt)` when `O ≠ G`. -/
theorem arrowInner_lineOrthProj_self {P : Type*} [ScalarArrowSpace P] {O G : P} (hOG : O ≠ G)
    (P_pt : P) :
    arrowInner (mkArrow O (lineOrthProj O G P_pt)) (mkArrow O (lineOrthProj O G P_pt)) =
      arrowInner (mkArrow O G) (mkArrow O P_pt) ^ 2 /
        arrowInner (mkArrow O G) (mkArrow O G) := by
  have hne : arrowInner (mkArrow O G) (mkArrow O G) ≠ 0 :=
    (arrowInner_self_eq_zero_iff O G).not.mpr hOG
  rw [eq_div_iff hne, mkArrow_lineOrthProj, arrowInner_smul_smul]
  calc
    lineProjCoeff O G P_pt * lineProjCoeff O G P_pt *
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow O G) (mkArrow O G)
      = (lineProjCoeff O G P_pt * arrowInner (mkArrow O G) (mkArrow O G)) ^ 2 := by ring
    _ = arrowInner (mkArrow O G) (mkArrow O P_pt) ^ 2 := by
      rw [lineProjCoeff_mul_self_inner hOG P_pt]

/-- For `O ≠ G` and `W ∈ lineThrough O G`, the origin-anchored orthogonality condition
`arrowInner (mkArrow W O) (mkArrow W P_pt) = 0` holds if and only if `W = O` or
`W = lineOrthProj O G P_pt`. -/
theorem mem_lineThrough_inner_origin_eq_zero_iff {P : Type*} [ScalarArrowSpace P] {O G W : P}
    (hOG : O ≠ G) (hW : W ∈ lineThrough O G) (P_pt : P) :
    arrowInner (mkArrow W O) (mkArrow W P_pt) = 0 ↔ W = O ∨ W = lineOrthProj O G P_pt := by
  obtain ⟨t, ht⟩ := hW
  have hne : arrowInner (mkArrow O G) (mkArrow O G) ≠ 0 :=
    (arrowInner_self_eq_zero_iff O G).not.mpr hOG
  have hquad : t ^ 2 * arrowInner (mkArrow O G) (mkArrow O G) -
      t * arrowInner (mkArrow O G) (mkArrow O P_pt) =
      t * (t * arrowInner (mkArrow O G) (mkArrow O G) -
        arrowInner (mkArrow O G) (mkArrow O P_pt)) := by ring
  rw [arrowInner_origin_of_mkArrow_eq_smul ht P_pt, hquad, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | ht_inner)
    · rw [zero_smul_mkArrow] at ht; exact Or.inl ((mkArrow_inj O W O O).mp ht).2
    · right
      have ht_eq : t = lineProjCoeff O G P_pt := (eq_div_iff hne).mpr ht_inner
      have hmk : mkArrow O W = mkArrow O (lineOrthProj O G P_pt) := by
        rw [ht, ht_eq, mkArrow_lineOrthProj]
      exact ((mkArrow_inj O W O (lineOrthProj O G P_pt)).mp hmk).2
  · rintro (hWO | hWP)
    · left; rw [hWO] at ht
      exact eq_of_smul_eq_smul hOG (ht.symm.trans (zero_smul_mkArrow O G).symm)
    · right; rw [hWP] at ht
      rw [eq_of_smul_eq_smul hOG (ht.symm.trans (mkArrow_lineOrthProj O G P_pt)),
        lineProjCoeff_mul_self_inner hOG P_pt]

/-- Repaired uniqueness on the punctured line `lineThrough O G \ {O}`: when `O ≠ G` and
`arrowInner (mkArrow O G) (mkArrow O P_pt) ≠ 0`, `lineOrthProj O G P_pt` is the unique point
`W ∈ lineThrough O G` with `W ≠ O` and `arrowInner (mkArrow W O) (mkArrow W P_pt) = 0`. -/
theorem existsUnique_mem_lineThrough_ne_origin_inner_eq_zero {P : Type*} [ScalarArrowSpace P]
    {O G P_pt : P} (hOG : O ≠ G) (h_inner : arrowInner (mkArrow O G) (mkArrow O P_pt) ≠ 0) :
    ∃! W : P, W ∈ lineThrough O G ∧ W ≠ O ∧ arrowInner (mkArrow W O) (mkArrow W P_pt) = 0 := by
  refine ⟨lineOrthProj O G P_pt, ⟨lineOrthProj_mem_lineThrough O G P_pt,
    (lineOrthProj_eq_origin_iff hOG P_pt).not.mpr h_inner,
    arrowInner_lineOrthProj_origin_eq_zero O G P_pt⟩, fun W ⟨hW, hWO, h0⟩ => ?_⟩
  rcases (mem_lineThrough_inner_origin_eq_zero_iff hOG hW P_pt).mp h0 with rfl | hproj
  · exact absurd rfl hWO
  · exact hproj

/-- When `O ≠ G`, `W ∈ lineThrough O G` satisfying `arrowInner (mkArrow W O) (mkArrow W P_pt) = 0`
is unique on the full line `lineThrough O G` iff `arrowInner (mkArrow O G) (mkArrow O P_pt) = 0`. -/
theorem existsUnique_mem_lineThrough_inner_origin_eq_zero_iff {P : Type*} [ScalarArrowSpace P]
    {O G : P} (hOG : O ≠ G) (P_pt : P) :
    (∃! W : P, W ∈ lineThrough O G ∧ arrowInner (mkArrow W O) (mkArrow W P_pt) = 0) ↔
      arrowInner (mkArrow O G) (mkArrow O P_pt) = 0 := by
  constructor
  · rintro ⟨W, _, huniq⟩
    have hO : W = O := (huniq O ⟨left_mem_lineThrough O G, arrowInner_self_left O _⟩).symm
    have hP : W = lineOrthProj O G P_pt :=
      (huniq (lineOrthProj O G P_pt) ⟨lineOrthProj_mem_lineThrough O G P_pt,
        arrowInner_lineOrthProj_origin_eq_zero O G P_pt⟩).symm
    exact (lineOrthProj_eq_origin_iff hOG P_pt).mp (hP.symm.trans hO)
  · intro h0
    refine ⟨O, ⟨left_mem_lineThrough O G, arrowInner_self_left O _⟩, fun W ⟨hW, hW0⟩ => ?_⟩
    rcases (mem_lineThrough_inner_origin_eq_zero_iff hOG hW P_pt).mp hW0 with hWO | hWP
    · exact hWO
    · exact hWP.trans ((lineOrthProj_eq_origin_iff hOG P_pt).mpr h0)

/-- Explicit counterexample in `EuclideanSpace ℝ (Fin 2)` showing that for `O = 0`, `G = e₀`, and
`P_pt = e₀ + e₁`, we have `O ≠ G` and `P_pt ∉ lineThrough O G`, yet two distinct points `W₁ = 0`
and `W₂ = e₀` on `lineThrough O G` satisfy `arrowInner (mkArrow W O) (mkArrow W P_pt) = 0`. -/
theorem exists_counterexample_thm59_uniqueness :
    ∃ O G P_pt W₁ W₂ : EuclideanSpace ℝ (Fin 2),
      O ≠ G ∧ P_pt ∉ lineThrough O G ∧
      W₁ ∈ lineThrough O G ∧ W₂ ∈ lineThrough O G ∧ W₁ ≠ W₂ ∧
      arrowInner (mkArrow W₁ O) (mkArrow W₁ P_pt) = 0 ∧
      arrowInner (mkArrow W₂ O) (mkArrow W₂ P_pt) = 0 ∧
      ¬ (∃! W : EuclideanSpace ℝ (Fin 2),
          W ∈ lineThrough O G ∧ arrowInner (mkArrow W O) (mkArrow W P_pt) = 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h => by
    simpa [e₀] using congrArg (fun x => x 0) h
  have hnot_mem : e₀ + e₁ ∉ lineThrough (0 : EuclideanSpace ℝ (Fin 2)) e₀ := by
    rintro ⟨t, ht⟩
    have hhead : e₀ + e₁ = 0 + t • (e₀ - 0) := ((mkArrow_inj _ _ _ _).mp ht).2
    simpa [e₀, e₁] using congrArg (fun x => x 1) hhead
  have horth₂ : arrowInner (mkArrow e₀ 0) (mkArrow e₀ (e₀ + e₁)) = 0 := by
    rw [innerModel_arrowInner]
    simp only [mkArrow_head, mkArrow_tail, zero_sub, add_sub_cancel_left, inner_neg_left, e₀, e₁]
    rw [EuclideanSpace.inner_single_left]; simp
  refine ⟨0, e₀, e₀ + e₁, 0, e₀, he₀_ne, hnot_mem, left_mem_lineThrough 0 e₀,
    right_mem_lineThrough 0 e₀, he₀_ne, arrowInner_self_left 0 _, horth₂, fun ⟨_, _, huniq⟩ => ?_⟩
  exact he₀_ne ((huniq 0 ⟨left_mem_lineThrough 0 e₀, arrowInner_self_left 0 _⟩).trans
    (huniq e₀ ⟨right_mem_lineThrough 0 e₀, horth₂⟩).symm)

/-! ### Cauchy–Schwarz inequality for arrows and sharp equality characterizations -/

/-- Exact Pythagorean-projection identity for the Cauchy–Schwarz deficit of two arrows sharing the
tail `O` when `O ≠ G`. -/
theorem arrowInner_mul_self_sub_sq_same_tail {P : Type*} [ScalarArrowSpace P] {O G : P}
    (hOG : O ≠ G) (B : P) :
    arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow O B) (mkArrow O B) -
        arrowInner (mkArrow O G) (mkArrow O B) ^ 2 =
      arrowInner (mkArrow O G) (mkArrow O G) *
        arrowInner (mkArrow (lineOrthProj O G B) B) (mkArrow (lineOrthProj O G B) B) := by
  have hOW : arrowInner (mkArrow O G) (mkArrow O G) *
      arrowInner (mkArrow O (lineOrthProj O G B)) (mkArrow O (lineOrthProj O G B)) =
      arrowInner (mkArrow O G) (mkArrow O B) ^ 2 := by
    rw [mkArrow_lineOrthProj, arrowInner_smul_smul]
    calc
      arrowInner (mkArrow O G) (mkArrow O G) *
          (lineProjCoeff O G B * lineProjCoeff O G B * arrowInner (mkArrow O G) (mkArrow O G))
        = (lineProjCoeff O G B * arrowInner (mkArrow O G) (mkArrow O G)) ^ 2 := by ring
      _ = arrowInner (mkArrow O G) (mkArrow O B) ^ 2 := by rw [lineProjCoeff_mul_self_inner hOG B]
  rw [arrowInner_pythagorean_lineOrthProj O G B, mul_add, hOW, add_sub_cancel_left]

/-- Cauchy–Schwarz inequality for two arrows sharing the same tail in any `ScalarArrowSpace`. -/
theorem arrowInner_sq_le_mul_self_same_tail {P : Type*} [ScalarArrowSpace P] (O G B : P) :
    arrowInner (mkArrow O G) (mkArrow O B) ^ 2 ≤
      arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow O B) (mkArrow O B) := by
  by_cases hOG : O = G
  · subst hOG; simp
  · linarith [arrowInner_mul_self_sub_sq_same_tail hOG B,
      mul_nonneg (arrowInner_self_nonneg (mkArrow O G))
        (arrowInner_self_nonneg (mkArrow (lineOrthProj O G B) B))]

/-- Cauchy–Schwarz inequality for arbitrary arrows `mkArrow O G` and `mkArrow A B` in an
`ArrowSpace`, proved via parallel translation to tail `O` and orthogonal projection onto
`lineThrough O G`. -/
theorem arrowInner_sq_le_mul_self {P : Type*} [ArrowSpace P] (O G A B : P) :
    arrowInner (mkArrow O G) (mkArrow A B) ^ 2 ≤
      arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow A B) (mkArrow A B) := by
  let P_pt : P := translateFromTail (mkArrow A B) O
  have hAB_OP : ArrowEquiv (mkArrow A B) (mkArrow O P_pt) := translateFromTail_spec (mkArrow A B) O
  rw [arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl (mkArrow O G)) hAB_OP, hAB_OP.inner_self_congr]
  exact arrowInner_sq_le_mul_self_same_tail O G P_pt
/-- Arrow-bundled form of the squared Cauchy–Schwarz inequality. -/
theorem arrowInner_sq_le_mul_self_arrow {P : Type*} [ArrowSpace P] (u v : Arrow P) :
    arrowInner u v ^ 2 ≤ arrowInner u u * arrowInner v v :=
  arrowInner_sq_le_mul_self u.tail u.head v.tail v.head
/-- Norm form of the Cauchy–Schwarz inequality for arrows: `|arrowInner u v|` is bounded above by
`arrowNorm u * arrowNorm v`. -/
theorem abs_arrowInner_le_mul_arrowNorm {P : Type*} [ArrowSpace P] (u v : Arrow P) :
    |arrowInner u v| ≤ arrowNorm u * arrowNorm v := by
  have hprod : 0 ≤ arrowNorm u * arrowNorm v :=
    mul_nonneg (arrowNorm_nonneg u) (arrowNorm_nonneg v)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hprod, mul_pow, arrowNorm_sq, arrowNorm_sq]
  exact Real.sqrt_le_sqrt (arrowInner_sq_le_mul_self_arrow u v)

/-- Sharp Cauchy–Schwarz equality characterization for arrows sharing a common tail `O` when
`O ≠ G`: equality holds if and only if `mkArrow O B = s • mkArrow O G` for some `s : ℝ`. -/
theorem arrowInner_sq_eq_mul_self_same_tail_iff {P : Type*} [ScalarArrowSpace P] {O G : P}
    (hOG : O ≠ G) (B : P) :
    arrowInner (mkArrow O G) (mkArrow O B) ^ 2 =
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow O B) (mkArrow O B) ↔
      ∃ s : ℝ, mkArrow O B = s • mkArrow O G := by
  have hOG_ne : arrowInner (mkArrow O G) (mkArrow O G) ≠ 0 :=
    (arrowInner_self_eq_zero_iff O G).not.mpr hOG
  have hsub : arrowInner (mkArrow O G) (mkArrow O B) ^ 2 =
      arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow O B) (mkArrow O B) ↔
      arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow O B) (mkArrow O B) -
        arrowInner (mkArrow O G) (mkArrow O B) ^ 2 = 0 := by rw [sub_eq_zero, eq_comm]
  rw [hsub, arrowInner_mul_self_sub_sq_same_tail hOG B, mul_eq_zero, or_iff_right hOG_ne,
    arrowInner_self_eq_zero_iff]
  refine ⟨fun hWB => ⟨lineProjCoeff O G B, ?_⟩, lineOrthProj_eq_self_of_mem_lineThrough hOG⟩
  rw [← mkArrow_lineOrthProj, hWB]

/-- Sharp Cauchy–Schwarz equality characterization when `O ≠ G`: equality holds for `mkArrow O G`
and `mkArrow A B` iff `mkArrow A B` is equivalent to `s • mkArrow O G` for some `s : ℝ`. -/
theorem arrowInner_sq_eq_mul_self_iff_arrowEquiv_smul {P : Type*} [ArrowSpace P] {O G : P}
    (hOG : O ≠ G) (A B : P) :
    arrowInner (mkArrow O G) (mkArrow A B) ^ 2 =
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow A B) (mkArrow A B) ↔
      ∃ s : ℝ, ArrowEquiv (mkArrow A B) (s • mkArrow O G) := by
  let P_pt : P := translateFromTail (mkArrow A B) O
  have hAB_OP : ArrowEquiv (mkArrow A B) (mkArrow O P_pt) := translateFromTail_spec (mkArrow A B) O
  rw [arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl (mkArrow O G)) hAB_OP,
    hAB_OP.inner_self_congr, arrowInner_sq_eq_mul_self_same_tail_iff hOG P_pt]
  refine ⟨fun ⟨s, hs⟩ => ⟨s, hs ▸ hAB_OP⟩, fun ⟨s, hs⟩ => ⟨s, ?_⟩⟩
  have hsame : ArrowEquiv (mkArrow O P_pt) (mkArrow O (s • mkArrow O G).head) := by
    rw [← smul_eq_mkArrow_head s O G]; exact hAB_OP.symm.trans hs
  rw [eq_of_arrowEquiv_same_tail hsame, ← smul_eq_mkArrow_head]

/-- General sharp Cauchy–Schwarz equality characterization for all arrows `mkArrow O G` and
`mkArrow A B`: equality holds iff `O = G` or `mkArrow A B` is equivalent to `s • mkArrow O G` for
some `s : ℝ`. -/
theorem arrowInner_sq_eq_mul_self_iff {P : Type*} [ArrowSpace P] (O G A B : P) :
    arrowInner (mkArrow O G) (mkArrow A B) ^ 2 =
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow A B) (mkArrow A B) ↔
      O = G ∨ ∃ s : ℝ, ArrowEquiv (mkArrow A B) (s • mkArrow O G) := by
  by_cases hOG : O = G
  · subst hOG; simp
  · simp [hOG, arrowInner_sq_eq_mul_self_iff_arrowEquiv_smul hOG A B]
/-- Quotient-vector form of the sharp Cauchy–Schwarz equality characterization: equality holds for
`mkArrow O G` and `mkArrow A B` iff `O = G` or `[mkArrow A B] = s • [mkArrow O G]` for some
`s : ℝ`. -/
theorem arrowInner_sq_eq_mul_self_iff_vector {P : Type*} [ArrowSpace P] (O G A B : P) :
    arrowInner (mkArrow O G) (mkArrow A B) ^ 2 =
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow A B) (mkArrow A B) ↔
      O = G ∨ ∃ s : ℝ, ArrowVector.mk (mkArrow A B) = s • ArrowVector.mk (mkArrow O G) := by
  simp only [smul_mk, ArrowVector.mk_eq_mk_iff]; exact arrowInner_sq_eq_mul_self_iff O G A B

/-- Explicit counterexample in `EuclideanSpace ℝ (Fin 2)` with distinct tails (`O = 0`, `G = e₀`,
`A = e₁`, `B = e₀ + e₁`): Cauchy–Schwarz equality holds because `mkArrow A B` is parallel to
`mkArrow O G`, yet `mkArrow A B ≠ s • mkArrow O G` for every `s : ℝ` since their tails differ. -/
theorem exists_counterexample_thm60_distinct_tails :
    ∃ O G A B : EuclideanSpace ℝ (Fin 2),
      O ≠ G ∧ A ≠ B ∧ A ≠ O ∧
      arrowInner (mkArrow O G) (mkArrow A B) ^ 2 =
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow A B) (mkArrow A B) ∧
      ∀ s : ℝ, mkArrow A B ≠ s • mkArrow O G := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨0, e₀, e₁, e₀ + e₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simpa [e₀] using congrArg (fun x => x 0) h
  · intro h; simpa [e₀, e₁] using congrArg (fun x => x 0) h
  · intro h; simpa [e₁] using congrArg (fun x => x 1) h
  · rw [arrowInner_sq_eq_mul_self_iff]; refine Or.inr ⟨1, ?_⟩
    rw [one_smul_mkArrow, innerModel_arrowEquiv_iff]; simp
  · intro s hs
    have htail : e₁ = 0 := by simpa using congrArg Arrow.tail hs
    simpa [e₁] using congrArg (fun x => x 1) htail

/-- Explicit counterexample in `EuclideanSpace ℝ (Fin 2)` with degenerate first arrow and shared
tail (`O = 0`, `G = 0`, `A = 0`, `B = e₀`): Cauchy–Schwarz equality holds trivially (`0 = 0`), yet
`mkArrow A B` is neither equal nor equivalent under `ArrowEquiv` to `s • mkArrow O G` for any
`s : ℝ`. -/
theorem exists_counterexample_thm60_degenerate_first :
    ∃ O G A B : EuclideanSpace ℝ (Fin 2),
      A = O ∧ O = G ∧ A ≠ B ∧
      arrowInner (mkArrow O G) (mkArrow A B) ^ 2 =
        arrowInner (mkArrow O G) (mkArrow O G) * arrowInner (mkArrow A B) (mkArrow A B) ∧
      (∀ s : ℝ, mkArrow A B ≠ s • mkArrow O G) ∧
      (∀ s : ℝ, ¬ ArrowEquiv (mkArrow A B) (s • mkArrow O G)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h => by
    simpa [e₀] using congrArg (fun x => x 0) h
  refine ⟨0, 0, 0, e₀, rfl, rfl, he₀, by simp, fun s hs => ?_, fun s hs => ?_⟩
  · rw [smul_mkArrow_self] at hs; exact he₀ ((mkArrow_inj 0 e₀ 0 0).mp hs).2.symm
  · rw [smul_mkArrow_self, arrowEquiv_self_right_iff] at hs; exact he₀ hs

/-! ### Barycentric coordinates, origin independence, and `Finset.affineCombination` bridge -/

/-- Inductive head-to-tail step for weighted arrow sums anchored at `O`: adjoining a fresh index
`i ∉ s` translates the partial-sum endpoint `R` along `w i • mkArrow O (pts i)`. -/
theorem sum_mk_smul_cons_eq_mk_add {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    {s : Finset ι} {i : ι} (hi : i ∉ s) {O R : P} {pts : ι → P} {w : ι → ℝ}
    (hR : ∑ j ∈ s, ArrowVector.mk (w j • mkArrow O (pts j)) = ArrowVector.mk (mkArrow O R)) :
    ∑ j ∈ s.cons i hi, ArrowVector.mk (w j • mkArrow O (pts j)) =
      ArrowVector.mk
        (Arrow.add (mkArrow O R)
          (mkArrow R (translateFromTail (w i • mkArrow O (pts i)) R)) rfl) := by
  rw [Finset.sum_cons, add_comm_arrowVector, hR,
    ArrowVector.sound (translateFromTail_spec (w i • mkArrow O (pts i)) R),
    mk_add_mk_composable, add_mkArrow]

/-- For any finite index set `s`, point family `pts`, real weights `w`, and origin `O`, there
exists a unique point `M` such that `∑ i ∈ s, [w i • mkArrow O (pts i)] = [mkArrow O M]`. -/
theorem existsUnique_barycenter_at_origin {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (pts : ι → P) (w : ι → ℝ) (O : P) :
    ∃! M : P, ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O (pts i)) = ArrowVector.mk (mkArrow O M) := by
  simpa only [eq_comm] using
    existsUnique_mk_from_tail (∑ i ∈ s, ArrowVector.mk (w i • mkArrow O (pts i))) O

/-- Change-of-origin decomposition for weighted sums of arrow vectors: shifting the origin from `O`
to `O'` adds `(∑ i ∈ s, w i) • [mkArrow O O']`. -/
theorem sum_smul_mk_change_origin {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (O O' : P) (pts : ι → P) (w : ι → ℝ) :
    ∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i)) =
      (∑ i ∈ s, w i) • ArrowVector.mk (mkArrow O O') +
        ∑ i ∈ s, w i • ArrowVector.mk (mkArrow O' (pts i)) := by
  have hterm : ∀ i : ι, w i • ArrowVector.mk (mkArrow O (pts i)) =
      w i • ArrowVector.mk (mkArrow O O') + w i • ArrowVector.mk (mkArrow O' (pts i)) := by
    intro i; rw [← mk_add_mk_composable O O' (pts i), smul_add_arrowVector]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_smul]

/-- Origin independence of affine combinations: when `∑ i ∈ s, w i = 1`, if `M` represents the
weighted arrow sum from origin `O` and `L` represents the weighted arrow sum from origin `O'`,
then `L = M`. -/
theorem barycenter_eq_of_sum_eq_one {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    {s : Finset ι} {pts : ι → P} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) {O O' M L : P}
    (hM : ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O (pts i)) = ArrowVector.mk (mkArrow O M))
    (hL : ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O' (pts i)) = ArrowVector.mk (mkArrow O' L)) :
    L = M := by
  have hOL_eq_OM : ArrowVector.mk (mkArrow O M) = ArrowVector.mk (mkArrow O L) := by
    calc
      ArrowVector.mk (mkArrow O M)
        = ∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i)) := hM.symm
      _ = (∑ i ∈ s, w i) • ArrowVector.mk (mkArrow O O') +
            ∑ i ∈ s, w i • ArrowVector.mk (mkArrow O' (pts i)) :=
          sum_smul_mk_change_origin s O O' pts w
      _ = ArrowVector.mk (mkArrow O O') + ArrowVector.mk (mkArrow O' L) := by
          rw [hw, one_smul_arrowVector]; exact congrArg _ hL
      _ = ArrowVector.mk (mkArrow O L) := mk_add_mk_composable O O' L
  exact eq_of_arrowEquiv_same_tail (ArrowVector.exact hOL_eq_OM.symm)

/-- Specialization of `existsUnique_barycenter_at_origin` to `Fin n`-indexed families. -/
theorem existsUnique_barycenter_fin {P : Type*} [ArrowSpace P] [Nonempty P] {n : ℕ}
    (pts : Fin n → P) (w : Fin n → ℝ) (O : P) :
    ∃! M : P, ∑ i : Fin n, ArrowVector.mk (w i • mkArrow O (pts i)) =
      ArrowVector.mk (mkArrow O M) :=
  existsUnique_barycenter_at_origin Finset.univ pts w O
/-- Specialization of `barycenter_eq_of_sum_eq_one` to `Fin n`-indexed families. -/
theorem barycenter_fin_eq_of_sum_eq_one {P : Type*} [ArrowSpace P] [Nonempty P] {n : ℕ}
    {pts : Fin n → P} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) {O O' M L : P}
    (hM : ∑ i : Fin n, ArrowVector.mk (w i • mkArrow O (pts i)) = ArrowVector.mk (mkArrow O M))
    (hL : ∑ i : Fin n, ArrowVector.mk (w i • mkArrow O' (pts i)) = ArrowVector.mk (mkArrow O' L)) :
    L = M :=
  barycenter_eq_of_sum_eq_one hw hM hL

/-- Coordinate-free affine combination (barycenter) of a finite family of points `pts` with real
weights `w` over `s : Finset ι`. When `∑ i ∈ s, w i = 1`, this point is independent of the chosen
origin. -/
noncomputable def barycenter {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (pts : ι → P) (w : ι → ℝ) : P :=
  let O : P := Classical.choice ‹Nonempty P›
  translateVectorFromTail (∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i))) O
/-- Explicit definition of `barycenter`. -/
theorem barycenter_def {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (pts : ι → P) (w : ι → ℝ) :
    barycenter s pts w =
      translateVectorFromTail
        (∑ i ∈ s, w i • ArrowVector.mk (mkArrow (Classical.choice ‹Nonempty P›) (pts i)))
        (Classical.choice ‹Nonempty P›) := rfl

/-- When `∑ i ∈ s, w i = 1`, the arrow vector from any origin `O` to `barycenter s pts w` equals
the weighted sum `∑ i ∈ s, w i • [mkArrow O (pts i)]`. -/
@[simp] theorem mk_barycenter_of_sum_eq_one {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    {s : Finset ι} (pts : ι → P) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (O : P) :
    ArrowVector.mk (mkArrow O (barycenter s pts w)) =
      ∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i)) := by
  let O₀ : P := Classical.choice ‹Nonempty P›
  let L : P := translateVectorFromTail (∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i))) O
  have hM : ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O₀ (pts i)) =
      ArrowVector.mk (mkArrow O₀ (barycenter s pts w)) := (mk_translateVectorFromTail _ O₀).symm
  have hL : ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O (pts i)) = ArrowVector.mk (mkArrow O L) :=
    (mk_translateVectorFromTail _ O).symm
  rw [← barycenter_eq_of_sum_eq_one hw hM hL]
  exact mk_translateVectorFromTail _ O
/-- Companion equation expressing `∑ i ∈ s, [w i • mkArrow O (pts i)]` as
`[mkArrow O (barycenter s pts w)]` whenever `∑ i ∈ s, w i = 1`. -/
theorem sum_mk_smul_eq_mk_barycenter {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    {s : Finset ι} (pts : ι → P) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (O : P) :
    ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O (pts i)) =
      ArrowVector.mk (mkArrow O (barycenter s pts w)) :=
  (mk_barycenter_of_sum_eq_one pts hw O).symm
/-- When `∑ i ∈ s, w i = 1`, `barycenter s pts w` equals the parallel translation of
`∑ i ∈ s, w i • [mkArrow O (pts i)]` from any origin `O`. -/
theorem barycenter_eq_translateVectorFromTail {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    {s : Finset ι} (pts : ι → P) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (O : P) :
    barycenter s pts w =
      translateVectorFromTail (∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i))) O :=
  (translateVectorFromTail_eq_iff.mpr (mk_barycenter_of_sum_eq_one pts hw O)).symm
/-- Uniqueness characterization of `barycenter s pts w` at any origin `O` when
`∑ i ∈ s, w i = 1`. -/
theorem barycenter_eq_iff {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*} {s : Finset ι}
    {pts : ι → P} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (O M : P) :
    barycenter s pts w = M ↔
      ∑ i ∈ s, ArrowVector.mk (w i • mkArrow O (pts i)) = ArrowVector.mk (mkArrow O M) := by
  rw [barycenter_eq_translateVectorFromTail pts hw O, translateVectorFromTail_eq_iff, eq_comm]; rfl

/-- Real weights `w` on `s : Finset ι` form barycentric coordinates of `M` relative to `pts` when
every weight `w i` (`i ∈ s`) is nonnegative, `∑ i ∈ s, w i = 1`, and `M = barycenter s pts w`. -/
def IsBarycentricCoords {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (pts : ι → P) (w : ι → ℝ) (M : P) : Prop :=
  (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i = 1) ∧ M = barycenter s pts w
/-- Unfolding characterization of `IsBarycentricCoords`. -/
@[simp] theorem isBarycentricCoords_iff {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (pts : ι → P) (w : ι → ℝ) (M : P) :
    IsBarycentricCoords s pts w M ↔
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i = 1) ∧ M = barycenter s pts w := Iff.rfl
/-- Characterization of `IsBarycentricCoords` relative to an arbitrary origin `O`. -/
theorem isBarycentricCoords_iff_at_origin {P : Type*} [ArrowSpace P] [Nonempty P] {ι : Type*}
    (s : Finset ι) (pts : ι → P) (w : ι → ℝ) (O M : P) :
    IsBarycentricCoords s pts w M ↔
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i = 1) ∧
        ArrowVector.mk (mkArrow O M) = ∑ i ∈ s, w i • ArrowVector.mk (mkArrow O (pts i)) := by
  rw [isBarycentricCoords_iff]
  refine and_congr_right fun _ => and_congr_right fun hw => ?_
  rw [eq_comm, barycenter_eq_iff hw O M, eq_comm]; rfl

/-- Under `toArrowAffine`, `barycenter s pts w` agrees with Mathlib's `Finset.affineCombination`
on `ArrowAffineSpace P` whenever `∑ i ∈ s, w i = 1`. -/
theorem toArrowAffine_barycenter_eq_affineCombination {P : Type*} [ArrowSpace P] [Nonempty P]
    {ι : Type*} (s : Finset ι) (pts : ι → P) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) :
    toArrowAffine (barycenter s pts w) =
      s.affineCombination ℝ (fun i => toArrowAffine (pts i)) w := by
  let O : P := Classical.choice ‹Nonempty P›
  rw [s.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w
      (fun i => toArrowAffine (pts i)) hw (toArrowAffine O),
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_toArrowAffine, vadd_toArrowAffine]; rfl

/-- On any real inner product space `E` (including `EuclideanSpace ℝ (Fin d)`), `barycenter s pts w`
evaluates to the weighted vector sum `∑ i ∈ s, w i • pts i` whenever `∑ i ∈ s, w i = 1`. -/
theorem innerModel_barycenter_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (pts : ι → E) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) :
    barycenter s pts w = ∑ i ∈ s, w i • pts i := by
  have hvec := congrArg (arrowVectorLinearEquiv E) (mk_barycenter_of_sum_eq_one pts hw (0 : E))
  rw [map_sum] at hvec
  simpa only [arrowVectorLinearEquiv_apply, innerModel_arrowVectorEquiv_mk,
    innerModel_arrowVectorEquiv_smul, mkArrow_head, mkArrow_tail, sub_zero] using hvec

end Papers.arxiv_2201_09991
end
