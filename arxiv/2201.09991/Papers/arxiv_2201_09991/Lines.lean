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
public import Papers.arxiv_2201_09991.Comparison

/-!
# Lines in an Arrow Space

This module formalizes Section 5 of Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance,
*Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`),
developing the geometry of lines in an abstract scalar arrow space. Starting from the scalar-ray
definition of the line through two points, it derives the bijection between `ℝ` and any line,
defines betweenness of collinear points via opposite unit directions, proves the inner-product
collinearity criteria and existence and uniqueness of a line through two distinct points, restricts
the arrow space structure to any line, and establishes that equal-length same-direction equivalence
on a line is an equivalence relation satisfying existence and uniqueness of parallel arrows.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09991».lineThrough` and `Papers.«arxiv-2201.09991».IsLine`: the set of points
  parameterized by real scalar multiples of `mkArrow A B` and the predicate for lines (`A ≠ B`).
* `Papers.«arxiv-2201.09991».lineEquivReal`, `Papers.«arxiv-2201.09991».arrowInner_of_smul_coords`,
  and `Papers.«arxiv-2201.09991».arrowNorm_of_smul_coords`: bijection `ℝ ≃ ↥(lineThrough A B)` for
  `A ≠ B` and one-dimensional coordinate formulas for `arrowInner` and `arrowNorm`.
* `Papers.«arxiv-2201.09991».Between`, `Papers.«arxiv-2201.09991».between_iff_on_line`, and
  `Papers.«arxiv-2201.09991».between_lineEquivReal_iff`: betweenness of three points and its
  collinear and real-coordinate characterizations.
* `Papers.«arxiv-2201.09991».sameDirection_collinear_characterization` and
  `Papers.«arxiv-2201.09991».oppositeDirection_collinear_characterization`: normalized inner-product
  characterizations of collinearity, segment-length additivity, and signed scalar parameters.
* `Papers.«arxiv-2201.09991».lineThrough_eq_of_mem` and
  `Papers.«arxiv-2201.09991».existsUnique_line_containing`: invariance of `lineThrough` under change
  of distinct generating points and unique line existence through two distinct points.
* `Papers.«arxiv-2201.09991».instPreArrowSpaceLine` and
  `Papers.«arxiv-2201.09991».instScalarArrowSpaceLine`: restricted arrow space structures on
  `↥(lineThrough O Q)`.
* `Papers.«arxiv-2201.09991».LineArrowEquiv`,
  `Papers.«arxiv-2201.09991».arrowInner_eq_of_lineArrowEquiv`,
  `Papers.«arxiv-2201.09991».equivalence_lineArrowEquiv`, and
  `Papers.«arxiv-2201.09991».existsUnique_lineArrowEquiv_from_tail`: arrow equivalence on a line,
  inner-product invariance, equivalence-relation structure, and unique parallel arrow transport.

## Source correspondence

* Section 5, Definition 28 (`def:A LINE`): `lineThrough`, `IsLine`, `left_mem_lineThrough`,
  `right_mem_lineThrough`, `smul_head_mem_lineThrough`, `lineThrough_self`, `isLine_lineThrough`.
* Section 5, Axiom 3: `eq_of_mkArrow_eq_smul`, `existsUnique_smul_of_mem_lineThrough`,
  `lineEquivReal`, `nonempty_equiv_real_of_isLine`, `nonempty_lineThrough`.
* Section 5, Definition 29 (`def:orderof2points`): `Between`, `Between.ne_left`, `Between.ne_right`,
  `Between.ne_outer`, `between_comm`, `between_iff_on_line`, `between_lineEquivReal_iff`.
* Section 5.1, Lemma 30 (`lem:LAAALM`): `arrowInner_div_norm_eq_pm_one_of_mem_lineThrough`.
* Section 5.1, Theorem 31 (`thm:ONETWO`): `inner_div_eq_pm_one_of_inner_div_eq_one`,
  `norm_eq_add_or_norm_eq_add_of_inner_div_eq_one`, `exists_pos_smul_of_inner_div_eq_one`,
  `mem_lineThrough_of_inner_div_eq_one`, `sameDirection_collinear_characterization`.
* Section 5.1, Theorem 32 (`thm:ONETWO1`): `inner_div_eq_pm_one_of_inner_div_eq_neg_one`,
  `norm_eq_neg_add_of_inner_div_eq_neg_one`, `exists_neg_smul_of_inner_div_eq_neg_one`,
  `mem_lineThrough_of_inner_div_eq_neg_one`, `oppositeDirection_collinear_characterization`.
* Section 5.1, Theorem 33 (`thm:WAS.Axiom (3)`): `lineThrough_subset_of_mem`,
  `lineThrough_eq_of_mem`, `lineThrough_symm`, `existsUnique_line_containing`.
* Section 5.2, Definition 34 (`def:RelatioOfArrowOnline-1`), Proposition 35
  (`prop:A=00003DB,C=00003DD`), & Corollary 36 (`cor:AnotequalB`): `instPreArrowSpaceLine`,
  `instScalarArrowSpaceLine`, `LineArrowEquiv`, `LineArrowEquiv.eq_of_eq`,
  `LineArrowEquiv.ne_of_ne`.
* Section 5.2, Theorem 37 (`thm:WAS.AXIOM (5)`), Theorem 38 (`thm:WAS Axiom (4)-1`), & Theorem 39
  (`thm:Equvs.Relan.of.ArrowONline-1`): `arrowInner_eq_of_lineArrowEquiv`,
  `LineArrowEquiv.trans_right`, `equivalence_lineArrowEquiv`, `lineArrowSetoid`.
* Section 5.3, Theorem 40 (`thm:WAS.AXIOM (6)`): `existsUnique_lineArrowEquiv_from_tail`,
  `existsUnique_lineArrowEquiv_to_head`, `lineArrowEquiv_from_tail_iff_lineEquivReal`,
  `lineArrowEquiv_to_head_iff_lineEquivReal`, `existsUnique_parallel_arrow_on_lineThrough`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09991

/-! ### Lines, real parameterization, and betweenness (Definition 28, Axiom 3, Definition 29) -/

/-- The set of points `C` whose arrow `mkArrow A C` from `A` is a real scalar multiple of
`mkArrow A B`. When `A ≠ B`, this is the line determined by `A` and `B`. -/
def lineThrough {P : Type*} [ScalarArrowSpace P] (A B : P) : Set P :=
  {C : P | ∃ t : ℝ, mkArrow A C = t • mkArrow A B}
/-- Explicit set-builder definition of `lineThrough`. -/
theorem lineThrough_def {P : Type*} [ScalarArrowSpace P] (A B : P) :
    lineThrough A B = {C : P | ∃ t : ℝ, mkArrow A C = t • mkArrow A B} := rfl
/-- Membership in `lineThrough A B` holds iff `mkArrow A C` is a real multiple of `mkArrow A B`. -/
@[simp] theorem mem_lineThrough_iff {P : Type*} [ScalarArrowSpace P] {A B C : P} :
    C ∈ lineThrough A B ↔ ∃ t : ℝ, mkArrow A C = t • mkArrow A B := Iff.rfl
/-- The base point `A` belongs to `lineThrough A B` via the scalar `0`. -/
theorem left_mem_lineThrough {P : Type*} [ScalarArrowSpace P] (A B : P) :
    A ∈ lineThrough A B := ⟨0, (zero_smul_mkArrow A B).symm⟩
/-- The second generating point `B` belongs to `lineThrough A B` via the scalar `1`. -/
theorem right_mem_lineThrough {P : Type*} [ScalarArrowSpace P] (A B : P) :
    B ∈ lineThrough A B := ⟨1, (one_smul_mkArrow A B).symm⟩
/-- For every real scalar `t`, the head of `t • mkArrow A B` belongs to `lineThrough A B`. -/
theorem smul_head_mem_lineThrough {P : Type*} [ScalarArrowSpace P] (t : ℝ) (A B : P) :
    (t • mkArrow A B).head ∈ lineThrough A B := ⟨t, (smul_eq_mkArrow_head t A B).symm⟩
/-- When both generating points coincide, `lineThrough A A` collapses to `{A}`. -/
theorem lineThrough_self {P : Type*} [ScalarArrowSpace P] (A : P) :
    lineThrough A A = {A} := by ext C; simp [eq_comm]

/-- A subset `l` of `P` is a line when `l = lineThrough A B` for two distinct points `A ≠ B`. -/
def IsLine {P : Type*} [ScalarArrowSpace P] (l : Set P) : Prop :=
  ∃ A B : P, A ≠ B ∧ l = lineThrough A B
/-- Unfolding characterization of `IsLine`. -/
@[simp] theorem isLine_iff {P : Type*} [ScalarArrowSpace P] (l : Set P) :
    IsLine l ↔ ∃ A B : P, A ≠ B ∧ l = lineThrough A B := Iff.rfl
/-- For any two distinct points `A ≠ B`, `lineThrough A B` is a line. -/
theorem isLine_lineThrough {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    IsLine (lineThrough A B) := ⟨A, B, hAB, rfl⟩

/-- When `A ≠ B`, the real scalar representing `mkArrow A C` in terms of `mkArrow A B` is unique. -/
theorem eq_of_mkArrow_eq_smul {P : Type*} [ScalarArrowSpace P] {A B C : P} (hAB : A ≠ B)
    {a b : ℝ} (ha : mkArrow A C = a • mkArrow A B) (hb : mkArrow A C = b • mkArrow A B) :
    a = b := eq_of_smul_eq_smul hAB (ha.symm.trans hb)

/-- Every point on `lineThrough A B` (`A ≠ B`) admits a unique real coordinate relative to
`mkArrow A B`. -/
theorem existsUnique_smul_of_mem_lineThrough {P : Type*} [ScalarArrowSpace P] {A B C : P}
    (hAB : A ≠ B) (hC : C ∈ lineThrough A B) : ∃! t : ℝ, mkArrow A C = t • mkArrow A B :=
  let ⟨t, ht⟩ := hC; ⟨t, ht, fun _ hs => eq_of_mkArrow_eq_smul hAB hs ht⟩

/-- Canonical bijection between `ℝ` and the points on `lineThrough A B` when `A ≠ B`, sending each
scalar `t` to the head of `t • mkArrow A B`. -/
noncomputable def lineEquivReal {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    ℝ ≃ ↥(lineThrough A B) where
  toFun t := ⟨(t • mkArrow A B).head, smul_head_mem_lineThrough t A B⟩
  invFun C := C.2.choose
  left_inv t := eq_of_mkArrow_eq_smul hAB (smul_head_mem_lineThrough t A B).choose_spec
    (smul_eq_mkArrow_head t A B).symm
  right_inv C := Subtype.ext (congrArg Arrow.head C.2.choose_spec.symm)

/-- Evaluating `lineEquivReal hAB` at `t` produces `(t • mkArrow A B).head`. -/
@[simp] theorem lineEquivReal_apply_coe {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B)
    (t : ℝ) : ((lineEquivReal hAB t : ↥(lineThrough A B)) : P) = (t • mkArrow A B).head := rfl
/-- The arrow from `A` to `lineEquivReal hAB t` equals `t • mkArrow A B`. -/
theorem mkArrow_lineEquivReal {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) (t : ℝ) :
    mkArrow A (lineEquivReal hAB t : P) = t • mkArrow A B := (smul_eq_mkArrow_head t A B).symm
/-- Reconstructing `mkArrow A C.1` from the scalar coordinate `(lineEquivReal hAB).symm C`. -/
@[simp] theorem mkArrow_lineEquivReal_symm {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) (C : ↥(lineThrough A B)) :
    mkArrow A C.1 = (lineEquivReal hAB).symm C • mkArrow A B := C.2.choose_spec
/-- Under `lineEquivReal hAB`, `0` corresponds to the base point `A`. -/
theorem lineEquivReal_zero {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    lineEquivReal hAB 0 = ⟨A, left_mem_lineThrough A B⟩ := by ext; simp
/-- Under `lineEquivReal hAB`, `1` corresponds to the second generating point `B`. -/
theorem lineEquivReal_one {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    lineEquivReal hAB 1 = ⟨B, right_mem_lineThrough A B⟩ := by
  ext; rw [lineEquivReal_apply_coe, one_smul_mkArrow, mkArrow_head]
/-- The scalar coordinate of `A` under `(lineEquivReal hAB).symm` is `0`. -/
@[simp] theorem lineEquivReal_symm_left {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    (lineEquivReal hAB).symm ⟨A, left_mem_lineThrough A B⟩ = 0 :=
  (lineEquivReal hAB).symm_apply_eq.mpr (lineEquivReal_zero hAB).symm
/-- The scalar coordinate of `B` under `(lineEquivReal hAB).symm` is `1`. -/
@[simp] theorem lineEquivReal_symm_right {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    (lineEquivReal hAB).symm ⟨B, right_mem_lineThrough A B⟩ = 1 :=
  (lineEquivReal hAB).symm_apply_eq.mpr (lineEquivReal_one hAB).symm
/-- Every line `l` in a scalar arrow space is in one-to-one correspondence with `ℝ`. -/
theorem nonempty_equiv_real_of_isLine {P : Type*} [ScalarArrowSpace P] {l : Set P}
    (hl : IsLine l) : Nonempty (ℝ ≃ ↥l) := by
  rcases hl with ⟨A, B, hAB, rfl⟩; exact ⟨lineEquivReal hAB⟩
/-- Every set `lineThrough A B` is nonempty. -/
theorem nonempty_lineThrough {P : Type*} [ScalarArrowSpace P] (A B : P) :
    (lineThrough A B).Nonempty := ⟨A, left_mem_lineThrough A B⟩

/-- Coordinate formula for `arrowInner (mkArrow X Y) (mkArrow Z W)` when `X, Y, Z, W` are expressed
as scalar multiples of `mkArrow O Q` from a common origin `O`. -/
theorem arrowInner_of_smul_coords {P : Type*} [ScalarArrowSpace P] {O Q X Y Z W : P}
    {x y z w : ℝ} (hx : mkArrow O X = x • mkArrow O Q) (hy : mkArrow O Y = y • mkArrow O Q)
    (hz : mkArrow O Z = z • mkArrow O Q) (hw : mkArrow O W = w • mkArrow O Q) :
    arrowInner (mkArrow X Y) (mkArrow Z W) =
      (y - x) * (w - z) * arrowInner (mkArrow O Q) (mkArrow O Q) := by
  have hXY : mkArrow X Y = Arrow.add (mkArrow X O) (mkArrow O Y) rfl := rfl
  have hZW : mkArrow Z W = Arrow.add (mkArrow Z O) (mkArrow O W) rfl := rfl
  rw [hXY, hZW, arrowInner_add_add, ← neg_mkArrow O X, ← neg_mkArrow O Z, hx, hy, hz, hw]
  simp only [arrowInner_neg_left, arrowInner_neg_right, arrowInner_smul_left,
    arrowInner_smul_right]; ring

/-- Coordinate formula for `arrowNorm (mkArrow X Y)` when `X` and `Y` have scalar coordinates `x`
and `y` relative to `mkArrow O Q`. -/
theorem arrowNorm_of_smul_coords {P : Type*} [ScalarArrowSpace P] {O Q X Y : P} {x y : ℝ}
    (hx : mkArrow O X = x • mkArrow O Q) (hy : mkArrow O Y = y • mkArrow O Q) :
    arrowNorm (mkArrow X Y) = |y - x| * arrowNorm (mkArrow O Q) := by
  rw [arrowNorm_def, arrowNorm_def, arrowInner_of_smul_coords hx hy hx hy, ← sq (y - x),
    Real.sqrt_mul (sq_nonneg (y - x)), Real.sqrt_sq_eq_abs]

/-- Point `B` lies between `A` and `C` when `mkArrow B A` and `mkArrow B C` are non-degenerate and
have opposite unit direction. -/
def Between {P : Type*} [ScalarArrowSpace P] (A B C : P) : Prop :=
  OppositeDirection (mkArrow B A) (mkArrow B C)
/-- Explicit unfolding characterization of `Between`. -/
theorem between_def {P : Type*} [ScalarArrowSpace P] (A B C : P) :
    Between A B C ↔ OppositeDirection (mkArrow B A) (mkArrow B C) := Iff.rfl
/-- If `B` lies between `A` and `C`, then `A ≠ B`. -/
theorem Between.ne_left {P : Type*} [ScalarArrowSpace P] {A B C : P} (h : Between A B C) :
    A ≠ B := h.1.symm
/-- If `B` lies between `A` and `C`, then `B ≠ C`. -/
theorem Between.ne_right {P : Type*} [ScalarArrowSpace P] {A B C : P} (h : Between A B C) :
    B ≠ C := h.2.1

/-- If `B` lies between `A` and `C`, then the outer endpoints `A` and `C` are distinct. -/
theorem Between.ne_outer {P : Type*} [ScalarArrowSpace P] {A B C : P} (h : Between A B C) :
    A ≠ C := by
  rintro rfl
  have hsq : arrowInner (normalizeArrow (mkArrow B A)) (normalizeArrow (mkArrow B A)) = 1 := by
    rw [← arrowNorm_sq, arrowNorm_normalizeArrow h.1, one_pow]
  linarith [h.2.2]

/-- Betweenness is symmetric in the two outer endpoints `A` and `C`. -/
theorem between_comm {P : Type*} [ScalarArrowSpace P] (A B C : P) :
    Between A B C ↔ Between C B A := by
  rw [between_def, between_def, oppositeDirection_def, oppositeDirection_def]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, by rw [arrowInner_symm, h3]⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h2, h1, by rw [arrowInner_symm, h3]⟩⟩

/-! ### Subsection 5.1: Collinearity criteria and unique line existence (Lemma 30, Thms 31–33) -/

private theorem div_mul_abs_eq_pm_one {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (0 < q → q * r / (r * |q|) = 1) ∧ (q < 0 → q * r / (r * |q|) = -1) :=
  ⟨fun hp => by rw [abs_of_pos hp, div_eq_iff (mul_ne_zero hr hq)]; ring,
   fun hn => by rw [abs_of_neg hn, div_eq_iff (mul_ne_zero hr (neg_ne_zero.mpr hq))]; ring⟩

/-- Any non-degenerate arrow `mkArrow M L` (`M ≠ L`) with endpoints on `lineThrough A B` (`A ≠ B`)
has normalized pre-inner product `1` or `-1` with `mkArrow A B`. -/
theorem arrowInner_div_norm_eq_pm_one_of_mem_lineThrough {P : Type*} [ScalarArrowSpace P]
    {A B M L : P} (hAB : A ≠ B) (hM : M ∈ lineThrough A B) (hL : L ∈ lineThrough A B)
    (hML : M ≠ L) :
    arrowInner (mkArrow M L) (mkArrow A B) /
        (arrowNorm (mkArrow M L) * arrowNorm (mkArrow A B)) = 1 ∨
      arrowInner (mkArrow M L) (mkArrow A B) /
        (arrowNorm (mkArrow M L) * arrowNorm (mkArrow A B)) = -1 := by
  obtain ⟨tM, htM⟩ := hM; obtain ⟨tL, htL⟩ := hL
  have hsub : tL - tM ≠ 0 := fun hz =>
    hML ((mkArrow_inj A M A L).mp (by rw [htM, htL, sub_eq_zero.mp hz])).2
  have hnormAB : arrowNorm (mkArrow A B) ≠ 0 := (arrowNorm_ne_zero_iff A B).mpr hAB
  have hinner := arrowInner_of_smul_coords htM htL (zero_smul_mkArrow A B).symm
    (one_smul_mkArrow A B).symm
  rw [sub_zero, mul_one, ← arrowNorm_sq, sq] at hinner
  rw [hinner, arrowNorm_of_smul_coords htM htL]
  rcases lt_or_gt_of_ne hsub with hneg | hpos
  · right; rw [abs_of_neg hneg]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsub) hnormAB) hnormAB)]; ring
  · left; rw [abs_of_pos hpos, div_eq_iff (mul_ne_zero (mul_ne_zero hsub hnormAB) hnormAB)]; ring

private theorem sq_inner_AB_BD_eq {P : Type*} [PreArrowSpace P] {A B D : P}
    (hsq_AD : arrowInner (mkArrow A B) (mkArrow A D) ^ 2 =
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) ^ 2) :
    arrowInner (mkArrow A B) (mkArrow B D) ^ 2 =
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) ^ 2 := by
  have hAD_sum : mkArrow A D = Arrow.add (mkArrow A B) (mkArrow B D) rfl := rfl
  have h1 : arrowInner (mkArrow A B) (mkArrow A D) =
      arrowNorm (mkArrow A B) ^ 2 + arrowInner (mkArrow A B) (mkArrow B D) := by
    rw [hAD_sum, arrowInner_add_right, arrowNorm_sq]
  have h2 : arrowNorm (mkArrow A D) ^ 2 = arrowNorm (mkArrow A B) ^ 2 +
      2 * arrowInner (mkArrow A B) (mkArrow B D) + arrowNorm (mkArrow B D) ^ 2 := by
    rw [arrowNorm_sq, hAD_sum, arrowInner_add_add, arrowInner_symm (mkArrow B D) (mkArrow A B),
      ← arrowNorm_sq, ← arrowNorm_sq]; ring
  nlinarith

/-- For three distinct points `A, B, D`, if the normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equals `1`, then that of `mkArrow A B` and `mkArrow B D` equals `1` or `-1`. -/
theorem inner_div_eq_pm_one_of_inner_div_eq_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = 1) :
    arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = 1 ∨
      arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = -1 := by
  have ha := (arrowNorm_ne_zero_iff A B).mpr hAB
  have hd := (arrowNorm_ne_zero_iff A D).mpr hAD
  have hAD_eq := (div_eq_one_iff_eq (mul_ne_zero ha hd)).mp h
  have hprod := mul_ne_zero ha ((arrowNorm_ne_zero_iff B D).mpr hBD)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_inner_AB_BD_eq (by rw [hAD_eq])) with hp | hn
  · exact Or.inl ((div_eq_one_iff_eq hprod).mpr hp)
  · right; rw [div_eq_iff hprod, hn]; ring

/-- For three distinct points `A, B, D` whose normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equals `1`, either `arrowNorm (mkArrow A D) = arrowNorm (mkArrow A B) +
arrowNorm (mkArrow B D)` or `arrowNorm (mkArrow A B) = arrowNorm (mkArrow A D) +
arrowNorm (mkArrow D B)`. -/
theorem norm_eq_add_or_norm_eq_add_of_inner_div_eq_one {P : Type*} [ScalarArrowSpace P]
    {A B D : P} (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = 1) :
    arrowNorm (mkArrow A D) = arrowNorm (mkArrow A B) + arrowNorm (mkArrow B D) ∨
      arrowNorm (mkArrow A B) = arrowNorm (mkArrow A D) + arrowNorm (mkArrow D B) := by
  have ha := (arrowNorm_ne_zero_iff A B).mpr hAB
  have hd := (arrowNorm_ne_zero_iff A D).mpr hAD
  have hinnerAD := (div_eq_one_iff_eq (mul_ne_zero ha hd)).mp h
  have hAD_sum : mkArrow A D = Arrow.add (mkArrow A B) (mkArrow B D) rfl := rfl
  have h1 : arrowNorm (mkArrow A B) ^ 2 + arrowInner (mkArrow A B) (mkArrow B D) =
      arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D) := by
    rw [← hinnerAD, hAD_sum, arrowInner_add_right, arrowNorm_sq]
  have hprod := mul_ne_zero ha ((arrowNorm_ne_zero_iff B D).mpr hBD)
  rcases inner_div_eq_pm_one_of_inner_div_eq_one hAB hAD hBD h with hpos | hneg
  · have hp := (div_eq_one_iff_eq hprod).mp hpos
    exact Or.inl (mul_left_cancel₀ ha (by linarith))
  · rw [div_eq_iff hprod] at hneg; rw [← arrowNorm_swap B D]
    exact Or.inr (mul_left_cancel₀ ha (by linarith))

/-- For three distinct points `A, B, D` with normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equal to `1`, there exists `tD > 0` with `mkArrow A D = tD • mkArrow A B`. -/
theorem exists_pos_smul_of_inner_div_eq_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = 1) :
    ∃ tD : ℝ, 0 < tD ∧ mkArrow A D = tD • mkArrow A B := by
  have ha : 0 < arrowNorm (mkArrow A B) := (arrowNorm_pos_iff A B).mpr hAB
  have hd : 0 < arrowNorm (mkArrow A D) := (arrowNorm_pos_iff A D).mpr hAD
  have hinnerAD := (div_eq_one_iff_eq (mul_ne_zero ha.ne' hd.ne')).mp h
  rcases norm_eq_add_or_norm_eq_add_of_inner_div_eq_one hAB hAD hBD h with hsum | hdiff
  · have ht : 0 < 1 + arrowNorm (mkArrow B D) / arrowNorm (mkArrow A B) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (arrowNorm_nonneg _) ha.le)
    refine ⟨1 + arrowNorm (mkArrow B D) / arrowNorm (mkArrow A B), ht, ?_⟩
    rw [eq_smul_of_norm_and_inner ht.ne']
    refine ⟨?_, fun _ => hinnerAD, fun hlt => absurd hlt (not_lt.mpr ht.le)⟩
    rw [abs_of_pos ht, add_mul, one_mul, div_mul_cancel₀ _ ha.ne', hsum]
  · have ht : 0 < 1 - arrowNorm (mkArrow D B) / arrowNorm (mkArrow A B) := by
      have hlt : arrowNorm (mkArrow D B) < arrowNorm (mkArrow A B) := by linarith
      linarith [(div_lt_one ha).mpr hlt]
    refine ⟨1 - arrowNorm (mkArrow D B) / arrowNorm (mkArrow A B), ht, ?_⟩
    rw [eq_smul_of_norm_and_inner ht.ne']
    refine ⟨?_, fun _ => hinnerAD, fun hlt => absurd hlt (not_lt.mpr ht.le)⟩
    rw [abs_of_pos ht, sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']; linarith

/-- For three distinct points `A, B, D` with normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equal to `1`, the point `D` belongs to `lineThrough A B`. -/
theorem mem_lineThrough_of_inner_div_eq_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = 1) :
    D ∈ lineThrough A B :=
  let ⟨tD, _, htD⟩ := exists_pos_smul_of_inner_div_eq_one hAB hAD hBD h; ⟨tD, htD⟩

/-- Combined collinearity, length-additivity, and positive-scalar characterization when
`mkArrow A B` and `mkArrow A D` have normalized pre-inner product `1` for three distinct points. -/
theorem sameDirection_collinear_characterization {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = 1) :
    (arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = 1 ∨
      arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = -1) ∧
    (arrowNorm (mkArrow A D) = arrowNorm (mkArrow A B) + arrowNorm (mkArrow B D) ∨
      arrowNorm (mkArrow A B) = arrowNorm (mkArrow A D) + arrowNorm (mkArrow D B)) ∧
    (∃ tD : ℝ, 0 < tD ∧ mkArrow A D = tD • mkArrow A B) ∧ D ∈ lineThrough A B :=
  ⟨inner_div_eq_pm_one_of_inner_div_eq_one hAB hAD hBD h,
    norm_eq_add_or_norm_eq_add_of_inner_div_eq_one hAB hAD hBD h,
    exists_pos_smul_of_inner_div_eq_one hAB hAD hBD h,
    mem_lineThrough_of_inner_div_eq_one hAB hAD hBD h⟩

/-- For three distinct points `A, B, D`, if the normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equals `-1`, then that of `mkArrow A B` and `mkArrow B D` equals `1` or `-1`. -/
theorem inner_div_eq_pm_one_of_inner_div_eq_neg_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = -1) :
    arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = 1 ∨
      arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = -1 := by
  have ha := (arrowNorm_ne_zero_iff A B).mpr hAB
  have hd := (arrowNorm_ne_zero_iff A D).mpr hAD
  have hAD_eq : arrowInner (mkArrow A B) (mkArrow A D) =
      -(arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) := by
    rw [div_eq_iff (mul_ne_zero ha hd)] at h; linarith
  have hprod := mul_ne_zero ha ((arrowNorm_ne_zero_iff B D).mpr hBD)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_inner_AB_BD_eq (by rw [hAD_eq, neg_sq])) with hp | hn
  · exact Or.inl ((div_eq_one_iff_eq hprod).mpr hp)
  · right; rw [div_eq_iff hprod, hn]; ring

/-- For three distinct points `A, B, D` whose normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equals `-1`, `arrowNorm (mkArrow A D) = -arrowNorm (mkArrow A B) +
arrowNorm (mkArrow B D)`. -/
theorem norm_eq_neg_add_of_inner_div_eq_neg_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = -1) :
    arrowNorm (mkArrow A D) = -arrowNorm (mkArrow A B) + arrowNorm (mkArrow B D) := by
  have ha := (arrowNorm_pos_iff A B).mpr hAB
  have hd := (arrowNorm_pos_iff A D).mpr hAD
  have hb := (arrowNorm_pos_iff B D).mpr hBD
  have hinnerAD : arrowInner (mkArrow A B) (mkArrow A D) =
      -(arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) := by
    rw [div_eq_iff (mul_ne_zero ha.ne' hd.ne')] at h; linarith
  have hAD_sum : mkArrow A D = Arrow.add (mkArrow A B) (mkArrow B D) rfl := rfl
  have h1 : arrowNorm (mkArrow A B) ^ 2 + arrowInner (mkArrow A B) (mkArrow B D) =
      -(arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) := by
    rw [← hinnerAD, hAD_sum, arrowInner_add_right, arrowNorm_sq]
  have hprod := mul_ne_zero ha.ne' hb.ne'
  rcases inner_div_eq_pm_one_of_inner_div_eq_neg_one hAB hAD hBD h with hpos | hneg
  · exfalso; have hp := (div_eq_one_iff_eq hprod).mp hpos; nlinarith
  · rw [div_eq_iff hprod] at hneg; exact mul_left_cancel₀ ha.ne' (by linarith)

/-- For three distinct points `A, B, D` with normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equal to `-1`, there exists `tD < 0` with `mkArrow A D = tD • mkArrow A B`. -/
theorem exists_neg_smul_of_inner_div_eq_neg_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = -1) :
    ∃ tD : ℝ, tD < 0 ∧ mkArrow A D = tD • mkArrow A B := by
  have ha := (arrowNorm_pos_iff A B).mpr hAB
  have hd := (arrowNorm_pos_iff A D).mpr hAD
  have hinnerAD : arrowInner (mkArrow A B) (mkArrow A D) =
      -(arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) := by
    rw [div_eq_iff (mul_ne_zero ha.ne' hd.ne')] at h; linarith
  have hnorm := norm_eq_neg_add_of_inner_div_eq_neg_one hAB hAD hBD h
  have ht : 1 - arrowNorm (mkArrow B D) / arrowNorm (mkArrow A B) < 0 := by
    linarith [(one_lt_div ha).mpr (by linarith : arrowNorm (mkArrow A B) < arrowNorm (mkArrow B D))]
  refine ⟨1 - arrowNorm (mkArrow B D) / arrowNorm (mkArrow A B), ht, ?_⟩
  rw [eq_smul_of_norm_and_inner ht.ne]
  refine ⟨?_, fun hpos => absurd hpos (not_lt.mpr ht.le), fun _ => hinnerAD⟩
  rw [abs_of_neg ht, neg_sub, sub_mul, div_mul_cancel₀ _ ha.ne', one_mul]; linarith

/-- For three distinct points `A, B, D` with normalized pre-inner product of `mkArrow A B` and
`mkArrow A D` equal to `-1`, the point `D` belongs to `lineThrough A B`. -/
theorem mem_lineThrough_of_inner_div_eq_neg_one {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = -1) :
    D ∈ lineThrough A B :=
  let ⟨tD, _, htD⟩ := exists_neg_smul_of_inner_div_eq_neg_one hAB hAD hBD h; ⟨tD, htD⟩

/-- Combined collinearity, length-difference, and negative-scalar characterization when
`mkArrow A B` and `mkArrow A D` have normalized pre-inner product `-1` for three distinct points. -/
theorem oppositeDirection_collinear_characterization {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (h : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = -1) :
    (arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = 1 ∨
      arrowInner (mkArrow A B) (mkArrow B D) /
        (arrowNorm (mkArrow A B) * arrowNorm (mkArrow B D)) = -1) ∧
    arrowNorm (mkArrow A D) = -arrowNorm (mkArrow A B) + arrowNorm (mkArrow B D) ∧
    (∃ tD : ℝ, tD < 0 ∧ mkArrow A D = tD • mkArrow A B) ∧ D ∈ lineThrough A B :=
  ⟨inner_div_eq_pm_one_of_inner_div_eq_neg_one hAB hAD hBD h,
    norm_eq_neg_add_of_inner_div_eq_neg_one hAB hAD hBD h,
    exists_neg_smul_of_inner_div_eq_neg_one hAB hAD hBD h,
    mem_lineThrough_of_inner_div_eq_neg_one hAB hAD hBD h⟩

/-- `Between A B C` holds if and only if `A, B, C` are three distinct points on a common line whose
normalized arrows `mkArrow B A` and `mkArrow B C` have pre-inner product `-1`. -/
theorem between_iff_on_line {P : Type*} [ScalarArrowSpace P] (A B C : P) :
    Between A B C ↔
      (∃ l : Set P, IsLine l ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l) ∧
        A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        arrowInner (normalizeArrow (mkArrow B A)) (normalizeArrow (mkArrow B C)) = -1 := by
  refine ⟨fun h => ?_, fun ⟨_, hAB, hBC, _, hnorm⟩ => ⟨hAB.symm, hBC, hnorm⟩⟩
  have hdiv : arrowInner (mkArrow B A) (mkArrow B C) /
      (arrowNorm (mkArrow B A) * arrowNorm (mkArrow B C)) = -1 := by
    rw [← arrowInner_normalizeArrow]; exact h.2.2
  exact ⟨⟨lineThrough B A, isLine_lineThrough h.ne_left.symm, right_mem_lineThrough B A,
    left_mem_lineThrough B A,
    mem_lineThrough_of_inner_div_eq_neg_one h.ne_left.symm h.ne_right h.ne_outer hdiv⟩,
    h.ne_left, h.ne_right, h.ne_outer, h.2.2⟩

/-- Under `lineEquivReal hAB`, betweenness of points corresponds to strict real order `(a < b ∧
b < c) ∨ (c < b ∧ b < a)` of their coordinates. -/
theorem between_lineEquivReal_iff {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B)
    (a b c : ℝ) :
    Between (lineEquivReal hAB a).1 (lineEquivReal hAB b).1 (lineEquivReal hAB c).1 ↔
      (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
  rw [between_def, oppositeDirection_iff_inner_eq]
  have ha := mkArrow_lineEquivReal hAB a
  have hb := mkArrow_lineEquivReal hAB b
  have hc := mkArrow_lineEquivReal hAB c
  have hinner := arrowInner_of_smul_coords hb ha hb hc; rw [← arrowNorm_sq] at hinner
  have hr2 : 0 < arrowNorm (mkArrow A B) ^ 2 := sq_pos_of_pos ((arrowNorm_pos_iff A B).mpr hAB)
  simp only [mkArrow_tail, mkArrow_head, ne_eq, ← Subtype.ext_iff,
    (lineEquivReal hAB).apply_eq_iff_eq, hinner, arrowNorm_of_smul_coords hb ha,
    arrowNorm_of_smul_coords hb hc]
  constructor
  · rintro ⟨hba, hbc, heq⟩
    have hmul_eq : (a - b) * (c - b) = -(|a - b| * |c - b|) :=
      mul_right_cancel₀ hr2.ne' (by linarith)
    have hpos : 0 < |a - b| * |c - b| :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hba)))
        (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hbc)))
    rcases mul_neg_iff.mp (by linarith : (a - b) * (c - b) < 0) with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨hab, hbc⟩ | ⟨hcb, hba⟩)
    · refine ⟨hab.ne', hbc.ne, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hab), abs_of_pos (sub_pos.mpr hbc)]; ring
    · refine ⟨hba.ne, hcb.ne', ?_⟩
      rw [abs_of_pos (sub_pos.mpr hba), abs_of_neg (sub_neg.mpr hcb)]; ring

private theorem mem_lineThrough_of_inner_and_norm_abs {P : Type*} [ScalarArrowSpace P]
    {A B D : P} (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D) {q : ℝ}
    (hinner : arrowInner (mkArrow A B) (mkArrow A D) = q * arrowNorm (mkArrow A B))
    (hnorm : arrowNorm (mkArrow A D) = |q|) : D ∈ lineThrough A B := by
  have ha := (arrowNorm_ne_zero_iff A B).mpr hAB
  have hq : q ≠ 0 := by rw [← abs_ne_zero, ← hnorm]; exact (arrowNorm_ne_zero_iff A D).mpr hAD
  rcases lt_or_gt_of_ne hq with hn | hp
  · refine mem_lineThrough_of_inner_div_eq_neg_one hAB hAD hBD ?_
    rw [hinner, hnorm]; exact (div_mul_abs_eq_pm_one hq ha).2 hn
  · refine mem_lineThrough_of_inner_div_eq_one hAB hAD hBD ?_
    rw [hinner, hnorm]; exact (div_mul_abs_eq_pm_one hq ha).1 hp

/-- If `M` and `L` are two distinct points on `lineThrough A B` (`A ≠ B`), then every point of
`lineThrough M L` belongs to `lineThrough A B`. -/
theorem lineThrough_subset_of_mem {P : Type*} [ScalarArrowSpace P] {A B M L : P}
    (hAB : A ≠ B) (hML : M ≠ L) (hM : M ∈ lineThrough A B) (hL : L ∈ lineThrough A B) :
    lineThrough M L ⊆ lineThrough A B := by
  intro D hD
  by_cases hAD : A = D
  · subst hAD; exact left_mem_lineThrough A B
  · by_cases hBD : B = D
    · subst hBD; exact right_mem_lineThrough A B
    · obtain ⟨tM, htM⟩ := hM; obtain ⟨sD, hsD⟩ := hD
      have hAD_sum : mkArrow A D = Arrow.add (mkArrow A M) (mkArrow M D) rfl := rfl
      have ha := (arrowNorm_ne_zero_iff A B).mpr hAB
      have hm := (arrowNorm_ne_zero_iff M L).mpr hML
      have hnum : arrowInner (mkArrow A B) (mkArrow A D) =
          tM * arrowNorm (mkArrow A B) ^ 2 + sD * arrowInner (mkArrow M L) (mkArrow A B) := by
        rw [hAD_sum, arrowInner_add_right, htM, hsD, arrowInner_smul_right, arrowInner_smul_right,
          arrowInner_symm (mkArrow A B) (mkArrow M L), arrowNorm_sq]
      have hden_sq : arrowInner (mkArrow A D) (mkArrow A D) =
          tM ^ 2 * arrowNorm (mkArrow A B) ^ 2 +
            2 * tM * sD * arrowInner (mkArrow M L) (mkArrow A B) +
            sD ^ 2 * arrowNorm (mkArrow M L) ^ 2 := by
        rw [hAD_sum, arrowInner_add_add, htM, hsD]
        simp only [arrowInner_smul_left, arrowInner_smul_right]
        rw [← arrowNorm_sq (mkArrow A B), ← arrowNorm_sq (mkArrow M L),
          arrowInner_symm (mkArrow A B) (mkArrow M L)]; ring
      rcases arrowInner_div_norm_eq_pm_one_of_mem_lineThrough hAB ⟨tM, htM⟩ hL hML with hp | hn
      · have hML_eq := (div_eq_one_iff_eq (mul_ne_zero hm ha)).mp hp
        refine mem_lineThrough_of_inner_and_norm_abs hAB hAD hBD
          (q := tM * arrowNorm (mkArrow A B) + sD * arrowNorm (mkArrow M L))
          (by rw [hnum, hML_eq]; ring) ?_
        rw [arrowNorm_def, hden_sq, hML_eq, ← Real.sqrt_sq_eq_abs]; congr 1; ring
      · have hML_eq : arrowInner (mkArrow M L) (mkArrow A B) =
            -(arrowNorm (mkArrow M L) * arrowNorm (mkArrow A B)) := by
          rw [div_eq_iff (mul_ne_zero hm ha)] at hn; linarith
        refine mem_lineThrough_of_inner_and_norm_abs hAB hAD hBD
          (q := tM * arrowNorm (mkArrow A B) - sD * arrowNorm (mkArrow M L))
          (by rw [hnum, hML_eq]; ring) ?_
        rw [arrowNorm_def, hden_sq, hML_eq, ← Real.sqrt_sq_eq_abs]; congr 1; ring

/-- Any two distinct points `M ≠ L` on `lineThrough A B` (`A ≠ B`) generate the exact same line
`lineThrough M L = lineThrough A B`. -/
theorem lineThrough_eq_of_mem {P : Type*} [ScalarArrowSpace P] {A B M L : P}
    (hAB : A ≠ B) (hML : M ≠ L) (hM : M ∈ lineThrough A B) (hL : L ∈ lineThrough A B) :
    lineThrough M L = lineThrough A B := by
  refine Set.Subset.antisymm (lineThrough_subset_of_mem hAB hML hM hL) (fun X hX => ?_)
  by_cases hMX : M = X
  · subst hMX; exact left_mem_lineThrough M L
  · by_cases hLX : L = X
    · subst hLX; exact right_mem_lineThrough M L
    · obtain ⟨tM, htM⟩ := hM; obtain ⟨tL, htL⟩ := hL; obtain ⟨tX, htX⟩ := hX
      have hinner := arrowInner_of_smul_coords htM htL htM htX; rw [← arrowNorm_sq] at hinner
      have habs : |tL - tM| ≠ 0 := abs_ne_zero.mpr fun hz =>
        hML ((mkArrow_inj A M A L).mp (by rw [htM, htL, sub_eq_zero.mp hz])).2
      refine mem_lineThrough_of_inner_and_norm_abs hML hMX hLX
        (q := (tX - tM) * (tL - tM) / |tL - tM| * arrowNorm (mkArrow A B)) ?_ ?_
      · rw [hinner, arrowNorm_of_smul_coords htM htL]
        calc (tL - tM) * (tX - tM) * arrowNorm (mkArrow A B) ^ 2
            = (tX - tM) * (tL - tM) / |tL - tM| * |tL - tM| * arrowNorm (mkArrow A B) ^ 2 := by
              rw [div_mul_cancel₀ _ habs]; ring
          _ = (tX - tM) * (tL - tM) / |tL - tM| * arrowNorm (mkArrow A B) *
                (|tL - tM| * arrowNorm (mkArrow A B)) := by ring
      · rw [arrowNorm_of_smul_coords htM htX, abs_mul, abs_div, abs_mul, abs_abs,
          mul_div_cancel_right₀ _ habs, abs_of_nonneg (arrowNorm_nonneg _)]

/-- Swapping two distinct generating points leaves `lineThrough` unchanged. -/
theorem lineThrough_symm {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    lineThrough A B = lineThrough B A :=
  (lineThrough_eq_of_mem hAB hAB.symm (right_mem_lineThrough A B) (left_mem_lineThrough A B)).symm

/-- Given any two distinct points `A` and `B`, there exists a unique line containing `A` and `B`. -/
theorem existsUnique_line_containing {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    ∃! l : Set P, IsLine l ∧ A ∈ l ∧ B ∈ l :=
  ⟨lineThrough A B, ⟨isLine_lineThrough hAB, left_mem_lineThrough A B, right_mem_lineThrough A B⟩,
    fun _ ⟨⟨_, _, hML, hEq⟩, hA, hB⟩ => hEq.trans (lineThrough_eq_of_mem hML hAB
      (hEq ▸ hA) (hEq ▸ hB)).symm⟩

/-! ### Subsections 5.2 & 5.3: Restricted line arrow space, equivalence, and parallel arrows -/

/-- Restricted `PreArrowSpace` structure on `↥(lineThrough O Q)` from the ambient space. -/
instance instPreArrowSpaceLine {P : Type*} [ScalarArrowSpace P] (O Q : P) :
    PreArrowSpace ↥(lineThrough O Q) where
  arrowInner u v := arrowInner (mkArrow u.tail.1 u.head.1) (mkArrow v.tail.1 v.head.1)
  arrowInner_self_nonneg u := arrowInner_self_nonneg (mkArrow u.tail.1 u.head.1)
  arrowInner_self_eq_zero_iff A B := by
    rw [mkArrow_tail, mkArrow_head, arrowInner_self_eq_zero_iff, Subtype.ext_iff]
  arrowInner_symm _ _ := arrowInner_symm _ _
  arrowInner_add_left A B C L M := arrowInner_add_left A.1 B.1 C.1 L.1 M.1
  arrowInner_neg_left u v := arrowInner_neg_left (mkArrow u.tail.1 u.head.1) _

private theorem eq_on_lineThrough_self {P : Type*} [ScalarArrowSpace P] {O : P}
    (X Y : ↥(lineThrough O O)) : X = Y := by
  apply Subtype.ext
  exact (by simpa [lineThrough_self] using X.2 : X.1 = O).trans
    (by simpa [lineThrough_self] using Y.2 : Y.1 = O).symm

/-- Scaling an arrow with endpoints in `lineThrough O Q` keeps its head inside `lineThrough O Q`. -/
theorem line_smul_head_mem {P : Type*} [ScalarArrowSpace P] {O Q : P} (t : ℝ)
    (u : Arrow ↥(lineThrough O Q)) :
    (t • mkArrow u.tail.1 u.head.1).head ∈ lineThrough O Q := by
  by_cases h : u.tail.1 = u.head.1
  · rw [h, smul_mkArrow_self, mkArrow_head, ← h]; exact u.tail.2
  · have hOQ : O ≠ Q := fun hOQ_eq => by
      subst hOQ_eq; exact h (congrArg Subtype.val (eq_on_lineThrough_self u.tail u.head))
    exact (lineThrough_eq_of_mem hOQ h u.tail.2 u.head.2).subset
      (smul_head_mem_lineThrough t u.tail.1 u.head.1)

/-- Restricted `ScalarArrowSpace` structure on `↥(lineThrough O Q)` inherited from the ambient
scalar arrow space. -/
instance instScalarArrowSpaceLine {P : Type*} [ScalarArrowSpace P] (O Q : P) :
    ScalarArrowSpace ↥(lineThrough O Q) where
  smul t u := ⟨u.tail, ⟨(t • mkArrow u.tail.1 u.head.1).head, line_smul_head_mem t u⟩⟩
  smul_tail _ _ := rfl
  smul_of_tail_eq_head t {u} h := by
    have hval := congrArg Subtype.val h
    ext
    · rfl
    · change (t • mkArrow u.tail.1 u.head.1).head = u.tail.1
      rw [hval, smul_mkArrow_self, mkArrow_head, ← hval]
  zero_smul_arrow u := by
    ext
    · rfl
    · change ((0 : ℝ) • mkArrow u.tail.1 u.head.1).head = u.tail.1
      rw [zero_smul_mkArrow, mkArrow_head]
  arrowInner_smul_left t u v := by
    change arrowInner (mkArrow u.tail.1 (t • mkArrow u.tail.1 u.head.1).head)
        (mkArrow v.tail.1 v.head.1) =
      t * arrowInner (mkArrow u.tail.1 u.head.1) (mkArrow v.tail.1 v.head.1)
    rw [← smul_eq_mkArrow_head, arrowInner_smul_left]

/-- Evaluation of `arrowInner` on `↥(lineThrough O Q)` in terms of the ambient space `P`. -/
@[simp] theorem line_arrowInner {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u v : Arrow ↥(lineThrough O Q)) :
    arrowInner u v = arrowInner (mkArrow u.tail.1 u.head.1) (mkArrow v.tail.1 v.head.1) := rfl
/-- Evaluation of `arrowNorm` on `↥(lineThrough O Q)` in terms of the ambient space `P`. -/
@[simp] theorem line_arrowNorm {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u : Arrow ↥(lineThrough O Q)) : arrowNorm u = arrowNorm (mkArrow u.tail.1 u.head.1) := rfl
/-- Evaluation of the coerced head of `t • u` for `u : Arrow ↥(lineThrough O Q)`. -/
@[simp] theorem line_smul_coe_head {P : Type*} [ScalarArrowSpace P] {O Q : P} (t : ℝ)
    (u : Arrow ↥(lineThrough O Q)) :
    ((t • u).head : P) = (t • mkArrow u.tail.1 u.head.1).head := rfl

/-- Equivalence relation on arrows in `↥(lineThrough O Q)`: two arrows are related when both are
degenerate or when they have equal length and unit normalizations with pre-inner product `1`. -/
def LineArrowEquiv {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u v : Arrow ↥(lineThrough O Q)) : Prop :=
  (u.tail = u.head ∧ v.tail = v.head) ∨
    (arrowNorm u = arrowNorm v ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = 1)
/-- Explicit definition of `LineArrowEquiv`. -/
theorem lineArrowEquiv_def {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u v : Arrow ↥(lineThrough O Q)) :
    LineArrowEquiv u v ↔
      (u.tail = u.head ∧ v.tail = v.head) ∨
        (arrowNorm u = arrowNorm v ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = 1) :=
  Iff.rfl
/-- Characterization of `LineArrowEquiv` via the normalized inner-product ratio equaling `1`. -/
theorem lineArrowEquiv_iff_div_eq_one {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u v : Arrow ↥(lineThrough O Q)) :
    LineArrowEquiv u v ↔
      (u.tail = u.head ∧ v.tail = v.head) ∨
        (arrowNorm u = arrowNorm v ∧ arrowInner u v / (arrowNorm u * arrowNorm v) = 1) := by
  rw [lineArrowEquiv_def, arrowInner_normalizeArrow]

/-- If `mkArrow A B` is equivalent on `lineThrough O Q` to `mkArrow C D` and `A = B`, then
`C = D`. -/
theorem LineArrowEquiv.eq_of_eq {P : Type*} [ScalarArrowSpace P] {O Q : P}
    {A B C D : ↥(lineThrough O Q)} (h : LineArrowEquiv (mkArrow A B) (mkArrow C D))
    (hAB : A = B) : C = D := by
  rcases h with ⟨_, hCD⟩ | ⟨hnorm, _⟩
  · exact hCD
  · subst hAB; exact (arrowNorm_mkArrow_eq_zero_iff C D).mp
      (hnorm.symm.trans ((arrowNorm_mkArrow_eq_zero_iff A A).mpr rfl))

/-- If `mkArrow A B` is equivalent on `lineThrough O Q` to `mkArrow C D` and `A ≠ B`, then
`C ≠ D`. -/
theorem LineArrowEquiv.ne_of_ne {P : Type*} [ScalarArrowSpace P] {O Q : P}
    {A B C D : ↥(lineThrough O Q)} (h : LineArrowEquiv (mkArrow A B) (mkArrow C D))
    (hAB : A ≠ B) : C ≠ D := by
  rintro rfl
  rcases h with ⟨hAB_eq, _⟩ | ⟨hnorm, _⟩
  · exact hAB hAB_eq
  · exact hAB ((arrowNorm_mkArrow_eq_zero_iff A B).mp
      (hnorm.trans ((arrowNorm_mkArrow_eq_zero_iff C C).mpr rfl)))

/-- For `O ≠ Q`, two arrows on `lineThrough O Q` satisfy `LineArrowEquiv` if and only if their
coordinate displacements under `(lineEquivReal hOQ).symm` are equal. -/
theorem lineArrowEquiv_iff_sub_eq {P : Type*} [ScalarArrowSpace P] {O Q : P} (hOQ : O ≠ Q)
    (u v : Arrow ↥(lineThrough O Q)) :
    LineArrowEquiv u v ↔
      (lineEquivReal hOQ).symm u.head - (lineEquivReal hOQ).symm u.tail =
        (lineEquivReal hOQ).symm v.head - (lineEquivReal hOQ).symm v.tail := by
  set a := (lineEquivReal hOQ).symm u.tail; set b := (lineEquivReal hOQ).symm u.head
  set c := (lineEquivReal hOQ).symm v.tail; set d := (lineEquivReal hOQ).symm v.head
  have hr : 0 < arrowNorm (mkArrow O Q) := (arrowNorm_pos_iff O Q).mpr hOQ
  have hnAB := arrowNorm_of_smul_coords (mkArrow_lineEquivReal_symm hOQ u.tail)
    (mkArrow_lineEquivReal_symm hOQ u.head)
  have hnCD := arrowNorm_of_smul_coords (mkArrow_lineEquivReal_symm hOQ v.tail)
    (mkArrow_lineEquivReal_symm hOQ v.head)
  have hin := arrowInner_of_smul_coords (mkArrow_lineEquivReal_symm hOQ u.tail)
    (mkArrow_lineEquivReal_symm hOQ u.head) (mkArrow_lineEquivReal_symm hOQ v.tail)
    (mkArrow_lineEquivReal_symm hOQ v.head)
  rw [← arrowNorm_sq] at hin; rw [lineArrowEquiv_iff_div_eq_one]
  constructor
  · intro h
    by_cases hAB : u.tail = u.head
    · have hCD := LineArrowEquiv.eq_of_eq ((lineArrowEquiv_iff_div_eq_one u v).mpr h) hAB
      linarith [congrArg (lineEquivReal hOQ).symm hAB, congrArg (lineEquivReal hOQ).symm hCD]
    · rcases h with ⟨hAB', _⟩ | ⟨hnorm, hdiv⟩
      · exact absurd hAB' hAB
      · rw [line_arrowNorm, line_arrowNorm, hnAB, hnCD] at hnorm
        have habs : |b - a| = |d - c| := mul_right_cancel₀ hr.ne' hnorm
        have hba_ne : b - a ≠ 0 := fun hz =>
          hAB ((lineEquivReal hOQ).symm.injective (by linarith))
        have hden : |b - a| * arrowNorm (mkArrow O Q) *
            (|d - c| * arrowNorm (mkArrow O Q)) ≠ 0 := by
          rw [← habs]; exact mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hba_ne) hr.ne')
            (mul_ne_zero (abs_ne_zero.mpr hba_ne) hr.ne')
        rw [line_arrowInner, line_arrowNorm, line_arrowNorm, hin, hnAB, hnCD,
          div_eq_one_iff_eq hden] at hdiv
        have hmul : (b - a) * (d - c) = |b - a| * |d - c| :=
          mul_right_cancel₀ (sq_pos_of_pos hr).ne' (by linarith)
        have hsq : ((b - a) - (d - c)) ^ 2 = 0 := by
          calc ((b - a) - (d - c)) ^ 2
              = (b - a) ^ 2 - 2 * ((b - a) * (d - c)) + (d - c) ^ 2 := by ring
            _ = |b - a| ^ 2 - 2 * (|b - a| * |d - c|) + |d - c| ^ 2 := by
                rw [← sq_abs (b - a), ← sq_abs (d - c), hmul]
            _ = (|b - a| - |d - c|) ^ 2 := by ring
            _ = 0 := by rw [habs, sub_self, sq, zero_mul]
        linarith [sq_eq_zero_iff.mp hsq]
  · intro hdiff
    by_cases hba : b - a = 0
    · exact Or.inl ⟨(lineEquivReal hOQ).symm.injective (by linarith),
        (lineEquivReal hOQ).symm.injective (by linarith)⟩
    · right; rw [line_arrowNorm, line_arrowNorm, line_arrowInner, hnAB, hnCD, hin, ← hdiff]
      refine ⟨rfl, (div_eq_one_iff_eq ?_).mpr ?_⟩
      · exact mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hba) hr.ne')
          (mul_ne_zero (abs_ne_zero.mpr hba) hr.ne')
      · have hsq : (b - a) * (b - a) = |b - a| * |b - a| := by rw [← sq, ← sq_abs, sq]
        calc (b - a) * (b - a) * arrowNorm (mkArrow O Q) ^ 2
            = |b - a| * |b - a| * arrowNorm (mkArrow O Q) ^ 2 := by rw [hsq]
          _ = |b - a| * arrowNorm (mkArrow O Q) * (|b - a| * arrowNorm (mkArrow O Q)) := by ring

/-- The restricted arrow pre-inner product on `↥(lineThrough O Q)` is invariant under
`LineArrowEquiv` in both arguments. -/
theorem arrowInner_eq_of_lineArrowEquiv {P : Type*} [ScalarArrowSpace P] {O Q : P}
    {u₁ v₁ u₂ v₂ : Arrow ↥(lineThrough O Q)} (h₁ : LineArrowEquiv u₁ v₁)
    (h₂ : LineArrowEquiv u₂ v₂) : arrowInner u₁ u₂ = arrowInner v₁ v₂ := by
  by_cases hOQ : O = Q
  · subst hOQ
    simp [congrArg Subtype.val (eq_on_lineThrough_self u₁.tail u₁.head),
      congrArg Subtype.val (eq_on_lineThrough_self v₁.tail v₁.head)]
  · rw [line_arrowInner, line_arrowInner,
      arrowInner_of_smul_coords (mkArrow_lineEquivReal_symm hOQ u₁.tail)
        (mkArrow_lineEquivReal_symm hOQ u₁.head) (mkArrow_lineEquivReal_symm hOQ u₂.tail)
        (mkArrow_lineEquivReal_symm hOQ u₂.head),
      arrowInner_of_smul_coords (mkArrow_lineEquivReal_symm hOQ v₁.tail)
        (mkArrow_lineEquivReal_symm hOQ v₁.head) (mkArrow_lineEquivReal_symm hOQ v₂.tail)
        (mkArrow_lineEquivReal_symm hOQ v₂.head),
      (lineArrowEquiv_iff_sub_eq hOQ u₁ v₁).mp h₁, (lineArrowEquiv_iff_sub_eq hOQ u₂ v₂).mp h₂]

/-- Right-transitive property of `LineArrowEquiv`: if `u` and `v` are both equivalent to `w`, then
`u` is equivalent to `v`. -/
theorem LineArrowEquiv.trans_right {P : Type*} [ScalarArrowSpace P] {O Q : P}
    {u v w : Arrow ↥(lineThrough O Q)} (huw : LineArrowEquiv u w) (hvw : LineArrowEquiv v w) :
    LineArrowEquiv u v := by
  by_cases hu : u.tail = u.head
  · have hw := LineArrowEquiv.eq_of_eq huw hu
    exact Or.inl ⟨hu, by by_contra hne; exact (LineArrowEquiv.ne_of_ne hvw hne) hw⟩
  · have hw := LineArrowEquiv.ne_of_ne huw hu
    have hv : v.tail ≠ v.head := fun hveq => hw (LineArrowEquiv.eq_of_eq hvw hveq)
    have hinner_eq := arrowInner_eq_of_lineArrowEquiv huw hvw
    rcases huw with ⟨hueq, _⟩ | ⟨hn_uw, _⟩; · exact absurd hueq hu
    rcases hvw with ⟨hveq, _⟩ | ⟨hn_vw, _⟩; · exact absurd hveq hv
    rw [lineArrowEquiv_iff_div_eq_one]; right; refine ⟨hn_uw.trans hn_vw.symm, ?_⟩
    have hnw_ne := (arrowNorm_ne_zero_iff_ne w).mpr hw
    have hden : arrowNorm u * arrowNorm v ≠ 0 := by
      rw [hn_uw, hn_vw]; exact mul_ne_zero hnw_ne hnw_ne
    rw [div_eq_one_iff_eq hden, hinner_eq, hn_uw, hn_vw, arrowNorm_mul_self]

/-- Reflexivity of `LineArrowEquiv`. -/
theorem LineArrowEquiv.refl {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u : Arrow ↥(lineThrough O Q)) : LineArrowEquiv u u := by
  by_cases hu : u.tail = u.head
  · exact Or.inl ⟨hu, hu⟩
  · exact Or.inr ⟨rfl, by rw [← arrowNorm_sq, arrowNorm_normalizeArrow hu, one_pow]⟩
/-- Symmetry of `LineArrowEquiv`. -/
theorem LineArrowEquiv.symm {P : Type*} [ScalarArrowSpace P] {O Q : P}
    {u v : Arrow ↥(lineThrough O Q)} (h : LineArrowEquiv u v) : LineArrowEquiv v u :=
  h.elim (fun ⟨hu, hv⟩ => Or.inl ⟨hv, hu⟩)
    (fun ⟨hn, hi⟩ => Or.inr ⟨hn.symm, by rw [arrowInner_symm, hi]⟩)
/-- Transitivity of `LineArrowEquiv`. -/
theorem LineArrowEquiv.trans {P : Type*} [ScalarArrowSpace P] {O Q : P}
    {u v w : Arrow ↥(lineThrough O Q)} (huv : LineArrowEquiv u v) (hvw : LineArrowEquiv v w) :
    LineArrowEquiv u w := LineArrowEquiv.trans_right huv hvw.symm
/-- `LineArrowEquiv` is an equivalence relation on `Arrow ↥(lineThrough O Q)`. -/
theorem equivalence_lineArrowEquiv {P : Type*} [ScalarArrowSpace P] {O Q : P} :
    Equivalence (LineArrowEquiv (P := P) (O := O) (Q := Q)) :=
  ⟨LineArrowEquiv.refl, LineArrowEquiv.symm, LineArrowEquiv.trans⟩
/-- The `Setoid` on `Arrow ↥(lineThrough O Q)` induced by `LineArrowEquiv`. -/
def lineArrowSetoid {P : Type*} [ScalarArrowSpace P] (O Q : P) :
    Setoid (Arrow ↥(lineThrough O Q)) := ⟨LineArrowEquiv, equivalence_lineArrowEquiv⟩

/-- Given any arrow `mkArrow A B` and point `P_pt` on `lineThrough O Q`, there exists a unique
point `K` on `lineThrough O Q` such that `LineArrowEquiv (mkArrow A B) (mkArrow P_pt K)`. -/
theorem existsUnique_lineArrowEquiv_from_tail {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (A B P_pt : ↥(lineThrough O Q)) :
    ∃! K : ↥(lineThrough O Q), LineArrowEquiv (mkArrow A B) (mkArrow P_pt K) := by
  by_cases hOQ : O = Q
  · subst hOQ; exact ⟨P_pt, Or.inl ⟨eq_on_lineThrough_self A B, rfl⟩,
      fun K _ => eq_on_lineThrough_self K P_pt⟩
  · refine ⟨lineEquivReal hOQ ((lineEquivReal hOQ).symm P_pt +
        ((lineEquivReal hOQ).symm B - (lineEquivReal hOQ).symm A)), ?_, fun K hK => ?_⟩
    · dsimp only; rw [lineArrowEquiv_iff_sub_eq hOQ]
      simp only [mkArrow_tail, mkArrow_head, Equiv.symm_apply_apply]; ring
    · dsimp only at hK; rw [lineArrowEquiv_iff_sub_eq hOQ] at hK
      simp only [mkArrow_tail, mkArrow_head] at hK
      exact (lineEquivReal hOQ).symm.injective (by rw [Equiv.symm_apply_apply]; linarith)

/-- Given any arrow `mkArrow A B` and point `P_pt` on `lineThrough O Q`, there exists a unique
point `K'` on `lineThrough O Q` such that `LineArrowEquiv (mkArrow A B) (mkArrow K' P_pt)`. -/
theorem existsUnique_lineArrowEquiv_to_head {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (A B P_pt : ↥(lineThrough O Q)) :
    ∃! K' : ↥(lineThrough O Q), LineArrowEquiv (mkArrow A B) (mkArrow K' P_pt) := by
  by_cases hOQ : O = Q
  · subst hOQ; exact ⟨P_pt, Or.inl ⟨eq_on_lineThrough_self A B, rfl⟩,
      fun K' _ => eq_on_lineThrough_self K' P_pt⟩
  · refine ⟨lineEquivReal hOQ ((lineEquivReal hOQ).symm P_pt -
        ((lineEquivReal hOQ).symm B - (lineEquivReal hOQ).symm A)), ?_, fun K' hK' => ?_⟩
    · dsimp only; rw [lineArrowEquiv_iff_sub_eq hOQ]
      simp only [mkArrow_tail, mkArrow_head, Equiv.symm_apply_apply]; ring
    · dsimp only at hK'; rw [lineArrowEquiv_iff_sub_eq hOQ] at hK'
      simp only [mkArrow_tail, mkArrow_head] at hK'
      exact (lineEquivReal hOQ).symm.injective (by rw [Equiv.symm_apply_apply]; linarith)

/-- On `lineThrough A B` with `A ≠ B`, `mkArrow P_pt K` is equivalent to `mkArrow A B` if and only
if `K` has coordinate `(lineEquivReal hAB).symm P_pt + 1`. -/
theorem lineArrowEquiv_from_tail_iff_lineEquivReal {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) (P_pt K : ↥(lineThrough A B)) :
    LineArrowEquiv
        (mkArrow ⟨A, left_mem_lineThrough A B⟩ ⟨B, right_mem_lineThrough A B⟩)
        (mkArrow P_pt K) ↔
      K = lineEquivReal hAB ((lineEquivReal hAB).symm P_pt + 1) := by
  rw [lineArrowEquiv_iff_sub_eq hAB]
  simp only [mkArrow_tail, mkArrow_head, lineEquivReal_symm_left, lineEquivReal_symm_right,
    sub_zero]
  exact ⟨fun h => (lineEquivReal hAB).symm.injective (by rw [Equiv.symm_apply_apply]; linarith),
    by rintro rfl; rw [Equiv.symm_apply_apply]; ring⟩

/-- On `lineThrough A B` with `A ≠ B`, `mkArrow K' P_pt` is equivalent to `mkArrow A B` if and only
if `K'` has coordinate `(lineEquivReal hAB).symm P_pt - 1`. -/
theorem lineArrowEquiv_to_head_iff_lineEquivReal {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) (P_pt K' : ↥(lineThrough A B)) :
    LineArrowEquiv
        (mkArrow ⟨A, left_mem_lineThrough A B⟩ ⟨B, right_mem_lineThrough A B⟩)
        (mkArrow K' P_pt) ↔
      K' = lineEquivReal hAB ((lineEquivReal hAB).symm P_pt - 1) := by
  rw [lineArrowEquiv_iff_sub_eq hAB]
  simp only [mkArrow_tail, mkArrow_head, lineEquivReal_symm_left, lineEquivReal_symm_right,
    sub_zero]
  exact ⟨fun h => (lineEquivReal hAB).symm.injective (by rw [Equiv.symm_apply_apply]; linarith),
    by rintro rfl; rw [Equiv.symm_apply_apply]; ring⟩

/-- Given a non-degenerate generating arrow `mkArrow A B` (`A ≠ B`) on `lineThrough A B` and any
point `P_pt` on `lineThrough A B`, there exist a unique point `K` and a unique point `K'` on
`lineThrough A B` such that `mkArrow P_pt K` and `mkArrow K' P_pt` are equivalent to
`mkArrow A B`. -/
theorem existsUnique_parallel_arrow_on_lineThrough {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) (P_pt : ↥(lineThrough A B)) :
    (∃! K : ↥(lineThrough A B),
      LineArrowEquiv
        (mkArrow ⟨A, left_mem_lineThrough A B⟩ ⟨B, right_mem_lineThrough A B⟩)
        (mkArrow P_pt K)) ∧
    (∃! K' : ↥(lineThrough A B),
      LineArrowEquiv
        (mkArrow ⟨A, left_mem_lineThrough A B⟩ ⟨B, right_mem_lineThrough A B⟩)
        (mkArrow K' P_pt)) :=
  ⟨⟨lineEquivReal hAB ((lineEquivReal hAB).symm P_pt + 1),
      (lineArrowEquiv_from_tail_iff_lineEquivReal hAB P_pt _).mpr rfl,
      fun K hK => (lineArrowEquiv_from_tail_iff_lineEquivReal hAB P_pt K).mp hK⟩,
    ⟨lineEquivReal hAB ((lineEquivReal hAB).symm P_pt - 1),
      (lineArrowEquiv_to_head_iff_lineEquivReal hAB P_pt _).mpr rfl,
      fun K' hK' => (lineArrowEquiv_to_head_iff_lineEquivReal hAB P_pt K').mp hK'⟩⟩

end Papers.arxiv_2201_09991
end
