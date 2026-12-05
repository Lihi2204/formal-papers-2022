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
public import Papers.arxiv_2201_09991.Lines
public import Papers.arxiv_2201_09991.Equivalence
public import Mathlib.Analysis.Normed.Group.AddTorsor

/-!
# Equivalence Classes of Arrows as a Real Inner Product Space

This module formalizes Section 7 of Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance,
*Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`),
proving that the quotient `ArrowVector P` of arrows modulo `ArrowEquiv` forms a real vector space
and a real inner product space, instantiating the full `ArrowSpace` structure on any line in a
`ScalarArrowSpace`, upgrading the canonical displacement bijection on any real inner product space
`E` to a bundled `ℝ`-linear isometric equivalence `ArrowVector E ≃ₗᵢ[ℝ] E`, and equipping the point
space (via the diamond-free synonym `ArrowAffineSpace P`) with its canonical `MetricSpace`,
`AddTorsor`, and `NormedAddTorsor` structures over `ArrowVector P`.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09991».arrowEquiv_add_comm_of_arrowEquiv`,
  `Papers.«arxiv-2201.09991».vectorAddAt_comm`, and
  `Papers.«arxiv-2201.09991».add_comm_arrowVector`: swapped-summand head-to-tail arrow congruence
  (parallelogram law) and commutativity of vector addition on `ArrowVector P`.
* `Papers.«arxiv-2201.09991».add_assoc_arrowVector`,
  `Papers.«arxiv-2201.09991».add_mk_self_arrowVector`,
  `Papers.«arxiv-2201.09991».add_neg_mk_arrowVector`, and
  `Papers.«arxiv-2201.09991».instAddCommGroupArrowVector`: associativity, degenerate-arrow additive
  identity, endpoint-reversal additive inverse, and `AddCommGroup (ArrowVector P)`.
* `Papers.«arxiv-2201.09991».mul_smul_mk_arrowVector`,
  `Papers.«arxiv-2201.09991».add_smul_mk_arrowVector`,
  `Papers.«arxiv-2201.09991».smul_add_arrowVector`,
  `Papers.«arxiv-2201.09991».one_smul_arrowVector`, and
  `Papers.«arxiv-2201.09991».instModuleRealArrowVector`: scalar associativity, right and left
  distributivity, unit scalar law, and `Module ℝ (ArrowVector P)`.
* `Papers.«arxiv-2201.09991».arrowVectorInner`, `Papers.«arxiv-2201.09991».arrowVectorNorm`,
  `Papers.«arxiv-2201.09991».instNormedAddCommGroupArrowVector`, and
  `Papers.«arxiv-2201.09991».instInnerProductSpaceArrowVector`: induced inner product, induced
  norm, and canonical `NormedAddCommGroup` and `InnerProductSpace ℝ` structures on `ArrowVector P`.
* `Papers.«arxiv-2201.09991».lineArrowEquiv_iff_arrowEquiv`,
  `Papers.«arxiv-2201.09991».instArrowSpaceLine`, and
  `Papers.«arxiv-2201.09991».lineArrowVectorLinearEquivReal`: full `ArrowSpace` structure on any
  line `↥(lineThrough O Q)` in a `ScalarArrowSpace` and `ℝ`-linear isomorphism with `ℝ` when
  `O ≠ Q`.
* `Papers.«arxiv-2201.09991».arrowVectorLinearIsometryEquiv`: canonical `ℝ`-linear isometric
  equivalence `ArrowVector E ≃ₗᵢ[ℝ] E` for any real inner product space `E`.
* `Papers.«arxiv-2201.09991».ArrowAffineSpace`, `Papers.«arxiv-2201.09991».toArrowAffine`,
  `Papers.«arxiv-2201.09991».instMetricSpaceArrowAffineSpace`,
  `Papers.«arxiv-2201.09991».instAddTorsorArrowAffineSpace`, and
  `Papers.«arxiv-2201.09991».instNormedAddTorsorArrowAffineSpace`: diamond-free normed affine
  torsor realization of an arrow space over `ArrowVector P`.

## Source correspondence

* Section 6, lines 2129–2132 (restriction of `ArrowSpace` and vector space construction to a line
  using Section 5 parallel-arrow and inner-product theorems in place of global axioms):
  `lineArrowEquiv_iff_arrowEquiv`, `instNonemptyLineThrough`, `instArrowSpaceLine`,
  `lineArrowVectorLinearEquivReal`.
* Section 7, Theorem 53 (`thm:poi`): `arrowNorm_add_comm_eq_of_arrowEquiv`,
  `arrowInner_add_comm_eq_self_of_arrowEquiv`, `arrowEquiv_add_comm_of_arrowEquiv`,
  `vectorAddAt_comm`, `add_comm_arrowVector`.
* Section 7, Theorem 54: `add_assoc_arrowVector`, `add_mk_self_arrowVector`,
  `mk_self_add_arrowVector`, `add_zero_arrowVector`, `zero_add_arrowVector`.
* Section 7, Theorem 55: `add_neg_mk_arrowVector`, `neg_add_mk_arrowVector`,
  `add_neg_cancel_arrowVector`, `neg_add_cancel_arrowVector`, `instAddCommGroupArrowVector`,
  `sub_mk_same_tail`, `sub_mk_same_head`.
* Section 7, Theorem 56 (`thm:iaddedthislabel`): `mul_smul_mk_arrowVector`,
  `mul_smul_arrowVector`, `add_smul_mk_arrowVector`, `add_smul_arrowVector`.
* Section 7, Theorem 57 (`thm:Hussmade`): `smul_add_mk_arrowVector`, `smul_add_arrowVector`,
  `one_smul_mk_arrowVector`, `one_smul_arrowVector`, `zero_smul_arrowVector`,
  `smul_zero_arrowVector`, `instModuleRealArrowVector`.
* Section 7, Remark 58: `arrowVectorInner`, `arrowVectorInner_mk`, `arrowVectorNorm`,
  `arrowVectorNorm_mk`, `arrowVectorNorm_eq_sqrt_inner`, `arrowVectorInnerCore`,
  `instNormedAddCommGroupArrowVector`, `instInnerProductSpaceArrowVector`,
  `inner_arrowVector_mk`, `norm_arrowVector_mk`, `arrowVectorLinearIsometryEquiv`,
  `ArrowAffineSpace`, `instNormedAddTorsorArrowAffineSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09991

/-! ### Commutativity of vector addition via swapped-order head-to-tail congruence -/

/-- If `mkArrow K₁ P₁` is equivalent to `mkArrow P₂ L₂` and `mkArrow P₁ L₁` is equivalent to
`mkArrow K₂ P₂`, then the swapped-order head-to-tail sums `mkArrow K₁ L₁` and `mkArrow K₂ L₂` have
equal measures. -/
theorem arrowNorm_add_comm_eq_of_arrowEquiv {P : Type*} [ArrowSpace P] {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (h₁ : ArrowEquiv (mkArrow K₁ P₁) (mkArrow P₂ L₂))
    (h₂ : ArrowEquiv (mkArrow P₁ L₁) (mkArrow K₂ P₂)) :
    arrowNorm (mkArrow K₁ L₁) = arrowNorm (mkArrow K₂ L₂) := by
  have hcross : arrowInner (mkArrow K₁ P₁) (mkArrow P₁ L₁) =
      arrowInner (mkArrow K₂ P₂) (mkArrow P₂ L₂) :=
    (arrowInner_eq_of_arrowEquiv h₁ h₂).trans (arrowInner_symm _ _)
  have hsum : arrowInner (mkArrow K₁ L₁) (mkArrow K₁ L₁) =
      arrowInner (mkArrow K₂ L₂) (mkArrow K₂ L₂) := by
    have ha₁ : mkArrow K₁ L₁ = Arrow.add (mkArrow K₁ P₁) (mkArrow P₁ L₁) rfl := rfl
    have ha₂ : mkArrow K₂ L₂ = Arrow.add (mkArrow K₂ P₂) (mkArrow P₂ L₂) rfl := rfl
    rw [ha₁, ha₂, arrowInner_add_add, arrowInner_add_add,
      arrowInner_symm (mkArrow P₁ L₁) (mkArrow K₁ P₁),
      arrowInner_symm (mkArrow P₂ L₂) (mkArrow K₂ P₂),
      h₁.inner_self_congr, h₂.inner_self_congr, hcross]
    ring
  rw [arrowNorm_def, arrowNorm_def, hsum]

/-- Under swapped-summand equivalence `ArrowEquiv (mkArrow K₁ P₁) (mkArrow P₂ L₂)` and
`ArrowEquiv (mkArrow P₁ L₁) (mkArrow K₂ P₂)`, the pre-inner product of `mkArrow K₁ L₁` and
`mkArrow K₂ L₂` equals the self pre-inner product of `mkArrow K₁ L₁`. -/
theorem arrowInner_add_comm_eq_self_of_arrowEquiv {P : Type*} [ArrowSpace P]
    {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (h₁ : ArrowEquiv (mkArrow K₁ P₁) (mkArrow P₂ L₂))
    (h₂ : ArrowEquiv (mkArrow P₁ L₁) (mkArrow K₂ P₂)) :
    arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂) =
      arrowInner (mkArrow K₁ L₁) (mkArrow K₁ L₁) := by
  have ha₁ : mkArrow K₁ L₁ = Arrow.add (mkArrow K₁ P₁) (mkArrow P₁ L₁) rfl := rfl
  have ha₂ : mkArrow K₂ L₂ = Arrow.add (mkArrow K₂ P₂) (mkArrow P₂ L₂) rfl := rfl
  rw [ha₁, ha₂, arrowInner_add_add, arrowInner_add_add, h₁.inner_self_eq, h₂.inner_self_eq,
    arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) h₂.symm,
    arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) h₁.symm]
  ring

/-- Parallelogram congruence for head-to-tail arrow sums in opposite order: if `mkArrow K₁ P₁` is
equivalent to `mkArrow P₂ L₂` and `mkArrow P₁ L₁` is equivalent to `mkArrow K₂ P₂`, then
`mkArrow K₁ L₁` is equivalent to `mkArrow K₂ L₂`. -/
theorem arrowEquiv_add_comm_of_arrowEquiv {P : Type*} [ArrowSpace P] {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (h₁ : ArrowEquiv (mkArrow K₁ P₁) (mkArrow P₂ L₂))
    (h₂ : ArrowEquiv (mkArrow P₁ L₁) (mkArrow K₂ P₂)) :
    ArrowEquiv (mkArrow K₁ L₁) (mkArrow K₂ L₂) := by
  have hnorm := arrowNorm_add_comm_eq_of_arrowEquiv h₁ h₂
  rw [arrowEquiv_iff_norm_eq_and_inner_eq]
  refine ⟨hnorm, ?_⟩
  rw [arrowInner_add_comm_eq_self_of_arrowEquiv h₁ h₂, ← arrowNorm_mul_self (mkArrow K₁ L₁), hnorm]

/-- Anchored vector addition commutes across any two base points `P₁` and `P₂`. -/
theorem vectorAddAt_comm {P : Type*} [ArrowSpace P] (P₁ P₂ : P) (x y : ArrowVector P) :
    vectorAddAt P₁ x y = vectorAddAt P₂ y x := by
  induction x, y using ArrowVector.ind₂ with
  | mk u v =>
    have hK₁P₁ : ArrowEquiv (mkArrow (translateToHead u P₁) P₁) u :=
      (translateToHead_spec u P₁).symm
    have hP₁L₁ : ArrowEquiv (mkArrow P₁ (translateFromTail v P₁)) v :=
      (translateFromTail_spec v P₁).symm
    have hP₂L₂ : ArrowEquiv (mkArrow P₂ (translateFromTail u P₂)) u :=
      (translateFromTail_spec u P₂).symm
    have hK₂P₂ : ArrowEquiv (mkArrow (translateToHead v P₂) P₂) v :=
      (translateToHead_spec v P₂).symm
    rw [vectorAddAt_mk_of_arrowEquiv hK₁P₁ hP₁L₁, vectorAddAt_mk_of_arrowEquiv hK₂P₂ hP₂L₂]
    exact ArrowVector.sound
      (arrowEquiv_add_comm_of_arrowEquiv (hK₁P₁.trans hP₂L₂.symm) (hP₁L₁.trans hK₂P₂.symm))

/-- Vector addition on `ArrowVector P` is commutative. -/
theorem add_comm_arrowVector {P : Type*} [ArrowSpace P] (x y : ArrowVector P) :
    x + y = y + x := by
  induction x, y using ArrowVector.ind₂ with
  | mk u v =>
    rw [← vectorAddAt_eq_add u.head, ← vectorAddAt_eq_add v.head]
    exact vectorAddAt_comm u.head v.head (ArrowVector.mk u) (ArrowVector.mk v)

/-! ### Associativity, additive identity, additive inverse, and abelian group structure -/

/-- Vector addition on `ArrowVector P` is associative. -/
theorem add_assoc_arrowVector {P : Type*} [ArrowSpace P] (x y z : ArrowVector P) :
    (x + y) + z = x + (y + z) := by
  induction x, y, z using ArrowVector.ind₃ with
  | mk u v w =>
    let P₁ : P := u.head
    let K₁ : P := translateToHead u P₁
    let L₁ : P := translateFromTail v P₁
    let T₁ : P := translateFromTail w L₁
    have hu : ArrowVector.mk u = ArrowVector.mk (mkArrow K₁ P₁) :=
      ArrowVector.sound (translateToHead_spec u P₁)
    have hv : ArrowVector.mk v = ArrowVector.mk (mkArrow P₁ L₁) :=
      ArrowVector.sound (translateFromTail_spec v P₁)
    have hw : ArrowVector.mk w = ArrowVector.mk (mkArrow L₁ T₁) :=
      ArrowVector.sound (translateFromTail_spec w L₁)
    rw [hu, hv, hw, mk_add_mk_of_composable (u := mkArrow K₁ P₁) (v := mkArrow P₁ L₁) rfl,
      mk_add_mk_of_composable
        (u := Arrow.add (mkArrow K₁ P₁) (mkArrow P₁ L₁) rfl) (v := mkArrow L₁ T₁) rfl,
      add_assoc_mkArrow K₁ P₁ L₁ T₁,
      ← mk_add_mk_of_composable
        (u := mkArrow K₁ P₁) (v := Arrow.add (mkArrow P₁ L₁) (mkArrow L₁ T₁) rfl) rfl,
      ← mk_add_mk_of_composable (u := mkArrow P₁ L₁) (v := mkArrow L₁ T₁) rfl]

/-- Canonical commutative additive semigroup structure on `ArrowVector P`. -/
noncomputable instance instAddCommSemigroupArrowVector {P : Type*} [ArrowSpace P] :
    AddCommSemigroup (ArrowVector P) where
  add_assoc := add_assoc_arrowVector
  add_comm := add_comm_arrowVector

/-- Adding the vector class of any degenerate arrow `mkArrow P_pt P_pt` on the right acts as the
identity on `ArrowVector P`. -/
theorem add_mk_self_arrowVector {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) :
    ArrowVector.mk u + ArrowVector.mk (mkArrow P_pt P_pt) = ArrowVector.mk u := by
  let K : P := translateToHead u P_pt
  have hKP : ArrowEquiv (mkArrow K P_pt) u := (translateToHead_spec u P_pt).symm
  rw [← ArrowVector.sound hKP, mk_add_mk_composable K P_pt P_pt]
/-- Adding the vector class of any degenerate arrow `mkArrow P_pt P_pt` on the left acts as the
identity on `ArrowVector P`. -/
theorem mk_self_add_arrowVector {P : Type*} [ArrowSpace P] (P_pt : P) (u : Arrow P) :
    ArrowVector.mk (mkArrow P_pt P_pt) + ArrowVector.mk u = ArrowVector.mk u := by
  rw [add_comm_arrowVector, add_mk_self_arrowVector]
/-- Right additive identity law on `ArrowVector P` over a nonempty point space. -/
theorem add_zero_arrowVector {P : Type*} [ArrowSpace P] [Nonempty P] (x : ArrowVector P) :
    x + 0 = x := by
  induction x with | mk u => rw [← mk_self_eq_zero u.head, add_mk_self_arrowVector]
/-- Left additive identity law on `ArrowVector P` over a nonempty point space. -/
theorem zero_add_arrowVector {P : Type*} [ArrowSpace P] [Nonempty P] (x : ArrowVector P) :
    0 + x = x := by rw [add_comm_arrowVector, add_zero_arrowVector]

/-- Adding `[mkArrow A B]` and `[-mkArrow A B]` produces the degenerate class `[mkArrow A A]`. -/
theorem add_neg_mk_arrowVector {P : Type*} [ArrowSpace P] (A B : P) :
    ArrowVector.mk (mkArrow A B) + ArrowVector.mk (-mkArrow A B) =
      ArrowVector.mk (mkArrow A A) := by
  rw [neg_mkArrow, mk_add_mk_composable]
/-- Adding `[-mkArrow A B]` and `[mkArrow A B]` produces the degenerate class `[mkArrow B B]`. -/
theorem neg_add_mk_arrowVector {P : Type*} [ArrowSpace P] (A B : P) :
    ArrowVector.mk (-mkArrow A B) + ArrowVector.mk (mkArrow A B) =
      ArrowVector.mk (mkArrow B B) := by
  rw [neg_mkArrow, mk_add_mk_composable]
/-- Right additive inverse law on `ArrowVector P` over a nonempty point space. -/
theorem add_neg_cancel_arrowVector {P : Type*} [ArrowSpace P] [Nonempty P] (x : ArrowVector P) :
    x + -x = 0 := by
  induction x with
  | mk u =>
    rcases u with ⟨A, B⟩
    rw [neg_mk, ← mkArrow_def, add_neg_mk_arrowVector, mk_self_eq_zero]
/-- Left additive inverse law on `ArrowVector P` over a nonempty point space. -/
theorem neg_add_cancel_arrowVector {P : Type*} [ArrowSpace P] [Nonempty P] (x : ArrowVector P) :
    -x + x = 0 := by rw [add_comm_arrowVector, add_neg_cancel_arrowVector]

/-- Canonical abelian group structure on `ArrowVector P` over any nonempty arrow space `P`. -/
noncomputable instance instAddCommGroupArrowVector {P : Type*} [ArrowSpace P] [Nonempty P] :
    AddCommGroup (ArrowVector P) where
  add_assoc := add_assoc_arrowVector
  zero_add := zero_add_arrowVector
  add_zero := add_zero_arrowVector
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel_arrowVector
  add_comm := add_comm_arrowVector

/-- Subtracting two vector classes sharing a common tail `O` yields the class of `mkArrow A B`. -/
@[simp] theorem sub_mk_same_tail {P : Type*} [ArrowSpace P] [Nonempty P] (O A B : P) :
    ArrowVector.mk (mkArrow O B) - ArrowVector.mk (mkArrow O A) = ArrowVector.mk (mkArrow A B) := by
  rw [sub_eq_add_neg, neg_mk, neg_mkArrow, add_comm_arrowVector, mk_add_mk_composable]
/-- Subtracting two vector classes sharing a common head `O` yields the class of `mkArrow A B`. -/
theorem sub_mk_same_head {P : Type*} [ArrowSpace P] [Nonempty P] (A B O : P) :
    ArrowVector.mk (mkArrow A O) - ArrowVector.mk (mkArrow B O) = ArrowVector.mk (mkArrow A B) := by
  rw [sub_eq_add_neg, neg_mk, neg_mkArrow, mk_add_mk_composable]

/-! ### Scalar associativity, distributivity laws, and real vector space structure -/

/-- Multiplicative associativity of real scalar multiplication on explicit arrow representatives. -/
theorem mul_smul_mk_arrowVector {P : Type*} [ArrowSpace P] (t s : ℝ) (A B : P) :
    (t * s) • ArrowVector.mk (mkArrow A B) = t • ArrowVector.mk (s • mkArrow A B) := by
  rw [smul_mk, smul_mk, mul_smul_mkArrow]
/-- Multiplicative associativity of real scalar multiplication on `ArrowVector P`. -/
theorem mul_smul_arrowVector {P : Type*} [ArrowSpace P] (t s : ℝ) (x : ArrowVector P) :
    (t * s) • x = t • (s • x) := by
  induction x with | mk u => rw [smul_mk, smul_mk, smul_mk, mul_smul_arrow]

/-- Distributivity of scalar addition over a fixed arrow vector class `[mkArrow A B]`. -/
theorem add_smul_mk_arrowVector {P : Type*} [ArrowSpace P] (t s : ℝ) (A B : P) :
    (t + s) • ArrowVector.mk (mkArrow A B) =
      t • ArrowVector.mk (mkArrow A B) + s • ArrowVector.mk (mkArrow A B) := by
  let K : P := (t • mkArrow A B).head
  let L : P := (s • mkArrow A B).head
  let D : P := translateFromTail (mkArrow A L) K
  have hAK : mkArrow A K = t • mkArrow A B := (smul_eq_mkArrow_head t A B).symm
  have hAL : mkArrow A L = s • mkArrow A B := (smul_eq_mkArrow_head s A B).symm
  have hAL_KD : ArrowEquiv (mkArrow A L) (mkArrow K D) := translateFromTail_spec (mkArrow A L) K
  have hKD : ArrowEquiv (mkArrow K D) (s • mkArrow A B) := by rw [← hAL]; exact hAL_KD.symm
  have hsum_rhs : t • ArrowVector.mk (mkArrow A B) + s • ArrowVector.mk (mkArrow A B) =
      ArrowVector.mk (mkArrow A D) := by
    rw [smul_mk, smul_mk, ← hAK, ← hAL, ArrowVector.sound hAL_KD, mk_add_mk_composable]
  rw [hsum_rhs, smul_mk]
  apply ArrowVector.sound; apply ArrowEquiv.symm
  have hAD_add : mkArrow A D = Arrow.add (mkArrow A K) (mkArrow K D) rfl := rfl
  have hAD_sq : arrowInner (mkArrow A D) (mkArrow A D) =
      (t + s) ^ 2 * arrowInner (mkArrow A B) (mkArrow A B) := by
    have h1 : arrowInner (mkArrow A K) (mkArrow A K) =
        t ^ 2 * arrowInner (mkArrow A B) (mkArrow A B) := by rw [hAK, arrowInner_smul_smul, sq]
    have h2 : arrowInner (mkArrow A K) (mkArrow K D) =
        t * s * arrowInner (mkArrow A B) (mkArrow A B) := by
      rw [arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) hKD, hAK, arrowInner_smul_smul]
    have h3 : arrowInner (mkArrow K D) (mkArrow K D) =
        s ^ 2 * arrowInner (mkArrow A B) (mkArrow A B) := by
      rw [hKD.inner_self_congr, arrowInner_smul_smul, sq]
    rw [hAD_add, arrowInner_add_add, arrowInner_symm (mkArrow K D) (mkArrow A K), h1, h2, h3]; ring
  have hnorm : arrowNorm (mkArrow A D) = arrowNorm ((t + s) • mkArrow A B) := by
    rw [arrowNorm_def, hAD_sq, Real.sqrt_mul (sq_nonneg (t + s)), Real.sqrt_sq_eq_abs,
      ← arrowNorm_def, arrowNorm_smul]
  rw [arrowEquiv_iff_norm_eq_and_inner_eq]
  refine ⟨hnorm, ?_⟩
  have hAK_AB : arrowInner (mkArrow A K) (mkArrow A B) =
      t * arrowInner (mkArrow A B) (mkArrow A B) := by rw [hAK, arrowInner_smul_left]
  have hKD_AB : arrowInner (mkArrow K D) (mkArrow A B) =
      s * arrowInner (mkArrow A B) (mkArrow A B) := by
    rw [arrowInner_eq_of_arrowEquiv hKD (ArrowEquiv.refl _), arrowInner_smul_left]
  rw [arrowInner_smul_right, hnorm, hAD_add, arrowInner_add_left, hAK_AB, hKD_AB, arrowNorm_smul,
    ← arrowNorm_mul_self (mkArrow A B)]
  calc
    (t + s) * (t * (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B)) +
        s * (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B)))
      = ((t + s) * (t + s)) * (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B)) := by ring
    _ = (|t + s| * |t + s|) * (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B)) := by
      rw [abs_mul_abs_self]
    _ = |t + s| * arrowNorm (mkArrow A B) * (|t + s| * arrowNorm (mkArrow A B)) := by ring

/-- Distributivity of scalar addition over any vector in `ArrowVector P`. -/
theorem add_smul_arrowVector {P : Type*} [ArrowSpace P] (t s : ℝ) (x : ArrowVector P) :
    (t + s) • x = t • x + s • x := by
  induction x with | mk u => exact add_smul_mk_arrowVector t s u.tail u.head

/-- Distributivity of real scalar multiplication over vector addition on explicit arrow
representatives. -/
theorem smul_add_mk_arrowVector {P : Type*} [ArrowSpace P] (t : ℝ) (A B C D : P) :
    t • (ArrowVector.mk (mkArrow A B) + ArrowVector.mk (mkArrow C D)) =
      t • ArrowVector.mk (mkArrow A B) + t • ArrowVector.mk (mkArrow C D) := by
  let K : P := translateFromTail (mkArrow C D) B
  have hCD_BK : ArrowEquiv (mkArrow C D) (mkArrow B K) := translateFromTail_spec (mkArrow C D) B
  let M : P := (t • mkArrow A B).head
  let N : P := (t • mkArrow C D).head
  let L : P := translateFromTail (mkArrow C N) M
  have hAM : mkArrow A M = t • mkArrow A B := (smul_eq_mkArrow_head t A B).symm
  have hCN : mkArrow C N = t • mkArrow C D := (smul_eq_mkArrow_head t C D).symm
  have hCN_ML : ArrowEquiv (mkArrow C N) (mkArrow M L) := translateFromTail_spec (mkArrow C N) M
  have hML : ArrowEquiv (mkArrow M L) (t • mkArrow B K) := by
    refine hCN_ML.symm.trans ?_; rw [hCN]; exact hCD_BK.smul t
  have hlhs : t • (ArrowVector.mk (mkArrow A B) + ArrowVector.mk (mkArrow C D)) =
      ArrowVector.mk (t • mkArrow A K) := by
    rw [ArrowVector.sound hCD_BK, mk_add_mk_composable, smul_mk]
  have hrhs : t • ArrowVector.mk (mkArrow A B) + t • ArrowVector.mk (mkArrow C D) =
      ArrowVector.mk (mkArrow A L) := by
    rw [smul_mk, smul_mk, ← hAM, ← hCN, ArrowVector.sound hCN_ML, mk_add_mk_composable]
  rw [hlhs, hrhs]; apply ArrowVector.sound
  have hAK_add : mkArrow A K = Arrow.add (mkArrow A B) (mkArrow B K) rfl := rfl
  have hAL_add : mkArrow A L = Arrow.add (mkArrow A M) (mkArrow M L) rfl := rfl
  have hAL_sq : arrowInner (mkArrow A L) (mkArrow A L) =
      t ^ 2 * arrowInner (mkArrow A K) (mkArrow A K) := by
    have h1 : arrowInner (mkArrow A M) (mkArrow A M) =
        t ^ 2 * arrowInner (mkArrow A B) (mkArrow A B) := by rw [hAM, arrowInner_smul_smul, sq]
    have h2 : arrowInner (mkArrow A M) (mkArrow M L) =
        t ^ 2 * arrowInner (mkArrow A B) (mkArrow B K) := by
      rw [arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) hML, hAM, arrowInner_smul_smul, sq]
    have h3 : arrowInner (mkArrow M L) (mkArrow M L) =
        t ^ 2 * arrowInner (mkArrow B K) (mkArrow B K) := by
      rw [hML.inner_self_congr, arrowInner_smul_smul, sq]
    rw [hAL_add, hAK_add, arrowInner_add_add, arrowInner_add_add,
      arrowInner_symm (mkArrow M L) (mkArrow A M),
      arrowInner_symm (mkArrow B K) (mkArrow A B), h1, h2, h3]; ring
  have hnorm : arrowNorm (t • mkArrow A K) = arrowNorm (mkArrow A L) := by
    rw [arrowNorm_smul, arrowNorm_def (mkArrow A L), hAL_sq, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq_eq_abs, ← arrowNorm_def]
  rw [arrowEquiv_iff_norm_eq_and_inner_eq]
  refine ⟨hnorm, ?_⟩
  have hAB_AM : arrowInner (mkArrow A B) (mkArrow A M) =
      t * arrowInner (mkArrow A B) (mkArrow A B) := by rw [hAM, arrowInner_smul_right]
  have hAB_ML : arrowInner (mkArrow A B) (mkArrow M L) =
      t * arrowInner (mkArrow A B) (mkArrow B K) := by
    rw [arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) hML, arrowInner_smul_right]
  have hBK_AM : arrowInner (mkArrow B K) (mkArrow A M) =
      t * arrowInner (mkArrow B K) (mkArrow A B) := by rw [hAM, arrowInner_smul_right]
  have hBK_ML : arrowInner (mkArrow B K) (mkArrow M L) =
      t * arrowInner (mkArrow B K) (mkArrow B K) := by
    rw [arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) hML, arrowInner_smul_right]
  have hAK_AL : arrowInner (mkArrow A K) (mkArrow A L) =
      t * arrowInner (mkArrow A K) (mkArrow A K) := by
    rw [hAK_add, hAL_add, arrowInner_add_add, arrowInner_add_add, hAB_AM, hAB_ML, hBK_AM, hBK_ML]
    ring
  rw [arrowInner_smul_left, hAK_AL, ← hnorm, arrowNorm_smul, ← arrowNorm_mul_self (mkArrow A K)]
  calc
    t * (t * (arrowNorm (mkArrow A K) * arrowNorm (mkArrow A K)))
      = (t * t) * (arrowNorm (mkArrow A K) * arrowNorm (mkArrow A K)) := by ring
    _ = (|t| * |t|) * (arrowNorm (mkArrow A K) * arrowNorm (mkArrow A K)) := by
      rw [abs_mul_abs_self]
    _ = |t| * arrowNorm (mkArrow A K) * (|t| * arrowNorm (mkArrow A K)) := by ring

/-- Distributivity of real scalar multiplication over vector addition on `ArrowVector P`. -/
theorem smul_add_arrowVector {P : Type*} [ArrowSpace P] (t : ℝ) (x y : ArrowVector P) :
    t • (x + y) = t • x + t • y := by
  induction x, y using ArrowVector.ind₂ with
  | mk u v => exact smul_add_mk_arrowVector t u.tail u.head v.tail v.head

/-- Scaling `[mkArrow A B]` by `1 : ℝ` acts as the identity. -/
theorem one_smul_mk_arrowVector {P : Type*} [ArrowSpace P] (A B : P) :
    (1 : ℝ) • ArrowVector.mk (mkArrow A B) = ArrowVector.mk (mkArrow A B) := by
  rw [smul_mk, one_smul_mkArrow]
/-- Scaling any vector in `ArrowVector P` by `1 : ℝ` returns the same vector. -/
theorem one_smul_arrowVector {P : Type*} [ArrowSpace P] (x : ArrowVector P) :
    (1 : ℝ) • x = x := by induction x with | mk u => rw [smul_mk, one_smul_arrow]
/-- Scaling any vector in `ArrowVector P` by `0 : ℝ` yields the zero vector. -/
theorem zero_smul_arrowVector {P : Type*} [ArrowSpace P] [Nonempty P] (x : ArrowVector P) :
    (0 : ℝ) • x = 0 := by induction x with | mk u => rw [smul_mk, zero_smul_arrow, mk_self_eq_zero]
/-- Scaling the zero vector in `ArrowVector P` by any `t : ℝ` yields the zero vector. -/
theorem smul_zero_arrowVector {P : Type*} [ArrowSpace P] [Nonempty P] (t : ℝ) :
    t • (0 : ArrowVector P) = 0 := by
  let O : P := Classical.choice ‹Nonempty P›
  rw [← mk_self_eq_zero O, smul_mk, smul_mkArrow_self, mk_self_eq_zero]

/-- Canonical real vector space (`Module ℝ`) structure on `ArrowVector P` over any nonempty arrow
space `P`. -/
noncomputable instance instModuleRealArrowVector {P : Type*} [ArrowSpace P] [Nonempty P] :
    Module ℝ (ArrowVector P) where
  one_smul := one_smul_arrowVector
  mul_smul := mul_smul_arrowVector
  smul_zero := smul_zero_arrowVector
  smul_add := smul_add_arrowVector
  add_smul := add_smul_arrowVector
  zero_smul := zero_smul_arrowVector

/-! ### Induced inner product, norm, and `InnerProductSpace ℝ (ArrowVector P)` -/

/-- The real inner product on `ArrowVector P` induced by `arrowInner` on arrow representatives. -/
def arrowVectorInner {P : Type*} [ArrowSpace P] (x y : ArrowVector P) : ℝ :=
  ArrowVector.liftOn₂ x y arrowInner (fun _ _ _ _ h₁ h₂ => arrowInner_eq_of_arrowEquiv h₁ h₂)
/-- Evaluating `arrowVectorInner` on `[u]` and `[v]` recovers `arrowInner u v`. -/
@[simp] theorem arrowVectorInner_mk {P : Type*} [ArrowSpace P] (u v : Arrow P) :
    arrowVectorInner (ArrowVector.mk u) (ArrowVector.mk v) = arrowInner u v := rfl
/-- Symmetry of `arrowVectorInner`. -/
theorem arrowVectorInner_symm {P : Type*} [ArrowSpace P] (x y : ArrowVector P) :
    arrowVectorInner x y = arrowVectorInner y x := by
  induction x, y using ArrowVector.ind₂ with | mk u v => exact arrowInner_symm u v
/-- Nonnegativity of self inner products for `arrowVectorInner`. -/
theorem arrowVectorInner_self_nonneg {P : Type*} [ArrowSpace P] (x : ArrowVector P) :
    0 ≤ arrowVectorInner x x := by
  induction x with | mk u => exact arrowInner_self_nonneg u

/-- Left additivity of `arrowVectorInner` with respect to vector addition. -/
theorem arrowVectorInner_add_left {P : Type*} [ArrowSpace P] (x y z : ArrowVector P) :
    arrowVectorInner (x + y) z = arrowVectorInner x z + arrowVectorInner y z := by
  induction x, y, z using ArrowVector.ind₃ with
  | mk u v w =>
    let K : P := translateFromTail v u.head
    have hsum : mkArrow u.tail K = Arrow.add (mkArrow u.tail u.head) (mkArrow u.head K) rfl := rfl
    rw [mk_add_mk, arrowVectorInner_mk, arrowVectorInner_mk, arrowVectorInner_mk]
    change arrowInner (mkArrow u.tail K) w = arrowInner u w + arrowInner v w
    rw [← mkArrow_eta w, hsum, arrowInner_add_left, mkArrow_eta, mkArrow_eta,
      arrowInner_eq_of_arrowEquiv (translateFromTail_spec v u.head).symm (ArrowEquiv.refl _)]
/-- Right additivity of `arrowVectorInner` with respect to vector addition. -/
theorem arrowVectorInner_add_right {P : Type*} [ArrowSpace P] (x y z : ArrowVector P) :
    arrowVectorInner x (y + z) = arrowVectorInner x y + arrowVectorInner x z := by
  rw [arrowVectorInner_symm, arrowVectorInner_add_left, arrowVectorInner_symm y,
    arrowVectorInner_symm z]
/-- Left homogeneity of `arrowVectorInner` under real scalar multiplication. -/
theorem arrowVectorInner_smul_left {P : Type*} [ArrowSpace P] (t : ℝ) (x y : ArrowVector P) :
    arrowVectorInner (t • x) y = t * arrowVectorInner x y := by
  induction x, y using ArrowVector.ind₂ with | mk u v => exact arrowInner_smul_left t u v
/-- Right homogeneity of `arrowVectorInner` under real scalar multiplication. -/
theorem arrowVectorInner_smul_right {P : Type*} [ArrowSpace P] (x : ArrowVector P) (t : ℝ)
    (y : ArrowVector P) : arrowVectorInner x (t • y) = t * arrowVectorInner x y := by
  rw [arrowVectorInner_symm, arrowVectorInner_smul_left, arrowVectorInner_symm]
/-- Positive definiteness of `arrowVectorInner`: `arrowVectorInner x x = 0` iff `x = 0`. -/
theorem arrowVectorInner_self_eq_zero_iff {P : Type*} [ArrowSpace P] [Nonempty P]
    (x : ArrowVector P) : arrowVectorInner x x = 0 ↔ x = 0 := by
  induction x with
  | mk u => rw [arrowVectorInner_mk, arrowInner_self_eq_zero_iff', mk_arrow_eq_zero_iff]

/-- The norm on `ArrowVector P` induced by `arrowNorm` on arrow representatives. -/
noncomputable def arrowVectorNorm {P : Type*} [ArrowSpace P] (x : ArrowVector P) : ℝ :=
  ArrowVector.liftOn x arrowNorm (fun _ _ h => h.norm_eq)
/-- Evaluating `arrowVectorNorm` on `[u]` recovers `arrowNorm u`. -/
@[simp] theorem arrowVectorNorm_mk {P : Type*} [ArrowSpace P] (u : Arrow P) :
    arrowVectorNorm (ArrowVector.mk u) = arrowNorm u := rfl
/-- `arrowVectorNorm x` equals the square root of `arrowVectorInner x x`. -/
theorem arrowVectorNorm_eq_sqrt_inner {P : Type*} [ArrowSpace P] (x : ArrowVector P) :
    arrowVectorNorm x = Real.sqrt (arrowVectorInner x x) := by
  induction x with | mk u => rfl
/-- Nonnegativity of `arrowVectorNorm`. -/
theorem arrowVectorNorm_nonneg {P : Type*} [ArrowSpace P] (x : ArrowVector P) :
    0 ≤ arrowVectorNorm x := by rw [arrowVectorNorm_eq_sqrt_inner]; exact Real.sqrt_nonneg _

/-- `InnerProductSpace.Core` bundle for `ArrowVector P` constructed from `arrowVectorInner`. -/
@[instance_reducible]
noncomputable def arrowVectorInnerCore (P : Type*) [ArrowSpace P] [Nonempty P] :
    InnerProductSpace.Core ℝ (ArrowVector P) where
  inner := arrowVectorInner
  conj_inner_symm x y := by rw [RCLike.conj_to_real]; exact arrowVectorInner_symm y x
  re_inner_nonneg x := by rw [RCLike.re_to_real]; exact arrowVectorInner_self_nonneg x
  add_left := arrowVectorInner_add_left
  smul_left x y r := by rw [RCLike.conj_to_real]; exact arrowVectorInner_smul_left r x y
  definite x hx := (arrowVectorInner_self_eq_zero_iff x).mp hx

/-- Canonical `NormedAddCommGroup` structure on `ArrowVector P` induced by its inner product. -/
noncomputable instance instNormedAddCommGroupArrowVector {P : Type*} [ArrowSpace P] [Nonempty P] :
    NormedAddCommGroup (ArrowVector P) :=
  (arrowVectorInnerCore P).toNormedAddCommGroup

/-- Canonical real `InnerProductSpace` structure on `ArrowVector P`. -/
noncomputable instance instInnerProductSpaceArrowVector {P : Type*} [ArrowSpace P] [Nonempty P] :
    InnerProductSpace ℝ (ArrowVector P) :=
  InnerProductSpace.ofCore (arrowVectorInnerCore P).toCore

/-- The `Inner ℝ` operation on `ArrowVector P` coincides with `arrowVectorInner`. -/
theorem inner_eq_arrowVectorInner {P : Type*} [ArrowSpace P] [Nonempty P] (x y : ArrowVector P) :
    inner ℝ x y = arrowVectorInner x y := rfl
/-- Evaluating `inner ℝ` on arrow classes `[u]` and `[v]` yields `arrowInner u v`. -/
@[simp] theorem inner_arrowVector_mk {P : Type*} [ArrowSpace P] [Nonempty P] (u v : Arrow P) :
    inner ℝ (ArrowVector.mk u) (ArrowVector.mk v) = arrowInner u v := rfl
/-- The norm on `ArrowVector P` coincides with `arrowVectorNorm`. -/
theorem norm_eq_arrowVectorNorm {P : Type*} [ArrowSpace P] [Nonempty P] (x : ArrowVector P) :
    ‖x‖ = arrowVectorNorm x := by
  change Real.sqrt (RCLike.re (arrowVectorInner x x)) = arrowVectorNorm x
  rw [RCLike.re_to_real, arrowVectorNorm_eq_sqrt_inner]
/-- Evaluating the norm on `[u]` yields `arrowNorm u`. -/
@[simp] theorem norm_arrowVector_mk {P : Type*} [ArrowSpace P] [Nonempty P] (u : Arrow P) :
    ‖ArrowVector.mk u‖ = arrowNorm u := by
  rw [norm_eq_arrowVectorNorm, arrowVectorNorm_mk]

/-! ### Line `ArrowSpace` instance, linear isometry with `E`, and normed affine torsor -/

/-- On `↥(lineThrough O Q)` in any `ScalarArrowSpace`, `LineArrowEquiv` coincides with
`ArrowEquiv`. -/
theorem lineArrowEquiv_iff_arrowEquiv {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (u v : Arrow ↥(lineThrough O Q)) : LineArrowEquiv u v ↔ ArrowEquiv u v := by
  rw [lineArrowEquiv_def, arrowEquiv_def]

/-- Every subset `↥(lineThrough O Q)` in a `ScalarArrowSpace` is nonempty, witnessed by `O`. -/
instance instNonemptyLineThrough {P : Type*} [ScalarArrowSpace P] (O Q : P) :
    Nonempty ↥(lineThrough O Q) :=
  ⟨⟨O, left_mem_lineThrough O Q⟩⟩

/-- Every line `↥(lineThrough O Q)` in a mere `ScalarArrowSpace` is automatically a full
`ArrowSpace`, deriving inner-product congruence and unique parallel translation without assuming an
ambient `ArrowSpace P`. -/
instance instArrowSpaceLine {P : Type*} [ScalarArrowSpace P] (O Q : P) :
    ArrowSpace ↥(lineThrough O Q) where
  arrowInner_eq_of_arrowEquiv h₁ h₂ :=
    arrowInner_eq_of_lineArrowEquiv
      ((lineArrowEquiv_iff_arrowEquiv _ _).mpr h₁)
      ((lineArrowEquiv_iff_arrowEquiv _ _).mpr h₂)
  existsUnique_arrowEquiv_from_tail {A B} _ P_pt := by
    simpa only [← lineArrowEquiv_iff_arrowEquiv] using
      existsUnique_lineArrowEquiv_from_tail A B P_pt
  existsUnique_arrowEquiv_to_head {A B} _ P_pt := by
    simpa only [← lineArrowEquiv_iff_arrowEquiv] using
      existsUnique_lineArrowEquiv_to_head A B P_pt

/-- On `lineThrough O Q` (`O ≠ Q`), the arrow from `O` to `lineEquivReal hOQ t` equals `t` times
the generating arrow from `O` to `Q`. -/
theorem line_mkArrow_lineEquivReal {P : Type*} [ScalarArrowSpace P] {O Q : P} (hOQ : O ≠ Q)
    (t : ℝ) :
    mkArrow (⟨O, left_mem_lineThrough O Q⟩ : ↥(lineThrough O Q)) (lineEquivReal hOQ t) =
      t • mkArrow ⟨O, left_mem_lineThrough O Q⟩ ⟨Q, right_mem_lineThrough O Q⟩ := by
  ext <;> rfl

/-- For `O ≠ Q` in any `ScalarArrowSpace`, `ArrowVector ↥(lineThrough O Q)` is linearly isomorphic
to `ℝ` via coordinate displacement along `lineEquivReal hOQ`. -/
noncomputable def lineArrowVectorLinearEquivReal {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (hOQ : O ≠ Q) : ArrowVector ↥(lineThrough O Q) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.symm
    { toFun := fun t =>
        ArrowVector.mk (mkArrow ⟨O, left_mem_lineThrough O Q⟩ (lineEquivReal hOQ t))
      invFun := fun x => ArrowVector.liftOn x
        (fun u => (lineEquivReal hOQ).symm u.head - (lineEquivReal hOQ).symm u.tail)
        (fun u v huv => (lineArrowEquiv_iff_sub_eq hOQ u v).mp
          ((lineArrowEquiv_iff_arrowEquiv u v).mpr huv))
      left_inv := fun t => by simp [lineEquivReal_symm_left]
      right_inv := fun x => by
        induction x with
        | mk u =>
          apply ArrowVector.sound
          rw [← lineArrowEquiv_iff_arrowEquiv, lineArrowEquiv_iff_sub_eq hOQ]
          simp [lineEquivReal_symm_left]
      map_add' := fun s t => by
        simp only [line_mkArrow_lineEquivReal hOQ, ← smul_mk, add_smul]
      map_smul' := fun c t => by
        simp only [smul_eq_mul, RingHom.id_apply, line_mkArrow_lineEquivReal hOQ, ← smul_mk,
          mul_smul] }
/-- Evaluating `lineArrowVectorLinearEquivReal hOQ` on `[u]` extracts its real coordinate
displacement along `lineEquivReal hOQ`. -/
@[simp] theorem lineArrowVectorLinearEquivReal_mk {P : Type*} [ScalarArrowSpace P] {O Q : P}
    (hOQ : O ≠ Q) (u : Arrow ↥(lineThrough O Q)) :
    lineArrowVectorLinearEquivReal hOQ (ArrowVector.mk u) =
      (lineEquivReal hOQ).symm u.head - (lineEquivReal hOQ).symm u.tail := rfl
/-- Evaluating `(lineArrowVectorLinearEquivReal hOQ).symm` at `t` returns the vector class from `O`
to `lineEquivReal hOQ t`. -/
@[simp] theorem lineArrowVectorLinearEquivReal_symm_apply {P : Type*} [ScalarArrowSpace P]
    {O Q : P} (hOQ : O ≠ Q) (t : ℝ) :
    (lineArrowVectorLinearEquivReal hOQ).symm t =
      ArrowVector.mk (mkArrow ⟨O, left_mem_lineThrough O Q⟩ (lineEquivReal hOQ t)) := rfl

/-- Bundled `ℝ`-linear equivalence between `ArrowVector E` and `E` for any real inner product
space `E`. -/
noncomputable def arrowVectorLinearEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ArrowVector E ≃ₗ[ℝ] E :=
  { innerModel_arrowVectorEquiv E with
    map_add' := innerModel_arrowVectorEquiv_add
    map_smul' := innerModel_arrowVectorEquiv_smul }
/-- Evaluating `arrowVectorLinearEquiv E` agrees with `innerModel_arrowVectorEquiv E`. -/
@[simp] theorem arrowVectorLinearEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ArrowVector E) :
    arrowVectorLinearEquiv E x = innerModel_arrowVectorEquiv E x := rfl
/-- Evaluating `(arrowVectorLinearEquiv E).symm` at `v : E` returns `[mkArrow 0 v]`. -/
@[simp] theorem arrowVectorLinearEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    (arrowVectorLinearEquiv E).symm v = ArrowVector.mk (mkArrow 0 v) := rfl

/-- Canonical `ℝ`-linear isometric equivalence `ArrowVector E ≃ₗᵢ[ℝ] E` sending `[u]` to its
displacement vector `u.head - u.tail`. -/
noncomputable def arrowVectorLinearIsometryEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ArrowVector E ≃ₗᵢ[ℝ] E :=
  { arrowVectorLinearEquiv E with
    norm_map' x := by
      induction x with
      | mk u =>
        rcases u with ⟨A, B⟩
        change ‖B - A‖ = ‖ArrowVector.mk (mkArrow A B)‖
        rw [norm_arrowVector_mk, innerModel_arrowNorm] }
/-- Evaluating `arrowVectorLinearIsometryEquiv E` agrees with `innerModel_arrowVectorEquiv E`. -/
@[simp] theorem arrowVectorLinearIsometryEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ArrowVector E) :
    arrowVectorLinearIsometryEquiv E x = innerModel_arrowVectorEquiv E x := rfl
/-- Evaluating `arrowVectorLinearIsometryEquiv E` on `[u]` returns `u.head - u.tail`. -/
theorem arrowVectorLinearIsometryEquiv_mk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Arrow E) :
    arrowVectorLinearIsometryEquiv E (ArrowVector.mk u) = u.head - u.tail := rfl
/-- Evaluating `(arrowVectorLinearIsometryEquiv E).symm` at `v : E` returns `[mkArrow 0 v]`. -/
@[simp] theorem arrowVectorLinearIsometryEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    (arrowVectorLinearIsometryEquiv E).symm v = ArrowVector.mk (mkArrow 0 v) := rfl
/-- `arrowVectorLinearIsometryEquiv E` preserves the real inner product. -/
theorem arrowVectorLinearIsometryEquiv_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : ArrowVector E) :
    inner ℝ (arrowVectorLinearIsometryEquiv E x) (arrowVectorLinearIsometryEquiv E y) =
      inner ℝ x y := by
  induction x, y using ArrowVector.ind₂ with | mk u v => rfl

/-- Type synonym for a point space `P`, used to equip `P` with its arrow-induced `MetricSpace`,
`AddTorsor`, and `NormedAddTorsor` structures over `ArrowVector P` without creating typeclass
diamonds on spaces `E` that already carry a metric or self-torsor structure. -/
def ArrowAffineSpace (P : Type*) : Type _ := P
/-- Canonical bijection from `P` to its affine-space synonym `ArrowAffineSpace P`. -/
def toArrowAffine {P : Type*} : P ≃ ArrowAffineSpace P := Equiv.refl P
/-- Underlying point extraction from `ArrowAffineSpace P` back to `P`. -/
def ofArrowAffine {P : Type*} (p : ArrowAffineSpace P) : P := p
/-- Applying `toArrowAffine.symm` extracts the underlying point via `ofArrowAffine`. -/
@[simp] theorem toArrowAffine_symm_apply {P : Type*} (p : ArrowAffineSpace P) :
    toArrowAffine.symm p = ofArrowAffine p := rfl
/-- Extracting the point of `toArrowAffine p` recovers `p`. -/
@[simp] theorem ofArrowAffine_toArrowAffine {P : Type*} (p : P) :
    ofArrowAffine (toArrowAffine p) = p := rfl
/-- Wrapping `ofArrowAffine p` in `toArrowAffine` recovers `p`. -/
@[simp] theorem toArrowAffine_ofArrowAffine {P : Type*} (p : ArrowAffineSpace P) :
    toArrowAffine (ofArrowAffine p) = p := rfl
/-- Nonemptiness transfers from `P` to `ArrowAffineSpace P`. -/
instance instNonemptyArrowAffineSpace {P : Type*} [h : Nonempty P] :
    Nonempty (ArrowAffineSpace P) :=
  h.map toArrowAffine

/-- Translating a point by the zero vector leaves the point fixed. -/
theorem translateVectorFromTail_zero {P : Type*} [ArrowSpace P] [Nonempty P] (A : P) :
    translateVectorFromTail (0 : ArrowVector P) A = A :=
  translateVectorFromTail_eq_iff.mpr (mk_self_eq_zero A)

/-- Translating a point sequentially by `v₂` and then `v₁` agrees with translating by `v₁ + v₂`. -/
theorem translateVectorFromTail_add {P : Type*} [ArrowSpace P] (v₁ v₂ : ArrowVector P) (A : P) :
    translateVectorFromTail (v₁ + v₂) A =
      translateVectorFromTail v₁ (translateVectorFromTail v₂ A) := by
  let B : P := translateVectorFromTail v₂ A
  let C : P := translateVectorFromTail v₁ B
  refine translateVectorFromTail_eq_iff.mpr ?_
  calc
    ArrowVector.mk (mkArrow A C)
      = ArrowVector.mk (mkArrow A B) + ArrowVector.mk (mkArrow B C) :=
        (mk_add_mk_composable A B C).symm
    _ = v₂ + v₁ := by rw [mk_translateVectorFromTail, mk_translateVectorFromTail]
    _ = v₁ + v₂ := add_comm_arrowVector v₂ v₁

/-- Canonical `MetricSpace` structure on `ArrowAffineSpace P` with distance given by `arrowNorm`. -/
noncomputable instance instMetricSpaceArrowAffineSpace {P : Type*} [ArrowSpace P] :
    MetricSpace (ArrowAffineSpace P) where
  dist p q := arrowNorm (mkArrow (ofArrowAffine p) (ofArrowAffine q))
  dist_self p := arrowNorm_self (ofArrowAffine p)
  dist_comm p q := arrowNorm_swap (ofArrowAffine p) (ofArrowAffine q)
  dist_triangle p q r := by
    let _ : Nonempty P := ⟨ofArrowAffine p⟩
    have hpq : arrowNorm (mkArrow (ofArrowAffine p) (ofArrowAffine q)) =
        ‖ArrowVector.mk (mkArrow (ofArrowAffine p) (ofArrowAffine q))‖ :=
      (norm_arrowVector_mk _).symm
    have hqr : arrowNorm (mkArrow (ofArrowAffine q) (ofArrowAffine r)) =
        ‖ArrowVector.mk (mkArrow (ofArrowAffine q) (ofArrowAffine r))‖ :=
      (norm_arrowVector_mk _).symm
    have hpr : arrowNorm (mkArrow (ofArrowAffine p) (ofArrowAffine r)) =
        ‖ArrowVector.mk (mkArrow (ofArrowAffine p) (ofArrowAffine q)) +
          ArrowVector.mk (mkArrow (ofArrowAffine q) (ofArrowAffine r))‖ := by
      rw [mk_add_mk_composable, norm_arrowVector_mk]
    rw [hpr, hpq, hqr]
    exact norm_add_le _ _
  edist p q := ENNReal.ofReal (arrowNorm (mkArrow (ofArrowAffine p) (ofArrowAffine q)))
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {p q} h :=
    congrArg toArrowAffine
      ((arrowNorm_mkArrow_eq_zero_iff (ofArrowAffine p) (ofArrowAffine q)).mp h)

/-- Canonical `AddAction` of `ArrowVector P` on `ArrowAffineSpace P` by parallel translation from
the tail. -/
noncomputable instance instAddActionArrowAffineSpace {P : Type*} [ArrowSpace P] [Nonempty P] :
    AddAction (ArrowVector P) (ArrowAffineSpace P) where
  vadd v p := toArrowAffine (translateVectorFromTail v (ofArrowAffine p))
  zero_vadd p := by
    change toArrowAffine (translateVectorFromTail 0 (ofArrowAffine p)) = p
    rw [translateVectorFromTail_zero, toArrowAffine_ofArrowAffine]
  add_vadd v₁ v₂ p := by
    change toArrowAffine (translateVectorFromTail (v₁ + v₂) (ofArrowAffine p)) =
      toArrowAffine (translateVectorFromTail v₁
        (ofArrowAffine (toArrowAffine (translateVectorFromTail v₂ (ofArrowAffine p)))))
    rw [ofArrowAffine_toArrowAffine, translateVectorFromTail_add]

/-- Canonical `VSub` on `ArrowAffineSpace P` sending `(q, p)` to `[mkArrow p q]`. -/
instance instVSubArrowAffineSpace {P : Type*} [ArrowSpace P] :
    VSub (ArrowVector P) (ArrowAffineSpace P) where
  vsub q p := ArrowVector.mk (mkArrow (ofArrowAffine p) (ofArrowAffine q))

/-- Canonical `AddTorsor` structure of `ArrowVector P` acting on `ArrowAffineSpace P`. -/
noncomputable instance instAddTorsorArrowAffineSpace {P : Type*} [ArrowSpace P] [Nonempty P] :
    AddTorsor (ArrowVector P) (ArrowAffineSpace P) where
  vsub_vadd' p₁ p₂ := by
    change toArrowAffine (translateVectorFromTail
      (ArrowVector.mk (mkArrow (ofArrowAffine p₂) (ofArrowAffine p₁))) (ofArrowAffine p₂)) = p₁
    rw [translateVectorFromTail_mk, translateFromTail_mkArrow_tail, toArrowAffine_ofArrowAffine]
  vadd_vsub' g p := by
    change ArrowVector.mk (mkArrow (ofArrowAffine p)
      (ofArrowAffine (toArrowAffine (translateVectorFromTail g (ofArrowAffine p))))) = g
    rw [ofArrowAffine_toArrowAffine, mk_translateVectorFromTail]

/-- Canonical `NormedAddTorsor` structure on `ArrowAffineSpace P` over `ArrowVector P`. -/
noncomputable instance instNormedAddTorsorArrowAffineSpace {P : Type*} [ArrowSpace P]
    [Nonempty P] : NormedAddTorsor (ArrowVector P) (ArrowAffineSpace P) where
  dist_eq_norm' p q := by
    change arrowNorm (mkArrow (ofArrowAffine p) (ofArrowAffine q)) =
      ‖ArrowVector.mk (mkArrow (ofArrowAffine q) (ofArrowAffine p))‖
    rw [norm_arrowVector_mk, arrowNorm_swap]

/-- Evaluating `+ᵥ` on `toArrowAffine A` translates `A` along `v` via `translateVectorFromTail`. -/
@[simp] theorem vadd_toArrowAffine {P : Type*} [ArrowSpace P] [Nonempty P]
    (v : ArrowVector P) (A : P) :
    v +ᵥ toArrowAffine A = toArrowAffine (translateVectorFromTail v A) := rfl
/-- Evaluating `-ᵥ` on `toArrowAffine B` and `toArrowAffine A` yields `[mkArrow A B]`. -/
@[simp] theorem vsub_toArrowAffine {P : Type*} [ArrowSpace P] (B A : P) :
    toArrowAffine B -ᵥ toArrowAffine A = ArrowVector.mk (mkArrow A B) := rfl
/-- Evaluating `dist` on `toArrowAffine A` and `toArrowAffine B` yields
`arrowNorm (mkArrow A B)`. -/
@[simp] theorem dist_toArrowAffine {P : Type*} [ArrowSpace P] (A B : P) :
    dist (toArrowAffine A) (toArrowAffine B) = arrowNorm (mkArrow A B) := rfl

/-- On any real inner product space `E`, the arrow-induced metric on `ArrowAffineSpace E` agrees
with the norm metric on `E`. -/
theorem dist_toArrowAffine_innerModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E) : dist (toArrowAffine A) (toArrowAffine B) = dist A B := by
  rw [dist_toArrowAffine, innerModel_arrowNorm, dist_eq_norm, norm_sub_rev]

/-- On any real inner product space `E`, translating `toArrowAffine A` by `[u]` adds the
displacement `u.head - u.tail`. -/
theorem vadd_toArrowAffine_innerModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Arrow E) (A : E) :
    ArrowVector.mk u +ᵥ toArrowAffine A = toArrowAffine (A + (u.head - u.tail)) := by
  rw [vadd_toArrowAffine, translateVectorFromTail_mk]
  congr 1
  exact translateFromTail_eq ((innerModel_arrowEquiv_iff _ _).mpr (by simp))

end Papers.arxiv_2201_09991
end
