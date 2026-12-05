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
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Arrow Equivalence Relation and Vector Operations

This module formalizes Section 6 of Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance,
*Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`),
introducing the equivalence relation on arrows, the full arrow-space axioms (pre-inner product
congruence under equivalence and unique parallel translation), the quotient type of arrow vectors,
well-definedness and base-point independence of vector addition, vector negation, real scalar
multiplication on vectors, and the canonical realization on any real inner product space.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09991».ArrowEquiv`: equivalence relation on `Arrow P` identifying all
  degenerate arrows and identifying non-degenerate arrows of equal measure and unit normalized
  pre-inner product.
* `Papers.«arxiv-2201.09991».ArrowSpace` and
  `Papers.«arxiv-2201.09991».ArrowSpace.ofExistsFromTail`: arrow space class extending
  `ScalarArrowSpace` with invariance of `arrowInner` across `ArrowEquiv` and existence and
  uniqueness of parallel arrows from a given tail or to a given head.
* `Papers.«arxiv-2201.09991».equivalence_arrowEquiv`, `Papers.«arxiv-2201.09991».arrowSetoid`, and
  `Papers.«arxiv-2201.09991».ArrowVector`: equivalence-relation proof, setoid, and quotient type of
  vectors over an arrow space.
* `Papers.«arxiv-2201.09991».translateFromTail`, `Papers.«arxiv-2201.09991».translateToHead`,
  `Papers.«arxiv-2201.09991».translateVectorFromTail`, and
  `Papers.«arxiv-2201.09991».translateVectorToHead`: unique parallel-translation operations for all
  arrows and vectors.
* `Papers.«arxiv-2201.09991».arrowNorm_add_eq_of_arrowEquiv`,
  `Papers.«arxiv-2201.09991».arrowInner_add_eq_mul_norm_of_arrowEquiv`,
  `Papers.«arxiv-2201.09991».arrowInner_div_norm_eq_one_of_arrowEquiv`, and
  `Papers.«arxiv-2201.09991».arrowEquiv_add_of_arrowEquiv`: preservation of arrow measure,
  pre-inner product, and equivalence under head-to-tail arrow addition.
* `Papers.«arxiv-2201.09991».vectorAddAt`, `Papers.«arxiv-2201.09991».vectorAddAt_eq_vectorAddAt`,
  `Papers.«arxiv-2201.09991».instAddArrowVector`, `Papers.«arxiv-2201.09991».instNegArrowVector`,
  `Papers.«arxiv-2201.09991».instZeroArrowVector`, and
  `Papers.«arxiv-2201.09991».instSMulRealArrowVector`: algebraic operations on `ArrowVector P` and
  independence of vector addition from the chosen base point.
* `Papers.«arxiv-2201.09991».instArrowSpaceOfInner`,
  `Papers.«arxiv-2201.09991».innerModel_arrowVectorEquiv`, and
  `Papers.«arxiv-2201.09991».exists_degenerate_sum_counterexample_thm47`: canonical `ArrowSpace`
  instance and displacement equivalence on any real inner product space, together with an explicit
  counterexample in `ℝ²` to the unguarded ratio identity when head-to-tail summands are opposite.

## Source correspondence

* Section 6, Definition 41 (`def:RelatioOfArrowOnline`): `ArrowEquiv`, `arrowEquiv_def`,
  `arrowEquiv_iff_div_eq_one`, `arrowEquiv_iff_inner_eq`, `arrowEquiv_iff_sameDirection`,
  `arrowEquiv_iff_norm_eq_and_inner_eq`.
* Section 6, Axiom 4 (`eq:A5`) & Axiom 5 (`eq:AXIOM 6`): `ArrowSpace`,
  `arrowInner_eq_of_arrowEquiv`, `existsUnique_arrowEquiv_from_tail`,
  `existsUnique_arrowEquiv_to_head`, `ArrowSpace.ofExistsFromTail`.
* Section 6, Theorem 42 (`cor:WAS Axiom (4)`) & Theorem 43 (`thm:Equvs.Relan.of.ArrowONline`):
  `ArrowEquiv.trans`, `equivalence_arrowEquiv`, `arrowSetoid`.
* Section 6, Definition 44 (`def: (A Vector)`): `ArrowVector`, `ArrowVector.mk`,
  `instZeroArrowVector`, `mk_self_eq_zero`, `mk_eq_zero_iff`.
* Section 6, Definition 45 (`def:VectorAddition`): `vectorAddAt`, `instAddArrowVector`,
  `vectorAddAt_eq_add`, `mk_add_mk_composable`.
* Section 6, Lemma 46 (`lem:A22`): `arrowNorm_add_eq_of_arrowEquiv`.
* Section 6, Theorem 47 (`thm:WAS AXIOM (7)`) & Remark 48 (`rem:R1`):
  `arrowInner_add_eq_self_of_arrowEquiv`, `arrowInner_add_eq_mul_norm_of_arrowEquiv`,
  `arrowInner_div_norm_eq_one_of_arrowEquiv`, `exists_degenerate_sum_counterexample_thm47`.
* Section 6, Corollary 49 (`cor:COR I,2`): `arrowEquiv_add_of_arrowEquiv`,
  `ArrowEquiv.add_composable`.
* Section 6, Theorem 50 (`thm:ForAddition.Independnc.`): `vectorAddAt_eq_vectorAddAt`.
* Section 6, Definition 51 (`def:Vector-Scalar Multiplication`) & Lemma 52
  (`lem:AB R CD -> tAB R tCD`): `ArrowEquiv.smul`, `instSMulRealArrowVector`, `smul_mk`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09991

/-! ### Arrow equivalence relation and basic properties (Definition 41) -/

/-- Two arrows `u` and `v` are equivalent if either both are degenerate (`tail = head`) or they
have equal measures and the pre-inner product of their unit normalizations equals `1`. -/
def ArrowEquiv {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) : Prop :=
  (u.tail = u.head ∧ v.tail = v.head) ∨
    (arrowNorm u = arrowNorm v ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = 1)

/-- Explicit unfolding of `ArrowEquiv`. -/
theorem arrowEquiv_def {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    ArrowEquiv u v ↔
      (u.tail = u.head ∧ v.tail = v.head) ∨
        (arrowNorm u = arrowNorm v ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = 1) :=
  Iff.rfl

/-- Characterization of `ArrowEquiv` on explicit arrows `mkArrow A B` and `mkArrow C D` in terms of
endpoint equality or equal measures and unit normalized pre-inner-product ratio. -/
theorem arrowEquiv_iff_div_eq_one {P : Type*} [ScalarArrowSpace P] (A B C D : P) :
    ArrowEquiv (mkArrow A B) (mkArrow C D) ↔
      (A = B ∧ C = D) ∨
        (arrowNorm (mkArrow A B) = arrowNorm (mkArrow C D) ∧
          arrowInner (mkArrow A B) (mkArrow C D) /
            (arrowNorm (mkArrow A B) * arrowNorm (mkArrow C D)) = 1) := by
  rw [arrowEquiv_def, mkArrow_tail, mkArrow_head, mkArrow_tail, mkArrow_head,
    arrowInner_normalizeArrow]

/-- Characterization of `ArrowEquiv` via explicit non-degeneracy and product of measures. -/
theorem arrowEquiv_iff_inner_eq {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    ArrowEquiv u v ↔
      (u.tail = u.head ∧ v.tail = v.head) ∨
        (u.tail ≠ u.head ∧ v.tail ≠ v.head ∧
          arrowNorm u = arrowNorm v ∧ arrowInner u v = arrowNorm u * arrowNorm v) := by
  rw [arrowEquiv_def, arrowInner_normalizeArrow]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hnorm, hdiv⟩)
    · exact Or.inl ⟨hu, hv⟩
    · have hprod : arrowNorm u * arrowNorm v ≠ 0 := fun hz => by
        rw [hz, div_zero] at hdiv; exact zero_ne_one hdiv
      have hu := (arrowNorm_ne_zero_iff_ne u).mp (left_ne_zero_of_mul hprod)
      have hv := (arrowNorm_ne_zero_iff_ne v).mp (right_ne_zero_of_mul hprod)
      exact Or.inr ⟨hu, hv, hnorm, (div_eq_one_iff_eq hprod).mp hdiv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv, hnorm, hinner⟩)
    · exact Or.inl ⟨hu, hv⟩
    · have hprod :=
        mul_ne_zero ((arrowNorm_ne_zero_iff_ne u).mpr hu) ((arrowNorm_ne_zero_iff_ne v).mpr hv)
      exact Or.inr ⟨hnorm, (div_eq_one_iff_eq hprod).mpr hinner⟩

/-- Characterization of `ArrowEquiv` in terms of `SameDirection` on non-degenerate arrows. -/
theorem arrowEquiv_iff_sameDirection {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    ArrowEquiv u v ↔
      (u.tail = u.head ∧ v.tail = v.head) ∨ (arrowNorm u = arrowNorm v ∧ SameDirection u v) := by
  rw [arrowEquiv_iff_inner_eq, sameDirection_iff_inner_eq]
  exact ⟨fun | Or.inl h => Or.inl h | Or.inr ⟨hu, hv, hn, hi⟩ => Or.inr ⟨hn, hu, hv, hi⟩,
    fun | Or.inl h => Or.inl h | Or.inr ⟨hn, hu, hv, hi⟩ => Or.inr ⟨hu, hv, hn, hi⟩⟩

/-- Unified algebraic characterization of `ArrowEquiv`: two arrows are equivalent if and only if
they have equal measures and their pre-inner product equals the product of their measures. -/
theorem arrowEquiv_iff_norm_eq_and_inner_eq {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    ArrowEquiv u v ↔ arrowNorm u = arrowNorm v ∧ arrowInner u v = arrowNorm u * arrowNorm v := by
  rw [arrowEquiv_iff_inner_eq]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨_, _, hnorm, hinner⟩)
    · have hu_eq : u = mkArrow u.tail u.tail := by ext <;> simp [hu]
      rw [(arrowNorm_eq_zero_iff u).mpr hu, (arrowNorm_eq_zero_iff v).mpr hv, hu_eq,
        arrowInner_self_left, mul_zero]
      exact ⟨rfl, rfl⟩
    · exact ⟨hnorm, hinner⟩
  · rintro ⟨hnorm, hinner⟩
    by_cases hu : u.tail = u.head
    · have hv : v.tail = v.head := by
        rwa [← arrowNorm_eq_zero_iff, ← hnorm, arrowNorm_eq_zero_iff]
      exact Or.inl ⟨hu, hv⟩
    · have hv : v.tail ≠ v.head := by
        rwa [← arrowNorm_ne_zero_iff_ne, ← hnorm, arrowNorm_ne_zero_iff_ne]
      exact Or.inr ⟨hu, hv, hnorm, hinner⟩

/-- Every arrow is equivalent to itself. -/
@[refl] theorem ArrowEquiv.refl {P : Type*} [ScalarArrowSpace P] (u : Arrow P) : ArrowEquiv u u :=
  (arrowEquiv_iff_norm_eq_and_inner_eq u u).mpr ⟨rfl, (arrowNorm_mul_self u).symm⟩

/-- Arrow equivalence is symmetric. -/
@[symm] theorem ArrowEquiv.symm {P : Type*} [ScalarArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) : ArrowEquiv v u := by
  rw [arrowEquiv_iff_norm_eq_and_inner_eq] at h ⊢
  exact ⟨h.1.symm, by rw [arrowInner_symm, h.2, mul_comm]⟩

/-- Symmetry of `ArrowEquiv` as a logical equivalence. -/
theorem arrowEquiv_comm {P : Type*} [ScalarArrowSpace P] {u v : Arrow P} :
    ArrowEquiv u v ↔ ArrowEquiv v u := ⟨ArrowEquiv.symm, ArrowEquiv.symm⟩
/-- Any two degenerate arrows are equivalent. -/
theorem arrowEquiv_self_self {P : Type*} [ScalarArrowSpace P] (A C : P) :
    ArrowEquiv (mkArrow A A) (mkArrow C C) := Or.inl ⟨rfl, rfl⟩

/-- If `mkArrow A B` is equivalent to `mkArrow C D` and `A = B`, then `C = D`. -/
theorem ArrowEquiv.eq_of_eq {P : Type*} [ScalarArrowSpace P] {A B C D : P}
    (h : ArrowEquiv (mkArrow A B) (mkArrow C D)) (hAB : A = B) : C = D := by
  rcases (arrowEquiv_iff_inner_eq _ _).mp h with ⟨_, hCD⟩ | ⟨hAB', -⟩
  · exact hCD
  · exact absurd hAB hAB'

/-- If `mkArrow A B` is equivalent to `mkArrow C D` and `A ≠ B`, then `C ≠ D`. -/
theorem ArrowEquiv.ne_of_ne {P : Type*} [ScalarArrowSpace P] {A B C D : P}
    (h : ArrowEquiv (mkArrow A B) (mkArrow C D)) (hAB : A ≠ B) : C ≠ D :=
  fun hCD => hAB (h.symm.eq_of_eq hCD)
/-- Equivalent arrows are simultaneously degenerate or non-degenerate. -/
theorem ArrowEquiv.tail_eq_head_iff {P : Type*} [ScalarArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) : u.tail = u.head ↔ v.tail = v.head := ⟨h.eq_of_eq, h.symm.eq_of_eq⟩
/-- Characterization of equivalence with a degenerate arrow on the left. -/
@[simp] theorem arrowEquiv_self_left_iff {P : Type*} [ScalarArrowSpace P] (A C D : P) :
    ArrowEquiv (mkArrow A A) (mkArrow C D) ↔ C = D :=
  ⟨fun h => h.eq_of_eq rfl, fun h => h ▸ arrowEquiv_self_self A C⟩
/-- Characterization of equivalence with a degenerate arrow on the right. -/
@[simp] theorem arrowEquiv_self_right_iff {P : Type*} [ScalarArrowSpace P] (A B C : P) :
    ArrowEquiv (mkArrow A B) (mkArrow C C) ↔ A = B := by
  rw [arrowEquiv_comm, arrowEquiv_self_left_iff]

/-- Equivalent arrows have equal measures. -/
theorem ArrowEquiv.norm_eq {P : Type*} [ScalarArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) : arrowNorm u = arrowNorm v :=
  ((arrowEquiv_iff_norm_eq_and_inner_eq u v).mp h).1
/-- Equivalent arrows have equal self pre-inner products. -/
theorem ArrowEquiv.inner_self_congr {P : Type*} [ScalarArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) : arrowInner u u = arrowInner v v := by
  rw [← arrowNorm_sq, ← arrowNorm_sq, h.norm_eq]
/-- If `u` and `v` are equivalent, then `arrowInner u v` equals `arrowInner u u`. -/
theorem ArrowEquiv.inner_self_eq {P : Type*} [ScalarArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) : arrowInner u v = arrowInner u u := by
  obtain ⟨hnorm, hinner⟩ := (arrowEquiv_iff_norm_eq_and_inner_eq u v).mp h
  rw [hinner, ← hnorm, arrowNorm_mul_self]

/-- Arrow negation preserves `ArrowEquiv`. -/
theorem ArrowEquiv.neg {P : Type*} [ScalarArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) : ArrowEquiv (-u) (-v) := by
  rw [arrowEquiv_iff_norm_eq_and_inner_eq] at h ⊢
  rwa [arrowNorm_neg, arrowNorm_neg, arrowInner_neg_neg]
/-- Equivalence of negated arrows is logically equivalent to equivalence of the original arrows. -/
@[simp] theorem arrowEquiv_neg_iff {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    ArrowEquiv (-u) (-v) ↔ ArrowEquiv u v :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, ArrowEquiv.neg⟩

/-- Two equivalent arrows sharing the same tail have equal heads. -/
theorem eq_of_arrowEquiv_same_tail {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (h : ArrowEquiv (mkArrow A B) (mkArrow A D)) : B = D := by
  obtain ⟨hnorm, hinner⟩ := (arrowEquiv_iff_norm_eq_and_inner_eq _ _).mp h
  exact eq_of_norm_eq_and_inner_eq hnorm hinner
/-- Two equivalent arrows sharing the same head have equal tails. -/
theorem eq_of_arrowEquiv_same_head {P : Type*} [ScalarArrowSpace P] {A B D : P}
    (h : ArrowEquiv (mkArrow B A) (mkArrow D A)) : B = D :=
  eq_of_arrowEquiv_same_tail h.neg

/-- Every negated arrow `-u` is equivalent to the scalar multiple `(-1 : ℝ) • u`. -/
theorem arrowEquiv_neg_neg_one_smul {P : Type*} [ScalarArrowSpace P] (u : Arrow P) :
    ArrowEquiv (-u) ((-1 : ℝ) • u) := by
  rw [arrowEquiv_iff_norm_eq_and_inner_eq, arrowNorm_neg, arrowNorm_smul, abs_neg, abs_one,
    one_mul, arrowInner_neg_left, arrowInner_smul_right, neg_one_mul, neg_neg, arrowNorm_mul_self]
  exact ⟨rfl, rfl⟩

/-! ### Full arrow space axioms, transitivity, and vector quotient
(Axioms 4–5, Theorems 42–43, Definition 44) -/

/-- A full arrow space over a point type `P`, extending `ScalarArrowSpace P` with congruence of
`arrowInner` across `ArrowEquiv` and existence and uniqueness of parallel arrows from any tail or
to any head. -/
class ArrowSpace (P : Type*) extends ScalarArrowSpace P where
  /-- Equivalent pairs of arrows have equal pre-inner products. -/
  arrowInner_eq_of_arrowEquiv {u₁ v₁ u₂ v₂ : Arrow P} :
    ArrowEquiv u₁ v₁ → ArrowEquiv u₂ v₂ → arrowInner u₁ u₂ = arrowInner v₁ v₂
  /-- Given `A ≠ B` and any point `P_pt`, there exists a unique point `K` with
  `ArrowEquiv (mkArrow A B) (mkArrow P_pt K)`. -/
  existsUnique_arrowEquiv_from_tail {A B : P} (hAB : A ≠ B) (P_pt : P) :
    ∃! K : P, ArrowEquiv (mkArrow A B) (mkArrow P_pt K)
  /-- Given `A ≠ B` and any point `P_pt`, there exists a unique point `K'` with
  `ArrowEquiv (mkArrow A B) (mkArrow K' P_pt)`. -/
  existsUnique_arrowEquiv_to_head {A B : P} (hAB : A ≠ B) (P_pt : P) :
    ∃! K' : P, ArrowEquiv (mkArrow A B) (mkArrow K' P_pt)

export ArrowSpace (arrowInner_eq_of_arrowEquiv existsUnique_arrowEquiv_from_tail
  existsUnique_arrowEquiv_to_head)

/-- Constructs an `ArrowSpace P` from `arrowInner` congruence under `ArrowEquiv` and mere existence
of parallel arrows from a given tail, deriving endpoint uniqueness and head-based parallel
translation automatically. -/
@[instance_reducible]
def ArrowSpace.ofExistsFromTail {P : Type*} [ScalarArrowSpace P]
    (hInner : ∀ {u₁ v₁ u₂ v₂ : Arrow P},
      ArrowEquiv u₁ v₁ → ArrowEquiv u₂ v₂ → arrowInner u₁ u₂ = arrowInner v₁ v₂)
    (hFromTail : ∀ {A B : P}, A ≠ B → ∀ P_pt : P,
      ∃ K : P, ArrowEquiv (mkArrow A B) (mkArrow P_pt K)) : ArrowSpace P where
  arrowInner_eq_of_arrowEquiv := hInner
  existsUnique_arrowEquiv_from_tail {A B} hAB P_pt := by
    obtain ⟨K, hK⟩ := hFromTail hAB P_pt
    refine ⟨K, hK, fun K₂ hK₂ => ?_⟩
    have hnorm := hK₂.norm_eq.symm.trans hK.norm_eq
    have hinner : arrowInner (mkArrow P_pt K₂) (mkArrow P_pt K) =
        arrowNorm (mkArrow P_pt K₂) * arrowNorm (mkArrow P_pt K) := by
      rw [← hInner hK₂ hK, ← arrowNorm_mul_self (mkArrow A B), hK₂.norm_eq, ← hnorm]
    exact eq_of_norm_eq_and_inner_eq hnorm hinner
  existsUnique_arrowEquiv_to_head {A B} hAB P_pt := by
    obtain ⟨K', hK'⟩ := hFromTail hAB.symm P_pt
    have hK'_neg : ArrowEquiv (mkArrow A B) (mkArrow K' P_pt) := hK'.neg
    refine ⟨K', hK'_neg, fun K₂ hK₂ => ?_⟩
    have hnorm := hK₂.norm_eq.symm.trans hK'_neg.norm_eq
    have hinner : arrowInner (mkArrow K₂ P_pt) (mkArrow K' P_pt) =
        arrowNorm (mkArrow K₂ P_pt) * arrowNorm (mkArrow K' P_pt) := by
      rw [← hInner hK₂ hK'_neg, ← arrowNorm_mul_self (mkArrow A B), hK₂.norm_eq, ← hnorm]
    exact eq_of_arrowEquiv_same_head
      ((arrowEquiv_iff_norm_eq_and_inner_eq _ _).mpr ⟨hnorm, hinner⟩)

/-- Transitivity of `ArrowEquiv` in any `ArrowSpace`. -/
theorem ArrowEquiv.trans {P : Type*} [ArrowSpace P] {u v w : Arrow P}
    (huv : ArrowEquiv u v) (hvw : ArrowEquiv v w) : ArrowEquiv u w := by
  have hnorm : arrowNorm u = arrowNorm w := huv.norm_eq.trans hvw.norm_eq
  rw [arrowEquiv_iff_norm_eq_and_inner_eq]
  refine ⟨hnorm, ?_⟩
  rw [arrowInner_eq_of_arrowEquiv huv hvw.symm, ← arrowNorm_mul_self v, ← huv.norm_eq, ← hnorm]

/-- `ArrowEquiv` is an equivalence relation on `Arrow P`. -/
theorem equivalence_arrowEquiv (P : Type*) [ArrowSpace P] : Equivalence (ArrowEquiv (P := P)) :=
  ⟨ArrowEquiv.refl, ArrowEquiv.symm, ArrowEquiv.trans⟩
/-- Canonical setoid on `Arrow P` induced by `ArrowEquiv`. -/
instance arrowSetoid (P : Type*) [ArrowSpace P] : Setoid (Arrow P) :=
  ⟨ArrowEquiv, equivalence_arrowEquiv P⟩
/-- Setoid equivalence on `Arrow P` coincides with `ArrowEquiv`. -/
@[simp] theorem arrowSetoid_equiv_iff {P : Type*} [ArrowSpace P] (u v : Arrow P) :
    (u ≈ v) ↔ ArrowEquiv u v := Iff.rfl

/-- The type of vectors over an arrow space `P`, defined as the quotient of `Arrow P` by
`ArrowEquiv`. -/
def ArrowVector (P : Type*) [ArrowSpace P] := Quotient (arrowSetoid P)
/-- Projects a directed arrow `u` to its equivalence class `[u]` in `ArrowVector P`. -/
def ArrowVector.mk {P : Type*} [ArrowSpace P] (u : Arrow P) : ArrowVector P :=
  Quotient.mk (arrowSetoid P) u
/-- Two arrows represent the same vector if and only if they satisfy `ArrowEquiv`. -/
@[simp] theorem ArrowVector.mk_eq_mk_iff {P : Type*} [ArrowSpace P] {u v : Arrow P} :
    ArrowVector.mk u = ArrowVector.mk v ↔ ArrowEquiv u v := Quotient.eq
/-- Equivalent arrows project to equal vectors. -/
theorem ArrowVector.sound {P : Type*} [ArrowSpace P] {u v : Arrow P} (h : ArrowEquiv u v) :
    ArrowVector.mk u = ArrowVector.mk v := Quotient.sound h
/-- Equal vectors arise from equivalent arrow representatives. -/
theorem ArrowVector.exact {P : Type*} [ArrowSpace P] {u v : Arrow P}
    (h : ArrowVector.mk u = ArrowVector.mk v) : ArrowEquiv u v := Quotient.exact h

/-- Quotient induction principle for `ArrowVector P`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem ArrowVector.ind {P : Type*} [ArrowSpace P] {motive : ArrowVector P → Prop}
    (mk : ∀ u : Arrow P, motive (ArrowVector.mk u)) (x : ArrowVector P) : motive x :=
  Quotient.ind mk x
/-- Two-variable quotient induction principle for `ArrowVector P`. -/
@[elab_as_elim]
theorem ArrowVector.ind₂ {P : Type*} [ArrowSpace P]
    {motive : ArrowVector P → ArrowVector P → Prop}
    (mk : ∀ u v : Arrow P, motive (ArrowVector.mk u) (ArrowVector.mk v))
    (x y : ArrowVector P) : motive x y := Quotient.ind₂ mk x y
/-- Three-variable quotient induction principle for `ArrowVector P`. -/
@[elab_as_elim]
theorem ArrowVector.ind₃ {P : Type*} [ArrowSpace P]
    {motive : ArrowVector P → ArrowVector P → ArrowVector P → Prop}
    (mk : ∀ u v w : Arrow P, motive (ArrowVector.mk u) (ArrowVector.mk v) (ArrowVector.mk w))
    (x y z : ArrowVector P) : motive x y z :=
  ArrowVector.ind (fun u => ArrowVector.ind₂ (mk u) y z) x

/-- Lifts a function on `Arrow P` invariant under `ArrowEquiv` to `ArrowVector P`. -/
def ArrowVector.liftOn {P : Type*} [ArrowSpace P] {α : Sort*} (x : ArrowVector P)
    (f : Arrow P → α) (hf : ∀ u v : Arrow P, ArrowEquiv u v → f u = f v) : α :=
  Quotient.liftOn x f hf
/-- Evaluating `ArrowVector.liftOn` on `ArrowVector.mk u` applies `f` to `u`. -/
@[simp] theorem ArrowVector.liftOn_mk {P : Type*} [ArrowSpace P] {α : Sort*} (u : Arrow P)
    (f : Arrow P → α) (hf : ∀ u v : Arrow P, ArrowEquiv u v → f u = f v) :
    ArrowVector.liftOn (ArrowVector.mk u) f hf = f u := rfl
/-- Lifts a binary function on `Arrow P` invariant under `ArrowEquiv` in both arguments to
`ArrowVector P`. -/
def ArrowVector.liftOn₂ {P : Type*} [ArrowSpace P] {α : Sort*} (x y : ArrowVector P)
    (f : Arrow P → Arrow P → α)
    (hf : ∀ u₁ u₂ v₁ v₂ : Arrow P, ArrowEquiv u₁ v₁ → ArrowEquiv u₂ v₂ → f u₁ u₂ = f v₁ v₂) : α :=
  Quotient.liftOn₂ x y f hf
/-- Evaluating `ArrowVector.liftOn₂` on `ArrowVector.mk u` and `ArrowVector.mk v` applies `f`. -/
@[simp] theorem ArrowVector.liftOn₂_mk {P : Type*} [ArrowSpace P] {α : Sort*} (u v : Arrow P)
    (f : Arrow P → Arrow P → α)
    (hf : ∀ u₁ u₂ v₁ v₂ : Arrow P, ArrowEquiv u₁ v₁ → ArrowEquiv u₂ v₂ → f u₁ u₂ = f v₁ v₂) :
    ArrowVector.liftOn₂ (ArrowVector.mk u) (ArrowVector.mk v) f hf = f u v := rfl

/-- The zero vector in `ArrowVector P` over any nonempty point space `P`, represented by any
degenerate arrow `mkArrow A A`. -/
noncomputable instance instZeroArrowVector {P : Type*} [ArrowSpace P] [Nonempty P] :
    Zero (ArrowVector P) where
  zero := ArrowVector.mk (mkArrow (Classical.choice ‹Nonempty P›) (Classical.choice ‹Nonempty P›))

/-- An arrow `mkArrow A B` represents the zero vector if and only if `A = B`. -/
@[simp] theorem mk_eq_zero_iff {P : Type*} [ArrowSpace P] [Nonempty P] (A B : P) :
    ArrowVector.mk (mkArrow A B) = 0 ↔ A = B := by
  change ArrowVector.mk (mkArrow A B) =
    ArrowVector.mk (mkArrow (Classical.choice ‹Nonempty P›) (Classical.choice ‹Nonempty P›)) ↔ A = B
  rw [ArrowVector.mk_eq_mk_iff, arrowEquiv_self_right_iff]
/-- Every degenerate arrow `mkArrow A A` represents the zero vector `0`. -/
theorem mk_self_eq_zero {P : Type*} [ArrowSpace P] [Nonempty P] (A : P) :
    ArrowVector.mk (mkArrow A A) = 0 := (mk_eq_zero_iff A A).mpr rfl
/-- An arbitrary arrow `u` represents `0` if and only if `u.tail = u.head`. -/
theorem mk_arrow_eq_zero_iff {P : Type*} [ArrowSpace P] [Nonempty P] (u : Arrow P) :
    ArrowVector.mk u = 0 ↔ u.tail = u.head := mk_eq_zero_iff u.tail u.head

/-! ### Parallel translation of arbitrary arrows and vectors -/

/-- Given any arrow `u` (degenerate or non-degenerate) and any base point `P_pt`, there exists a
unique point `K` such that `ArrowEquiv u (mkArrow P_pt K)`. -/
theorem existsUnique_arrowEquiv_from_tail_all {P : Type*} [ArrowSpace P] (u : Arrow P)
    (P_pt : P) : ∃! K : P, ArrowEquiv u (mkArrow P_pt K) := by
  by_cases hu : u.tail = u.head
  · exact ⟨P_pt, Or.inl ⟨hu, rfl⟩, fun K hK => (hK.eq_of_eq hu).symm⟩
  · exact existsUnique_arrowEquiv_from_tail hu P_pt

/-- Given any arrow `u` (degenerate or non-degenerate) and any base point `P_pt`, there exists a
unique point `K'` such that `ArrowEquiv u (mkArrow K' P_pt)`. -/
theorem existsUnique_arrowEquiv_to_head_all {P : Type*} [ArrowSpace P] (u : Arrow P)
    (P_pt : P) : ∃! K' : P, ArrowEquiv u (mkArrow K' P_pt) := by
  by_cases hu : u.tail = u.head
  · exact ⟨P_pt, Or.inl ⟨hu, rfl⟩, fun K' hK' => hK'.eq_of_eq hu⟩
  · exact existsUnique_arrowEquiv_to_head hu P_pt

/-- Unique head `K` of the arrow from tail `P_pt` equivalent to `u`. -/
noncomputable def translateFromTail {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) : P :=
  (existsUnique_arrowEquiv_from_tail_all u P_pt).choose
/-- `mkArrow P_pt (translateFromTail u P_pt)` is equivalent to `u`. -/
theorem translateFromTail_spec {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) :
    ArrowEquiv u (mkArrow P_pt (translateFromTail u P_pt)) :=
  (existsUnique_arrowEquiv_from_tail_all u P_pt).choose_spec.1
/-- Uniqueness characterization of `translateFromTail u P_pt`. -/
theorem translateFromTail_eq {P : Type*} [ArrowSpace P] {u : Arrow P} {P_pt K : P}
    (h : ArrowEquiv u (mkArrow P_pt K)) : translateFromTail u P_pt = K :=
  ((existsUnique_arrowEquiv_from_tail_all u P_pt).choose_spec.2 K h).symm
/-- `translateFromTail u P_pt = K` if and only if `ArrowEquiv u (mkArrow P_pt K)`. -/
theorem translateFromTail_eq_iff {P : Type*} [ArrowSpace P] {u : Arrow P} {P_pt K : P} :
    translateFromTail u P_pt = K ↔ ArrowEquiv u (mkArrow P_pt K) :=
  ⟨fun h => h ▸ translateFromTail_spec u P_pt, translateFromTail_eq⟩
/-- Translating a degenerate arrow `mkArrow A A` from tail `P_pt` returns `P_pt`. -/
@[simp] theorem translateFromTail_self {P : Type*} [ArrowSpace P] (A P_pt : P) :
    translateFromTail (mkArrow A A) P_pt = P_pt :=
  translateFromTail_eq (arrowEquiv_self_self A P_pt)
/-- Translating `mkArrow A B` from its own tail `A` returns `B`. -/
@[simp] theorem translateFromTail_mkArrow_tail {P : Type*} [ArrowSpace P] (A B : P) :
    translateFromTail (mkArrow A B) A = B := translateFromTail_eq (ArrowEquiv.refl _)
/-- Equivalent arrows produce the same translated head from any base point `P_pt`. -/
theorem translateFromTail_congr {P : Type*} [ArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) (P_pt : P) : translateFromTail u P_pt = translateFromTail v P_pt :=
  translateFromTail_eq (h.trans (translateFromTail_spec v P_pt))

/-- Unique tail `K'` of the arrow to head `P_pt` equivalent to `u`. -/
noncomputable def translateToHead {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) : P :=
  (existsUnique_arrowEquiv_to_head_all u P_pt).choose
/-- `mkArrow (translateToHead u P_pt) P_pt` is equivalent to `u`. -/
theorem translateToHead_spec {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) :
    ArrowEquiv u (mkArrow (translateToHead u P_pt) P_pt) :=
  (existsUnique_arrowEquiv_to_head_all u P_pt).choose_spec.1
/-- Uniqueness characterization of `translateToHead u P_pt`. -/
theorem translateToHead_eq {P : Type*} [ArrowSpace P] {u : Arrow P} {P_pt K' : P}
    (h : ArrowEquiv u (mkArrow K' P_pt)) : translateToHead u P_pt = K' :=
  ((existsUnique_arrowEquiv_to_head_all u P_pt).choose_spec.2 K' h).symm
/-- `translateToHead u P_pt = K'` if and only if `ArrowEquiv u (mkArrow K' P_pt)`. -/
theorem translateToHead_eq_iff {P : Type*} [ArrowSpace P] {u : Arrow P} {P_pt K' : P} :
    translateToHead u P_pt = K' ↔ ArrowEquiv u (mkArrow K' P_pt) :=
  ⟨fun h => h ▸ translateToHead_spec u P_pt, translateToHead_eq⟩
/-- Translating a degenerate arrow `mkArrow A A` to head `P_pt` returns `P_pt`. -/
@[simp] theorem translateToHead_self {P : Type*} [ArrowSpace P] (A P_pt : P) :
    translateToHead (mkArrow A A) P_pt = P_pt := translateToHead_eq (arrowEquiv_self_self A P_pt)
/-- Translating `mkArrow A B` to its own head `B` returns `A`. -/
@[simp] theorem translateToHead_mkArrow_head {P : Type*} [ArrowSpace P] (A B : P) :
    translateToHead (mkArrow A B) B = A := translateToHead_eq (ArrowEquiv.refl _)
/-- Equivalent arrows produce the same translated tail to any base point `P_pt`. -/
theorem translateToHead_congr {P : Type*} [ArrowSpace P] {u v : Arrow P}
    (h : ArrowEquiv u v) (P_pt : P) : translateToHead u P_pt = translateToHead v P_pt :=
  translateToHead_eq (h.trans (translateToHead_spec v P_pt))

/-- For every vector `v` and base point `P_pt`, there exists a unique head `K` with
`ArrowVector.mk (mkArrow P_pt K) = v`. -/
theorem existsUnique_mk_from_tail {P : Type*} [ArrowSpace P] (v : ArrowVector P) (P_pt : P) :
    ∃! K : P, ArrowVector.mk (mkArrow P_pt K) = v := by
  induction v with
  | mk u =>
    exact ⟨translateFromTail u P_pt, ArrowVector.sound (translateFromTail_spec u P_pt).symm,
      fun K hK => (translateFromTail_eq (ArrowVector.exact hK).symm).symm⟩

/-- For every vector `v` and base point `P_pt`, there exists a unique tail `K'` with
`ArrowVector.mk (mkArrow K' P_pt) = v`. -/
theorem existsUnique_mk_to_head {P : Type*} [ArrowSpace P] (v : ArrowVector P) (P_pt : P) :
    ∃! K' : P, ArrowVector.mk (mkArrow K' P_pt) = v := by
  induction v with
  | mk u =>
    exact ⟨translateToHead u P_pt, ArrowVector.sound (translateToHead_spec u P_pt).symm,
      fun K' hK' => (translateToHead_eq (ArrowVector.exact hK').symm).symm⟩

/-- Unique head `K` representing vector `v` as `ArrowVector.mk (mkArrow P_pt K)`. -/
noncomputable def translateVectorFromTail {P : Type*} [ArrowSpace P] (v : ArrowVector P)
    (P_pt : P) : P := (existsUnique_mk_from_tail v P_pt).choose
/-- The arrow from `P_pt` to `translateVectorFromTail v P_pt` represents `v`. -/
@[simp] theorem mk_translateVectorFromTail {P : Type*} [ArrowSpace P] (v : ArrowVector P)
    (P_pt : P) : ArrowVector.mk (mkArrow P_pt (translateVectorFromTail v P_pt)) = v :=
  (existsUnique_mk_from_tail v P_pt).choose_spec.1
/-- Uniqueness characterization of `translateVectorFromTail`. -/
theorem translateVectorFromTail_eq_iff {P : Type*} [ArrowSpace P] {v : ArrowVector P}
    {P_pt K : P} : translateVectorFromTail v P_pt = K ↔ ArrowVector.mk (mkArrow P_pt K) = v :=
  ⟨fun h => h ▸ mk_translateVectorFromTail v P_pt, fun h =>
    ((existsUnique_mk_from_tail v P_pt).choose_spec.2 K h).symm⟩
/-- Evaluating `translateVectorFromTail` on `ArrowVector.mk u` agrees with `translateFromTail`. -/
@[simp] theorem translateVectorFromTail_mk {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) :
    translateVectorFromTail (ArrowVector.mk u) P_pt = translateFromTail u P_pt :=
  translateVectorFromTail_eq_iff.mpr (ArrowVector.sound (translateFromTail_spec u P_pt).symm)

/-- Unique tail `K'` representing vector `v` as `ArrowVector.mk (mkArrow K' P_pt)`. -/
noncomputable def translateVectorToHead {P : Type*} [ArrowSpace P] (v : ArrowVector P)
    (P_pt : P) : P := (existsUnique_mk_to_head v P_pt).choose
/-- The arrow from `translateVectorToHead v P_pt` to `P_pt` represents `v`. -/
@[simp] theorem mk_translateVectorToHead {P : Type*} [ArrowSpace P] (v : ArrowVector P)
    (P_pt : P) : ArrowVector.mk (mkArrow (translateVectorToHead v P_pt) P_pt) = v :=
  (existsUnique_mk_to_head v P_pt).choose_spec.1
/-- Uniqueness characterization of `translateVectorToHead`. -/
theorem translateVectorToHead_eq_iff {P : Type*} [ArrowSpace P] {v : ArrowVector P}
    {P_pt K' : P} : translateVectorToHead v P_pt = K' ↔ ArrowVector.mk (mkArrow K' P_pt) = v :=
  ⟨fun h => h ▸ mk_translateVectorToHead v P_pt, fun h =>
    ((existsUnique_mk_to_head v P_pt).choose_spec.2 K' h).symm⟩
/-- Evaluating `translateVectorToHead` on `ArrowVector.mk u` agrees with `translateToHead`. -/
@[simp] theorem translateVectorToHead_mk {P : Type*} [ArrowSpace P] (u : Arrow P) (P_pt : P) :
    translateVectorToHead (ArrowVector.mk u) P_pt = translateToHead u P_pt :=
  translateVectorToHead_eq_iff.mpr (ArrowVector.sound (translateToHead_spec u P_pt).symm)

/-! ### Congruence of measure, pre-inner product, and equivalence under arrow addition
(Lemma 46, Theorem 47, Corollary 49) -/

/-- If `mkArrow K₁ P₁` is equivalent to `mkArrow K₂ P₂` and `mkArrow P₁ L₁` is equivalent to
`mkArrow P₂ L₂`, then their head-to-tail sums `mkArrow K₁ L₁` and `mkArrow K₂ L₂` have equal
measures. -/
theorem arrowNorm_add_eq_of_arrowEquiv {P : Type*} [ArrowSpace P] {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (hKP : ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂))
    (hPL : ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)) :
    arrowNorm (mkArrow K₁ L₁) = arrowNorm (mkArrow K₂ L₂) := by
  have hcross := arrowInner_eq_of_arrowEquiv hKP hPL
  have hsum : arrowInner (mkArrow K₁ L₁) (mkArrow K₁ L₁) =
      arrowInner (mkArrow K₂ L₂) (mkArrow K₂ L₂) := by
    have h₁ : mkArrow K₁ L₁ = Arrow.add (mkArrow K₁ P₁) (mkArrow P₁ L₁) rfl := rfl
    have h₂ : mkArrow K₂ L₂ = Arrow.add (mkArrow K₂ P₂) (mkArrow P₂ L₂) rfl := rfl
    rw [h₁, h₂, arrowInner_add_add, arrowInner_add_add,
      arrowInner_symm (mkArrow P₁ L₁) (mkArrow K₁ P₁),
      arrowInner_symm (mkArrow P₂ L₂) (mkArrow K₂ P₂),
      hKP.inner_self_congr, hPL.inner_self_congr, hcross]
  rw [arrowNorm_def, arrowNorm_def, hsum]

/-- Under componentwise `ArrowEquiv` on composable chains `K₁ → P₁ → L₁` and `K₂ → P₂ → L₂`,
`arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂)` equals `arrowInner (mkArrow K₁ L₁) (mkArrow K₁ L₁)`. -/
theorem arrowInner_add_eq_self_of_arrowEquiv {P : Type*} [ArrowSpace P] {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (hKP : ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂))
    (hPL : ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)) :
    arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂) =
      arrowInner (mkArrow K₁ L₁) (mkArrow K₁ L₁) := by
  have h₁ : mkArrow K₁ L₁ = Arrow.add (mkArrow K₁ P₁) (mkArrow P₁ L₁) rfl := rfl
  have h₂ : mkArrow K₂ L₂ = Arrow.add (mkArrow K₂ P₂) (mkArrow P₂ L₂) rfl := rfl
  rw [h₁, h₂, arrowInner_add_add, arrowInner_add_add, hKP.inner_self_eq, hPL.inner_self_eq,
    arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) hPL.symm,
    arrowInner_eq_of_arrowEquiv (ArrowEquiv.refl _) hKP.symm]

/-- Unconditional product form of pre-inner product congruence for head-to-tail arrow sums:
if `ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂)` and `ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)`,
then `arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂)` equals the product of their measures. -/
theorem arrowInner_add_eq_mul_norm_of_arrowEquiv {P : Type*} [ArrowSpace P]
    {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (hKP : ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂))
    (hPL : ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)) :
    arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂) =
      arrowNorm (mkArrow K₁ L₁) * arrowNorm (mkArrow K₂ L₂) := by
  rw [arrowInner_add_eq_self_of_arrowEquiv hKP hPL, ← arrowNorm_mul_self (mkArrow K₁ L₁),
    arrowNorm_add_eq_of_arrowEquiv hKP hPL]

/-- Normalized ratio form of pre-inner product congruence for non-degenerate head-to-tail arrow
sums (`K₁ ≠ L₁`): the normalized pre-inner product ratio of `mkArrow K₁ L₁` and `mkArrow K₂ L₂`
equals `1`. -/
theorem arrowInner_div_norm_eq_one_of_arrowEquiv {P : Type*} [ArrowSpace P]
    {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (hKP : ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂))
    (hPL : ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)) (hK₁L₁ : K₁ ≠ L₁) :
    arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂) /
      (arrowNorm (mkArrow K₁ L₁) * arrowNorm (mkArrow K₂ L₂)) = 1 := by
  have hnorm₁ : arrowNorm (mkArrow K₁ L₁) ≠ 0 := (arrowNorm_ne_zero_iff K₁ L₁).mpr hK₁L₁
  have hnorm₂ : arrowNorm (mkArrow K₂ L₂) ≠ 0 :=
    arrowNorm_add_eq_of_arrowEquiv hKP hPL ▸ hnorm₁
  exact (div_eq_one_iff_eq (mul_ne_zero hnorm₁ hnorm₂)).mpr
    (arrowInner_add_eq_mul_norm_of_arrowEquiv hKP hPL)

/-- Head-to-tail arrow addition respects `ArrowEquiv` unconditionally (requiring neither endpoint
disjointness nor `K₁ ≠ L₁`). -/
theorem arrowEquiv_add_of_arrowEquiv {P : Type*} [ArrowSpace P] {K₁ P₁ L₁ K₂ P₂ L₂ : P}
    (hKP : ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂))
    (hPL : ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)) :
    ArrowEquiv (mkArrow K₁ L₁) (mkArrow K₂ L₂) :=
  (arrowEquiv_iff_norm_eq_and_inner_eq _ _).mpr
    ⟨arrowNorm_add_eq_of_arrowEquiv hKP hPL, arrowInner_add_eq_mul_norm_of_arrowEquiv hKP hPL⟩

/-- Composable arrow sums preserve `ArrowEquiv` in both summands. -/
theorem ArrowEquiv.add_composable {P : Type*} [ArrowSpace P] {u₁ v₁ u₂ v₂ : Arrow P}
    (hu : ArrowEquiv u₁ u₂) (hv : ArrowEquiv v₁ v₂)
    (h₁ : u₁.Composable v₁) (h₂ : u₂.Composable v₂) :
    ArrowEquiv (Arrow.add u₁ v₁ h₁) (Arrow.add u₂ v₂ h₂) := by
  rcases u₁ with ⟨K₁, P₁⟩; rcases v₁ with ⟨_, L₁⟩
  rcases u₂ with ⟨K₂, P₂⟩; rcases v₂ with ⟨_, L₂⟩
  cases h₁; cases h₂
  exact arrowEquiv_add_of_arrowEquiv hu hv

/-! ### Vector addition, base-point independence, negation, and scalar multiplication
(Definition 45, Theorem 50, Definition 51, Lemma 52) -/

/-- Addition of vectors `x` and `y` anchored at a base point `P_pt`, constructed by translating
`x` to head `P_pt` and `y` from tail `P_pt` and composing the resulting arrows head-to-tail. -/
noncomputable def vectorAddAt {P : Type*} [ArrowSpace P] (P_pt : P)
    (x y : ArrowVector P) : ArrowVector P :=
  ArrowVector.mk (mkArrow (translateVectorToHead x P_pt) (translateVectorFromTail y P_pt))
/-- Explicit definition of `vectorAddAt`. -/
theorem vectorAddAt_def {P : Type*} [ArrowSpace P] (P_pt : P) (x y : ArrowVector P) :
    vectorAddAt P_pt x y =
      ArrowVector.mk (mkArrow (translateVectorToHead x P_pt) (translateVectorFromTail y P_pt)) :=
  rfl

/-- Evaluating `vectorAddAt P_pt` via explicit representatives `mkArrow K P_pt` and
`mkArrow P_pt L` equivalent to `u` and `v`. -/
theorem vectorAddAt_mk_of_arrowEquiv {P : Type*} [ArrowSpace P] {P_pt K L : P}
    {u v : Arrow P} (hu : ArrowEquiv (mkArrow K P_pt) u)
    (hv : ArrowEquiv (mkArrow P_pt L) v) :
    vectorAddAt P_pt (ArrowVector.mk u) (ArrowVector.mk v) = ArrowVector.mk (mkArrow K L) := by
  rw [vectorAddAt_def, translateVectorToHead_eq_iff.mpr (ArrowVector.sound hu),
    translateVectorFromTail_eq_iff.mpr (ArrowVector.sound hv)]

/-- Vector addition `vectorAddAt P_pt x y` is independent of the choice of base point `P_pt`. -/
theorem vectorAddAt_eq_vectorAddAt {P : Type*} [ArrowSpace P] (P₁ P₂ : P)
    (x y : ArrowVector P) : vectorAddAt P₁ x y = vectorAddAt P₂ x y := by
  have hKP := ArrowVector.exact
    ((mk_translateVectorToHead x P₁).trans (mk_translateVectorToHead x P₂).symm)
  have hPL := ArrowVector.exact
    ((mk_translateVectorFromTail y P₁).trans (mk_translateVectorFromTail y P₂).symm)
  exact ArrowVector.sound (arrowEquiv_add_of_arrowEquiv hKP hPL)

/-- Canonical base-point-free addition on `ArrowVector P`, translating the second summand so its
tail meets the head of the first summand. -/
noncomputable instance instAddArrowVector {P : Type*} [ArrowSpace P] : Add (ArrowVector P) where
  add x y := ArrowVector.liftOn₂ x y
    (fun u v => ArrowVector.mk (mkArrow u.tail (translateFromTail v u.head)))
    (fun u₁ u₂ v₁ v₂ hu hv => by
      have hPL := (translateFromTail_spec u₂ u₁.head).symm.trans
        (hv.trans (translateFromTail_spec v₂ v₁.head))
      exact ArrowVector.sound (arrowEquiv_add_of_arrowEquiv hu hPL))

/-- Explicit representative formula for addition on `ArrowVector P`. -/
theorem mk_add_mk {P : Type*} [ArrowSpace P] (u v : Arrow P) :
    ArrowVector.mk u + ArrowVector.mk v =
      ArrowVector.mk (mkArrow u.tail (translateFromTail v u.head)) := rfl

/-- Base-point vector addition `vectorAddAt P_pt x y` agrees with `x + y` for every point `P_pt`. -/
@[simp] theorem vectorAddAt_eq_add {P : Type*} [ArrowSpace P] (P_pt : P)
    (x y : ArrowVector P) : vectorAddAt P_pt x y = x + y := by
  induction x, y using ArrowVector.ind₂ with
  | mk u v =>
    rw [vectorAddAt_eq_vectorAddAt P_pt u.head, vectorAddAt_def, translateVectorToHead_mk,
      translateVectorFromTail_mk, mk_add_mk, translateToHead_eq (ArrowEquiv.refl u)]

/-- Adding vector classes of head-to-tail arrows `mkArrow A B` and `mkArrow B C` yields the class
of `mkArrow A C`. -/
@[simp] theorem mk_add_mk_composable {P : Type*} [ArrowSpace P] (A B C : P) :
    ArrowVector.mk (mkArrow A B) + ArrowVector.mk (mkArrow B C) = ArrowVector.mk (mkArrow A C) := by
  rw [mk_add_mk, mkArrow_tail, mkArrow_head, translateFromTail_mkArrow_tail]

/-- Adding vector classes of composable arrows `u` and `v` yields `ArrowVector.mk (u.add v h)`. -/
theorem mk_add_mk_of_composable {P : Type*} [ArrowSpace P] {u v : Arrow P}
    (h : u.Composable v) :
    ArrowVector.mk u + ArrowVector.mk v = ArrowVector.mk (Arrow.add u v h) := by
  rcases u with ⟨A, B⟩; rcases v with ⟨_, C⟩; cases h; exact mk_add_mk_composable A B C

/-- Adding vector classes via any head-to-tail representatives `mkArrow K P_pt` and
`mkArrow P_pt L` yields `ArrowVector.mk (mkArrow K L)`. -/
theorem mk_add_mk_of_arrowEquiv {P : Type*} [ArrowSpace P] {u v : Arrow P} {K P_pt L : P}
    (hu : ArrowEquiv (mkArrow K P_pt) u) (hv : ArrowEquiv (mkArrow P_pt L) v) :
    ArrowVector.mk u + ArrowVector.mk v = ArrowVector.mk (mkArrow K L) := by
  rw [← vectorAddAt_eq_add P_pt, vectorAddAt_mk_of_arrowEquiv hu hv]

/-- Negation on `ArrowVector P`, induced by arrow endpoint reversal. -/
instance instNegArrowVector {P : Type*} [ArrowSpace P] : Neg (ArrowVector P) where
  neg x := ArrowVector.liftOn x (fun u => ArrowVector.mk (-u))
    (fun _ _ h => ArrowVector.sound h.neg)
/-- Negating the vector class of an arrow `u` yields the vector class of `-u`. -/
@[simp] theorem neg_mk {P : Type*} [ArrowSpace P] (u : Arrow P) :
    -ArrowVector.mk u = ArrowVector.mk (-u) := rfl
/-- Vector negation is involutive. -/
instance instInvolutiveNegArrowVector {P : Type*} [ArrowSpace P] :
    InvolutiveNeg (ArrowVector P) where
  neg_neg x := by induction x with | mk u => simp

/-- Real scalar multiplication on arrows preserves `ArrowEquiv`. -/
theorem ArrowEquiv.smul {P : Type*} [ScalarArrowSpace P] (t : ℝ) {u v : Arrow P}
    (h : ArrowEquiv u v) : ArrowEquiv (t • u) (t • v) := by
  by_cases hu : u.tail = u.head
  · rw [smul_of_tail_eq_head t hu, smul_of_tail_eq_head t (h.tail_eq_head_iff.mp hu)]
    exact arrowEquiv_self_self u.tail v.tail
  · by_cases ht : t = 0
    · subst ht; rw [zero_smul_arrow, zero_smul_arrow]; exact arrowEquiv_self_self u.tail v.tail
    · have hv : v.tail ≠ v.head := fun hv => hu (h.tail_eq_head_iff.mpr hv)
      rw [arrowEquiv_def]
      refine Or.inr ⟨by rw [arrowNorm_smul, arrowNorm_smul, h.norm_eq], ?_⟩
      have hnorm_u : arrowNorm u ≠ 0 := (arrowNorm_ne_zero_iff_ne u).mpr hu
      have hnorm_v : arrowNorm v ≠ 0 := (arrowNorm_ne_zero_iff_ne v).mpr hv
      rw [arrowInner_normalizeArrow, arrowInner_smul_smul, arrowNorm_smul, arrowNorm_smul]
      have hdiv : arrowInner u v / (arrowNorm u * arrowNorm v) = 1 := by
        rcases (arrowEquiv_def u v).mp h with ⟨hu', _⟩ | ⟨_, hunit⟩
        · exact absurd hu' hu
        · rwa [arrowInner_normalizeArrow] at hunit
      have hinner := (div_eq_one_iff_eq (mul_ne_zero hnorm_u hnorm_v)).mp hdiv
      have hprod_t : |t| * arrowNorm u * (|t| * arrowNorm v) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr ht) hnorm_u)
          (mul_ne_zero (abs_ne_zero.mpr ht) hnorm_v)
      rw [div_eq_one_iff_eq hprod_t, hinner]
      calc
        t * t * (arrowNorm u * arrowNorm v)
          = (|t| * |t|) * (arrowNorm u * arrowNorm v) := by rw [abs_mul_abs_self]
        _ = |t| * arrowNorm u * (|t| * arrowNorm v) := by ring

/-- Real scalar multiplication on `ArrowVector P`, induced by scalar multiplication on arrows. -/
instance instSMulRealArrowVector {P : Type*} [ArrowSpace P] : SMul ℝ (ArrowVector P) where
  smul t x := ArrowVector.liftOn x (fun u => ArrowVector.mk (t • u))
    (fun _ _ h => ArrowVector.sound (h.smul t))
/-- Scaling the vector class of `u` by `t : ℝ` yields the vector class of `t • u`. -/
@[simp] theorem smul_mk {P : Type*} [ArrowSpace P] (t : ℝ) (u : Arrow P) :
    t • ArrowVector.mk u = ArrowVector.mk (t • u) := rfl
/-- On `ArrowVector P`, vector negation agrees with scalar multiplication by `-1 : ℝ`. -/
theorem neg_eq_neg_one_smul_vector {P : Type*} [ArrowSpace P] (x : ArrowVector P) :
    -x = (-1 : ℝ) • x := by
  induction x with | mk u => exact ArrowVector.sound (arrowEquiv_neg_neg_one_smul u)

/-! ### Canonical realization on real inner product spaces and counterexample to the unguarded
ratio identity -/

/-- In the canonical real inner-product-space model, two arrows are equivalent under `ArrowEquiv`
if and only if their displacement vectors `head - tail` are equal. -/
@[simp] theorem innerModel_arrowEquiv_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Arrow E) :
    ArrowEquiv u v ↔ u.head - u.tail = v.head - v.tail := by
  have hu : arrowNorm u = ‖u.head - u.tail‖ := innerModel_arrowNorm u.tail u.head
  have hv : arrowNorm v = ‖v.head - v.tail‖ := innerModel_arrowNorm v.tail v.head
  rw [arrowEquiv_iff_norm_eq_and_inner_eq, hu, hv, innerModel_arrowInner]
  constructor
  · rintro ⟨hnorm, hinner⟩
    have hsq : ‖(u.head - u.tail) - (v.head - v.tail)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hinner, hnorm]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro h; rw [h]; exact ⟨rfl, real_inner_self_eq_norm_mul_norm _⟩

/-- Canonical `ArrowSpace` structure on any real inner product space `E`. -/
noncomputable instance instArrowSpaceOfInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ArrowSpace E :=
  ArrowSpace.ofExistsFromTail
    (fun h₁ h₂ => by
      rw [innerModel_arrowEquiv_iff] at h₁ h₂
      simp only [innerModel_arrowInner, h₁, h₂])
    (fun {A B} _ P_pt => ⟨P_pt + (B - A), by rw [innerModel_arrowEquiv_iff]; simp⟩)

/-- Canonical bijection between `ArrowVector E` and `E` sending `[u]` to its displacement
`u.head - u.tail`. -/
noncomputable def innerModel_arrowVectorEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ArrowVector E ≃ E where
  toFun x := ArrowVector.liftOn x (fun u => u.head - u.tail)
    (fun _ _ h => (innerModel_arrowEquiv_iff _ _).mp h)
  invFun v := ArrowVector.mk (mkArrow 0 v)
  left_inv x := by
    induction x with | mk u => apply ArrowVector.sound; rw [innerModel_arrowEquiv_iff]; simp
  right_inv v := by simp

/-- Evaluating `innerModel_arrowVectorEquiv` on `[u]` extracts `u.head - u.tail`. -/
@[simp] theorem innerModel_arrowVectorEquiv_mk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Arrow E) :
    innerModel_arrowVectorEquiv E (ArrowVector.mk u) = u.head - u.tail := rfl
/-- `innerModel_arrowVectorEquiv` sends the zero vector of `ArrowVector E` to `0 : E`. -/
@[simp] theorem innerModel_arrowVectorEquiv_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : innerModel_arrowVectorEquiv E 0 = 0 := by
  rw [← mk_self_eq_zero (0 : E), innerModel_arrowVectorEquiv_mk, mkArrow_head, mkArrow_tail,
    sub_self]
/-- `innerModel_arrowVectorEquiv` preserves vector addition. -/
@[simp] theorem innerModel_arrowVectorEquiv_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : ArrowVector E) :
    innerModel_arrowVectorEquiv E (x + y) =
      innerModel_arrowVectorEquiv E x + innerModel_arrowVectorEquiv E y := by
  induction x, y using ArrowVector.ind₂ with
  | mk u v =>
    have hspec := (innerModel_arrowEquiv_iff _ _).mp (translateFromTail_spec v u.head)
    simp only [mk_add_mk, innerModel_arrowVectorEquiv_mk, mkArrow_head, mkArrow_tail] at hspec ⊢
    rw [hspec]
    abel
/-- `innerModel_arrowVectorEquiv` commutes with negation. -/
@[simp] theorem innerModel_arrowVectorEquiv_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ArrowVector E) :
    innerModel_arrowVectorEquiv E (-x) = -innerModel_arrowVectorEquiv E x := by
  induction x with | mk u => simp
/-- `innerModel_arrowVectorEquiv` commutes with real scalar multiplication. -/
@[simp] theorem innerModel_arrowVectorEquiv_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : ArrowVector E) :
    innerModel_arrowVectorEquiv E (t • x) = t • innerModel_arrowVectorEquiv E x := by
  induction x with
  | mk u =>
    rcases u with ⟨A, B⟩
    simp [← mkArrow_def, innerModel_smul_mkArrow]

/-- Explicit counterexample in `EuclideanSpace ℝ (Fin 2)` showing that non-degenerate arrows
`mkArrow K₁ P₁`, `mkArrow P₁ L₁`, `mkArrow K₂ P₂`, and `mkArrow P₂ L₂` with disjoint point sets
`{P₁, K₁, L₁}` and `{P₂, K₂, L₂}` can satisfy `ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂)` and
`ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂)` while `K₁ = L₁` and `K₂ = L₂`, making the denominator
`arrowNorm (mkArrow K₁ L₁) * arrowNorm (mkArrow K₂ L₂)` vanish and the normalized ratio unequal to
`1`. -/
theorem exists_degenerate_sum_counterexample_thm47 :
    ∃ K₁ P₁ L₁ K₂ P₂ L₂ : EuclideanSpace ℝ (Fin 2),
      K₁ ≠ P₁ ∧ P₁ ≠ L₁ ∧ K₂ ≠ P₂ ∧ P₂ ≠ L₂ ∧
      Disjoint ({P₁, K₁, L₁} : Set (EuclideanSpace ℝ (Fin 2))) {P₂, K₂, L₂} ∧
      ArrowEquiv (mkArrow K₁ P₁) (mkArrow K₂ P₂) ∧
      ArrowEquiv (mkArrow P₁ L₁) (mkArrow P₂ L₂) ∧
      K₁ = L₁ ∧ K₂ = L₂ ∧
      arrowNorm (mkArrow K₁ L₁) * arrowNorm (mkArrow K₂ L₂) = 0 ∧
      arrowInner (mkArrow K₁ L₁) (mkArrow K₂ L₂) /
        (arrowNorm (mkArrow K₁ L₁) * arrowNorm (mkArrow K₂ L₂)) ≠ 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨0, e₀, 0, e₁, e₀ + e₁, e₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro h; simpa [e₀] using congrArg (fun x => x 0) h
  · intro h; simpa [e₀] using congrArg (fun x => x 0) h
  · intro h; simpa [e₀, e₁] using congrArg (fun x => x 0) h
  · intro h; simpa [e₀, e₁] using congrArg (fun x => x 0) h
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hy₁ : x 1 = 0 := by rcases hx₁ with rfl | rfl | rfl <;> simp [e₀]
    have hy₂ : x 1 = 1 := by rcases hx₂ with rfl | rfl | rfl <;> simp [e₀, e₁]
    exact zero_ne_one (hy₁.symm.trans hy₂)
  · rw [innerModel_arrowEquiv_iff]; simp
  · rw [innerModel_arrowEquiv_iff]; simp only [mkArrow_head, mkArrow_tail]; abel
  · simp
  · simp

end Papers.arxiv_2201_09991
end
