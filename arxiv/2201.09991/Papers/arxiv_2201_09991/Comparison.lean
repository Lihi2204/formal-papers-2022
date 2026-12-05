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
public import Papers.arxiv_2201_09991.Basic

/-!
# Comparisons Between Arrow Spaces and Vector Spaces

This module formalizes Sections 3 and 4 of Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance,
*Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`),
establishing both the structural differences between arrows and vectors (partiality and
non-commutativity of arrow addition, distinction between arrow negation and multiplication by `-1`,
and failure of scalar-addition distributivity laws) and their algebraic similarities (associativity
of partial arrow addition, endpoint uniqueness from equal measure and unit direction, associativity
and unitality of real scalar multiplication yielding `MulAction ℝ (Arrow P)`, and unique local
identities and inverses). All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09991».neg_mkArrow_ne_neg_one_smul`,
  `Papers.«arxiv-2201.09991».not_composable_mkArrow_of_ne`, and
  `Papers.«arxiv-2201.09991».add_mkArrow_ne_comm`: structural distinctions between arrow operations
  and vector space operations.
* `Papers.«arxiv-2201.09991».not_composable_smul_smul_of_ne_one`,
  `Papers.«arxiv-2201.09991».some_add_smul_eq_smul_add?_smul_iff`, and
  `Papers.«arxiv-2201.09991».not_composable_self_neg_one_smul`: failure of vector-style
  distributivity for arrow scalar multiplication.
* `Papers.«arxiv-2201.09991».eq_of_norm_eq_and_inner_div_eq_one` and
  `Papers.«arxiv-2201.09991».eq_smul_of_norm_and_inner`: endpoint uniqueness for arrows sharing a
  tail, length, and direction, and uniqueness of the scalar-multiple endpoint.
* `Papers.«arxiv-2201.09991».mul_smul_arrow`, `Papers.«arxiv-2201.09991».one_smul_arrow`, and
  `Papers.«arxiv-2201.09991».instMulActionRealArrow`: multiplicative action of `ℝ` on `Arrow P`.
* `Papers.«arxiv-2201.09991».existsUnique_left_add_id`,
  `Papers.«arxiv-2201.09991».existsUnique_right_add_id`, and
  `Papers.«arxiv-2201.09991».existsUnique_right_add_inv`: unique local additive identities and
  inverses for partial arrow addition.

## Source correspondence

* Section 3, Proposition 14 (`prop:(-1)AB.NOT=00003D-AB`): `neg_mkArrow_ne_neg_one_smul`,
  `neg_ne_neg_one_smul`.
* Section 3, Proposition 15 (`arrowadditionnotwelldefined`): `not_composable_mkArrow_of_ne`,
  `add?_mkArrow_eq_none_of_ne`, `not_forall_composable`, `exists_add?_eq_none`.
* Section 3, Proposition 16 (`prop:arr.add not comutv`): `add_mkArrow_ne_comm`,
  `add?_mkArrow_ne_comm`, `not_forall_add_comm`.
* Section 3, Theorem 17: `smul_head_ne_head_of_ne_one`, `not_composable_smul_smul_of_ne_one`,
  `smul_add?_smul_eq_none_of_ne_one`, `some_smul_add_ne_smul_add?_smul`.
* Section 3, Theorem 18: `not_composable_smul_same_tail_of_ne_zero`,
  `smul_add?_smul_same_tail_eq_none_of_ne_zero`, `some_add_smul_ne_smul_add?_smul_of_ne_zero`,
  `zero_add_smul_eq_add`, `some_add_smul_eq_smul_add?_smul_iff`.
* Section 3, Corollary 19: `not_composable_self_neg_one_smul`, `add?_self_neg_one_smul_eq_none`.
* Section 4, Theorem 20 (`thm:ARR.ASSO`): `add_assoc_mkArrow`, `add_assoc_composable`,
  `add?_assoc`.
* Section 4, Proposition 21 (`lem:ABAD0`): `eq_of_norm_eq_and_inner_eq`,
  `eq_of_norm_eq_and_inner_div_eq_one`, `eq_smul_of_norm_and_inner`.
* Section 4, Theorem 22 (`scalarmultasscocthm`): `mul_smul_mkArrow`, `mul_smul_arrow`.
* Section 4, Theorem 23 (`thm:fg`): `existsUnique_left_add_id`, `existsUnique_right_add_id`,
  `add?_eq_self_left_iff`, `add?_eq_self_right_iff`.
* Section 4, Theorem 24 (`thm:fgh`): `existsUnique_right_add_inv`, `existsUnique_left_add_inv`,
  `add?_eq_mkArrow_tail_iff`.
* Section 4, Proposition 25 (`prop:sAA`), Theorem 26 (`thm:1 AB=00003DAB`), & Proposition 27
  (`prop:zeroAB`): `smul_mkArrow_self_eq`, `one_smul_mkArrow`, `one_smul_arrow`,
  `instMulActionRealArrow`, `zero_smul_mkArrow_eq`, `smul_eq_mkArrow_self_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09991

/-! ### Section 3: How arrows differ from vectors -/

/-- For any non-degenerate arrow `mkArrow A B` (`A ≠ B`), arrow negation `-mkArrow A B` differs
from scalar multiplication `(-1 : ℝ) • mkArrow A B` because their tails are `B` and `A`. -/
theorem neg_mkArrow_ne_neg_one_smul {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    -mkArrow A B ≠ (-1 : ℝ) • mkArrow A B := by
  intro h
  have htail := congrArg Arrow.tail h
  simp only [neg_tail, mkArrow_head, smul_tail_eq, mkArrow_tail] at htail
  exact hAB htail.symm

/-- Any non-degenerate arrow `u` (`u.tail ≠ u.head`) differs from `(-1 : ℝ) • u`. -/
theorem neg_ne_neg_one_smul {P : Type*} [ScalarArrowSpace P] {u : Arrow P} (hu : u.tail ≠ u.head) :
    -u ≠ (-1 : ℝ) • u := by
  rcases u with ⟨A, B⟩
  exact neg_mkArrow_ne_neg_one_smul hu

/-- Two arrows `mkArrow A B` and `mkArrow D C` with `B ≠ D` cannot be added head-to-tail. -/
theorem not_composable_mkArrow_of_ne {P : Type*} {A B D C : P} (hBD : B ≠ D) :
    ¬ (mkArrow A B).Composable (mkArrow D C) :=
  hBD

/-- Partial `Option`-valued arrow addition evaluates to `none` whenever `B ≠ D`. -/
theorem add?_mkArrow_eq_none_of_ne {P : Type*} {A B D C : P} (hBD : B ≠ D) :
    (mkArrow A B).add? (mkArrow D C) = none :=
  (add?_eq_none_iff _ _).mpr hBD

/-- Over any point space with at least two distinct points, head-to-tail arrow addition is not
defined for every pair of arrows. -/
theorem not_forall_composable (P : Type*) [Nontrivial P] :
    ¬ ∀ u v : Arrow P, u.Composable v := by
  intro hall
  obtain ⟨A, B, hAB⟩ := exists_pair_ne P
  exact hAB (hall (mkArrow A A) (mkArrow B B))

/-- Over any nontrivial point space, there exist pairs of arrows whose `Option`-valued sum is
`none`. -/
theorem exists_add?_eq_none (P : Type*) [Nontrivial P] :
    ∃ u v : Arrow P, u.add? v = none := by
  obtain ⟨A, B, hAB⟩ := exists_pair_ne P
  exact ⟨mkArrow A A, mkArrow B B, add?_mkArrow_eq_none_of_ne hAB⟩

/-- For distinct points `A ≠ B`, both `mkArrow A B + mkArrow B A` and `mkArrow B A + mkArrow A B`
are defined, yet they produce distinct degenerate arrows `mkArrow A A` and `mkArrow B B`. -/
theorem add_mkArrow_ne_comm {P : Type*} {A B : P} (hAB : A ≠ B) :
    Arrow.add (mkArrow A B) (mkArrow B A) rfl ≠ Arrow.add (mkArrow B A) (mkArrow A B) rfl := by
  simp [hAB]

/-- `Option`-valued arrow addition is non-commutative on `mkArrow A B` and `mkArrow B A` whenever
`A ≠ B`. -/
theorem add?_mkArrow_ne_comm {P : Type*} {A B : P} (hAB : A ≠ B) :
    (mkArrow A B).add? (mkArrow B A) ≠ (mkArrow B A).add? (mkArrow A B) := by
  simp [hAB]

/-- Over any nontrivial point space, partial head-to-tail arrow addition fails to commute even on
pairs that are composable in both orders. -/
theorem not_forall_add_comm (P : Type*) [Nontrivial P] :
    ¬ ∀ (u v : Arrow P) (h₁ : u.Composable v) (h₂ : v.Composable u),
        Arrow.add u v h₁ = Arrow.add v u h₂ := by
  intro hcomm
  obtain ⟨A, B, hAB⟩ := exists_pair_ne P
  exact add_mkArrow_ne_comm hAB (hcomm (mkArrow A B) (mkArrow B A) rfl rfl)

/-- Scaling a non-degenerate arrow `mkArrow A B` (`A ≠ B`) by any scalar `s ≠ 1` moves its head
away from `B`. -/
theorem smul_head_ne_head_of_ne_one {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B)
    {s : ℝ} (hs : s ≠ 1) : (s • mkArrow A B).head ≠ B := by
  intro hhead
  have heq : s • mkArrow A B = mkArrow A B := by
    rw [smul_eq_mkArrow_head, hhead]
  have hinner : s * arrowInner (mkArrow A B) (mkArrow A B) =
      1 * arrowInner (mkArrow A B) (mkArrow A B) := by
    rw [← arrowInner_smul_left, heq, one_mul]
  have hne : arrowInner (mkArrow A B) (mkArrow A B) ≠ 0 :=
    (arrowInner_self_eq_zero_iff A B).not.mpr hAB
  exact hs (mul_right_cancel₀ hne hinner)

/-- For `A ≠ B` and any scalar `s ≠ 1`, the scaled arrows `s • mkArrow A B` and `s • mkArrow B C`
are not composable because `(s • mkArrow A B).head ≠ B = (s • mkArrow B C).tail`. -/
theorem not_composable_smul_smul_of_ne_one {P : Type*} [ScalarArrowSpace P] {A B : P} (C : P)
    (hAB : A ≠ B) {s : ℝ} (hs : s ≠ 1) :
    ¬ (s • mkArrow A B).Composable (s • mkArrow B C) := by
  rw [composable_iff, smul_tail_eq, mkArrow_tail]
  exact smul_head_ne_head_of_ne_one hAB hs

/-- For `A ≠ B` and `s ≠ 1`, the `Option`-valued sum `(s • mkArrow A B).add? (s • mkArrow B C)` is
undefined (`none`). -/
theorem smul_add?_smul_eq_none_of_ne_one {P : Type*} [ScalarArrowSpace P] {A B : P} (C : P)
    (hAB : A ≠ B) {s : ℝ} (hs : s ≠ 1) :
    (s • mkArrow A B).add? (s • mkArrow B C) = none :=
  (add?_eq_none_iff _ _).mpr (not_composable_smul_smul_of_ne_one C hAB hs)

/-- For `A ≠ B` and `s ≠ 1`, `s • (mkArrow A B + mkArrow B C)` is defined while
`(s • mkArrow A B) + (s • mkArrow B C)` is undefined, so the two expressions are inequivalent. -/
theorem some_smul_add_ne_smul_add?_smul {P : Type*} [ScalarArrowSpace P] {A B : P} (C : P)
    (hAB : A ≠ B) {s : ℝ} (hs : s ≠ 1) :
    some (s • Arrow.add (mkArrow A B) (mkArrow B C) rfl) ≠
      (s • mkArrow A B).add? (s • mkArrow B C) := by
  rw [smul_add?_smul_eq_none_of_ne_one C hAB hs]
  exact Option.some_ne_none _

/-- For `A ≠ B` and `s ≠ 0`, `s • mkArrow A B` and `t • mkArrow A B` are not composable because
`(s • mkArrow A B).head ≠ A = (t • mkArrow A B).tail`. -/
theorem not_composable_smul_same_tail_of_ne_zero {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) {s : ℝ} (t : ℝ) (hs : s ≠ 0) :
    ¬ (s • mkArrow A B).Composable (t • mkArrow A B) := by
  rw [composable_iff, smul_tail_eq, mkArrow_tail]
  exact (smul_head_eq_tail_iff hAB).not.mpr hs

/-- For `A ≠ B` and `s ≠ 0`, `(s • mkArrow A B).add? (t • mkArrow A B)` evaluates to `none`. -/
theorem smul_add?_smul_same_tail_eq_none_of_ne_zero {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) {s : ℝ} (t : ℝ) (hs : s ≠ 0) :
    (s • mkArrow A B).add? (t • mkArrow A B) = none :=
  (add?_eq_none_iff _ _).mpr (not_composable_smul_same_tail_of_ne_zero hAB t hs)

/-- For `A ≠ B` and `s ≠ 0`, `(s + t) • mkArrow A B` is well-defined while
`(s • mkArrow A B) + (t • mkArrow A B)` is undefined. -/
theorem some_add_smul_ne_smul_add?_smul_of_ne_zero {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) {s : ℝ} (t : ℝ) (hs : s ≠ 0) :
    some ((s + t) • mkArrow A B) ≠ (s • mkArrow A B).add? (t • mkArrow A B) := by
  rw [smul_add?_smul_same_tail_eq_none_of_ne_zero hAB t hs]
  exact Option.some_ne_none _

/-- When the first scalar is `0`, `(0 : ℝ) • mkArrow A B` collapses to `mkArrow A A` and is
composable with `t • mkArrow A B`. -/
theorem composable_zero_smul_left {P : Type*} [ScalarArrowSpace P] (A B : P) (t : ℝ) :
    ((0 : ℝ) • mkArrow A B).Composable (t • mkArrow A B) := by
  simp

/-- When `s = 0`, `((0 : ℝ) + t) • mkArrow A B` agrees with the head-to-tail arrow sum
`((0 : ℝ) • mkArrow A B) + (t • mkArrow A B)`. -/
theorem zero_add_smul_eq_add {P : Type*} [ScalarArrowSpace P] (A B : P) (t : ℝ) :
    ((0 : ℝ) + t) • mkArrow A B =
      Arrow.add ((0 : ℝ) • mkArrow A B) (t • mkArrow A B) (composable_zero_smul_left A B t) := by
  rw [zero_add]
  ext <;> simp

/-- For `A ≠ B`, `(s + t) • mkArrow A B` coincides with `(s • mkArrow A B).add? (t • mkArrow A B)`
if and only if `s = 0`. -/
theorem some_add_smul_eq_smul_add?_smul_iff {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) (s t : ℝ) :
    some ((s + t) • mkArrow A B) = (s • mkArrow A B).add? (t • mkArrow A B) ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    exact some_add_smul_ne_smul_add?_smul_of_ne_zero hAB t hs h
  · rintro rfl
    rw [add?_of_composable (composable_zero_smul_left A B t), zero_add_smul_eq_add]

/-- For `A ≠ B`, `mkArrow A B` and `(-1 : ℝ) • mkArrow A B` cannot be added head-to-tail. -/
theorem not_composable_self_neg_one_smul {P : Type*} [ScalarArrowSpace P] {A B : P}
    (hAB : A ≠ B) : ¬ (mkArrow A B).Composable ((-1 : ℝ) • mkArrow A B) := by
  rw [composable_iff, mkArrow_head, smul_tail_eq, mkArrow_tail]
  exact hAB.symm

/-- For `A ≠ B`, `(mkArrow A B).add? ((-1 : ℝ) • mkArrow A B)` is `none`. -/
theorem add?_self_neg_one_smul_eq_none {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) :
    (mkArrow A B).add? ((-1 : ℝ) • mkArrow A B) = none :=
  (add?_eq_none_iff _ _).mpr (not_composable_self_neg_one_smul hAB)

/-! ### Section 4: Similarities between arrow spaces and vector spaces -/

/-- Partial arrow addition is associative on any composable chain `A → B → C → D`. -/
theorem add_assoc_mkArrow {P : Type*} (A B C D : P) :
    Arrow.add (Arrow.add (mkArrow A B) (mkArrow B C) rfl) (mkArrow C D) rfl =
      Arrow.add (mkArrow A B) (Arrow.add (mkArrow B C) (mkArrow C D) rfl) rfl := rfl

/-- Associativity of partial arrow addition for arbitrary composable arrows `u`, `v`, and `w`. -/
theorem add_assoc_composable {P : Type*} {u v w : Arrow P} (huv : u.Composable v)
    (hvw : v.Composable w) :
    Arrow.add (Arrow.add u v huv) w hvw = Arrow.add u (Arrow.add v w hvw) huv := rfl

/-- Associativity of `Option`-valued partial arrow addition across `Option.bind`. -/
theorem add?_assoc {P : Type*} (u v w : Arrow P) :
    (u.add? v).bind (fun uv ↦ uv.add? w) = (v.add? w).bind (fun vw ↦ u.add? vw) := by
  classical
  by_cases huv : u.Composable v
  · by_cases hvw : v.Composable w
    · rw [add?_of_composable huv, add?_of_composable hvw]
      simp only [Option.bind_some]
      rw [add?_of_composable (u := u.add v huv) (v := w) hvw,
        add?_of_composable (u := u) (v := v.add w hvw) huv]
      rfl
    · rw [add?_of_composable huv, (add?_eq_none_iff v w).mpr hvw]
      simp only [Option.bind_some, Option.bind_none]
      exact (add?_eq_none_iff _ w).mpr hvw
  · rw [(add?_eq_none_iff u v).mpr huv]
    simp only [Option.bind_none]
    by_cases hvw : v.Composable w
    · rw [add?_of_composable hvw]
      simp only [Option.bind_some]
      exact ((add?_eq_none_iff u (v.add w hvw)).mpr huv).symm
    · rw [(add?_eq_none_iff v w).mpr hvw]
      rfl

/-- Two arrows `mkArrow A B` and `mkArrow A D` sharing tail `A` with equal measures and inner
product equal to the product of their measures have identical heads `B = D`. -/
theorem eq_of_norm_eq_and_inner_eq {P : Type*} [PreArrowSpace P] {A B D : P}
    (hnorm : arrowNorm (mkArrow A B) = arrowNorm (mkArrow A D))
    (hinner : arrowInner (mkArrow A B) (mkArrow A D) =
      arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) : B = D := by
  have hAD : arrowInner (mkArrow A B) (mkArrow A D) = arrowInner (mkArrow A D) (mkArrow A D) := by
    rw [hinner, hnorm, arrowNorm_mul_self]
  have hAB : arrowInner (mkArrow A B) (mkArrow A D) = arrowInner (mkArrow A B) (mkArrow A B) := by
    rw [hinner, ← hnorm, arrowNorm_mul_self]
  have hDB_decomp : mkArrow D B = Arrow.add (mkArrow D A) (mkArrow A B) rfl := rfl
  have hDB_zero : arrowInner (mkArrow D B) (mkArrow D B) = 0 := by
    rw [hDB_decomp, arrowInner_add_add, ← neg_mkArrow A D]
    simp only [arrowInner_neg_left, arrowInner_neg_right, neg_neg]
    rw [arrowInner_symm (mkArrow A D) (mkArrow A B)]
    linarith
  exact ((arrowInner_self_eq_zero_iff D B).mp hDB_zero).symm

/-- Two arrows `mkArrow A B` and `mkArrow A D` sharing tail `A` with equal measures and normalized
pre-inner product ratio equal to `1` have identical heads `B = D`. -/
theorem eq_of_norm_eq_and_inner_div_eq_one {P : Type*} [PreArrowSpace P] {A B D : P}
    (hnorm : arrowNorm (mkArrow A B) = arrowNorm (mkArrow A D))
    (hdiv : arrowInner (mkArrow A B) (mkArrow A D) /
      (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) = 1) : B = D := by
  have hprod : arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D) ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at hdiv
    exact zero_ne_one hdiv
  exact eq_of_norm_eq_and_inner_eq hnorm ((div_eq_one_iff_eq hprod).mp hdiv)

/-- Two arrows with the same tail, equal measures, and the same direction are equal. -/
theorem eq_of_tail_eq_and_norm_eq_and_sameDirection {P : Type*} [ScalarArrowSpace P]
    {u v : Arrow P} (htail : u.tail = v.tail) (hnorm : arrowNorm u = arrowNorm v)
    (hdir : SameDirection u v) : u = v := by
  rcases u with ⟨A, B⟩
  rcases v with ⟨A', D⟩
  cases htail
  have hinner := ((sameDirection_iff_inner_eq (mkArrow A B) (mkArrow A D)).mp hdir).2.2
  rw [eq_of_norm_eq_and_inner_eq hnorm hinner]

/-- For `t ≠ 0`, `mkArrow A D` equals `t • mkArrow A B` if and only if it satisfies the length
and signed inner-product conditions characterizing scalar multiplication. -/
theorem eq_smul_of_norm_and_inner {P : Type*} [ScalarArrowSpace P] {A B D : P} {t : ℝ}
    (ht : t ≠ 0) :
    mkArrow A D = t • mkArrow A B ↔
      arrowNorm (mkArrow A D) = |t| * arrowNorm (mkArrow A B) ∧
        (0 < t → arrowInner (mkArrow A B) (mkArrow A D) =
          arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D)) ∧
        (t < 0 → arrowInner (mkArrow A B) (mkArrow A D) =
          -(arrowNorm (mkArrow A B) * arrowNorm (mkArrow A D))) := by
  constructor
  · rintro h
    rw [h]
    exact ⟨arrowNorm_smul t _, arrowInner_smul_self_pos _, arrowInner_smul_self_neg _⟩
  · rintro ⟨hnorm, hpos, hneg⟩
    rw [smul_eq_mkArrow_head, mkArrow_inj]
    refine ⟨rfl, ?_⟩
    have hnorm_eq : arrowNorm (mkArrow A D) = arrowNorm (mkArrow A (t • mkArrow A B).head) := by
      rw [← smul_eq_mkArrow_head, arrowNorm_smul, hnorm]
    have hinner_eq : arrowInner (mkArrow A D) (mkArrow A (t • mkArrow A B).head) =
        arrowNorm (mkArrow A D) * arrowNorm (mkArrow A (t • mkArrow A B).head) := by
      rw [← smul_eq_mkArrow_head, arrowInner_smul_right, arrowNorm_smul, arrowInner_symm]
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [hneg hlt, abs_of_neg hlt]; ring
      · rw [hpos hgt, abs_of_pos hgt]; ring
    exact eq_of_norm_eq_and_inner_eq hnorm_eq hinner_eq

/-- Associativity of real scalar multiplication on explicit arrows `mkArrow A B`. -/
theorem mul_smul_mkArrow {P : Type*} [ScalarArrowSpace P] (s t : ℝ) (A B : P) :
    (s * t) • mkArrow A B = s • (t • mkArrow A B) := by
  by_cases hAB : A = B
  · subst hAB; simp
  · by_cases hs : s = 0
    · subst hs
      rw [zero_mul, zero_smul_mkArrow, zero_smul_arrow, smul_tail_eq, mkArrow_tail]
    · by_cases ht : t = 0
      · subst ht; simp
      · rw [smul_eq_mkArrow_head (s * t) A B]
        have h_rhs : s • (t • mkArrow A B) = mkArrow A (s • (t • mkArrow A B)).head := by
          ext <;> simp
        rw [h_rhs, mkArrow_inj]
        refine ⟨rfl, ?_⟩
        have hnorm : arrowNorm (mkArrow A ((s * t) • mkArrow A B).head) =
            arrowNorm (mkArrow A (s • (t • mkArrow A B)).head) := by
          rw [← smul_eq_mkArrow_head, ← h_rhs, arrowNorm_smul, arrowNorm_smul, arrowNorm_smul,
            abs_mul, mul_assoc]
        have hinner : arrowInner (mkArrow A ((s * t) • mkArrow A B).head)
              (mkArrow A (s • (t • mkArrow A B)).head) =
            arrowNorm (mkArrow A ((s * t) • mkArrow A B).head) *
              arrowNorm (mkArrow A (s • (t • mkArrow A B)).head) := by
          rw [← smul_eq_mkArrow_head, ← h_rhs, arrowInner_smul_left, arrowInner_smul_right,
            arrowInner_smul_right, arrowNorm_smul, arrowNorm_smul, arrowNorm_smul,
            ← arrowNorm_mul_self (mkArrow A B)]
          have habs : |s * t| * (|s| * |t|) = (s * t) * (s * t) := by
            rw [abs_mul, ← sq (|s| * |t|), ← abs_mul, sq_abs, sq]
          calc
            s * t * (s * (t * (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B))))
              = (s * t) * (s * t) * (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B)) := by ring
            _ = |s * t| * (|s| * |t|) *
                (arrowNorm (mkArrow A B) * arrowNorm (mkArrow A B)) := by rw [habs]
            _ = |s * t| * arrowNorm (mkArrow A B) *
                (|s| * (|t| * arrowNorm (mkArrow A B))) := by ring
        exact eq_of_norm_eq_and_inner_eq hnorm hinner

/-- Associativity of real scalar multiplication on arbitrary arrows in a `ScalarArrowSpace`. -/
theorem mul_smul_arrow {P : Type*} [ScalarArrowSpace P] (s t : ℝ) (u : Arrow P) :
    (s * t) • u = s • (t • u) :=
  mul_smul_mkArrow s t u.tail u.head

/-- Given an arrow `mkArrow A B`, `mkArrow A A` is the unique arrow composable on the left with
`mkArrow A B` that acts as a left additive identity. -/
theorem existsUnique_left_add_id {P : Type*} (A B : P) :
    ∃! u : Arrow P, ∃ h : u.Composable (mkArrow A B),
      Arrow.add u (mkArrow A B) h = mkArrow A B := by
  refine ⟨mkArrow A A, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨C, D⟩ ⟨hcomp, hsum⟩
  simp only [composable_iff, mkArrow_tail] at hcomp
  subst hcomp
  have hC := congrArg Arrow.tail hsum
  simp only [add_tail, mkArrow_tail] at hC
  subst hC
  rfl

/-- Given an arrow `mkArrow A B`, `mkArrow B B` is the unique arrow composable on the right with
`mkArrow A B` that acts as a right additive identity. -/
theorem existsUnique_right_add_id {P : Type*} (A B : P) :
    ∃! u : Arrow P, ∃ h : (mkArrow A B).Composable u,
      Arrow.add (mkArrow A B) u h = mkArrow A B := by
  refine ⟨mkArrow B B, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨C, D⟩ ⟨hcomp, hsum⟩
  simp only [composable_iff, mkArrow_head] at hcomp
  subst hcomp
  have hD := congrArg Arrow.head hsum
  simp only [add_head, mkArrow_head] at hD
  subst hD
  rfl

/-- Characterization of left additive identities for `Option`-valued arrow addition. -/
theorem add?_eq_self_left_iff {P : Type*} (u v : Arrow P) :
    u.add? v = some v ↔ u = mkArrow v.tail v.tail := by
  rw [add?_eq_some_iff]
  rcases u with ⟨C, D⟩
  rcases v with ⟨A, B⟩
  constructor
  · rintro ⟨hDA, hEq⟩
    cases hDA
    have hAC := congrArg Arrow.tail hEq
    cases hAC
    rfl
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

/-- Characterization of right additive identities for `Option`-valued arrow addition. -/
theorem add?_eq_self_right_iff {P : Type*} (u v : Arrow P) :
    v.add? u = some v ↔ u = mkArrow v.head v.head := by
  rw [add?_eq_some_iff]
  rcases u with ⟨C, D⟩
  rcases v with ⟨A, B⟩
  constructor
  · rintro ⟨hBC, hEq⟩
    cases hBC
    have hBD := congrArg Arrow.head hEq
    cases hBD
    rfl
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

/-- Given `mkArrow A B`, `mkArrow B A` is the unique arrow composable on the right with
`mkArrow A B` whose sum equals the degenerate arrow `mkArrow A A`. -/
theorem existsUnique_right_add_inv {P : Type*} (A B : P) :
    ∃! u : Arrow P, ∃ h : (mkArrow A B).Composable u,
      Arrow.add (mkArrow A B) u h = mkArrow A A := by
  refine ⟨mkArrow B A, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨C, D⟩ ⟨hcomp, hsum⟩
  simp only [composable_iff, mkArrow_head] at hcomp
  subst hcomp
  have hD := congrArg Arrow.head hsum
  simp only [add_head, mkArrow_head] at hD
  subst hD
  rfl

/-- Given `mkArrow A B`, `mkArrow B A` is the unique arrow composable on the left with
`mkArrow A B` whose sum equals the degenerate arrow `mkArrow B B`. -/
theorem existsUnique_left_add_inv {P : Type*} (A B : P) :
    ∃! u : Arrow P, ∃ h : u.Composable (mkArrow A B),
      Arrow.add u (mkArrow A B) h = mkArrow B B := by
  refine ⟨mkArrow B A, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨C, D⟩ ⟨hcomp, hsum⟩
  simp only [composable_iff, mkArrow_tail] at hcomp
  subst hcomp
  have hC := congrArg Arrow.tail hsum
  simp only [add_tail, mkArrow_tail] at hC
  subst hC
  rfl

/-- Characterization of right additive inverses for `Option`-valued arrow addition. -/
theorem add?_eq_mkArrow_tail_iff {P : Type*} (A B : P) (u : Arrow P) :
    (mkArrow A B).add? u = some (mkArrow A A) ↔ u = mkArrow B A := by
  rw [add?_eq_some_iff]
  rcases u with ⟨C, D⟩
  constructor
  · rintro ⟨hBC, hEq⟩
    cases hBC
    have hAD : A = D := congrArg Arrow.head hEq
    cases hAD
    rfl
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

/-- Scaling any degenerate arrow `mkArrow A A` by a real scalar `s` returns `mkArrow A A`. -/
theorem smul_mkArrow_self_eq {P : Type*} [ScalarArrowSpace P] (s : ℝ) (A : P) :
    s • mkArrow A A = mkArrow A A :=
  smul_mkArrow_self s A

/-- Scaling any arrow `mkArrow A B` by `1` leaves `mkArrow A B` unchanged. -/
theorem one_smul_mkArrow {P : Type*} [ScalarArrowSpace P] (A B : P) :
    (1 : ℝ) • mkArrow A B = mkArrow A B := by
  by_cases hAB : A = B
  · subst hAB; simp
  · rw [smul_eq_mkArrow_head (1 : ℝ) A B, mkArrow_inj]
    refine ⟨rfl, (eq_of_norm_eq_and_inner_eq (A := A) ?_ ?_).symm⟩
    · rw [← smul_eq_mkArrow_head, arrowNorm_smul, abs_one, one_mul]
    · rw [← smul_eq_mkArrow_head, arrowInner_smul_right, arrowNorm_smul, abs_one, one_mul,
        one_mul, arrowNorm_mul_self]

/-- Scaling any arrow `u` by `1` returns `u`. -/
theorem one_smul_arrow {P : Type*} [ScalarArrowSpace P] (u : Arrow P) : (1 : ℝ) • u = u :=
  one_smul_mkArrow u.tail u.head

/-- Canonical multiplicative action of `ℝ` on `Arrow P` in any `ScalarArrowSpace`. -/
instance instMulActionRealArrow {P : Type*} [ScalarArrowSpace P] : MulAction ℝ (Arrow P) where
  one_smul := one_smul_arrow
  mul_smul := mul_smul_arrow

/-- Scaling any arrow `mkArrow A B` by `0` yields the degenerate arrow `mkArrow A A`. -/
theorem zero_smul_mkArrow_eq {P : Type*} [ScalarArrowSpace P] (A B : P) :
    (0 : ℝ) • mkArrow A B = mkArrow A A :=
  zero_smul_mkArrow A B

/-- Scaling `mkArrow A B` yields `mkArrow A A` if and only if `s = 0` or `A = B`. -/
@[simp] theorem smul_eq_mkArrow_self_iff {P : Type*} [ScalarArrowSpace P] (s : ℝ) (A B : P) :
    s • mkArrow A B = mkArrow A A ↔ s = 0 ∨ A = B := by
  by_cases hAB : A = B
  · subst hAB; simp
  · rw [smul_eq_mkArrow_head s A B, mkArrow_inj]
    simp [smul_head_eq_tail_iff hAB, hAB]

end Papers.arxiv_2201_09991
end
