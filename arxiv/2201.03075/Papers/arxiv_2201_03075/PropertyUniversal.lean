module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Talal H. Alrawajfeh, "A Logical Analysis of Universal Properties", arXiv:2201.03075v2
(submitted 2022-01-09, updated 2022-02-14), https://arxiv.org/abs/2201.03075. Original paper
copyright (c) 2022 Talal H. Alrawajfeh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2201_03075.Defs

/-!
# A Logical Analysis of Universal Properties: Property-Based Universality

Formalization of property-induced relations, binary product fan predicates, unamended and repaired
predicate-UMP characterizations, counterexamples to the unamended converses, and optimization
(greatest/least feasible element) interpretations for Talal H. Alrawajfeh,
*"A Logical Analysis of Universal Properties"* (`arXiv:2201.03075v2`, submitted `2022-01-09`,
updated `2022-02-14`, https://arxiv.org/abs/2201.03075).

## Main declarations

- Predicate universality vs. preorder relation universality:
  `Papers.arxiv_2201_03075.isPredUniversal_iff_and_isPreorderRelUniversal`.
- Binary product fan triple predicate and conversion to `CategoryTheory.Limits.BinaryFan`:
  `Papers.arxiv_2201_03075.isProductFanTriple`, `Papers.arxiv_2201_03075.isProductFanTriple_def`,
  `Papers.arxiv_2201_03075.isProductFanTriple_iff`,
  `Papers.arxiv_2201_03075.propRelBoth_isProductFanTriple_iff`,
  `Papers.arxiv_2201_03075.productFanTripleToBinaryFan`,
  `Papers.arxiv_2201_03075.productFanTripleToBinaryFan_def`,
  `Papers.arxiv_2201_03075.productFanTripleToBinaryFan_pt`,
  `Papers.arxiv_2201_03075.productFanTripleToBinaryFan_fst`,
  `Papers.arxiv_2201_03075.productFanTripleToBinaryFan_snd`.
- Unamended predicate-UMP implications, exact characterizations, and counterexamples:
  `Papers.arxiv_2201_03075.isPredUMPUnamended_implies_forall_le`,
  `Papers.arxiv_2201_03075.isPredUMPDualUnamended_implies_forall_ge`,
  `Papers.arxiv_2201_03075.isPredUMPUnamended_iff_forall_le_and_off_pred`,
  `Papers.arxiv_2201_03075.isPredUMPDualUnamended_iff_forall_ge_and_off_pred`,
  `Papers.arxiv_2201_03075.fin2_counterexample_isPredUMPUnamended`,
  `Papers.arxiv_2201_03075.fin2_counterexample_isPredUMPDualUnamended`,
  `Papers.arxiv_2201_03075.real_counterexample_isPredUMPUnamended`.
- Repaired predicate-UMP equivalence (primal, dual, and `OrderDual` transfer):
  `Papers.arxiv_2201_03075.isPredUMP_iff_forall_le`,
  `Papers.arxiv_2201_03075.isPredUMPDual_iff_forall_ge`,
  `Papers.arxiv_2201_03075.isPredUMPDual_iff_orderDual`.
- Optimization interpretation and non-degenerate witnesses:
  `Papers.arxiv_2201_03075.isPredUMP_iff_isGreatest`,
  `Papers.arxiv_2201_03075.isPredUMPDual_iff_isLeast`,
  `Papers.arxiv_2201_03075.real_interval_witness_isPredUMP`,
  `Papers.arxiv_2201_03075.real_interval_witness_isPredUMPDual`,
  `Papers.arxiv_2201_03075.boolFin2_nonAntisymm_witness_isPredUMP`.

## Source correspondence

- Definition 4.1 (relation to Definition 3.1):
  `Papers.arxiv_2201_03075.isPredUniversal_iff_and_isPreorderRelUniversal`.
- Section 4 product-cone predicate (`P(Y, f, g)` and `Q = P \wedge P`):
  `Papers.arxiv_2201_03075.isProductFanTriple`, `Papers.arxiv_2201_03075.isProductFanTriple_def`,
  `Papers.arxiv_2201_03075.isProductFanTriple_iff`,
  `Papers.arxiv_2201_03075.propRelBoth_isProductFanTriple_iff`,
  `Papers.arxiv_2201_03075.productFanTripleToBinaryFan`.
- Remark 4.2 (unamended implications, characterizations, and counterexamples):
  `Papers.arxiv_2201_03075.isPredUMPUnamended_implies_forall_le`,
  `Papers.arxiv_2201_03075.isPredUMPDualUnamended_implies_forall_ge`,
  `Papers.arxiv_2201_03075.isPredUMPUnamended_iff_forall_le_and_off_pred`,
  `Papers.arxiv_2201_03075.isPredUMPDualUnamended_iff_forall_ge_and_off_pred`,
  `Papers.arxiv_2201_03075.fin2_counterexample_isPredUMPUnamended`,
  `Papers.arxiv_2201_03075.fin2_counterexample_isPredUMPDualUnamended`,
  `Papers.arxiv_2201_03075.real_counterexample_isPredUMPUnamended`.
- Proposition 4.3 (repaired primal/dual equivalences and `OrderDual` symmetry):
  `Papers.arxiv_2201_03075.isPredUMP_iff_forall_le`,
  `Papers.arxiv_2201_03075.isPredUMPDual_iff_forall_ge`,
  `Papers.arxiv_2201_03075.isPredUMPDual_iff_orderDual`.
- Section 4 optimization remark (greatest/least feasible elements and non-antisymmetric preorder):
  `Papers.arxiv_2201_03075.isPredUMP_iff_isGreatest`,
  `Papers.arxiv_2201_03075.isPredUMPDual_iff_isLeast`,
  `Papers.arxiv_2201_03075.real_interval_witness_isPredUMP`,
  `Papers.arxiv_2201_03075.real_interval_witness_isPredUMPDual`,
  `Papers.arxiv_2201_03075.boolFin2_nonAntisymm_witness_isPredUMP`.
-/

public section

namespace Papers.arxiv_2201_03075

universe v u

section PropPredBridge

/-- Predicate-based universality for `P` and `φ` holds if and only if `P u` holds and `u` is
`propRel φ P`-universal with respect to the preorder. -/
theorem isPredUniversal_iff_and_isPreorderRelUniversal {C : Type u} [Preorder C]
    {P : C → Prop} {φ : Prop → Prop → Prop} {u : C} :
    IsPredUniversal P φ u ↔ P u ∧ IsPreorderRelUniversal (propRel φ P) u := by
  rw [isPredUniversal_iff, isPreorderRelUniversal_iff]
  simp only [propRel_iff]

end PropPredBridge

section ProductCone

open CategoryTheory

/-- A triple `(Y, f, g)` in `C × Arrow C × Arrow C` is a product fan over `A` and `B` if both
arrows have domain `Y`, `f` has codomain `A`, and `g` has codomain `B`. -/
def isProductFanTriple {C : Type u} [Category.{v} C] (A B : C)
    (t : C × Arrow C × Arrow C) : Prop :=
  t.2.1.left = t.1 ∧ t.2.2.left = t.1 ∧ t.2.1.right = A ∧ t.2.2.right = B

/-- Definitional formula for `Papers.arxiv_2201_03075.isProductFanTriple`. -/
theorem isProductFanTriple_def {C : Type u} [Category.{v} C] (A B : C)
    (t : C × Arrow C × Arrow C) :
    isProductFanTriple A B t =
      (t.2.1.left = t.1 ∧ t.2.2.left = t.1 ∧ t.2.1.right = A ∧ t.2.2.right = B) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.isProductFanTriple`. -/
@[simp, grind =]
theorem isProductFanTriple_iff {C : Type u} [Category.{v} C] {A B : C}
    {t : C × Arrow C × Arrow C} :
    isProductFanTriple A B t ↔
      t.2.1.left = t.1 ∧ t.2.2.left = t.1 ∧ t.2.1.right = A ∧ t.2.2.right = B :=
  Iff.rfl

/-- Characterization of `propRelBoth (isProductFanTriple A B)` in terms of domain and codomain
equalities for both candidate product fans. -/
theorem propRelBoth_isProductFanTriple_iff {C : Type u} [Category.{v} C] {A B : C}
    {s t : C × Arrow C × Arrow C} :
    propRelBoth (isProductFanTriple A B) s t ↔
      (s.2.1.left = s.1 ∧ s.2.2.left = s.1 ∧ s.2.1.right = A ∧ s.2.2.right = B) ∧
        (t.2.1.left = t.1 ∧ t.2.2.left = t.1 ∧ t.2.1.right = A ∧ t.2.2.right = B) := by
  rw [propRelBoth_iff, isProductFanTriple_iff, isProductFanTriple_iff]

/-- Constructs a `CategoryTheory.Limits.BinaryFan A B` with vertex `t.1` from a proof of
`isProductFanTriple A B t` by transporting domains and codomains along `eqToHom`. -/
@[expose] def productFanTripleToBinaryFan {C : Type u} [Category.{v} C] {A B : C}
    {t : C × Arrow C × Arrow C} (h : isProductFanTriple A B t) :
    Limits.BinaryFan A B :=
  have h' : t.2.1.left = t.1 ∧ t.2.2.left = t.1 ∧ t.2.1.right = A ∧ t.2.2.right = B :=
    isProductFanTriple_iff.mp h
  Limits.BinaryFan.mk
    (eqToHom h'.1.symm ≫ t.2.1.hom ≫ eqToHom h'.2.2.1)
    (eqToHom h'.2.1.symm ≫ t.2.2.hom ≫ eqToHom h'.2.2.2)

/-- Definitional formula for `Papers.arxiv_2201_03075.productFanTripleToBinaryFan`. -/
theorem productFanTripleToBinaryFan_def {C : Type u} [Category.{v} C] {A B : C}
    {t : C × Arrow C × Arrow C} (h : isProductFanTriple A B t) :
    productFanTripleToBinaryFan h =
      Limits.BinaryFan.mk
        (eqToHom (isProductFanTriple_iff.mp h).1.symm ≫ t.2.1.hom ≫
          eqToHom (isProductFanTriple_iff.mp h).2.2.1)
        (eqToHom (isProductFanTriple_iff.mp h).2.1.symm ≫ t.2.2.hom ≫
          eqToHom (isProductFanTriple_iff.mp h).2.2.2) := by
  rfl

/-- The vertex of `productFanTripleToBinaryFan h` is `t.1`. -/
@[simp]
theorem productFanTripleToBinaryFan_pt {C : Type u} [Category.{v} C] {A B : C}
    {t : C × Arrow C × Arrow C} (h : isProductFanTriple A B t) :
    (productFanTripleToBinaryFan h).pt = t.1 :=
  rfl

/-- The first projection of `productFanTripleToBinaryFan h`. -/
@[simp]
theorem productFanTripleToBinaryFan_fst {C : Type u} [Category.{v} C] {A B : C}
    {t : C × Arrow C × Arrow C} (h : isProductFanTriple A B t) :
    (productFanTripleToBinaryFan h).fst =
      eqToHom (isProductFanTriple_iff.mp h).1.symm ≫ t.2.1.hom ≫
        eqToHom (isProductFanTriple_iff.mp h).2.2.1 :=
  rfl

/-- The second projection of `productFanTripleToBinaryFan h`. -/
@[simp]
theorem productFanTripleToBinaryFan_snd {C : Type u} [Category.{v} C] {A B : C}
    {t : C × Arrow C × Arrow C} (h : isProductFanTriple A B t) :
    (productFanTripleToBinaryFan h).snd =
      eqToHom (isProductFanTriple_iff.mp h).2.1.symm ≫ t.2.2.hom ≫
        eqToHom (isProductFanTriple_iff.mp h).2.2.2 :=
  rfl

end ProductCone

section UnamendedUMP

/-- The unamended primal predicate-UMP condition implies `P u` and that `u` bounds all elements
satisfying `P` from above. -/
theorem isPredUMPUnamended_implies_forall_le {C : Type u} [Preorder C] {P : C → Prop} {u : C}
    (h : IsPredUMPUnamended P u) : P u ∧ ∀ x, P x → x ≤ u := by
  rcases isPredUMPUnamended_iff.mp h with ⟨hPu, hle, -⟩
  exact ⟨hPu, fun x hx ↦ hle x ⟨hx, hPu⟩⟩

/-- The unamended dual predicate-UMP condition implies `P u` and that `u` bounds all elements
satisfying `P` from below. -/
theorem isPredUMPDualUnamended_implies_forall_ge {C : Type u} [Preorder C] {P : C → Prop} {u : C}
    (h : IsPredUMPDualUnamended P u) : P u ∧ ∀ x, P x → u ≤ x := by
  rcases isPredUMPDualUnamended_iff.mp h with ⟨hPu, hge, -⟩
  exact ⟨hPu, fun x hx ↦ hge x ⟨hx, hPu⟩⟩

/-- Exact characterization of `Papers.arxiv_2201_03075.IsPredUMPUnamended`: it holds if and only if
`u` satisfies `P`, bounds every `x` satisfying `P` from above, and is `≤`-equivalent to every
`v` not satisfying `P`. -/
theorem isPredUMPUnamended_iff_forall_le_and_off_pred {C : Type u} [Preorder C]
    {P : C → Prop} {u : C} :
    IsPredUMPUnamended P u ↔
      P u ∧ (∀ x, P x → x ≤ u) ∧ ∀ v, ¬ P v → AntisymmRel (· ≤ ·) v u := by
  classical
  rw [isPredUMPUnamended_iff]
  constructor
  · rintro ⟨hPu, hle, huniq⟩
    refine ⟨hPu, fun x hx ↦ hle x ⟨hx, hPu⟩, fun v hnv ↦ ?_⟩
    exact huniq v fun _ ⟨_, hPv⟩ ↦ absurd hPv hnv
  · rintro ⟨hPu, hle, hoff⟩
    refine ⟨hPu, fun x ⟨hx, _⟩ ↦ hle x hx, fun v hv ↦ ?_⟩
    by_cases hPv : P v
    · exact ⟨hle v hPv, hv u ⟨hPu, hPv⟩⟩
    · exact hoff v hPv

/-- Exact characterization of `IsPredUMPDualUnamended`: it holds if and only if
`u` satisfies `P`, bounds every `x` satisfying `P` from below, and is `≤`-equivalent to every
`v` not satisfying `P`. -/
theorem isPredUMPDualUnamended_iff_forall_ge_and_off_pred {C : Type u} [Preorder C]
    {P : C → Prop} {u : C} :
    IsPredUMPDualUnamended P u ↔
      P u ∧ (∀ x, P x → u ≤ x) ∧ ∀ v, ¬ P v → AntisymmRel (· ≤ ·) v u := by
  classical
  rw [isPredUMPDualUnamended_iff]
  constructor
  · rintro ⟨hPu, hge, huniq⟩
    refine ⟨hPu, fun x hx ↦ hge x ⟨hx, hPu⟩, fun v hnv ↦ ?_⟩
    exact huniq v fun _ ⟨_, hPv⟩ ↦ absurd hPv hnv
  · rintro ⟨hPu, hge, hoff⟩
    refine ⟨hPu, fun x ⟨hx, _⟩ ↦ hge x hx, fun v hv ↦ ?_⟩
    by_cases hPv : P v
    · exact ⟨hv u ⟨hPu, hPv⟩, hge v hPv⟩
    · exact hoff v hPv

/-- Counterexample on `Fin 2` refuting the converse of the unamended primal predicate-UMP
implication: `1` is the greatest element satisfying `x = 1`, yet `IsPredUMPUnamended` fails. -/
theorem fin2_counterexample_isPredUMPUnamended :
    (let P : Fin 2 → Prop := fun x ↦ x = 1
    (P 1 ∧ ∀ x, P x → x ≤ 1) ∧ ¬ IsPredUMPUnamended P 1) := by
  refine ⟨⟨rfl, fun x hx ↦ hx ▸ le_rfl⟩, fun h ↦ ?_⟩
  have hoff := (isPredUMPUnamended_iff_forall_le_and_off_pred.mp h).2.2
  have hrel : AntisymmRel (· ≤ ·) (0 : Fin 2) 1 := hoff 0 Fin.zero_ne_one
  have hle : (1 : Fin 2) ≤ 0 := hrel.2
  exact Nat.not_succ_le_zero 0 hle

/-- Counterexample on `Fin 2` refuting the converse of the unamended dual predicate-UMP
implication: `0` is the least element satisfying `x = 0`, yet `IsPredUMPDualUnamended` fails. -/
theorem fin2_counterexample_isPredUMPDualUnamended :
    (let P : Fin 2 → Prop := fun x ↦ x = 0
    (P 0 ∧ ∀ x, P x → 0 ≤ x) ∧ ¬ IsPredUMPDualUnamended P 0) := by
  refine ⟨⟨rfl, fun x hx ↦ hx ▸ le_rfl⟩, fun h ↦ ?_⟩
  have hoff := (isPredUMPDualUnamended_iff_forall_ge_and_off_pred.mp h).2.2
  have hrel : AntisymmRel (· ≤ ·) (1 : Fin 2) 0 := hoff 1 Fin.zero_ne_one.symm
  have hle : (1 : Fin 2) ≤ 0 := hrel.1
  exact Nat.not_succ_le_zero 0 hle

/-- Counterexample on `ℝ` refuting the converse of the unamended primal predicate-UMP
implication: `0` is the greatest element satisfying `x ≤ 0`, yet `IsPredUMPUnamended` fails. -/
theorem real_counterexample_isPredUMPUnamended :
    (let P : ℝ → Prop := fun x ↦ x ≤ 0
    (P 0 ∧ ∀ x, P x → x ≤ 0) ∧ ¬ IsPredUMPUnamended P 0) := by
  refine ⟨⟨le_rfl, fun _ hx ↦ hx⟩, fun h ↦ ?_⟩
  have hoff := (isPredUMPUnamended_iff_forall_le_and_off_pred.mp h).2.2
  have hrel : AntisymmRel (· ≤ ·) (1 : ℝ) 0 := hoff 1 (not_le_of_gt zero_lt_one)
  exact not_le_of_gt zero_lt_one hrel.1

end UnamendedUMP

section RepairedUMP

/-- An element `u` satisfies the guarded primal predicate-UMP condition `IsPredUMP P u` if and
only if `P u` holds and `x ≤ u` for every `x` satisfying `P`. -/
theorem isPredUMP_iff_forall_le {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMP P u ↔ P u ∧ ∀ x, P x → x ≤ u := by
  rw [isPredUMP_iff]
  constructor
  · rintro ⟨hPu, hle, -⟩
    exact ⟨hPu, fun x hx ↦ hle x ⟨hx, hPu⟩⟩
  · rintro ⟨hPu, hle⟩
    exact ⟨hPu, fun x ⟨hx, _⟩ ↦ hle x hx, fun v hPv hv ↦ ⟨hle v hPv, hv u ⟨hPu, hPv⟩⟩⟩

/-- An element `u` satisfies the guarded dual predicate-UMP condition `IsPredUMPDual P u` if and
only if `P u` holds and `u ≤ x` for every `x` satisfying `P`. -/
theorem isPredUMPDual_iff_forall_ge {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMPDual P u ↔ P u ∧ ∀ x, P x → u ≤ x := by
  rw [isPredUMPDual_iff]
  constructor
  · rintro ⟨hPu, hge, -⟩
    exact ⟨hPu, fun x hx ↦ hge x ⟨hx, hPu⟩⟩
  · rintro ⟨hPu, hge⟩
    exact ⟨hPu, fun x ⟨hx, _⟩ ↦ hge x hx, fun v hPv hv ↦ ⟨hv u ⟨hPu, hPv⟩, hge v hPv⟩⟩

/-- Order-dual equivalence between `Papers.arxiv_2201_03075.IsPredUMPDual` on `C` and
`Papers.arxiv_2201_03075.IsPredUMP` on `Cᵒᵈ`. -/
theorem isPredUMPDual_iff_orderDual {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMPDual P u ↔
      IsPredUMP (C := Cᵒᵈ) (fun x ↦ P (OrderDual.ofDual x)) (OrderDual.toDual u) := by
  rw [isPredUMPDual_iff_forall_ge, isPredUMP_iff_forall_le]
  constructor
  · rintro ⟨hPu, hge⟩
    exact ⟨hPu, fun x hx ↦ hge (OrderDual.ofDual x) hx⟩
  · rintro ⟨hPu, hle⟩
    exact ⟨hPu, fun x hx ↦ hle (OrderDual.toDual x) hx⟩

end RepairedUMP

section OptimizationInterpretation

/-- A preorder element `u` satisfies `IsPredUMP P u` if and only if `u` is a greatest element
of `{x | P x}`. -/
theorem isPredUMP_iff_isGreatest {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMP P u ↔ IsGreatest {x | P x} u := by
  rw [isPredUMP_iff_forall_le]
  rfl

/-- A preorder element `u` satisfies `IsPredUMPDual P u` if and only if `u` is a least element
of `{x | P x}`. -/
theorem isPredUMPDual_iff_isLeast {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMPDual P u ↔ IsLeast {x | P x} u := by
  rw [isPredUMPDual_iff_forall_ge]
  rfl

/-- Non-degenerate real-interval witness for `IsPredUMP`: `1` satisfies `IsPredUMP` and is a
greatest element, but not a least element, of `{x : ℝ | x ≤ 1}`. -/
theorem real_interval_witness_isPredUMP :
    IsPredUMP (fun x : ℝ ↦ x ≤ 1) 1 ∧ IsGreatest {x : ℝ | x ≤ 1} 1 ∧
      ¬ IsLeast {x : ℝ | x ≤ 1} 1 := by
  have hump : IsPredUMP (fun x : ℝ ↦ x ≤ 1) 1 :=
    isPredUMP_iff_forall_le.mpr ⟨le_rfl, fun _ hx ↦ hx⟩
  refine ⟨hump, isPredUMP_iff_isGreatest.mp hump, fun hleast ↦ ?_⟩
  have hle : (1 : ℝ) ≤ 0 := hleast.2 zero_le_one
  exact not_le_of_gt zero_lt_one hle

/-- Non-degenerate real-interval witness for `IsPredUMPDual`: `0` satisfies `IsPredUMPDual` and
is a least element, but not a greatest element, of `{x : ℝ | 0 ≤ x}`. -/
theorem real_interval_witness_isPredUMPDual :
    IsPredUMPDual (fun x : ℝ ↦ 0 ≤ x) 0 ∧ IsLeast {x : ℝ | 0 ≤ x} 0 ∧
      ¬ IsGreatest {x : ℝ | 0 ≤ x} 0 := by
  have hump : IsPredUMPDual (fun x : ℝ ↦ 0 ≤ x) 0 :=
    isPredUMPDual_iff_forall_ge.mpr ⟨le_rfl, fun _ hx ↦ hx⟩
  refine ⟨hump, isPredUMPDual_iff_isLeast.mp hump, fun hgreat ↦ ?_⟩
  have hle : (1 : ℝ) ≤ 0 := hgreat.2 zero_le_one
  exact not_le_of_gt zero_lt_one hle

/-- Non-antisymmetric preorder witness showing that distinct elements `(false, 1)` and
`(true, 1)` of `Bool × Fin 2` (ordered via `Preorder.lift Prod.snd`) both satisfy
`IsPredUMP (fun x ↦ x.2 = 1)` and are `≤`-equivalent without being equal. -/
theorem boolFin2_nonAntisymm_witness_isPredUMP :
    (let inst : Preorder (Bool × Fin 2) := Preorder.lift (Prod.snd : Bool × Fin 2 → Fin 2)
    let P : Bool × Fin 2 → Prop := fun x ↦ x.2 = 1
    (false, (1 : Fin 2)) ≠ (true, (1 : Fin 2)) ∧
      @IsPredUMP (Bool × Fin 2) inst P (false, (1 : Fin 2)) ∧
      @IsPredUMP (Bool × Fin 2) inst P (true, (1 : Fin 2)) ∧
      @AntisymmRel (Bool × Fin 2) inst.le (false, (1 : Fin 2)) (true, (1 : Fin 2))) := by
  intro inst P
  have hle : ∀ x : Bool × Fin 2, P x → @LE.le (Bool × Fin 2) inst.toLE x (false, (1 : Fin 2)) :=
    fun x hx ↦ show x.2 ≤ (1 : Fin 2) from hx ▸ le_rfl
  have hle' : ∀ x : Bool × Fin 2, P x → @LE.le (Bool × Fin 2) inst.toLE x (true, (1 : Fin 2)) :=
    fun x hx ↦ show x.2 ≤ (1 : Fin 2) from hx ▸ le_rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact (@isPredUMP_iff_forall_le (Bool × Fin 2) inst P (false, (1 : Fin 2))).mpr ⟨rfl, hle⟩
  · exact (@isPredUMP_iff_forall_le (Bool × Fin 2) inst P (true, (1 : Fin 2))).mpr ⟨rfl, hle'⟩
  · exact ⟨show (1 : Fin 2) ≤ 1 from le_rfl, show (1 : Fin 2) ≤ 1 from le_rfl⟩

end OptimizationInterpretation

end Papers.arxiv_2201_03075
