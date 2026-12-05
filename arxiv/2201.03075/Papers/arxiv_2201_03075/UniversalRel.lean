module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Talal H. Alrawajfeh, "A Logical Analysis of Universal Properties", arXiv:2201.03075v2
(submitted 2022-01-09, updated 2022-02-14), https://arxiv.org/abs/2201.03075. Original paper
copyright (c) 2022 Talal H. Alrawajfeh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.Data.PNat.Defs
public import Papers.arxiv_2201_03075.Defs

/-!
# A Logical Analysis of Universal Properties: Relation-Based Universality

Formalization of Sections 1–2 of Talal H. Alrawajfeh, *"A Logical Analysis of Universal
Properties"* (`arXiv:2201.03075v2`, submitted `2022-01-09`, updated `2022-02-14`,
https://arxiv.org/abs/2201.03075).

This module establishes the relation-based universal property characterizations and counterexamples
for:
- binary products (`CategoryTheory.Limits.BinaryFan`) and uniqueness up to unique isomorphism;
- equality universality on `ℕ+` and `ℕ` under strict (`>`) and non-strict (`≥`) order relations;
- propositional universality up to logical equivalence (`↔`) versus implication (`→` and `←`);
- categorical and group-theoretic universality up to isomorphism versus unique incoming/outgoing
  morphisms.

## Main declarations

- Equality universality on `ℕ+` and `ℕ`: `Papers.arxiv_2201_03075.not_isEqUniversal_gt_pnat`,
  `Papers.arxiv_2201_03075.not_isEqUniversal_gt_one_pnat`,
  `Papers.arxiv_2201_03075.not_isEqUniversal_gt_nat`,
  `Papers.arxiv_2201_03075.isEqUniversal_ge_pnat`,
  `Papers.arxiv_2201_03075.isEqUniversal_ge_pnat_iff`,
  `Papers.arxiv_2201_03075.isEqUniversal_ge_nat`.
- Propositional logic characterizations and counterexamples:
  `Papers.arxiv_2201_03075.isPropEquivUniversal_implies_impl`,
  `Papers.arxiv_2201_03075.isPropEquivUniversal_implies_dualImpl`,
  `Papers.arxiv_2201_03075.isPropEquivUniversal_iff_impl_and_dualImpl`,
  `Papers.arxiv_2201_03075.iff_of_isPropImplUniversal`,
  `Papers.arxiv_2201_03075.iff_of_isPropDualImplUniversal`,
  `Papers.arxiv_2201_03075.prop_counterexample_impl_not_equiv`,
  `Papers.arxiv_2201_03075.prop_counterexample_dualImpl_not_equiv`.
- Category theory and `GrpCat` characterizations and counterexamples:
  `Papers.arxiv_2201_03075.exists_unique_iso_of_isCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.uniqueIso_of_isCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.uniqueIso_of_isCatDualUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.isCatIsoUniversal_of_isCatUniqueArrowUniversal_of_all`,
  `Papers.arxiv_2201_03075.grpCat_counterexample_uniqueArrow_not_iso`,
  `Papers.arxiv_2201_03075.grpCat_counterexample_iso_not_uniqueArrow`.
- Binary product universal mapping property and unique isomorphism:
  `Papers.arxiv_2201_03075.binaryFan_isLimit_iff_isCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.binaryFan_isLimit_iff_existsUnique_hom`,
  `Papers.arxiv_2201_03075.binaryFan_uniqueIso_of_isLimit`,
  `Papers.arxiv_2201_03075.binaryFan_iso_conePoint_unique_of_isLimit`.

## Source correspondence

- Section 1 (Binary product UMP and unique isomorphism):
  `Papers.arxiv_2201_03075.binaryFan_isLimit_iff_isCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.binaryFan_isLimit_iff_existsUnique_hom`,
  `Papers.arxiv_2201_03075.binaryFan_uniqueIso_of_isLimit`,
  `Papers.arxiv_2201_03075.binaryFan_iso_conePoint_unique_of_isLimit`.
- Definition 2.1 (`ℕ`/`ℕ+` order example):
  `Papers.arxiv_2201_03075.not_isEqUniversal_gt_pnat`,
  `Papers.arxiv_2201_03075.not_isEqUniversal_gt_one_pnat`,
  `Papers.arxiv_2201_03075.not_isEqUniversal_gt_nat`,
  `Papers.arxiv_2201_03075.isEqUniversal_ge_pnat`,
  `Papers.arxiv_2201_03075.isEqUniversal_ge_pnat_iff`,
  `Papers.arxiv_2201_03075.isEqUniversal_ge_nat`.
- Equations (1) and (2):
  `Papers.arxiv_2201_03075.isPropEquivUniversal_implies_impl`,
  `Papers.arxiv_2201_03075.isPropEquivUniversal_implies_dualImpl`,
  `Papers.arxiv_2201_03075.isPropEquivUniversal_iff_impl_and_dualImpl`,
  `Papers.arxiv_2201_03075.iff_of_isPropImplUniversal`,
  `Papers.arxiv_2201_03075.iff_of_isPropDualImplUniversal`,
  `Papers.arxiv_2201_03075.prop_counterexample_impl_not_equiv`,
  `Papers.arxiv_2201_03075.prop_counterexample_dualImpl_not_equiv`.
- Equations (3) and (4):
  `Papers.arxiv_2201_03075.exists_unique_iso_of_isCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.uniqueIso_of_isCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.uniqueIso_of_isCatDualUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.isCatIsoUniversal_of_isCatUniqueArrowUniversal_of_all`,
  `Papers.arxiv_2201_03075.grpCat_counterexample_uniqueArrow_not_iso`,
  `Papers.arxiv_2201_03075.grpCat_counterexample_iso_not_uniqueArrow`.
-/

public section

namespace Papers.arxiv_2201_03075

universe v u

section NatOrderExample

/-- No positive natural number `u` is `R`-universal for the strict order `R(a, b) := a > b`,
since `u > u` fails at `x = u`. -/
theorem not_isEqUniversal_gt_pnat (u : ℕ+) : ¬ IsEqUniversal (fun a b : ℕ+ ↦ a > b) u := by
  rw [isEqUniversal_iff]
  exact fun ⟨hu, _⟩ ↦ lt_irrefl u (hu u)

/-- In particular, `1 : ℕ+` is not `R`-universal for `R(a, b) := a > b`. -/
theorem not_isEqUniversal_gt_one_pnat : ¬ IsEqUniversal (fun a b : ℕ+ ↦ a > b) (1 : ℕ+) :=
  not_isEqUniversal_gt_pnat 1

/-- No natural number `u : ℕ` is `R`-universal for the strict order `R(a, b) := a > b`. -/
theorem not_isEqUniversal_gt_nat (u : ℕ) : ¬ IsEqUniversal (fun a b : ℕ ↦ a > b) u := by
  rw [isEqUniversal_iff]
  exact fun ⟨hu, _⟩ ↦ lt_irrefl u (hu u)

/-- `1 : ℕ+` is `R`-universal for the non-strict order `R(a, b) := a ≥ b`. -/
theorem isEqUniversal_ge_pnat : IsEqUniversal (fun a b : ℕ+ ↦ a ≥ b) (1 : ℕ+) := by
  rw [isEqUniversal_iff]
  refine ⟨fun x ↦ (PNat.coe_le_coe 1 x).mp x.pos, fun v hv ↦ ?_⟩
  exact le_antisymm (hv 1) ((PNat.coe_le_coe 1 v).mp v.pos)

/-- An element `u : ℕ+` is `R`-universal for `R(a, b) := a ≥ b` if and only if `u = 1`. -/
theorem isEqUniversal_ge_pnat_iff (u : ℕ+) :
    IsEqUniversal (fun a b : ℕ+ ↦ a ≥ b) u ↔ u = 1 := by
  constructor
  · intro hu
    rw [isEqUniversal_iff] at hu
    exact le_antisymm (hu.1 1) ((PNat.coe_le_coe 1 u).mp u.pos)
  · rintro rfl
    exact isEqUniversal_ge_pnat

/-- On `ℕ`, `0` is `R`-universal for the non-strict order `R(a, b) := a ≥ b`. -/
theorem isEqUniversal_ge_nat : IsEqUniversal (fun a b : ℕ ↦ a ≥ b) (0 : ℕ) := by
  rw [isEqUniversal_iff]
  exact ⟨fun x ↦ Nat.zero_le x, fun v hv ↦ Nat.eq_zero_of_le_zero (hv 0)⟩

end NatOrderExample

section PropUniversalExamples

/-- Universality with respect to logical equivalence implies universality with respect to forward
implication. -/
theorem isPropEquivUniversal_implies_impl {R : Prop → Prop → Prop} {u : Prop}
    (h : IsPropEquivUniversal R u) : IsPropImplUniversal R u := by
  rw [isPropEquivUniversal_iff] at h
  rw [isPropImplUniversal_iff]
  exact ⟨h.1, fun v hv ↦ (h.2 v hv).mp⟩

/-- Universality with respect to logical equivalence implies universality with respect to reverse
implication. -/
theorem isPropEquivUniversal_implies_dualImpl {R : Prop → Prop → Prop} {u : Prop}
    (h : IsPropEquivUniversal R u) : IsPropDualImplUniversal R u := by
  rw [isPropEquivUniversal_iff] at h
  rw [isPropDualImplUniversal_iff]
  exact ⟨h.1, fun v hv ↦ (h.2 v hv).mpr⟩

/-- A proposition `u` is `R`-universal with respect to logical equivalence if and only if it is
`R`-universal with respect to both forward and reverse implication. -/
theorem isPropEquivUniversal_iff_impl_and_dualImpl {R : Prop → Prop → Prop} {u : Prop} :
    IsPropEquivUniversal R u ↔ IsPropImplUniversal R u ∧ IsPropDualImplUniversal R u := by
  constructor
  · intro h
    exact ⟨isPropEquivUniversal_implies_impl h, isPropEquivUniversal_implies_dualImpl h⟩
  · rintro ⟨hi, hd⟩
    rw [isPropImplUniversal_iff] at hi
    rw [isPropDualImplUniversal_iff] at hd
    rw [isPropEquivUniversal_iff]
    exact ⟨hi.1, fun v hv ↦ ⟨hi.2 v hv, hd.2 v hv⟩⟩

/-- Any two propositions that are `R`-universal with respect to forward implication are logically
equivalent. -/
theorem iff_of_isPropImplUniversal {R : Prop → Prop → Prop} {u₁ u₂ : Prop}
    (h₁ : IsPropImplUniversal R u₁) (h₂ : IsPropImplUniversal R u₂) : u₁ ↔ u₂ := by
  rw [isPropImplUniversal_iff] at h₁ h₂
  exact ⟨h₂.2 u₁ h₁.1, h₁.2 u₂ h₂.1⟩

/-- Any two propositions that are `R`-universal with respect to reverse implication are logically
equivalent. -/
theorem iff_of_isPropDualImplUniversal {R : Prop → Prop → Prop} {u₁ u₂ : Prop}
    (h₁ : IsPropDualImplUniversal R u₁) (h₂ : IsPropDualImplUniversal R u₂) : u₁ ↔ u₂ := by
  rw [isPropDualImplUniversal_iff] at h₁ h₂
  exact ⟨h₁.2 u₂ h₂.1, h₂.2 u₁ h₁.1⟩

/-- Under `R(a, b) := True`, `True` is `R`-universal with respect to forward implication, but not
with respect to logical equivalence. -/
theorem prop_counterexample_impl_not_equiv :
    IsPropImplUniversal (fun _ _ : Prop ↦ True) True ∧
      ¬ IsPropEquivUniversal (fun _ _ : Prop ↦ True) True := by
  rw [isPropImplUniversal_iff, isPropEquivUniversal_iff]
  refine ⟨⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial⟩, fun ⟨_, h⟩ ↦ ?_⟩
  exact (h False (fun _ ↦ trivial)).mpr trivial

/-- Under `R(a, b) := True`, `False` is `R`-universal with respect to reverse implication, but not
with respect to logical equivalence. -/
theorem prop_counterexample_dualImpl_not_equiv :
    IsPropDualImplUniversal (fun _ _ : Prop ↦ True) False ∧
      ¬ IsPropEquivUniversal (fun _ _ : Prop ↦ True) False := by
  rw [isPropDualImplUniversal_iff, isPropEquivUniversal_iff]
  refine ⟨⟨fun _ ↦ trivial, fun _ _ h ↦ h.elim⟩, fun ⟨_, h⟩ ↦ ?_⟩
  exact (h True (fun _ ↦ trivial)).mp trivial

end PropUniversalExamples

section CategoryAndGroup

open CategoryTheory

/-- Any two objects `u₁` and `u₂` that are `R`-universal with respect to a unique incoming morphism
admit a unique isomorphism `u₁ ≅ u₂`. -/
theorem exists_unique_iso_of_isCatUniqueArrowUniversal {C : Type u} [Category.{v} C]
    {R : C → C → Prop} {u₁ u₂ : C}
    (h₁ : IsCatUniqueArrowUniversal R u₁) (h₂ : IsCatUniqueArrowUniversal R u₂) :
    ∃ e : u₁ ≅ u₂, ∀ e' : u₁ ≅ u₂, e' = e := by
  rw [isCatUniqueArrowUniversal_iff] at h₁ h₂
  obtain ⟨f, hf⟩ := h₂.2 u₁ h₁.1
  obtain ⟨g, _⟩ := h₁.2 u₂ h₂.1
  obtain ⟨_, hid₁⟩ := h₁.2 u₁ h₁.1
  obtain ⟨_, hid₂⟩ := h₂.2 u₂ h₂.1
  refine ⟨⟨f, g, (hid₁ _).trans (hid₁ _).symm, (hid₂ _).trans (hid₂ _).symm⟩, ?_⟩
  exact fun e' ↦ Iso.ext (hf e'.hom)

/-- If `u₁` and `u₂` are both `R`-universal with respect to a unique incoming morphism, then
`Unique (u₁ ≅ u₂)` is inhabited. -/
theorem uniqueIso_of_isCatUniqueArrowUniversal {C : Type u} [Category.{v} C]
    {R : C → C → Prop} {u₁ u₂ : C}
    (h₁ : IsCatUniqueArrowUniversal R u₁) (h₂ : IsCatUniqueArrowUniversal R u₂) :
    Nonempty (Unique (u₁ ≅ u₂)) := by
  obtain ⟨e, he⟩ := exists_unique_iso_of_isCatUniqueArrowUniversal h₁ h₂
  exact ⟨{ default := e, uniq := he }⟩

/-- If `u₁` and `u₂` are both `R`-universal with respect to a unique outgoing morphism, then
`Unique (u₁ ≅ u₂)` is inhabited. -/
theorem uniqueIso_of_isCatDualUniqueArrowUniversal {C : Type u} [Category.{v} C]
    {R : C → C → Prop} {u₁ u₂ : C}
    (h₁ : IsCatDualUniqueArrowUniversal R u₁) (h₂ : IsCatDualUniqueArrowUniversal R u₂) :
    Nonempty (Unique (u₁ ≅ u₂)) := by
  rw [isCatDualUniqueArrowUniversal_iff] at h₁ h₂
  obtain ⟨f, hf⟩ := h₁.2 u₂ h₂.1
  obtain ⟨g, _⟩ := h₂.2 u₁ h₁.1
  obtain ⟨_, hid₁⟩ := h₁.2 u₁ h₁.1
  obtain ⟨_, hid₂⟩ := h₂.2 u₂ h₂.1
  let e : u₁ ≅ u₂ := ⟨f, g, (hid₁ _).trans (hid₁ _).symm, (hid₂ _).trans (hid₂ _).symm⟩
  exact ⟨{ default := e, uniq := fun e' ↦ Iso.ext (hf e'.hom) }⟩

/-- If every pair of objects satisfying `∀ x, R x _` admits a unique morphism between them, then
`IsCatUniqueArrowUniversal R u` implies `IsCatIsoUniversal R u`. -/
theorem isCatIsoUniversal_of_isCatUniqueArrowUniversal_of_all {C : Type u} [Category.{v} C]
    {R : C → C → Prop} {u : C}
    (hall : ∀ v w : C, (∀ x, R x v) → (∀ x, R x w) → ∃ m : v ⟶ w, ∀ m' : v ⟶ w, m' = m)
    (hu : IsCatUniqueArrowUniversal R u) : IsCatIsoUniversal R u := by
  rw [isCatIsoUniversal_iff]
  refine ⟨(isCatUniqueArrowUniversal_iff.mp hu).1, fun v hv ↦ ?_⟩
  have hv_univ : IsCatUniqueArrowUniversal R v :=
    isCatUniqueArrowUniversal_iff.mpr ⟨hv, fun w hw ↦ hall w v hw hv⟩
  obtain ⟨e⟩ := uniqueIso_of_isCatUniqueArrowUniversal hv_univ hu
  exact ⟨e.default⟩

/-- In `GrpCat.{0}`, under `R(a, b) := True`, the trivial group `GrpCat.of PUnit` is
`R`-universal with respect to a unique incoming morphism, yet is not `R`-universal up to
isomorphism (refuted at `GrpCat.of (Multiplicative ℤ)`). -/
theorem grpCat_counterexample_uniqueArrow_not_iso :
    IsCatUniqueArrowUniversal (fun _ _ : GrpCat.{0} ↦ True) (GrpCat.of PUnit) ∧
      ¬ IsCatIsoUniversal (fun _ _ : GrpCat.{0} ↦ True) (GrpCat.of PUnit) := by
  rw [isCatUniqueArrowUniversal_iff, isCatIsoUniversal_iff]
  have hzero : Limits.IsZero (GrpCat.of PUnit) := GrpCat.isZero_of_subsingleton _
  refine ⟨⟨fun _ ↦ trivial, fun v _ ↦ exists_unique_hom_iff_nonempty_unique.mpr
    (hzero.unique_from v)⟩, fun ⟨_, hiso⟩ ↦ ?_⟩
  obtain ⟨e⟩ := hiso (GrpCat.of (Multiplicative ℤ)) (fun _ ↦ trivial)
  have hsub : Subsingleton (GrpCat.of (Multiplicative ℤ)) :=
    GrpCat.subsingleton_of_isZero (hzero.of_iso e)
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective (hsub.elim _ _)
  exact one_ne_zero h10

/-- In `GrpCat.{0}`, for `u := GrpCat.of (Multiplicative ℤ)` and
`R(a, b) := Nonempty (b ≅ u)`, `u` is `R`-universal up to isomorphism, yet is not `R`-universal
with respect to a unique incoming morphism (since `𝟙 u` and the trivial homomorphism `1` are
distinct endomorphisms of `u`). -/
theorem grpCat_counterexample_iso_not_uniqueArrow :
    IsCatIsoUniversal (fun _ b : GrpCat.{0} ↦ Nonempty (b ≅ GrpCat.of (Multiplicative ℤ)))
        (GrpCat.of (Multiplicative ℤ)) ∧
      ¬ IsCatUniqueArrowUniversal
        (fun _ b : GrpCat.{0} ↦ Nonempty (b ≅ GrpCat.of (Multiplicative ℤ)))
        (GrpCat.of (Multiplicative ℤ)) := by
  rw [isCatIsoUniversal_iff, isCatUniqueArrowUniversal_iff]
  refine ⟨⟨fun _ ↦ ⟨Iso.refl _⟩, fun v hv ↦ hv (GrpCat.of (Multiplicative ℤ))⟩,
    fun ⟨hu, huniq⟩ ↦ ?_⟩
  obtain ⟨_, hm⟩ := huniq (GrpCat.of (Multiplicative ℤ)) hu
  let triv : GrpCat.of (Multiplicative ℤ) ⟶ GrpCat.of (Multiplicative ℤ) :=
    GrpCat.ofHom (1 : Multiplicative ℤ →* Multiplicative ℤ)
  have hid : 𝟙 (GrpCat.of (Multiplicative ℤ)) = triv :=
    (hm _).trans (hm triv).symm
  have hval := ConcreteCategory.congr_hom hid (Multiplicative.ofAdd (1 : ℤ))
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hval
  exact one_ne_zero h10

end CategoryAndGroup

section ProductUMP

open CategoryTheory

/-- A binary fan `p : Limits.BinaryFan A B` is a limit cone (product of `A` and `B`) if and only
if it is universal with respect to a unique incoming cone morphism for the trivial relation on
`Limits.BinaryFan A B`. -/
theorem binaryFan_isLimit_iff_isCatUniqueArrowUniversal {C : Type u} [Category.{v} C]
    {A B : C} {p : Limits.BinaryFan A B} :
    Nonempty (Limits.IsLimit p) ↔
      IsCatUniqueArrowUniversal (fun _ _ : Limits.BinaryFan A B ↦ True) p := by
  rw [isCatUniqueArrowUniversal_iff]
  constructor
  · rintro ⟨hp⟩
    refine ⟨fun _ ↦ trivial, fun s _ ↦ ⟨hp.liftConeMorphism s, fun m' ↦ ?_⟩⟩
    exact hp.uniq_cone_morphism
  · rintro ⟨_, huniq⟩
    choose lift hlift using fun s ↦ huniq s (fun _ ↦ trivial)
    exact ⟨Limits.IsLimit.mkConeMorphism lift hlift⟩

/-- A binary fan `p : Limits.BinaryFan A B` is a limit cone if and only if every binary fan `s`
over `A` and `B` admits a unique morphism `u : s.pt ⟶ p.pt` commuting with `fst` and `snd`. -/
theorem binaryFan_isLimit_iff_existsUnique_hom {C : Type u} [Category.{v} C]
    {A B : C} {p : Limits.BinaryFan A B} :
    Nonempty (Limits.IsLimit p) ↔
      ∀ s : Limits.BinaryFan A B,
        ∃ u : s.pt ⟶ p.pt, (u ≫ p.fst = s.fst ∧ u ≫ p.snd = s.snd) ∧
          ∀ u' : s.pt ⟶ p.pt, u' ≫ p.fst = s.fst → u' ≫ p.snd = s.snd → u' = u := by
  constructor
  · rintro ⟨hp⟩ s
    refine ⟨hp.lift s, ⟨hp.fac s ⟨.left⟩, hp.fac s ⟨.right⟩⟩, fun u' h₁ h₂ ↦ ?_⟩
    exact hp.uniq s u' (by rintro ⟨⟨⟩⟩ <;> assumption)
  · intro h
    choose lift hlift using h
    refine ⟨{ lift := lift, fac := fun s j ↦ ?_, uniq := fun s m hm ↦ ?_ }⟩
    · rcases j with ⟨⟨⟩⟩
      exacts [(hlift s).1.1, (hlift s).1.2]
    · exact (hlift s).2 m (hm ⟨.left⟩) (hm ⟨.right⟩)

/-- Any two limit binary fans `p₁` and `p₂` for `A` and `B` are uniquely isomorphic as binary fans,
derived from `Papers.arxiv_2201_03075.uniqueIso_of_isCatUniqueArrowUniversal`. -/
theorem binaryFan_uniqueIso_of_isLimit {C : Type u} [Category.{v} C]
    {A B : C} {p₁ p₂ : Limits.BinaryFan A B}
    (h₁ : Limits.IsLimit p₁) (h₂ : Limits.IsLimit p₂) :
    Nonempty (Unique (p₁ ≅ p₂)) :=
  uniqueIso_of_isCatUniqueArrowUniversal
    (binaryFan_isLimit_iff_isCatUniqueArrowUniversal.mp ⟨h₁⟩)
    (binaryFan_isLimit_iff_isCatUniqueArrowUniversal.mp ⟨h₂⟩)

/-- Given two limit binary fans `p₁` and `p₂` for `A` and `B`,
`Limits.IsLimit.conePointUniqueUpToIso` commutes with `fst` and `snd`, and any two cone-point
isomorphisms `p₁.pt ≅ p₂.pt` commuting with `fst` and `snd` are equal. -/
theorem binaryFan_iso_conePoint_unique_of_isLimit {C : Type u} [Category.{v} C]
    {A B : C} {p₁ p₂ : Limits.BinaryFan A B}
    (h₁ : Limits.IsLimit p₁) (h₂ : Limits.IsLimit p₂) :
    ((Limits.IsLimit.conePointUniqueUpToIso h₁ h₂).hom ≫ p₂.fst = p₁.fst ∧
      (Limits.IsLimit.conePointUniqueUpToIso h₁ h₂).hom ≫ p₂.snd = p₁.snd) ∧
    ∀ e₁ e₂ : p₁.pt ≅ p₂.pt,
      e₁.hom ≫ p₂.fst = p₁.fst → e₁.hom ≫ p₂.snd = p₁.snd →
      e₂.hom ≫ p₂.fst = p₁.fst → e₂.hom ≫ p₂.snd = p₁.snd → e₁ = e₂ := by
  refine ⟨⟨h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨.left⟩,
    h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨.right⟩⟩, fun e₁ e₂ h₁f h₁s h₂f h₂s ↦ ?_⟩
  obtain ⟨hu⟩ := binaryFan_uniqueIso_of_isLimit h₁ h₂
  have hcone :
      Limits.BinaryFan.ext e₁ h₁f.symm h₁s.symm = Limits.BinaryFan.ext e₂ h₂f.symm h₂s.symm :=
    (hu.uniq _).trans (hu.uniq _).symm
  have hhom := congrArg (fun φ : p₁ ≅ p₂ ↦ φ.hom.hom) hcone
  exact Iso.ext hhom

end ProductUMP

end Papers.arxiv_2201_03075
