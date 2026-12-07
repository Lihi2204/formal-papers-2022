module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.BishopSubset

/-!
# Complemented Subsets and Boolean Partial Functions

This module develops Boolean operations on partial functions, positively disjoint complemented
subsets, distributive lattice and De Morgan laws (with non-absorption counterexamples),
detachable subsets, and the inverse correspondence between complemented subsets and strongly
extensional Boolean partial functions from Section 3 of Petrakis and Zeuner, *Pre-measure
spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.pOr`, `Papers.arxiv_2207_08684.BishopMeasure.pAnd`,
  `Papers.arxiv_2207_08684.BishopMeasure.pNot`, `Papers.arxiv_2207_08684.BishopMeasure.pDiff`,
  `Papers.arxiv_2207_08684.BishopMeasure.seOr`, `Papers.arxiv_2207_08684.BishopMeasure.seAnd`,
  `Papers.arxiv_2207_08684.BishopMeasure.seNot`,
  `Papers.arxiv_2207_08684.BishopMeasure.seDiff`
- `Papers.arxiv_2207_08684.BishopMeasure.Apart`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedSubset`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedSubset.LE`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedSubset.Equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.cOr`, `Papers.arxiv_2207_08684.BishopMeasure.cAnd`,
  `Papers.arxiv_2207_08684.BishopMeasure.cNeg`, `Papers.arxiv_2207_08684.BishopMeasure.cDiff`
- `Papers.arxiv_2207_08684.BishopMeasure.detachableInequality`,
  `Papers.arxiv_2207_08684.BishopMeasure.detachableSubset`
- `Papers.arxiv_2207_08684.BishopMeasure.charFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.delta`, and the inverse / homomorphism laws between
  complemented subsets and strongly extensional Boolean-valued partial functions

## Source correspondence

`PetrakisZeuner.tex` (Section 3, lines 1169–1314):
- Definition 3.2 (lines 1169–1174): `pOr`, `pAnd`, `pNot`, `pDiff`.
- Definition 3.3 (lines 1180–1205): `Apart`, `ComplementedSubset`,
  `ComplementedSubset.IsTotal`, `ComplementedSubset.LE`, `ComplementedSubset.Equiv`.
- Example 3.4 (lines 1218–1232): `detachableInequality`, `delta0Pos`, `delta0Neg`,
  `detachableSubset`.
- Remark 3.5 (lines 1238–1250): `charFun_isStronglyExtensional`, `charFun`.
- Definition 3.6 (lines 1253–1265): `cOr`, `cAnd`, `cNeg`, `cDiff`.
- Proposition 3.7 (lines 1268–1280): lattice, involution, and De Morgan laws (`cOr_*`,
  `cAnd_*`, `cNeg_*`), together with non-absorption witnesses `not_absorption_and_or`,
  `not_absorption_or_and`.
- Proposition 3.8 (lines 1290–1301): `charFun`, `delta`, `delta_charFun`, `charFun_delta`,
  `delta_seNot`, `charFun_cNeg`.
- Proposition 3.9 (lines 1304–1314): `charFun_cOr`, `charFun_cAnd`, `charFun_cNeg`,
  `charFun_cDiff`, `delta_seOr`, `delta_seAnd`, `delta_seDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe u v v₁ v₂ v₃ w

section BooleanPartialOps
variable {X : Type u} [Setoid X]

/-- Pointwise disjunction `f ∨ g` (i.e. `max f g`) of two `Bool`-valued partial functions. -/
@[expose] def pOr (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    PartialFun.{u, max v₁ v₂, 0} X Bool where
  dom := f.dom.inter g.dom
  toFun p := f.toFun p.1.1 || g.toFun p.1.2
  map_equiv {p q} hpq := by
    have hf : f.toFun p.1.1 = f.toFun q.1.1 := f.map_equiv (f.dom.inj_of_equiv hpq)
    have hg : g.toFun p.1.2 = g.toFun q.1.2 :=
      g.map_equiv (g.dom.inj_of_equiv (Setoid.trans (Setoid.symm p.2) (Setoid.trans hpq q.2)))
    rw [equiv_bool_iff, hf, hg]

/-- Pointwise conjunction `f ∧ g` (i.e. `min f g` or `f · g`) of `Bool`-valued partial functions. -/
@[expose] def pAnd (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    PartialFun.{u, max v₁ v₂, 0} X Bool where
  dom := f.dom.inter g.dom
  toFun p := f.toFun p.1.1 && g.toFun p.1.2
  map_equiv {p q} hpq := by
    have hf : f.toFun p.1.1 = f.toFun q.1.1 := f.map_equiv (f.dom.inj_of_equiv hpq)
    have hg : g.toFun p.1.2 = g.toFun q.1.2 :=
      g.map_equiv (g.dom.inj_of_equiv (Setoid.trans (Setoid.symm p.2) (Setoid.trans hpq q.2)))
    rw [equiv_bool_iff, hf, hg]

/-- Pointwise complement `~f = 1 - f` of a `Bool`-valued partial function. -/
@[expose] def pNot (f : PartialFun.{u, v, 0} X Bool) : PartialFun.{u, v, 0} X Bool where
  dom := f.dom
  toFun a := !(f.toFun a)
  map_equiv {a b} hab := by
    have hf : f.toFun a = f.toFun b := f.map_equiv hab
    rw [equiv_bool_iff, hf]

/-- Pointwise difference `f ~ g = f ∧ (~g)` of two `Bool`-valued partial functions. -/
@[expose] def pDiff (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    PartialFun.{u, max v₁ v₂, 0} X Bool := pAnd f (pNot g)

/-- Domain of `pOr f g`. -/
@[simp] lemma pOr_dom (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    (pOr f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pOr f g`. -/
@[simp, grind =] lemma pOr_toFun (f : PartialFun.{u, v₁, 0} X Bool)
    (g : PartialFun.{u, v₂, 0} X Bool) (p : (pOr f g).dom.Carrier) :
    (pOr f g).toFun p = (f.toFun p.1.1 || g.toFun p.1.2) := rfl
/-- Domain of `pAnd f g`. -/
@[simp] lemma pAnd_dom (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    (pAnd f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pAnd f g`. -/
@[simp, grind =] lemma pAnd_toFun (f : PartialFun.{u, v₁, 0} X Bool)
    (g : PartialFun.{u, v₂, 0} X Bool) (p : (pAnd f g).dom.Carrier) :
    (pAnd f g).toFun p = (f.toFun p.1.1 && g.toFun p.1.2) := rfl
/-- Domain of `pNot f`. -/
@[simp] lemma pNot_dom (f : PartialFun.{u, v, 0} X Bool) : (pNot f).dom = f.dom := rfl
/-- Evaluation of `pNot f`. -/
@[simp, grind =] lemma pNot_toFun (f : PartialFun.{u, v, 0} X Bool) (a : f.dom.Carrier) :
    (pNot f).toFun a = !(f.toFun a) := rfl
/-- Unfolding lemma for `pDiff`. -/
lemma pDiff_def (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    pDiff f g = pAnd f (pNot g) := rfl
/-- Domain of `pDiff f g`. -/
@[simp] lemma pDiff_dom (f : PartialFun.{u, v₁, 0} X Bool) (g : PartialFun.{u, v₂, 0} X Bool) :
    (pDiff f g).dom = f.dom.inter g.dom := rfl
/-- Evaluation of `pDiff f g`. -/
@[simp, grind =] lemma pDiff_toFun (f : PartialFun.{u, v₁, 0} X Bool)
    (g : PartialFun.{u, v₂, 0} X Bool) (p : (pDiff f g).dom.Carrier) :
    (pDiff f g).toFun p = (f.toFun p.1.1 && !(g.toFun p.1.2)) := rfl

private lemma partialFun_bool_equiv_iff
    {f : PartialFun.{u, v₁, 0} X Bool} {g : PartialFun.{u, v₂, 0} X Bool} :
    PartialFun.Equiv f g ↔ ∀ x : X,
      ((∃ a : f.dom.Carrier, f.dom.toFun a ≈ x ∧ f.toFun a = true) ↔
        (∃ b : g.dom.Carrier, g.dom.toFun b ≈ x ∧ g.toFun b = true)) ∧
      ((∃ a : f.dom.Carrier, f.dom.toFun a ≈ x ∧ f.toFun a = false) ↔
        (∃ b : g.dom.Carrier, g.dom.toFun b ≈ x ∧ g.toFun b = false)) := by
  constructor
  · intro ⟨⟨φ⟩, ⟨ψ⟩⟩ x; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, hfa⟩; exact ⟨φ.emb a, Setoid.trans (φ.emb.comm a) ha, (φ.comm a).trans hfa⟩
    · rintro ⟨b, hb, hgb⟩; exact ⟨ψ.emb b, Setoid.trans (ψ.emb.comm b) hb, (ψ.comm b).trans hgb⟩
    · rintro ⟨a, ha, hfa⟩; exact ⟨φ.emb a, Setoid.trans (φ.emb.comm a) ha, (φ.comm a).trans hfa⟩
    · rintro ⟨b, hb, hgb⟩; exact ⟨ψ.emb b, Setoid.trans (ψ.emb.comm b) hb, (ψ.comm b).trans hgb⟩
  · intro h; refine ⟨PartialFun.le_iff_forall_exists.mpr fun a ↦ ?_,
        PartialFun.le_iff_forall_exists.mpr fun b ↦ ?_⟩
    · cases hfa : f.toFun a
      · exact (h (f.dom.toFun a)).2.mp ⟨a, Setoid.refl _, hfa⟩
      · exact (h (f.dom.toFun a)).1.mp ⟨a, Setoid.refl _, hfa⟩
    · cases hgb : g.toFun b
      · exact (h (g.dom.toFun b)).2.mpr ⟨b, Setoid.refl _, hgb⟩
      · exact (h (g.dom.toFun b)).1.mpr ⟨b, Setoid.refl _, hgb⟩

/-- Disjunction preserves strong extensionality. -/
lemma pOr_isStronglyExtensional [Inequality X] {f : PartialFun.{u, v₁, 0} X Bool}
    {g : PartialFun.{u, v₂, 0} X Bool} (hf : f.IsStronglyExtensional)
    (hg : g.IsStronglyExtensional) : (pOr f g).IsStronglyExtensional := by
  intro p q hpq; rw [neq_bool_iff] at hpq
  by_cases hfe : f.toFun p.1.1 = f.toFun q.1.1
  · have hge : g.toFun p.1.2 ≢ g.toFun q.1.2 := (neq_bool_iff _ _).mpr
      fun (h : g.toFun p.1.2 = g.toFun q.1.2) ↦ hpq (by dsimp only [pOr]; rw [hfe, h])
    exact neq_respects (Setoid.symm p.2) (Setoid.symm q.2) (hg hge)
  · exact hf hfe

/-- Conjunction preserves strong extensionality. -/
lemma pAnd_isStronglyExtensional [Inequality X] {f : PartialFun.{u, v₁, 0} X Bool}
    {g : PartialFun.{u, v₂, 0} X Bool} (hf : f.IsStronglyExtensional)
    (hg : g.IsStronglyExtensional) : (pAnd f g).IsStronglyExtensional := by
  intro p q hpq; rw [neq_bool_iff] at hpq
  by_cases hfe : f.toFun p.1.1 = f.toFun q.1.1
  · have hge : g.toFun p.1.2 ≢ g.toFun q.1.2 := (neq_bool_iff _ _).mpr
      fun (h : g.toFun p.1.2 = g.toFun q.1.2) ↦ hpq (by dsimp only [pAnd]; rw [hfe, h])
    exact neq_respects (Setoid.symm p.2) (Setoid.symm q.2) (hg hge)
  · exact hf hfe

/-- Complement preserves strong extensionality. -/
lemma pNot_isStronglyExtensional [Inequality X] {f : PartialFun.{u, v, 0} X Bool}
    (hf : f.IsStronglyExtensional) : (pNot f).IsStronglyExtensional := by
  intro a b hab; rw [neq_bool_iff] at hab; dsimp only [pNot] at hab
  exact hf ((neq_bool_iff (f.toFun a) (f.toFun b)).mpr fun h ↦ hab (by rw [h]))

/-- Disjunction on strongly extensional `Bool`-valued partial functions. -/
@[expose] def seOr [Inequality X] (f : StronglyExtPartialFun.{u, v₁, 0} X Bool)
    (g : StronglyExtPartialFun.{u, v₂, 0} X Bool) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X Bool :=
  ⟨pOr f.1 g.1, pOr_isStronglyExtensional f.2 g.2⟩

/-- Conjunction on strongly extensional `Bool`-valued partial functions. -/
@[expose] def seAnd [Inequality X] (f : StronglyExtPartialFun.{u, v₁, 0} X Bool)
    (g : StronglyExtPartialFun.{u, v₂, 0} X Bool) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X Bool :=
  ⟨pAnd f.1 g.1, pAnd_isStronglyExtensional f.2 g.2⟩

/-- Complement on strongly extensional `Bool`-valued partial functions. -/
@[expose] def seNot [Inequality X] (f : StronglyExtPartialFun.{u, v, 0} X Bool) :
    StronglyExtPartialFun.{u, v, 0} X Bool := ⟨pNot f.1, pNot_isStronglyExtensional f.2⟩

/-- Difference on strongly extensional `Bool`-valued partial functions. -/
@[expose] def seDiff [Inequality X] (f : StronglyExtPartialFun.{u, v₁, 0} X Bool)
    (g : StronglyExtPartialFun.{u, v₂, 0} X Bool) :
    StronglyExtPartialFun.{u, max v₁ v₂, 0} X Bool :=
  ⟨pDiff f.1 g.1, pAnd_isStronglyExtensional f.2 (pNot_isStronglyExtensional g.2)⟩

private lemma pOr_le_of_le {f₁ : PartialFun.{u, v₁, 0} X Bool} {f₂ : PartialFun.{u, v₂, 0} X Bool}
    {g₁ : PartialFun.{u, v₃, 0} X Bool} {g₂ : PartialFun.{u, v, 0} X Bool}
    (hf : PartialFun.LE f₁ f₂) (hg : PartialFun.LE g₁ g₂) :
    PartialFun.LE (pOr f₁ g₁) (pOr f₂ g₂) := by
  rcases hf with ⟨φ⟩; rcases hg with ⟨ψ⟩
  refine ⟨⟨⟨fun p ↦ ⟨(φ.emb p.1.1, ψ.emb p.1.2),
      Setoid.trans (φ.emb.comm p.1.1) (Setoid.trans p.2 (Setoid.symm (ψ.emb.comm p.1.2)))⟩,
    fun p ↦ φ.emb.comm p.1.1⟩, fun p ↦ ?_⟩⟩
  change (f₂.toFun (φ.emb p.1.1) || g₂.toFun (ψ.emb p.1.2)) = (f₁.toFun p.1.1 || g₁.toFun p.1.2)
  rw [φ.comm p.1.1, ψ.comm p.1.2]

private lemma pAnd_le_of_le {f₁ : PartialFun.{u, v₁, 0} X Bool} {f₂ : PartialFun.{u, v₂, 0} X Bool}
    {g₁ : PartialFun.{u, v₃, 0} X Bool} {g₂ : PartialFun.{u, v, 0} X Bool}
    (hf : PartialFun.LE f₁ f₂) (hg : PartialFun.LE g₁ g₂) :
    PartialFun.LE (pAnd f₁ g₁) (pAnd f₂ g₂) := by
  rcases hf with ⟨φ⟩; rcases hg with ⟨ψ⟩
  refine ⟨⟨⟨fun p ↦ ⟨(φ.emb p.1.1, ψ.emb p.1.2),
      Setoid.trans (φ.emb.comm p.1.1) (Setoid.trans p.2 (Setoid.symm (ψ.emb.comm p.1.2)))⟩,
    fun p ↦ φ.emb.comm p.1.1⟩, fun p ↦ ?_⟩⟩
  change (f₂.toFun (φ.emb p.1.1) && g₂.toFun (ψ.emb p.1.2)) = (f₁.toFun p.1.1 && g₁.toFun p.1.2)
  rw [φ.comm p.1.1, ψ.comm p.1.2]

/-- `pOr` respects `PartialFun.Equiv`. -/
lemma pOr_congr {f₁ : PartialFun.{u, v₁, 0} X Bool} {f₂ : PartialFun.{u, v₂, 0} X Bool}
    {g₁ : PartialFun.{u, v₃, 0} X Bool} {g₂ : PartialFun.{u, v, 0} X Bool}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pOr f₁ g₁) (pOr f₂ g₂) := ⟨pOr_le_of_le hf.1 hg.1, pOr_le_of_le hf.2 hg.2⟩
/-- `pAnd` respects `PartialFun.Equiv`. -/
lemma pAnd_congr {f₁ : PartialFun.{u, v₁, 0} X Bool} {f₂ : PartialFun.{u, v₂, 0} X Bool}
    {g₁ : PartialFun.{u, v₃, 0} X Bool} {g₂ : PartialFun.{u, v, 0} X Bool}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pAnd f₁ g₁) (pAnd f₂ g₂) := ⟨pAnd_le_of_le hf.1 hg.1, pAnd_le_of_le hf.2 hg.2⟩
/-- `pNot` respects `PartialFun.Equiv`. -/
lemma pNot_congr {f₁ : PartialFun.{u, v₁, 0} X Bool} {f₂ : PartialFun.{u, v₂, 0} X Bool}
    (hf : PartialFun.Equiv f₁ f₂) : PartialFun.Equiv (pNot f₁) (pNot f₂) := by
  rcases hf with ⟨⟨φ₁⟩, ⟨φ₂⟩⟩
  refine ⟨⟨φ₁.emb, fun a ↦ ?_⟩, ⟨φ₂.emb, fun b ↦ ?_⟩⟩
  · rw [equiv_bool_iff]; dsimp only [pNot]; exact congrArg Bool.not (φ₁.comm a)
  · rw [equiv_bool_iff]; dsimp only [pNot]; exact congrArg Bool.not (φ₂.comm b)
/-- `pDiff` respects `PartialFun.Equiv`. -/
lemma pDiff_congr {f₁ : PartialFun.{u, v₁, 0} X Bool} {f₂ : PartialFun.{u, v₂, 0} X Bool}
    {g₁ : PartialFun.{u, v₃, 0} X Bool} {g₂ : PartialFun.{u, v, 0} X Bool}
    (hf : PartialFun.Equiv f₁ f₂) (hg : PartialFun.Equiv g₁ g₂) :
    PartialFun.Equiv (pDiff f₁ g₁) (pDiff f₂ g₂) := pAnd_congr hf (pNot_congr hg)

end BooleanPartialOps

/-! ### 4. Disjoint Subsets and Complemented Subsets -/

/-- Positive disjointness `A ⟧⟦ B` of two Bishop subsets with respect to `≢`. -/
@[expose] def Apart {X : Type u} [Setoid X] [Inequality X]
    (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) : Prop :=
  ∀ (a : A.Carrier) (b : B.Carrier), A.toFun a ≢ B.toFun b

/-- A complemented subset `A = (A¹, A⁰)` of `X`: a pair of Bishop subsets `pos` and `neg`
that are positively disjoint (`Apart pos neg`). -/
structure ComplementedSubset.{u₀, v₀} (X : Type u₀) [Setoid X] [Inequality X] where
  /-- The positive (1-)part of the complemented subset. -/
  pos : BishopSubset.{u₀, v₀} X
  /-- The negative (0-)part of the complemented subset. -/
  neg : BishopSubset.{u₀, v₀} X
  /-- Positive disjointness between `pos` and `neg`. -/
  apart : Apart pos neg

section ComplementedCore
variable {X : Type u} [Setoid X] [Inequality X]

/-- Unfolding lemma for `Apart`. -/
lemma apart_iff {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X} :
    Apart A B ↔ ∀ (a : A.Carrier) (b : B.Carrier), A.toFun a ≢ B.toFun b := Iff.rfl
/-- Symmetry of `Apart`. -/
lemma apart_symm {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X}
    (h : Apart A B) : Apart B A := fun b a ↦ neq_symm (h a b)
/-- Disjointness is downward-closed under `SubsetLE`. -/
lemma apart_of_subsetLE {A₁ : BishopSubset.{u, v₁} X} {A₂ : BishopSubset.{u, v₂} X}
    {B₁ : BishopSubset.{u, v₃} X} {B₂ : BishopSubset.{u, v} X}
    (hA : SubsetLE A₁ A₂) (hB : SubsetLE B₁ B₂) (h : Apart A₂ B₂) : Apart A₁ B₁ := by
  rcases hA with ⟨eA⟩; rcases hB with ⟨eB⟩
  intro a b; exact neq_respects (eA.comm a) (eB.comm b) (h (eA a) (eB b))

namespace ComplementedSubset

/-- The domain `A¹ ∪ A⁰` of a complemented subset `A = (A¹, A⁰)`. -/
@[expose] def dom (A : ComplementedSubset.{u, v} X) : BishopSubset.{u, v} X := A.pos.union A.neg
/-- Unfolding lemma for `ComplementedSubset.dom`. -/
lemma dom_def (A : ComplementedSubset.{u, v} X) : A.dom = A.pos.union A.neg := rfl
/-- A complemented subset `A` is *total* if `A¹ ∪ A⁰` equals `X` as a subset. -/
@[expose]
def IsTotal (A : ComplementedSubset.{u, v} X) : Prop := SubsetEquiv (BishopSubset.univ X) A.dom
/-- Simplified characterization of totality of a complemented subset. -/
lemma isTotal_iff (A : ComplementedSubset.{u, v} X) :
    A.IsTotal ↔ SubsetLE (BishopSubset.univ X) A.dom :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, subsetLE_univ A.dom⟩⟩
/-- Inclusion `A ⊆ B` on complemented subsets: `A¹ ⊆ B¹` and `B⁰ ⊆ A⁰`. -/
@[expose]
protected def LE (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) : Prop :=
  SubsetLE A.pos B.pos ∧ SubsetLE B.neg A.neg
/-- Equality `A =_{P^{Disj}(X)} B` on complemented subsets: `A ⊆ B ∧ B ⊆ A`. -/
@[expose]
protected def Equiv (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    Prop := A.LE B ∧ B.LE A
/-- Unfolding lemma for `ComplementedSubset.LE`. -/
lemma le_def {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X} :
    A.LE B ↔ SubsetLE A.pos B.pos ∧ SubsetLE B.neg A.neg := Iff.rfl
/-- Unfolding lemma for `ComplementedSubset.Equiv`. -/
lemma equiv_def {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X} :
    A.Equiv B ↔ A.LE B ∧ B.LE A := Iff.rfl
/-- Equivalent complemented subsets have equivalent `pos` and `neg` parts. -/
lemma equiv_iff_subsetEquiv
    {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X} :
    A.Equiv B ↔ SubsetEquiv A.pos B.pos ∧ SubsetEquiv A.neg B.neg :=
  ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.2.2, h.1.2⟩⟩, fun h ↦ ⟨⟨h.1.1, h.2.2⟩, ⟨h.1.2, h.2.1⟩⟩⟩
/-- Reflexivity of `ComplementedSubset.LE`. -/
lemma le_refl (A : ComplementedSubset.{u, v₁} X) : A.LE A :=
  ⟨subsetLE_refl A.pos, subsetLE_refl A.neg⟩
/-- Transitivity of `ComplementedSubset.LE`. -/
lemma le_trans {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    {C : ComplementedSubset.{u, v₃} X} (h₁ : A.LE B) (h₂ : B.LE C) : A.LE C :=
  ⟨subsetLE_trans h₁.1 h₂.1, subsetLE_trans h₂.2 h₁.2⟩
/-- Reflexivity of `ComplementedSubset.Equiv`. -/
lemma equiv_refl (A : ComplementedSubset.{u, v₁} X) : A.Equiv A := ⟨le_refl A, le_refl A⟩
/-- Symmetry of `ComplementedSubset.Equiv`. -/
lemma equiv_symm {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) : B.Equiv A := ⟨h.2, h.1⟩
/-- Transitivity of `ComplementedSubset.Equiv`. -/
lemma equiv_trans {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    {C : ComplementedSubset.{u, v₃} X} (h₁ : A.Equiv B) (h₂ : B.Equiv C) : A.Equiv C :=
  ⟨le_trans h₁.1 h₂.1, le_trans h₂.2 h₁.2⟩
/-- Setoid instance on `ComplementedSubset.{u, v} X`. -/
instance instSetoidComplementedSubset : Setoid (ComplementedSubset.{u, v} X) where
  r := ComplementedSubset.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩
/-- Equivalence on `ComplementedSubset` coincides with `ComplementedSubset.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (A B : ComplementedSubset.{u, v} X) :
    (A ≈ B) ↔ A.Equiv B := Iff.rfl

end ComplementedSubset

end ComplementedCore

section ComplementedOps
variable {X : Type u} [Setoid X] [Inequality X]

private def InPos (A : ComplementedSubset.{u, v} X) (x : X) : Prop :=
  ∃ a : A.pos.Carrier, A.pos.toFun a ≈ x
private def InNeg (A : ComplementedSubset.{u, v} X) (x : X) : Prop :=
  ∃ b : A.neg.Carrier, A.neg.toFun b ≈ x

private lemma not_inPos_and_inNeg (A : ComplementedSubset.{u, v} X) (x : X) :
    ¬ (InPos A x ∧ InNeg A x) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact not_equiv_of_neq (A.apart a b) (Setoid.trans ha (Setoid.symm hb))

private lemma inPos_congr_of_equiv {A : ComplementedSubset.{u, v₁} X}
    {B : ComplementedSubset.{u, v₂} X} (h : A.Equiv B) (x : X) : InPos A x ↔ InPos B x :=
  ⟨fun ⟨a, ha⟩ ↦ let ⟨e⟩ := h.1.1; ⟨e a, Setoid.trans (e.comm a) ha⟩,
   fun ⟨b, hb⟩ ↦ let ⟨e⟩ := h.2.1; ⟨e b, Setoid.trans (e.comm b) hb⟩⟩

private lemma inNeg_congr_of_equiv {A : ComplementedSubset.{u, v₁} X}
    {B : ComplementedSubset.{u, v₂} X} (h : A.Equiv B) (x : X) : InNeg A x ↔ InNeg B x :=
  ⟨fun ⟨a, ha⟩ ↦ let ⟨e⟩ := h.2.2; ⟨e a, Setoid.trans (e.comm a) ha⟩,
   fun ⟨b, hb⟩ ↦ let ⟨e⟩ := h.1.2; ⟨e b, Setoid.trans (e.comm b) hb⟩⟩

private lemma complementedSubset_equiv_of_pointwise
    {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h1 : ∀ x : X, InPos A x ↔ InPos B x) (h0 : ∀ x : X, InNeg A x ↔ InNeg B x) :
    A.Equiv B :=
  ComplementedSubset.equiv_iff_subsetEquiv.mpr
    ⟨subsetEquiv_of_forall_iff h1, subsetEquiv_of_forall_iff h0⟩

/-- Union `A ∨ B = ((A¹ ∩ B¹) ∪ (A¹ ∩ B⁰) ∪ (A⁰ ∩ B¹), A⁰ ∩ B⁰)` of complemented subsets. -/
@[expose] def cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    ComplementedSubset.{u, max v₁ v₂} X where
  pos := ((A.pos.inter B.pos).union (A.pos.inter B.neg)).union (A.neg.inter B.pos)
  neg := A.neg.inter B.neg
  apart p q := by
    rcases q with ⟨⟨a₀, b₀⟩, hab₀⟩
    rcases p with (⟨⟨a₁, b₁⟩, hab₁⟩ | ⟨⟨a₁, b₁⟩, hab₁⟩) | ⟨⟨a₁, b₁⟩, hab₁⟩
    · exact A.apart a₁ a₀
    · exact A.apart a₁ a₀
    · exact neq_respects (Setoid.symm hab₁) (Setoid.symm hab₀) (B.apart b₁ b₀)

/-- Intersection `A ∧ B = (A¹ ∩ B¹, (A¹ ∩ B⁰) ∪ (A⁰ ∩ B¹) ∪ (A⁰ ∩ B⁰))` of complemented subsets. -/
@[expose] def cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    ComplementedSubset.{u, max v₁ v₂} X where
  pos := A.pos.inter B.pos
  neg := ((A.pos.inter B.neg).union (A.neg.inter B.pos)).union (A.neg.inter B.neg)
  apart p q := by
    rcases p with ⟨⟨a₁, b₁⟩, hab₁⟩
    rcases q with (⟨⟨a₀, b₀⟩, hab₀⟩ | ⟨⟨a₀, b₀⟩, hab₀⟩) | ⟨⟨a₀, b₀⟩, hab₀⟩
    · exact neq_respects (Setoid.symm hab₁) (Setoid.symm hab₀) (B.apart b₁ b₀)
    · exact A.apart a₁ a₀
    · exact A.apart a₁ a₀

/-- Complement `-A = (A⁰, A¹)` of a complemented subset. -/
@[expose] def cNeg (A : ComplementedSubset.{u, v} X) : ComplementedSubset.{u, v} X :=
  ⟨A.neg, A.pos, fun b a ↦ neq_symm (A.apart a b)⟩

/-- Difference `A - B = A ∧ (-B)` of complemented subsets. -/
@[expose] def cDiff (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    ComplementedSubset.{u, max v₁ v₂} X := cAnd A (cNeg B)

/-- Unfolding of `(cOr A B).pos`. -/
@[simp] lemma cOr_pos (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cOr A B).pos = ((A.pos.inter B.pos).union (A.pos.inter B.neg)).union (A.neg.inter B.pos) :=
  rfl
/-- Unfolding of `(cOr A B).neg`. -/
@[simp] lemma cOr_neg (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cOr A B).neg = A.neg.inter B.neg := rfl
/-- Unfolding of `(cAnd A B).pos`. -/
@[simp] lemma cAnd_pos (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cAnd A B).pos = A.pos.inter B.pos := rfl
/-- Unfolding of `(cAnd A B).neg`. -/
@[simp] lemma cAnd_neg (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cAnd A B).neg = ((A.pos.inter B.neg).union (A.neg.inter B.pos)).union (A.neg.inter B.neg) :=
  rfl
/-- Unfolding of `(cNeg A).pos`. -/
@[simp] lemma cNeg_pos (A : ComplementedSubset.{u, v} X) : (cNeg A).pos = A.neg := rfl
/-- Unfolding of `(cNeg A).neg`. -/
@[simp] lemma cNeg_neg (A : ComplementedSubset.{u, v} X) : (cNeg A).neg = A.pos := rfl
/-- Unfolding lemma for `cDiff`. -/
lemma cDiff_def (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    cDiff A B = cAnd A (cNeg B) := rfl
/-- Unfolding of `(cDiff A B).pos`. -/
@[simp] lemma cDiff_pos (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cDiff A B).pos = A.pos.inter B.neg := rfl
/-- Unfolding of `(cDiff A B).neg`. -/
@[simp] lemma cDiff_neg (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cDiff A B).neg = ((A.pos.inter B.pos).union (A.neg.inter B.neg)).union (A.neg.inter B.pos) :=
  rfl

private lemma inPos_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X)
    (x : X) : InPos (cOr A B) x ↔
      ((InPos A x ∧ InPos B x) ∨ (InPos A x ∧ InNeg B x)) ∨ (InNeg A x ∧ InPos B x) := by
  simp only [InPos, InNeg, cOr_pos, exists_union_equiv_iff, exists_inter_equiv_iff]
private lemma inNeg_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X)
    (x : X) : InNeg (cOr A B) x ↔ InNeg A x ∧ InNeg B x := by
  simp only [InNeg, cOr_neg, exists_inter_equiv_iff]
private lemma inPos_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X)
    (x : X) : InPos (cAnd A B) x ↔ InPos A x ∧ InPos B x := by
  simp only [InPos, cAnd_pos, exists_inter_equiv_iff]
private lemma inNeg_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X)
    (x : X) : InNeg (cAnd A B) x ↔
      ((InPos A x ∧ InNeg B x) ∨ (InNeg A x ∧ InPos B x)) ∨ (InNeg A x ∧ InNeg B x) := by
  simp only [InPos, InNeg, cAnd_neg, exists_union_equiv_iff, exists_inter_equiv_iff]
private lemma inPos_cNeg (A : ComplementedSubset.{u, v} X) (x : X) :
    InPos (cNeg A) x ↔ InNeg A x := Iff.rfl
private lemma inNeg_cNeg (A : ComplementedSubset.{u, v} X) (x : X) :
    InNeg (cNeg A) x ↔ InPos A x := Iff.rfl

/-- `cOr` respects `ComplementedSubset.Equiv`. -/
lemma cOr_congr {A₁ : ComplementedSubset.{u, v₁} X} {A₂ : ComplementedSubset.{u, v₂} X}
    {B₁ : ComplementedSubset.{u, v₃} X} {B₂ : ComplementedSubset.{u, v} X}
    (hA : A₁.Equiv A₂) (hB : B₁.Equiv B₂) : (cOr A₁ B₁).Equiv (cOr A₂ B₂) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [inPos_cOr, inPos_cOr, inPos_congr_of_equiv hA, inNeg_congr_of_equiv hA,
      inPos_congr_of_equiv hB, inNeg_congr_of_equiv hB]
  · rw [inNeg_cOr, inNeg_cOr, inNeg_congr_of_equiv hA, inNeg_congr_of_equiv hB]

/-- `cAnd` respects `ComplementedSubset.Equiv`. -/
lemma cAnd_congr {A₁ : ComplementedSubset.{u, v₁} X} {A₂ : ComplementedSubset.{u, v₂} X}
    {B₁ : ComplementedSubset.{u, v₃} X} {B₂ : ComplementedSubset.{u, v} X}
    (hA : A₁.Equiv A₂) (hB : B₁.Equiv B₂) : (cAnd A₁ B₁).Equiv (cAnd A₂ B₂) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [inPos_cAnd, inPos_cAnd, inPos_congr_of_equiv hA, inPos_congr_of_equiv hB]
  · rw [inNeg_cAnd, inNeg_cAnd, inPos_congr_of_equiv hA, inNeg_congr_of_equiv hA,
      inPos_congr_of_equiv hB, inNeg_congr_of_equiv hB]

/-- `cNeg` respects `ComplementedSubset.Equiv`. -/
lemma cNeg_congr {A₁ : ComplementedSubset.{u, v₁} X} {A₂ : ComplementedSubset.{u, v₂} X}
    (hA : A₁.Equiv A₂) : (cNeg A₁).Equiv (cNeg A₂) := ⟨⟨hA.2.2, hA.2.1⟩, ⟨hA.1.2, hA.1.1⟩⟩

/-- `cDiff` respects `ComplementedSubset.Equiv`. -/
lemma cDiff_congr {A₁ : ComplementedSubset.{u, v₁} X} {A₂ : ComplementedSubset.{u, v₂} X}
    {B₁ : ComplementedSubset.{u, v₃} X} {B₂ : ComplementedSubset.{u, v} X}
    (hA : A₁.Equiv A₂) (hB : B₁.Equiv B₂) : (cDiff A₁ B₁).Equiv (cDiff A₂ B₂) :=
  cAnd_congr hA (cNeg_congr hB)

/-- Idempotence of union `A ∨ A = A` on complemented subsets. -/
theorem cOr_idem (A : ComplementedSubset.{u, v} X) : (cOr A A).Equiv A := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [inPos_cOr]; have h := not_inPos_and_inNeg A x; tauto
  · rw [inNeg_cOr]; tauto

/-- Idempotence of intersection `A ∧ A = A` on complemented subsets. -/
theorem cAnd_idem (A : ComplementedSubset.{u, v} X) : (cAnd A A).Equiv A := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [inPos_cAnd]; tauto
  · rw [inNeg_cAnd]; have h := not_inPos_and_inNeg A x; tauto

/-- Commutativity of union `A ∨ B = B ∨ A` on complemented subsets. -/
theorem cOr_comm (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cOr A B).Equiv (cOr B A) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cOr]; tauto
  · simp only [inNeg_cOr]; tauto

/-- Commutativity of intersection `A ∧ B = B ∧ A` on complemented subsets. -/
theorem cAnd_comm (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cAnd A B).Equiv (cAnd B A) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cAnd]; tauto
  · simp only [inNeg_cAnd]; tauto

private lemma not_inPos_and_inNeg3 (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (C : ComplementedSubset.{u, v₃} X) (x : X) :
    ¬ (InPos A x ∧ InNeg A x) ∧ ¬ (InPos B x ∧ InNeg B x) ∧ ¬ (InPos C x ∧ InNeg C x) :=
  ⟨not_inPos_and_inNeg A x, not_inPos_and_inNeg B x, not_inPos_and_inNeg C x⟩

/-- Associativity of union `(A ∨ B) ∨ C = A ∨ (B ∨ C)` on complemented subsets. -/
theorem cOr_assoc (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X)
    (C : ComplementedSubset.{u, v₃} X) : (cOr (cOr A B) C).Equiv (cOr A (cOr B C)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cOr, inNeg_cOr]; have := not_inPos_and_inNeg3 A B C x; tauto
  · simp only [inNeg_cOr]; tauto
/-- Associativity of intersection `(A ∧ B) ∧ C = A ∧ (B ∧ C)` on complemented subsets. -/
theorem cAnd_assoc (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X)
    (C : ComplementedSubset.{u, v₃} X) : (cAnd (cAnd A B) C).Equiv (cAnd A (cAnd B C)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cAnd]; tauto
  · simp only [inNeg_cAnd, inPos_cAnd]; have := not_inPos_and_inNeg3 A B C x; tauto
/-- Left distributivity of `∧` over `∨`: `A ∧ (B ∨ C) = (A ∧ B) ∨ (A ∧ C)`. -/
theorem cAnd_cOr_distrib_left (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (C : ComplementedSubset.{u, v₃} X) :
    (cAnd A (cOr B C)).Equiv (cOr (cAnd A B) (cAnd A C)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cAnd, inPos_cOr, inNeg_cAnd]; have := not_inPos_and_inNeg3 A B C x; tauto
  · simp only [inNeg_cAnd, inPos_cOr, inNeg_cOr]; have := not_inPos_and_inNeg3 A B C x; tauto
/-- Right distributivity of `∧` over `∨`: `(A ∨ B) ∧ C = (A ∧ C) ∨ (B ∧ C)`. -/
theorem cAnd_cOr_distrib_right (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (C : ComplementedSubset.{u, v₃} X) :
    (cAnd (cOr A B) C).Equiv (cOr (cAnd A C) (cAnd B C)) :=
  ComplementedSubset.equiv_trans (cAnd_comm (cOr A B) C)
    (ComplementedSubset.equiv_trans (cAnd_cOr_distrib_left C A B)
      (cOr_congr (cAnd_comm C A) (cAnd_comm C B)))
/-- Left distributivity of `∨` over `∧`: `A ∨ (B ∧ C) = (A ∨ B) ∧ (A ∨ C)`. -/
theorem cOr_cAnd_distrib_left (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (C : ComplementedSubset.{u, v₃} X) :
    (cOr A (cAnd B C)).Equiv (cAnd (cOr A B) (cOr A C)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cOr, inPos_cAnd, inNeg_cAnd]; have := not_inPos_and_inNeg3 A B C x; tauto
  · simp only [inNeg_cOr, inNeg_cAnd, inPos_cOr]; have := not_inPos_and_inNeg3 A B C x; tauto
/-- Right distributivity of `∨` over `∧`: `(A ∧ B) ∨ C = (A ∨ C) ∧ (B ∨ C)`. -/
theorem cOr_cAnd_distrib_right (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (C : ComplementedSubset.{u, v₃} X) :
    (cOr (cAnd A B) C).Equiv (cAnd (cOr A C) (cOr B C)) :=
  ComplementedSubset.equiv_trans (cOr_comm (cAnd A B) C)
    (ComplementedSubset.equiv_trans (cOr_cAnd_distrib_left C A B)
      (cAnd_congr (cOr_comm C A) (cOr_comm C B)))
/-- Double complement law `-(-A) = A` on complemented subsets. -/
theorem cNeg_cNeg (A : ComplementedSubset.{u, v} X) : (cNeg (cNeg A)).Equiv A :=
  ComplementedSubset.equiv_refl A
/-- De Morgan law `-(A ∨ B) = (-A) ∧ (-B)` on complemented subsets. -/
theorem cNeg_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cNeg (cOr A B)).Equiv (cAnd (cNeg A) (cNeg B)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cNeg, inNeg_cOr, inPos_cAnd]
  · simp only [inNeg_cNeg, inPos_cOr, inNeg_cAnd, inPos_cNeg]; tauto
/-- De Morgan law `-(A ∧ B) = (-A) ∨ (-B)` on complemented subsets. -/
theorem cNeg_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    (cNeg (cAnd A B)).Equiv (cOr (cNeg A) (cNeg B)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [inPos_cNeg, inNeg_cAnd, inPos_cOr, inNeg_cNeg]; tauto
  · simp only [inNeg_cNeg, inPos_cAnd, inNeg_cOr]

end ComplementedOps

section NonAbsorption

private def boolUnivPos : ComplementedSubset.{0, 0} Bool :=
  ⟨BishopSubset.univ Bool, BishopSubset.empty Bool, fun _ b ↦ PEmpty.elim b⟩
private def boolEmptyCompl : ComplementedSubset.{0, 0} Bool :=
  ⟨BishopSubset.empty Bool, BishopSubset.empty Bool, fun a _ ↦ PEmpty.elim a⟩
private lemma not_inPos_boolEmptyCompl (x : Bool) : ¬ InPos boolEmptyCompl x :=
  fun ⟨a, _⟩ ↦ PEmpty.elim a
private lemma not_inNeg_boolEmptyCompl (x : Bool) : ¬ InNeg boolEmptyCompl x :=
  fun ⟨a, _⟩ ↦ PEmpty.elim a

/-- Counterexample showing that absorption `(A ∧ B) ∨ A = A` fails for complemented subsets. -/
theorem not_absorption_and_or :
    ∃ A B : ComplementedSubset.{0, 0} Bool, ¬ (cOr (cAnd A B) A).Equiv A := by
  refine ⟨boolUnivPos, boolEmptyCompl, fun h ↦ ?_⟩
  have hpos := (inPos_congr_of_equiv h true).mpr ⟨true, rfl⟩
  rw [inPos_cOr, inPos_cAnd, inNeg_cAnd] at hpos
  have h1 := not_inPos_boolEmptyCompl true; have h0 := not_inNeg_boolEmptyCompl true; tauto

/-- Counterexample showing that absorption `(A ∨ B) ∧ A = A` fails for complemented subsets. -/
theorem not_absorption_or_and :
    ∃ A B : ComplementedSubset.{0, 0} Bool, ¬ (cAnd (cOr A B) A).Equiv A := by
  refine ⟨boolUnivPos, boolEmptyCompl, fun h ↦ ?_⟩
  have hpos := (inPos_congr_of_equiv h true).mpr ⟨true, rfl⟩
  rw [inPos_cAnd, inPos_cOr] at hpos
  have h1 := not_inPos_boolEmptyCompl true; have h0 := not_inNeg_boolEmptyCompl true; tauto

end NonAbsorption

/-! ### 5. Detachable Subsets -/

/-- The detachable inequality on a setoid `X`: `x ≢ y` holds when some `Bool`-valued
setoid homomorphism separates `x` (`true`) and `y` (`false`). -/
@[expose, instance_reducible]
def detachableInequality (X : Type u) [Setoid X] : Inequality X where
  rel := { p : X × X | ∃ f : SetoidHom X Bool, f p.1 = true ∧ f p.2 = false }
  symm' {x y} h := by
    rcases h with ⟨f, hx, hy⟩
    refine ⟨⟨fun z ↦ !(f z), fun {a b} hab ↦ ?_⟩, ?_, ?_⟩
    · have hfab : f a = f b := f.map_equiv hab; simp [hfab]
    · simp [hy]
    · simp [hx]
  not_of_equiv' {x y} h hne := by
    rcases hne with ⟨f, hx, hy⟩
    have hfx : f x = f y := f.map_equiv h; rw [hx, hy] at hfx; exact Bool.noConfusion hfx
  respects' {x x' y y'} hx hy h := by
    rcases h with ⟨f, hfx, hfy⟩
    exact ⟨f, (f.map_equiv hx).symm.trans hfx, (f.map_equiv hy).symm.trans hfy⟩

section Detachable
variable {X : Type u} [Setoid X]

/-- Characterization of `Neq` under `detachableInequality X`. -/
lemma detachableInequality_neq_iff (x y : X) :
    @Neq X _ (detachableInequality X) x y ↔
      ∃ f : SetoidHom X Bool, f x = true ∧ f y = false := Iff.rfl
/-- The positive detachable subset `δ₀¹(f) = { x ∈ X | f x = true }`. -/
@[expose] def delta0Pos (f : SetoidHom X Bool) : BishopSubset.{u, u} X :=
  BishopSubset.ofPred fun x ↦ f x = true
/-- The negative detachable subset `δ₀⁰(f) = { x ∈ X | f x = false }`. -/
@[expose] def delta0Neg (f : SetoidHom X Bool) : BishopSubset.{u, u} X :=
  BishopSubset.ofPred fun x ↦ f x = false
/-- Disjointness of `δ₀¹(f)` and `δ₀⁰(f)` with respect to `detachableInequality X`. -/
lemma delta0_apart (f : SetoidHom X Bool) :
    @Apart X _ (detachableInequality X) (delta0Pos f) (delta0Neg f) :=
  fun a b ↦ ⟨f, (show { x : X // f x = true } from a).2, (show { x : X // f x = false } from b).2⟩
/-- The complemented detachable subset `δ(f) = (δ₀¹(f), δ₀⁰(f))`. -/
@[expose]
def detachableSubset (f : SetoidHom X Bool) : @ComplementedSubset X _ (detachableInequality X) :=
  @ComplementedSubset.mk X _ (detachableInequality X) (delta0Pos f) (delta0Neg f) (delta0_apart f)
/-- Unfolding of `(detachableSubset f).pos`. -/
@[simp] lemma detachableSubset_pos (f : SetoidHom X Bool) :
    (@ComplementedSubset.pos X _ (detachableInequality X) (detachableSubset f)) = delta0Pos f :=
  rfl
/-- Unfolding of `(detachableSubset f).neg`. -/
@[simp] lemma detachableSubset_neg (f : SetoidHom X Bool) :
    (@ComplementedSubset.neg X _ (detachableInequality X) (detachableSubset f)) = delta0Neg f :=
  rfl

/-- Every detachable complemented subset `δ(f)` is total. -/
theorem detachableSubset_isTotal (f : SetoidHom X Bool) :
    @ComplementedSubset.IsTotal X _ (detachableInequality X) (detachableSubset f) := by
  refine (@ComplementedSubset.isTotal_iff X _ (detachableInequality X)
    (detachableSubset f)).mpr (subsetLE_iff_forall_exists.mpr fun (x : X) ↦ ?_)
  cases hfx : f x
  · exact ⟨Sum.inr (show (delta0Neg f).Carrier from ⟨x, hfx⟩), Setoid.refl x⟩
  · exact ⟨Sum.inl (show (delta0Pos f).Carrier from ⟨x, hfx⟩), Setoid.refl x⟩

end Detachable

/-! ### 6. Characteristic Functions and the Correspondence with Partial Functions -/

section Correspondence

section CharFun
variable {X : Type u} [Setoid X] [Inequality X]

/-- The characteristic partial function `χ_A` of a complemented subset `A`. -/
@[expose] def charFunPartial (A : ComplementedSubset.{u, v} X) : PartialFun.{u, v, 0} X Bool where
  dom := A.dom
  toFun | Sum.inl _ => true | Sum.inr _ => false
  map_equiv {z w} hzw := by
    cases z with
    | inl a =>
      cases w with | inl _ => rfl | inr b => exact False.elim (not_equiv_of_neq (A.apart a b) hzw)
    | inr b =>
      cases w with
      | inl a => exact False.elim (not_equiv_of_neq (A.apart a b) (Setoid.symm hzw)) | inr _ => rfl

/-- Domain of `charFunPartial A`. -/
@[simp] lemma charFunPartial_dom (A : ComplementedSubset.{u, v} X) :
    (charFunPartial A).dom = A.dom := rfl
/-- Evaluation of `charFunPartial A` on `Sum.inl`. -/
@[simp, grind =] lemma charFunPartial_toFun_inl (A : ComplementedSubset.{u, v} X)
    (a : A.pos.Carrier) : (charFunPartial A).toFun (Sum.inl a) = true := rfl
/-- Evaluation of `charFunPartial A` on `Sum.inr`. -/
@[simp, grind =] lemma charFunPartial_toFun_inr (A : ComplementedSubset.{u, v} X)
    (b : A.neg.Carrier) : (charFunPartial A).toFun (Sum.inr b) = false := rfl

/-- Every characteristic partial function `χ_A` is strongly extensional. -/
theorem charFun_isStronglyExtensional (A : ComplementedSubset.{u, v} X) :
    (charFunPartial A).IsStronglyExtensional := by
  intro z w hzw; rw [neq_bool_iff] at hzw
  cases z with
  | inl a => cases w with | inl _ => exact False.elim (hzw rfl) | inr b => exact A.apart a b
  | inr b =>
    cases w with | inl a => exact neq_symm (A.apart a b) | inr _ => exact False.elim (hzw rfl)

/-- The characteristic function `χ(A)` as a strongly extensional partial function. -/
@[expose] def charFun (A : ComplementedSubset.{u, v} X) : StronglyExtPartialFun.{u, v, 0} X Bool :=
  ⟨charFunPartial A, charFun_isStronglyExtensional A⟩
/-- Underlying partial function of `charFun A`. -/
@[simp] lemma charFun_val (A : ComplementedSubset.{u, v} X) :
    (charFun A).1 = charFunPartial A := rfl

private lemma charFun_true_iff (A : ComplementedSubset.{u, v} X) (x : X) :
    (∃ z : (charFun A).1.dom.Carrier,
      (charFun A).1.dom.toFun z ≈ x ∧ (charFun A).1.toFun z = true) ↔ InPos A x := by
  constructor
  · rintro ⟨z, hz, hval⟩
    cases z with | inl a => exact ⟨a, hz⟩ | inr _ => exact False.elim (Bool.noConfusion hval)
  · rintro ⟨a, ha⟩; exact ⟨Sum.inl a, ha, rfl⟩

private lemma charFun_false_iff (A : ComplementedSubset.{u, v} X) (x : X) :
    (∃ z : (charFun A).1.dom.Carrier,
      (charFun A).1.dom.toFun z ≈ x ∧ (charFun A).1.toFun z = false) ↔ InNeg A x := by
  constructor
  · rintro ⟨z, hz, hval⟩
    cases z with | inl _ => exact False.elim (Bool.noConfusion hval) | inr b => exact ⟨b, hz⟩
  · rintro ⟨b, hb⟩; exact ⟨Sum.inr b, hb, rfl⟩

/-- `charFun` preserves `ComplementedSubset.Equiv`. -/
theorem charFun_congr {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) : PartialFun.Equiv (charFun A).1 (charFun B).1 := by
  refine partialFun_bool_equiv_iff.mpr fun x ↦ ?_
  rw [charFun_true_iff, charFun_true_iff, charFun_false_iff, charFun_false_iff]
  exact ⟨inPos_congr_of_equiv h x, inNeg_congr_of_equiv h x⟩

end CharFun

/-- For a detachable subset `δ(f)`, its characteristic function agrees with `f`. -/
theorem charFun_detachableSubset {X : Type u} [Setoid X] (f : SetoidHom X Bool) :
    @PartialFun.Equiv X Bool _ _
      (@charFun X _ (detachableInequality X) (detachableSubset f)).1
      (PartialFun.ofSetoidHom f) := by
  refine partialFun_bool_equiv_iff.mpr fun x ↦ ⟨?_, ?_⟩
  · constructor
    · rintro ⟨z, hz, hval⟩; cases z with
      | inl a => exact ⟨x, Setoid.refl x,
          (f.map_equiv hz).symm.trans (show { y : X // f y = true } from a).2⟩
      | inr _ => exact False.elim (Bool.noConfusion hval)
    · rintro ⟨y, hy, hfy⟩; exact ⟨Sum.inl (show (delta0Pos f).Carrier from ⟨y, hfy⟩), hy, rfl⟩
  · constructor
    · rintro ⟨z, hz, hval⟩; cases z with
      | inl _ => exact False.elim (Bool.noConfusion hval)
      | inr b => exact ⟨x, Setoid.refl x,
          (f.map_equiv hz).symm.trans (show { y : X // f y = false } from b).2⟩
    · rintro ⟨y, hy, hfy⟩; exact ⟨Sum.inr (show (delta0Neg f).Carrier from ⟨y, hfy⟩), hy, rfl⟩

section DeltaPosNeg
variable {X : Type u} [Setoid X]

/-- The positive locus `δ¹(f) = { a ∈ dom(f) | f(a) = true }`. -/
@[expose] def deltaPos (f : PartialFun.{u, v, 0} X Bool) : BishopSubset.{u, v} X :=
  ⟨{ a : f.dom.Carrier // f.toFun a = true },
    Setoid.comap (fun a ↦ f.dom.toFun a.1) inferInstance,
    fun a ↦ f.dom.toFun a.1, fun h ↦ h, fun h ↦ h⟩
/-- The negative locus `δ⁰(f) = { a ∈ dom(f) | f(a) = false }`. -/
@[expose] def deltaNeg (f : PartialFun.{u, v, 0} X Bool) : BishopSubset.{u, v} X :=
  ⟨{ a : f.dom.Carrier // f.toFun a = false },
    Setoid.comap (fun a ↦ f.dom.toFun a.1) inferInstance,
    fun a ↦ f.dom.toFun a.1, fun h ↦ h, fun h ↦ h⟩
/-- Evaluation of `(deltaPos f).toFun`. -/
@[simp, grind =] lemma deltaPos_toFun (f : PartialFun.{u, v, 0} X Bool)
    (a : (deltaPos f).Carrier) : (deltaPos f).toFun a = f.dom.toFun a.1 := rfl
/-- Evaluation of `(deltaNeg f).toFun`. -/
@[simp, grind =] lemma deltaNeg_toFun (f : PartialFun.{u, v, 0} X Bool)
    (b : (deltaNeg f).Carrier) : (deltaNeg f).toFun b = f.dom.toFun b.1 := rfl

end DeltaPosNeg

section Delta
variable {X : Type u} [Setoid X] [Inequality X]

/-- For a strongly extensional partial function `f`, `δ¹(f)` and `δ⁰(f)` are apart. -/
lemma delta_apart (f : StronglyExtPartialFun.{u, v, 0} X Bool) :
    Apart (deltaPos f.1) (deltaNeg f.1) := by
  intro a b; apply f.2; rw [neq_bool_iff, a.2, b.2]; exact Bool.noConfusion
/-- The complemented subset `δ(f) = (δ¹(f), δ⁰(f))` associated to `f`. -/
@[expose] def delta (f : StronglyExtPartialFun.{u, v, 0} X Bool) : ComplementedSubset.{u, v} X :=
  ⟨deltaPos f.1, deltaNeg f.1, delta_apart f⟩
/-- Unfolding of `(delta f).pos`. -/
@[simp] lemma delta_pos (f : StronglyExtPartialFun.{u, v, 0} X Bool) :
    (delta f).pos = deltaPos f.1 := rfl
/-- Unfolding of `(delta f).neg`. -/
@[simp] lemma delta_neg (f : StronglyExtPartialFun.{u, v, 0} X Bool) :
    (delta f).neg = deltaNeg f.1 := rfl

private lemma inPos_delta_iff (f : StronglyExtPartialFun.{u, v, 0} X Bool) (x : X) :
    InPos (delta f) x ↔ ∃ a : f.1.dom.Carrier, f.1.dom.toFun a ≈ x ∧ f.1.toFun a = true :=
  ⟨fun ⟨⟨a, ha⟩, hx⟩ ↦ ⟨a, hx, ha⟩, fun ⟨a, hx, ha⟩ ↦ ⟨⟨a, ha⟩, hx⟩⟩
private lemma inNeg_delta_iff (f : StronglyExtPartialFun.{u, v, 0} X Bool) (x : X) :
    InNeg (delta f) x ↔ ∃ a : f.1.dom.Carrier, f.1.dom.toFun a ≈ x ∧ f.1.toFun a = false :=
  ⟨fun ⟨⟨a, ha⟩, hx⟩ ↦ ⟨a, hx, ha⟩, fun ⟨a, hx, ha⟩ ↦ ⟨⟨a, ha⟩, hx⟩⟩

/-- `delta` preserves `PartialFun.Equiv`. -/
theorem delta_congr {f : StronglyExtPartialFun.{u, v₁, 0} X Bool}
    {g : StronglyExtPartialFun.{u, v₂, 0} X Bool} (h : PartialFun.Equiv f.1 g.1) :
    (delta f).Equiv (delta g) := by
  have he := partialFun_bool_equiv_iff.mp h
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [inPos_delta_iff, inPos_delta_iff]; exact (he x).1
  · rw [inNeg_delta_iff, inNeg_delta_iff]; exact (he x).2

/-- `delta` is left inverse to `charFun`: `δ(χ(A)) = A`. -/
theorem delta_charFun (A : ComplementedSubset.{u, v} X) : (delta (charFun A)).Equiv A :=
  complementedSubset_equiv_of_pointwise
    (fun x ↦ (inPos_delta_iff (charFun A) x).trans (charFun_true_iff A x))
    (fun x ↦ (inNeg_delta_iff (charFun A) x).trans (charFun_false_iff A x))

/-- `charFun` is left inverse to `delta`: `χ(δ(f)) = f`. -/
theorem charFun_delta (f : StronglyExtPartialFun.{u, v, 0} X Bool) :
    PartialFun.Equiv (charFun (delta f)).1 f.1 := by
  refine partialFun_bool_equiv_iff.mpr fun x ↦ ?_
  rw [charFun_true_iff, charFun_false_iff, inPos_delta_iff, inNeg_delta_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `delta` commutes with negation: `δ(~f) = -δ(f)`. -/
theorem delta_seNot (f : StronglyExtPartialFun.{u, v, 0} X Bool) :
    (delta (seNot f)).Equiv (cNeg (delta f)) := by
  refine complementedSubset_equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_)
  · simp [inPos_delta_iff, inPos_cNeg, inNeg_delta_iff, seNot]
  · simp [inNeg_delta_iff, inNeg_cNeg, inPos_delta_iff, seNot]

/-- `charFun` commutes with negation: `χ_{-A} = ~χ_A`. -/
theorem charFun_cNeg (A : ComplementedSubset.{u, v} X) :
    PartialFun.Equiv (charFun (cNeg A)).1 (pNot (charFun A).1) := by
  refine partialFun_bool_equiv_iff.mpr fun x ↦ ?_
  rw [charFun_true_iff, charFun_false_iff, inPos_cNeg, inNeg_cNeg]
  simp only [pNot_dom, pNot_toFun, Bool.not_eq_true', Bool.not_eq_false']
  rw [← charFun_false_iff, ← charFun_true_iff]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- `charFun` preserves disjunction: `χ_{A ∨ B} = χ_A ∨ χ_B`. -/
theorem charFun_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    PartialFun.Equiv (charFun (cOr A B)).1 (pOr (charFun A).1 (charFun B).1) := by
  refine partialFun_bool_equiv_iff.mpr fun x ↦ ⟨?_, ?_⟩
  · rw [charFun_true_iff, inPos_cOr, ← charFun_true_iff A, ← charFun_true_iff B,
      ← charFun_false_iff A, ← charFun_false_iff B]
    constructor
    · rintro ((⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩ | ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩) |
        ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩) <;> exact ⟨⟨(za, zb), Setoid.trans ha (Setoid.symm hb)⟩,
          ha, by dsimp only [pOr]; rw [hta, htb]; rfl⟩
    · rintro ⟨⟨⟨za, zb⟩, hab⟩, ha, hval⟩
      have hb : (charFun B).1.dom.toFun zb ≈ x := Setoid.trans (Setoid.symm hab) ha
      dsimp only [pOr] at hval
      cases hta : (charFun A).1.toFun za <;> cases htb : (charFun B).1.toFun zb
      · rw [hta, htb] at hval; cases hval
      · exact Or.inr ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩
      · exact Or.inl (Or.inr ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩)
      · exact Or.inl (Or.inl ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩)
  · rw [charFun_false_iff, inNeg_cOr, ← charFun_false_iff A, ← charFun_false_iff B]
    constructor
    · rintro ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩
      exact ⟨⟨(za, zb), Setoid.trans ha (Setoid.symm hb)⟩, ha,
        by dsimp only [pOr]; rw [hta, htb]; rfl⟩
    · rintro ⟨⟨⟨za, zb⟩, hab⟩, ha, hval⟩
      dsimp only [pOr] at hval; obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hval
      exact ⟨⟨za, ha, h1⟩, ⟨zb, Setoid.trans (Setoid.symm hab) ha, h2⟩⟩

/-- `charFun` preserves conjunction: `χ_{A ∧ B} = χ_A ∧ χ_B`. -/
theorem charFun_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    PartialFun.Equiv (charFun (cAnd A B)).1 (pAnd (charFun A).1 (charFun B).1) := by
  refine partialFun_bool_equiv_iff.mpr fun x ↦ ⟨?_, ?_⟩
  · rw [charFun_true_iff, inPos_cAnd, ← charFun_true_iff A, ← charFun_true_iff B]
    constructor
    · rintro ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩
      exact ⟨⟨(za, zb), Setoid.trans ha (Setoid.symm hb)⟩, ha,
        by dsimp only [pAnd]; rw [hta, htb]; rfl⟩
    · rintro ⟨⟨⟨za, zb⟩, hab⟩, ha, hval⟩
      dsimp only [pAnd] at hval; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hval
      exact ⟨⟨za, ha, h1⟩, ⟨zb, Setoid.trans (Setoid.symm hab) ha, h2⟩⟩
  · rw [charFun_false_iff, inNeg_cAnd, ← charFun_true_iff A, ← charFun_true_iff B,
      ← charFun_false_iff A, ← charFun_false_iff B]
    constructor
    · rintro ((⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩ | ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩) |
        ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩) <;> exact ⟨⟨(za, zb), Setoid.trans ha (Setoid.symm hb)⟩,
          ha, by dsimp only [pAnd]; rw [hta, htb]; rfl⟩
    · rintro ⟨⟨⟨za, zb⟩, hab⟩, ha, hval⟩
      have hb : (charFun B).1.dom.toFun zb ≈ x := Setoid.trans (Setoid.symm hab) ha
      dsimp only [pAnd] at hval
      cases hta : (charFun A).1.toFun za <;> cases htb : (charFun B).1.toFun zb
      · exact Or.inr ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩
      · exact Or.inl (Or.inr ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩)
      · exact Or.inl (Or.inl ⟨⟨za, ha, hta⟩, ⟨zb, hb, htb⟩⟩)
      · rw [hta, htb] at hval; cases hval

/-- `charFun` preserves difference: `χ_{A - B} = χ_A ∧ (~χ_B)`. -/
theorem charFun_cDiff (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    PartialFun.Equiv (charFun (cDiff A B)).1 (pDiff (charFun A).1 (charFun B).1) :=
  PartialFun.equiv_trans (charFun_cAnd A (cNeg B))
    (pAnd_congr (PartialFun.equiv_refl _) (charFun_cNeg B))

/-- `delta` preserves disjunction: `δ(f) ∨ δ(g) = δ(f ∨ g)`. -/
theorem delta_seOr (f : StronglyExtPartialFun.{u, v₁, 0} X Bool)
    (g : StronglyExtPartialFun.{u, v₂, 0} X Bool) :
    (cOr (delta f) (delta g)).Equiv (delta (seOr f g)) :=
  ComplementedSubset.equiv_trans
    (ComplementedSubset.equiv_symm (delta_charFun (cOr (delta f) (delta g))))
    (delta_congr (PartialFun.equiv_trans (charFun_cOr (delta f) (delta g))
      (pOr_congr (charFun_delta f) (charFun_delta g))))

/-- `delta` preserves conjunction: `δ(f) ∧ δ(g) = δ(f ∧ g)`. -/
theorem delta_seAnd (f : StronglyExtPartialFun.{u, v₁, 0} X Bool)
    (g : StronglyExtPartialFun.{u, v₂, 0} X Bool) :
    (cAnd (delta f) (delta g)).Equiv (delta (seAnd f g)) :=
  ComplementedSubset.equiv_trans
    (ComplementedSubset.equiv_symm (delta_charFun (cAnd (delta f) (delta g))))
    (delta_congr (PartialFun.equiv_trans (charFun_cAnd (delta f) (delta g))
      (pAnd_congr (charFun_delta f) (charFun_delta g))))

/-- `delta` preserves difference: `δ(f) - δ(g) = δ(f ~ g)`. -/
theorem delta_seDiff (f : StronglyExtPartialFun.{u, v₁, 0} X Bool)
    (g : StronglyExtPartialFun.{u, v₂, 0} X Bool) :
    (cDiff (delta f) (delta g)).Equiv (delta (seDiff f g)) :=
  ComplementedSubset.equiv_trans
    (cAnd_congr (ComplementedSubset.equiv_refl _) (ComplementedSubset.equiv_symm (delta_seNot g)))
    (delta_seAnd f (seNot g))

end Delta

end Correspondence

end Papers.arxiv_2207_08684.BishopMeasure
