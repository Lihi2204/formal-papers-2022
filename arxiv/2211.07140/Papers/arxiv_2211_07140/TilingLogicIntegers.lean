module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingLogicTheory
public import Mathlib.Algebra.Order.Ring.Defs

import TauCeti.ModelTheory.Semantics
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Sorted Subtypes and Internal Ordered Ring for `tilingBaseTheory`

Extracts the sorted subtypes (`ZRing`, `ZVec`, `Grp`, `InternalZSet`, `InternalGSet`) from any
`(TilingLang d).Structure M'` and proves that `ZRing d M'` is a discrete strict ordered
commutative ring with Euclidean division, first-order induction, and numeral realization when
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$.

## Main declarations

- `Papers.arxiv_2211_07140.ZRing`, `Papers.arxiv_2211_07140.ZVec`,
  `Papers.arxiv_2211_07140.Grp`: sorted subtypes extracted from any `(TilingLang d).Structure M'`.
- `Papers.arxiv_2211_07140.InternalZSet`, `Papers.arxiv_2211_07140.InternalGSet`: internal
  subsets of `ZVec` and `Grp`.
- `Papers.arxiv_2211_07140.zringCommRing`, `Papers.arxiv_2211_07140.zringLinearOrder`,
  `Papers.arxiv_2211_07140.zringIsStrictOrderedRing`, `Papers.arxiv_2211_07140.zring_discrete`,
  `Papers.arxiv_2211_07140.zring_euclid`, `Papers.arxiv_2211_07140.zring_ind`: internal
  discrete ordered ring operations, Euclidean division, and first-order induction.
- `Papers.arxiv_2211_07140.realize_natTerm`, `Papers.arxiv_2211_07140.realize_intTerm`:
  realization of closed syntactic numerals in `ZRing d M'`.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446): internal sorted
    domain types and ordered integer arithmetic inside models of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language

namespace Papers.arxiv_2211_07140

/-! ### Sorted Subtypes Extracted from a `TilingLang d` Structure -/

section Carriers

/-- Internal integers of a `(TilingLang d).Structure M'`. -/
@[ext]
structure ZRing (d : ℕ) (M' : Type*) [(TilingLang d).Structure M'] where
  /-- Underlying carrier element. -/
  val : M'
  /-- Sort membership in `isInt`. -/
  mem : Structure.RelMap (L := TilingLang d) .isInt ![val]

/-- Internal lattice vectors $(\mathbb{Z}^{M'})^d$ of a `(TilingLang d).Structure M'`. -/
@[ext]
structure ZVec (d : ℕ) (M' : Type*) [(TilingLang d).Structure M'] where
  /-- Underlying carrier element. -/
  val : M'
  /-- Sort membership in `isZVec`. -/
  mem : Structure.RelMap (L := TilingLang d) .isZVec ![val]

/-- Internal quotient group $\Gamma^{M'}$ of a `(TilingLang d).Structure M'`. -/
@[ext]
structure Grp (d : ℕ) (M' : Type*) [(TilingLang d).Structure M'] where
  /-- Underlying carrier element. -/
  val : M'
  /-- Sort membership in `isGrp`. -/
  mem : Structure.RelMap (L := TilingLang d) .isGrp ![val]

/-- Internal subset of `ZVec d M'` represented by an element of sort `isZSet`. -/
@[ext]
structure InternalZSet (d : ℕ) (M' : Type*) [(TilingLang d).Structure M'] where
  /-- Underlying set code in `M'`. -/
  rep : M'
  /-- Sort membership in `isZSet`. -/
  mem_rep : Structure.RelMap (L := TilingLang d) .isZSet ![rep]

/-- Underlying Lean `Set (ZVec d M')` denoted by an `InternalZSet`. -/
def InternalZSet.carrier {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (S : InternalZSet d M') : Set (ZVec d M') :=
  { v | Structure.RelMap (L := TilingLang d) .memZSet ![v.val, S.rep] }

@[simp]
theorem InternalZSet.mem_carrier {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (S : InternalZSet d M') (v : ZVec d M') :
    v ∈ S.carrier ↔ Structure.RelMap (L := TilingLang d) .memZSet ![v.val, S.rep] :=
  Iff.rfl

/-- Internal subset of `Grp d M'` represented by an element of sort `isGSet`. -/
@[ext]
structure InternalGSet (d : ℕ) (M' : Type*) [(TilingLang d).Structure M'] where
  /-- Underlying set code in `M'`. -/
  rep : M'
  /-- Sort membership in `isGSet`. -/
  mem_rep : Structure.RelMap (L := TilingLang d) .isGSet ![rep]

/-- Underlying Lean `Set (Grp d M')` denoted by an `InternalGSet`. -/
def InternalGSet.carrier {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (A : InternalGSet d M') : Set (Grp d M') :=
  { g | Structure.RelMap (L := TilingLang d) .memGSet ![g.val, A.rep] }

@[simp]
theorem InternalGSet.mem_carrier {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (A : InternalGSet d M') (g : Grp d M') :
    g ∈ A.carrier ↔ Structure.RelMap (L := TilingLang d) .memGSet ![g.val, A.rep] :=
  Iff.rfl

end Carriers

/-! ### Private Realization Helpers -/

section Helpers

private lemma realize_base_mem {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {σ : (TilingLang d).Sentence} (hσ : σ ∈ tilingBaseTheory d π hD) :
    M' ⊨ σ :=
  @Theory.Model.realize_of_mem (TilingLang d) M' _ (tilingBaseTheory d π hD) hM σ hσ

private lemma realize_rel1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (R : TilingRel 1) (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (@BoundedFormula.rel (TilingLang d) α n 1 R ![t]).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) R ![t.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := TilingLang d) R (fun i ↦ (![t] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := TilingLang d) R) (funext fun i ↦ ?_))
  fin_cases i; rfl

private lemma realize_rel2 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (R : TilingRel 2) (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    (@BoundedFormula.rel (TilingLang d) α n 2 R ![t₁, t₂]).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) R
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := TilingLang d) R
      (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := TilingLang d) R) (funext fun i ↦ ?_))
  fin_cases i <;> rfl

private lemma realize_fun0 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 0) :
    (@Term.func (TilingLang d) α 0 f Fin.elim0).realize w =
      Structure.funMap (L := TilingLang d) f Fin.elim0 := by
  change Structure.funMap (L := TilingLang d) f
      (fun i ↦ (Fin.elim0 i : (TilingLang d).Term α).realize w) = _
  congr 1; ext i; exact Fin.elim0 i

private lemma realize_fun1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 1) (t : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 1 f ![t]).realize w =
      Structure.funMap (L := TilingLang d) f ![t.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t] i).realize w) = _
  congr 1; ext i; fin_cases i; rfl

private lemma realize_fun2 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 2) (t₁ t₂ : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 2 f ![t₁, t₂]).realize w =
      Structure.funMap (L := TilingLang d) f ![t₁.realize w, t₂.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t₁, t₂] i).realize w) = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_isIntF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isIntF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .isInt ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .isInt t

private lemma realize_leIntF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M')
    (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    (leIntF t₁ t₂).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .leInt
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] :=
  realize_rel2 v xs .leInt t₁ t₂

private lemma realize_zeroIntT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') :
    (zeroIntT (d := d)).realize w = Structure.funMap (L := TilingLang d) .zeroInt Fin.elim0 :=
  realize_fun0 w .zeroInt

private lemma realize_oneIntT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') :
    (oneIntT (d := d)).realize w = Structure.funMap (L := TilingLang d) .oneInt Fin.elim0 :=
  realize_fun0 w .oneInt

private lemma realize_negIntT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (t : (TilingLang d).Term α) :
    (negIntT t).realize w = Structure.funMap (L := TilingLang d) .negInt ![t.realize w] :=
  realize_fun1 w .negInt t

private lemma realize_addIntT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) :
    (addIntT t₁ t₂).realize w =
      Structure.funMap (L := TilingLang d) .addInt ![t₁.realize w, t₂.realize w] :=
  realize_fun2 w .addInt t₁ t₂

private lemma realize_mulIntT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) :
    (mulIntT t₁ t₂).realize w =
      Structure.funMap (L := TilingLang d) .mulInt ![t₁.realize w, t₂.realize w] :=
  realize_fun2 w .mulInt t₁ t₂

end Helpers

/-! ### Internal Integer Ring, Order, Euclidean Division, and Induction -/

section InternalIntegers

private def zringZero {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    ZRing d M' :=
  ⟨Structure.funMap (L := TilingLang d) .zeroInt Fin.elim0, by
    have h := realize_base_mem hM (σ := isIntF zeroIntT)
      (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
    change (isIntF (d := d) zeroIntT).Realize default default at h
    rw [realize_isIntF, realize_zeroIntT] at h
    exact h⟩

private def zringOne {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    ZRing d M' :=
  ⟨Structure.funMap (L := TilingLang d) .oneInt Fin.elim0, by
    have h := realize_base_mem hM (σ := isIntF oneIntT)
      (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
    change (isIntF (d := d) oneIntT).Realize default default at h
    rw [realize_isIntF, realize_oneIntT] at h
    exact h⟩

private def zringNeg {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a : ZRing d M') : ZRing d M' :=
  ⟨Structure.funMap (L := TilingLang d) .negInt ![a.val], by
    have h := realize_base_mem hM (σ := ∀' (isIntF (bv0 (n := 0)) ⟹ isIntF (negIntT bv0)))
      (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
    have ha := (Sentence.realize_alls _).mp h ![a.val]
    rw [BoundedFormula.realize_imp, realize_isIntF, realize_isIntF,
      realize_negIntT, realize_bv0] at ha
    exact ha a.mem⟩

private def zringAdd {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') : ZRing d M' :=
  ⟨Structure.funMap (L := TilingLang d) .addInt ![a.val, b.val], by
    have h := realize_base_mem hM
      (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ isIntF (addIntT bv0 bv1)))
      (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
    have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_isIntF, realize_isIntF,
      realize_isIntF, realize_addIntT, realize_bv0, realize_bv1] at hab
    exact hab a.mem b.mem⟩

private def zringMul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') : ZRing d M' :=
  ⟨Structure.funMap (L := TilingLang d) .mulInt ![a.val, b.val], by
    have h := realize_base_mem hM
      (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ isIntF (mulIntT bv0 bv1)))
      (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
    have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_isIntF, realize_isIntF,
      realize_isIntF, realize_mulIntT, realize_bv0, realize_bv1] at hab
    exact hab a.mem b.mem⟩

/-- Commutative ring structure on `ZRing d M'` for any `M' ⊨ tilingBaseTheory d π hD`. -/
@[instance_reducible]
noncomputable def zringCommRing {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    CommRing (ZRing d M') :=
  let _ : Zero (ZRing d M') := ⟨zringZero hM⟩
  let _ : One (ZRing d M') := ⟨zringOne hM⟩
  let _ : Neg (ZRing d M') := ⟨zringNeg hM⟩
  let _ : Add (ZRing d M') := ⟨zringAdd hM⟩
  let _ : Mul (ZRing d M') := ⟨zringMul hM⟩
  CommRing.ofMinimalAxioms
    (fun a b c ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
          (addIntT (addIntT bv0 bv1) bv2 =' addIntT bv0 (addIntT bv1 bv2))))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have habc := (Sentence.realize_alls _).mp h ![a.val, b.val, c.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_addIntT, realize_bv0, realize_bv1, realize_bv2] at habc
      exact habc a.mem b.mem c.mem)
    (fun a ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' (isIntF (bv0 (n := 0)) ⟹ (addIntT zeroIntT bv0 =' bv0)))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have ha := (Sentence.realize_alls _).mp h ![a.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_addIntT, realize_zeroIntT, realize_bv0] at ha
      exact ha a.mem)
    (fun a ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' (isIntF (bv0 (n := 0)) ⟹ (addIntT (negIntT bv0) bv0 =' zeroIntT)))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have ha := (Sentence.realize_alls _).mp h ![a.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_addIntT, realize_negIntT, realize_zeroIntT, realize_bv0] at ha
      exact ha a.mem)
    (fun a b c ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
          (mulIntT (mulIntT bv0 bv1) bv2 =' mulIntT bv0 (mulIntT bv1 bv2))))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have habc := (Sentence.realize_alls _).mp h ![a.val, b.val, c.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_mulIntT, realize_bv0, realize_bv1, realize_bv2] at habc
      exact habc a.mem b.mem c.mem)
    (fun a b ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ (mulIntT bv0 bv1 =' mulIntT bv1 bv0)))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_mulIntT, realize_bv0, realize_bv1] at hab
      exact hab a.mem b.mem)
    (fun a ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' (isIntF (bv0 (n := 0)) ⟹ (mulIntT oneIntT bv0 =' bv0)))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have ha := (Sentence.realize_alls _).mp h ![a.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_mulIntT, realize_oneIntT, realize_bv0] at ha
      exact ha a.mem)
    (fun a b c ↦ ZRing.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
          (mulIntT bv0 (addIntT bv1 bv2) =' addIntT (mulIntT bv0 bv1) (mulIntT bv0 bv2))))
        (intRingAxioms_subset π hD (by rw [intRingAxioms_def]; simp))
      have habc := (Sentence.realize_alls _).mp h ![a.val, b.val, c.val]
      simp only [BoundedFormula.realize_imp, realize_isIntF, BoundedFormula.realize_bdEqual,
        realize_mulIntT, realize_addIntT, realize_bv0, realize_bv1, realize_bv2] at habc
      exact habc a.mem b.mem c.mem)

private def zringLe {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (a b : ZRing d M') : Prop :=
  Structure.RelMap (L := TilingLang d) .leInt ![a.val, b.val]

/-- Linear order on `ZRing d M'` for any `M' ⊨ tilingBaseTheory d π hD`. -/
@[instance_reducible]
noncomputable def zringLinearOrder {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    LinearOrder (ZRing d M') := by
  classical
  exact
    { le := zringLe
      lt := fun a b ↦ zringLe a b ∧ ¬ zringLe b a
      le_refl := fun a ↦ by
        have h := realize_base_mem hM
          (σ := ∀' (isIntF (bv0 (n := 0)) ⟹ leIntF bv0 bv0))
          (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
        have ha := (Sentence.realize_alls _).mp h ![a.val]
        simp only [BoundedFormula.realize_imp, realize_isIntF, realize_leIntF,
          realize_bv0] at ha
        exact ha a.mem
      le_trans := fun a b c hab hbc ↦ by
        have h := realize_base_mem hM
          (σ := ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
            leIntF bv0 bv1 ⟹ leIntF bv1 bv2 ⟹ leIntF bv0 bv2))
          (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
        have habc := (Sentence.realize_alls _).mp h ![a.val, b.val, c.val]
        simp only [BoundedFormula.realize_imp, realize_isIntF, realize_leIntF,
          realize_bv0, realize_bv1, realize_bv2] at habc
        exact habc a.mem b.mem c.mem hab hbc
      le_antisymm := fun a b hab hba ↦ ZRing.ext <| by
        have h := realize_base_mem hM
          (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹
            leIntF bv0 bv1 ⟹ leIntF bv1 bv0 ⟹ (bv0 =' bv1)))
          (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
        have hab' := (Sentence.realize_alls _).mp h ![a.val, b.val]
        simp only [BoundedFormula.realize_imp, realize_isIntF, realize_leIntF,
          BoundedFormula.realize_bdEqual, realize_bv0, realize_bv1] at hab'
        exact hab' a.mem b.mem hab hba
      le_total := fun a b ↦ by
        have h := realize_base_mem hM
          (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ (leIntF bv0 bv1 ⊔ leIntF bv1 bv0)))
          (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
        have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_isIntF,
          realize_leIntF, realize_bv0, realize_bv1] at hab
        exact hab a.mem b.mem
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      toDecidableLE := Classical.decRel _ }

/-- `ZRing d M'` is a strict ordered commutative ring. -/
theorem zringIsStrictOrderedRing {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    @IsStrictOrderedRing (ZRing d M') (zringCommRing hM).toSemiring
      (zringLinearOrder hM).toPartialOrder := by
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
  have h10 : ¬ ((1 : ZRing d M') ≤ (0 : ZRing d M')) := by
    have h := realize_base_mem hM (σ := ∼(leIntF oneIntT zeroIntT))
      (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
    rw [Sentence.realize_not] at h
    change ¬ (leIntF (d := d) oneIntT zeroIntT).Realize default default at h
    rw [realize_leIntF, realize_oneIntT, realize_zeroIntT] at h
    exact h
  have h01 : (0 : ZRing d M') < (1 : ZRing d M') := lt_of_not_ge h10
  have _ : ZeroLEOneClass (ZRing d M') := ⟨h01.le⟩
  have _ : Nontrivial (ZRing d M') := ⟨⟨1, 0, h01.ne'⟩⟩
  have _ : IsOrderedAddMonoid (ZRing d M') :=
    { add_le_add_left := fun a b hab c ↦ by
        have h := realize_base_mem hM
          (σ := ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
            leIntF bv0 bv1 ⟹ leIntF (addIntT bv2 bv0) (addIntT bv2 bv1)))
          (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
        have habc := (Sentence.realize_alls _).mp h ![a.val, b.val, c.val]
        simp only [BoundedFormula.realize_imp, realize_isIntF, realize_leIntF,
          realize_addIntT, realize_bv0, realize_bv1, realize_bv2] at habc
        rw [add_comm a c, add_comm b c]
        exact habc a.mem b.mem c.mem hab }
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    have h := realize_base_mem hM
      (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹
        ltIntF zeroIntT bv0 ⟹ ltIntF zeroIntT bv1 ⟹ ltIntF zeroIntT (mulIntT bv0 bv1)))
      (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
    have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      realize_isIntF, ltIntF_def, realize_leIntF, realize_zeroIntT, realize_mulIntT,
      realize_bv0, realize_bv1] at hab
    exact hab a.mem b.mem ha hb

theorem zring_discrete {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    ∀ a : ZRing d M', (0 : ZRing d M') < a → (1 : ZRing d M') ≤ a := by
  intro _ _ a ha
  have h := realize_base_mem hM
    (σ := ∀' (isIntF (bv0 (n := 0)) ⟹ ltIntF zeroIntT bv0 ⟹ leIntF oneIntT bv0))
    (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
  have ha' := (Sentence.realize_alls _).mp h ![a.val]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_isIntF, ltIntF_def, realize_leIntF, realize_zeroIntT, realize_oneIntT,
    realize_bv0] at ha'
  exact ha' a.mem ha

theorem zring_euclid {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    ∀ a b : ZRing d M', (0 : ZRing d M') < b →
      ∃ q r : ZRing d M', a = b * q + r ∧ (0 : ZRing d M') ≤ r ∧ r < b := by
  intro _ _ a b hb
  have h := realize_base_mem hM
    (σ := ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ ltIntF zeroIntT bv1 ⟹
      ∃' ∃' (isIntF (bv2 (n := 1)) ⊓ isIntF bv3 ⊓
        (bv0 =' addIntT (mulIntT bv1 bv2) bv3) ⊓ leIntF zeroIntT bv3 ⊓ ltIntF bv3 bv1)))
    (intOrderAxioms_subset π hD (by rw [intOrderAxioms_def]; simp))
  have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_isIntF, ltIntF_def, realize_leIntF,
    realize_zeroIntT, realize_addIntT, realize_mulIntT, realize_bv0, realize_bv1, realize_bv2,
    realize_bv3, BoundedFormula.realize_bdEqual] at hab
  obtain ⟨q, r, ⟨⟨⟨⟨hq, hr⟩, heq⟩, hr0⟩, hrb⟩⟩ := hab a.mem b.mem hb
  exact ⟨⟨q, hq⟩, ⟨r, hr⟩, ZRing.ext heq, hr0, hrb⟩

theorem zring_ind {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {n : ℕ} (φ : (TilingLang d).BoundedFormula Empty (n + 1)) (xs : Fin n → M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    φ.Realize Empty.elim (Fin.snoc xs (0 : ZRing d M').val) →
    (∀ m : ZRing d M', (0 : ZRing d M') ≤ m →
      φ.Realize Empty.elim (Fin.snoc xs m.val) →
      φ.Realize Empty.elim (Fin.snoc xs (m + 1).val)) →
    ∀ m : ZRing d M', (0 : ZRing d M') ≤ m →
      φ.Realize Empty.elim (Fin.snoc xs m.val) := by
  intro _ _ h0 hstep m hm0
  let mVar : (TilingLang d).Term (Empty ⊕ Fin (n + 1)) := bvTerm (Fin.last n)
  let φ0 : (TilingLang d).BoundedFormula Empty n := φ.substLast zeroIntT
  let φStep : (TilingLang d).BoundedFormula Empty n :=
    ∀' (isIntF mVar ⟹ leIntF zeroIntT mVar ⟹ φ ⟹
      ((φ.liftAt 1 n).substLast (addIntT mVar oneIntT)))
  let φConcl : (TilingLang d).BoundedFormula Empty n :=
    ∀' (isIntF mVar ⟹ leIntF zeroIntT mVar ⟹ φ)
  have hmem : (φ0 ⟹ φStep ⟹ φConcl).alls ∈ tilingBaseTheory d π hD :=
    intIndAxioms_subset π hD (by rw [intIndAxioms_def]; exact ⟨n, φ, rfl⟩)
  have hreal := (Sentence.realize_alls (φ0 ⟹ φStep ⟹ φConcl)).mp (realize_base_mem hM hmem) xs
  simp only [φ0, φStep, φConcl, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_substLast, realize_isIntF, realize_leIntF, realize_addIntT,
    realize_zeroIntT, realize_oneIntT, mVar, realize_bvTerm, Fin.snoc_last] at hreal
  have hconcl := hreal h0 (fun x hx hx0 hφx ↦ by
    have hs := hstep ⟨x, hx⟩ hx0 hφx
    rw [realize_liftAt_one_snoc_snoc]
    exact hs)
  exact hconcl m.val m.mem hm0

theorem realize_natTerm {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (v : α → M') :
    ∀ k : ℕ,
      let _ : CommRing (ZRing d M') := zringCommRing hM
      (natTerm (d := d) k).realize v = ((k : ZRing d M').val)
  | 0 => by
    dsimp only
    let _ : CommRing (ZRing d M') := zringCommRing hM
    rw [natTerm_zero, realize_zeroIntT]
    rfl
  | k + 1 => by
    dsimp only
    let _ : CommRing (ZRing d M') := zringCommRing hM
    have ih := realize_natTerm hM v k
    rw [natTerm_succ, realize_addIntT, realize_oneIntT, ih]
    change (zringAdd hM (k : ZRing d M') (1 : ZRing d M')).val = (((k + 1 : ℕ) : ZRing d M').val)
    rw [Nat.cast_succ]
    rfl

theorem realize_intTerm {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (v : α → M') (z : ℤ) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (intTerm (d := d) z).realize v = ((z : ZRing d M').val) := by
  dsimp only
  let _ : CommRing (ZRing d M') := zringCommRing hM
  cases z with
  | ofNat n =>
    rw [intTerm_ofNat, realize_natTerm hM v n]
    rfl
  | negSucc n =>
    rw [intTerm_negSucc, realize_negIntT, realize_natTerm hM v (n + 1)]
    change (zringNeg hM ((n + 1 : ℕ) : ZRing d M')).val = ((Int.negSucc n : ZRing d M').val)
    rw [Int.cast_negSucc]
    rfl

theorem zringZero_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (0 : ZRing d M').val = Structure.funMap (L := TilingLang d) .zeroInt Fin.elim0 := by
  intro _; rfl

theorem zringOne_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (1 : ZRing d M').val = Structure.funMap (L := TilingLang d) .oneInt Fin.elim0 := by
  intro _; rfl

theorem zringNeg_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a : ZRing d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (-a).val = Structure.funMap (L := TilingLang d) .negInt ![a.val] := by
  intro _; rfl

theorem zringAdd_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (a + b).val = Structure.funMap (L := TilingLang d) .addInt ![a.val, b.val] := by
  intro _; rfl

theorem zringMul_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (a * b).val = Structure.funMap (L := TilingLang d) .mulInt ![a.val, b.val] := by
  intro _; rfl

theorem zringLe_iff {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') :
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    a ≤ b ↔ Structure.RelMap (L := TilingLang d) .leInt ![a.val, b.val] := by
  intro _; exact Iff.rfl

theorem realize_zeroIntT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (zeroIntT (d := d)).realize w = (0 : ZRing d M').val := by
  intro _
  rw [realize_zeroIntT]
  rfl

theorem realize_oneIntT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (oneIntT (d := d)).realize w = (1 : ZRing d M').val := by
  intro _
  rw [realize_oneIntT]
  rfl

theorem realize_negIntT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t : (TilingLang d).Term α) (a : ZRing d M')
    (ha : t.realize w = a.val) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (negIntT t).realize w = (-a).val := by
  intro _
  rw [realize_negIntT, ha]
  rfl

theorem realize_addIntT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) (a b : ZRing d M')
    (h₁ : t₁.realize w = a.val) (h₂ : t₂.realize w = b.val) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (addIntT t₁ t₂).realize w = (a + b).val := by
  intro _
  rw [realize_addIntT, h₁, h₂]
  rfl

theorem realize_mulIntT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) (a b : ZRing d M')
    (h₁ : t₁.realize w = a.val) (h₂ : t₂.realize w = b.val) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    (mulIntT t₁ t₂).realize w = (a * b).val := by
  intro _
  rw [realize_mulIntT, h₁, h₂]
  rfl

theorem realize_leIntF_iff {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) (a b : ZRing d M')
    (h₁ : t₁.realize (Sum.elim v xs) = a.val) (h₂ : t₂.realize (Sum.elim v xs) = b.val) :
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    (leIntF t₁ t₂).Realize v xs ↔ a ≤ b := by
  intro _
  rw [realize_leIntF, h₁, h₂]
  exact Iff.rfl

theorem realize_ltIntF_iff {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) (a b : ZRing d M')
    (h₁ : t₁.realize (Sum.elim v xs) = a.val) (h₂ : t₂.realize (Sum.elim v xs) = b.val) :
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    (ltIntF t₁ t₂).Realize v xs ↔ a < b := by
  intro _
  have h12 := realize_leIntF_iff hM v xs t₁ t₂ a b h₁ h₂
  have h21 := realize_leIntF_iff hM v xs t₂ t₁ b a h₂ h₁
  dsimp only at h12 h21
  rw [ltIntF_def, BoundedFormula.realize_inf, BoundedFormula.realize_not, h12, h21,
    lt_iff_le_not_ge]

theorem realize_isIntF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isIntF t).Realize v xs ↔ ∃ a : ZRing d M', t.realize (Sum.elim v xs) = a.val := by
  rw [realize_isIntF]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.mem⟩

end InternalIntegers

end Papers.arxiv_2211_07140
