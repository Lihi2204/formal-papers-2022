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

public import Papers.arxiv_2211_07140.TilingLogicLanguage
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Base First-Order Tiling Theory and Kernel Basis

Defines the canonical free $\mathbb{Z}$-basis (`kerRank`, `kerBasis`) of
$\ker(\pi) \le \mathbb{Z}^d$ and the parameter-independent first-order base theory
`tilingBaseTheory` used in Corollary 1.4 of Meyerovitch,
Sanadhya, and Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.kerRank`, `Papers.arxiv_2211_07140.kerBasis`: canonical free
  $\mathbb{Z}$-basis for $\ker(\pi) \le \mathbb{Z}^d$.
- `Papers.arxiv_2211_07140.intRingAxioms`, `Papers.arxiv_2211_07140.intOrderAxioms`,
  `Papers.arxiv_2211_07140.intIndAxioms`, `Papers.arxiv_2211_07140.zvecAxioms`,
  `Papers.arxiv_2211_07140.grpAxioms`, `Papers.arxiv_2211_07140.compAxioms`,
  `Papers.arxiv_2211_07140.kerDomainAxioms`: axiom families for `tilingBaseTheory`.
- `Papers.arxiv_2211_07140.tilingBaseTheory`: complete parameter-independent base theory.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446): base theory for
    `\eqref{eq:tiling_reduction1}`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language

namespace Papers.arxiv_2211_07140

/-! ### Kernel Basis and Base Theory `tilingBaseTheory` -/

section BaseTheory

/-- Rank $r \le d$ of the free abelian subgroup $\ker(\pi) \le \mathbb{Z}^d$. -/
noncomputable def kerRank {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) : ℕ :=
  Module.finrank ℤ π.ker.toIntSubmodule

private noncomputable def kerBasisObj {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) :
    Module.Basis (Fin (kerRank π)) ℤ π.ker.toIntSubmodule := by
  have : Module.Free ℤ π.ker.toIntSubmodule := Module.free_of_finite_type_torsion_free'
  exact Module.finBasis ℤ π.ker.toIntSubmodule

/-- Canonical free $\mathbb{Z}$-basis $w_0, \dots, w_{r-1} \in \ker(\pi) \le \mathbb{Z}^d$. -/
noncomputable def kerBasis {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) : Fin (kerRank π) → (Fin d → ℤ) :=
  fun l ↦ (kerBasisObj π l).1

theorem kerBasis_mem {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (l : Fin (kerRank π)) :
    kerBasis π l ∈ π.ker :=
  (kerBasisObj π l).2

theorem kerBasis_linearIndependent {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) :
    LinearIndependent ℤ (kerBasis π) :=
  (kerBasisObj π).linearIndependent.map' π.ker.toIntSubmodule.subtype
    (Submodule.ker_subtype π.ker.toIntSubmodule)

theorem kerBasis_span {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {v : Fin d → ℤ} (hv : v ∈ π.ker) :
    ∃ c : Fin (kerRank π) → ℤ, v = ∑ l, c l • kerBasis π l := by
  refine ⟨fun l ↦ (kerBasisObj π).repr ⟨v, hv⟩ l, ?_⟩
  have hsum := (kerBasisObj π).sum_repr ⟨v, hv⟩
  dsimp only [kerBasis]
  simpa only [map_sum, map_smul, Submodule.coe_subtype] using
    (congrArg π.ker.toIntSubmodule.subtype hsum).symm

/-- Bound variable `0` at scope depth `n + 1`. -/
@[expose] def bv0 {d n : ℕ} : (TilingLang d).Term (Empty ⊕ Fin (n + 1)) := bvTerm 0

/-- Bound variable `1` at scope depth `n + 2`. -/
@[expose] def bv1 {d n : ℕ} : (TilingLang d).Term (Empty ⊕ Fin (n + 2)) := bvTerm 1

/-- Bound variable `2` at scope depth `n + 3`. -/
@[expose] def bv2 {d n : ℕ} : (TilingLang d).Term (Empty ⊕ Fin (n + 3)) := bvTerm 2

/-- Bound variable `3` at scope depth `n + 4`. -/
@[expose] def bv3 {d n : ℕ} : (TilingLang d).Term (Empty ⊕ Fin (n + 4)) := bvTerm 3

/-- Integer closure and commutative ring axioms (guarded by `isIntF`). -/
@[expose] def intRingAxioms (d : ℕ) : Set ((TilingLang d).Sentence) :=
  { isIntF zeroIntT,
    isIntF oneIntT,
    ∀' (isIntF (bv0 (n := 0)) ⟹ isIntF (negIntT bv0)),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ isIntF (addIntT bv0 bv1)),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ isIntF (mulIntT bv0 bv1)),
    ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
      (addIntT (addIntT bv0 bv1) bv2 =' addIntT bv0 (addIntT bv1 bv2))),
    ∀' (isIntF (bv0 (n := 0)) ⟹ (addIntT zeroIntT bv0 =' bv0)),
    ∀' (isIntF (bv0 (n := 0)) ⟹ (addIntT (negIntT bv0) bv0 =' zeroIntT)),
    ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
      (mulIntT (mulIntT bv0 bv1) bv2 =' mulIntT bv0 (mulIntT bv1 bv2))),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ (mulIntT bv0 bv1 =' mulIntT bv1 bv0)),
    ∀' (isIntF (bv0 (n := 0)) ⟹ (mulIntT oneIntT bv0 =' bv0)),
    ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
      (mulIntT bv0 (addIntT bv1 bv2) =' addIntT (mulIntT bv0 bv1) (mulIntT bv0 bv2))) }

/-- Linear order, strict ordered ring, discreteness, and Euclidean division axioms for `isInt`.
-/
@[expose] def intOrderAxioms (d : ℕ) : Set ((TilingLang d).Sentence) :=
  { ∀' (isIntF (bv0 (n := 0)) ⟹ leIntF bv0 bv0),
    ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
      leIntF bv0 bv1 ⟹ leIntF bv1 bv2 ⟹ leIntF bv0 bv2),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹
      leIntF bv0 bv1 ⟹ leIntF bv1 bv0 ⟹ (bv0 =' bv1)),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ (leIntF bv0 bv1 ⊔ leIntF bv1 bv0)),
    ∼(leIntF oneIntT zeroIntT),
    ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
      leIntF bv0 bv1 ⟹ leIntF (addIntT bv2 bv0) (addIntT bv2 bv1)),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹
      ltIntF zeroIntT bv0 ⟹ ltIntF zeroIntT bv1 ⟹ ltIntF zeroIntT (mulIntT bv0 bv1)),
    ∀' (isIntF (bv0 (n := 0)) ⟹ ltIntF zeroIntT bv0 ⟹ leIntF oneIntT bv0),
    ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ ltIntF zeroIntT bv1 ⟹
      ∃' ∃' (isIntF (bv2 (n := 1)) ⊓ isIntF bv3 ⊓
        (bv0 =' addIntT (mulIntT bv1 bv2) bv3) ⊓ leIntF zeroIntT bv3 ⊓ ltIntF bv3 bv1)) }

/-- First-order nonnegative integer induction schema over `TilingLang d` formulas. -/
@[expose] def intIndAxioms (d : ℕ) : Set ((TilingLang d).Sentence) :=
  { σ | ∃ (n : ℕ) (φ : (TilingLang d).BoundedFormula Empty (n + 1)),
    let m : (TilingLang d).Term (Empty ⊕ Fin (n + 1)) := bvTerm (Fin.last n)
    let φ0 : (TilingLang d).BoundedFormula Empty n := φ.substLast zeroIntT
    let φStep : (TilingLang d).BoundedFormula Empty n :=
      ∀' (isIntF m ⟹ leIntF zeroIntT m ⟹ φ ⟹
        ((φ.liftAt 1 n).substLast (addIntT m oneIntT)))
    let φConcl : (TilingLang d).BoundedFormula Empty n :=
      ∀' (isIntF m ⟹ leIntF zeroIntT m ⟹ φ)
    σ = (φ0 ⟹ φStep ⟹ φConcl).alls }

/-- Coordinate axioms identifying `isZVec` with $d$-tuples of `isInt`. -/
@[expose] def zvecAxioms (d : ℕ) : Set ((TilingLang d).Sentence) :=
  { (listConj (List.ofFn fun i : Fin d ↦ isIntF (bvTerm i)) ⟹
      isZVecF (mkVecT bvTerm)).alls,
    ∀' (isZVecF (bv0 (n := 0)) ⟹
      listConj (List.ofFn fun i : Fin d ↦ isIntF (coordT i bv0))),
    (listConj (List.ofFn fun i : Fin d ↦ isIntF (bvTerm i)) ⟹
      listConj (List.ofFn fun i : Fin d ↦ (coordT i (mkVecT bvTerm) =' bvTerm i))).alls,
    ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
      listConj (List.ofFn fun i : Fin d ↦ (coordT i bv0 =' coordT i bv1)) ⟹ (bv0 =' bv1)) }

/-- Abelian group and surjective homomorphism axioms for `isGrp` and `pi`. -/
@[expose] def grpAxioms (d : ℕ) : Set ((TilingLang d).Sentence) :=
  { isGrpF zeroGrpT,
    ∀' (isGrpF (bv0 (n := 0)) ⟹ isGrpF (negGrpT bv0)),
    ∀' ∀' (isGrpF (bv0 (n := 1)) ⟹ isGrpF bv1 ⟹ isGrpF (addGrpT bv0 bv1)),
    ∀' (isZVecF (bv0 (n := 0)) ⟹ isGrpF (piT bv0)),
    ∀' ∀' ∀' (isGrpF (bv0 (n := 2)) ⟹ isGrpF bv1 ⟹ isGrpF bv2 ⟹
      (addGrpT (addGrpT bv0 bv1) bv2 =' addGrpT bv0 (addGrpT bv1 bv2))),
    ∀' (isGrpF (bv0 (n := 0)) ⟹ (addGrpT zeroGrpT bv0 =' bv0)),
    ∀' (isGrpF (bv0 (n := 0)) ⟹ (addGrpT (negGrpT bv0) bv0 =' zeroGrpT)),
    ∀' ∀' (isGrpF (bv0 (n := 1)) ⟹ isGrpF bv1 ⟹ (addGrpT bv0 bv1 =' addGrpT bv1 bv0)),
    ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
      (piT (vecAddT bv0 bv1) =' addGrpT (piT bv0) (piT bv1))),
    ∀' (isGrpF (bv0 (n := 0)) ⟹ ∃' (isZVecF (bv1 (n := 0)) ⊓ (piT bv1 =' bv0))) }

/-- First-order subset comprehension schema for `isZSet` and `isGSet`. -/
@[expose] def compAxioms (d : ℕ) : Set ((TilingLang d).Sentence) :=
  { σ | ∃ (n : ℕ) (φ : (TilingLang d).BoundedFormula Empty (n + 1)),
    let sVar := bvTerm (d := d) (n := n + 1) (Fin.last n)
    let sVar2 := bvTerm (d := d) (n := n + 2) (Fin.castSucc (Fin.last n))
    let elVar := bvTerm (d := d) (n := n + 2) (Fin.last (n + 1))
    σ = (∃' (isZSetF sVar ⊓
      ∀' (isZVecF elVar ⟹ (memZSetF elVar sVar2 ⇔ φ.liftAt 1 n)))).alls } ∪
  { σ | ∃ (n : ℕ) (φ : (TilingLang d).BoundedFormula Empty (n + 1)),
    let sVar := bvTerm (d := d) (n := n + 1) (Fin.last n)
    let sVar2 := bvTerm (d := d) (n := n + 2) (Fin.castSucc (Fin.last n))
    let elVar := bvTerm (d := d) (n := n + 2) (Fin.last (n + 1))
    σ = (∃' (isGSetF sVar ⊓
      ∀' (isGrpF elVar ⟹ (memGSetF elVar sVar2 ⇔ φ.liftAt 1 n)))).alls }

/-- Kernel basis axioms for $\ker(\pi)$ and fundamental-domain axioms for $D$. -/
@[expose] noncomputable def kerDomainAxioms (d : ℕ) {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (_hD : IsFundamentalDomain D π.ker) :
    Set ((TilingLang d).Sentence) :=
  let r := kerRank π
  let w := kerBasis π
  { σ | ∃ l : Fin r, σ = (piT (vecTerm (w l)) =' zeroGrpT) } ∪
  { ∀' (isZVecF (bv0 (n := 0)) ⟹ (piT bv0 =' zeroGrpT) ⟹
      exsLoop r (n := 1)
        (listConj (List.ofFn fun l : Fin r ↦ isIntF (bvTerm (Fin.natAdd 1 l))) ⊓
          (bvTerm (Fin.castAdd r 0) ='
            vecSumT fun l ↦ vecSmulT (bvTerm (Fin.natAdd 1 l)) (vecTerm (w l))))),
    ∀' (memDF (bv0 (n := 0)) ⟹ isZVecF bv0),
    ∀' ∀' ∀' ∀' (memDF (bv0 (n := 3)) ⟹ memDF bv1 ⟹ isZVecF bv2 ⟹ isZVecF bv3 ⟹
      (piT bv2 =' zeroGrpT) ⟹ (piT bv3 =' zeroGrpT) ⟹
      (vecAddT bv0 bv2 =' vecAddT bv1 bv3) ⟹ ((bv0 =' bv1) ⊓ (bv2 =' bv3))),
    ∀' (isZVecF (bv0 (n := 0)) ⟹
      ∃' ∃' (memDF (bv1 (n := 1)) ⊓ isZVecF bv2 ⊓ (piT bv2 =' zeroGrpT) ⊓
        (bv0 =' vecAddT bv1 bv2))) } ∪
  { σ | ∃ v : Fin d → ℤ, v ∈ D ∧ σ = memDF (vecTerm v) }

/-- Complete base first-order theory for Corollary 1.4,
independent of the number of tiles $k$, tile tuple $F$, scaling $N$, and auxiliary tiles
$T_1, \dots, T_{2k}$. -/
@[expose] noncomputable def tilingBaseTheory (d : ℕ) {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) :
    (TilingLang d).Theory :=
  intRingAxioms d ∪ intOrderAxioms d ∪ intIndAxioms d ∪ zvecAxioms d ∪
    grpAxioms d ∪ compAxioms d ∪ kerDomainAxioms d π hD

theorem tilingBaseTheory_def (d : ℕ) {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) :
    tilingBaseTheory d π hD =
      intRingAxioms d ∪ intOrderAxioms d ∪ intIndAxioms d ∪ zvecAxioms d ∪
        grpAxioms d ∪ compAxioms d ∪ kerDomainAxioms d π hD :=
  rfl

end BaseTheory

section TheoryAPI

variable {d : ℕ}

theorem bv0_def {n : ℕ} : (bv0 (d := d) (n := n)) = bvTerm 0 := rfl

theorem bv1_def {n : ℕ} : (bv1 (d := d) (n := n)) = bvTerm 1 := rfl

theorem bv2_def {n : ℕ} : (bv2 (d := d) (n := n)) = bvTerm 2 := rfl

theorem bv3_def {n : ℕ} : (bv3 (d := d) (n := n)) = bvTerm 3 := rfl

@[simp]
theorem realize_bv0 {n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (v : Empty → M') (xs : Fin (n + 1) → M') :
    (bv0 (d := d) (n := n)).realize (Sum.elim v xs) = xs 0 := rfl

@[simp]
theorem realize_bv1 {n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (v : Empty → M') (xs : Fin (n + 2) → M') :
    (bv1 (d := d) (n := n)).realize (Sum.elim v xs) = xs 1 := rfl

@[simp]
theorem realize_bv2 {n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (v : Empty → M') (xs : Fin (n + 3) → M') :
    (bv2 (d := d) (n := n)).realize (Sum.elim v xs) = xs 2 := rfl

@[simp]
theorem realize_bv3 {n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (v : Empty → M') (xs : Fin (n + 4) → M') :
    (bv3 (d := d) (n := n)).realize (Sum.elim v xs) = xs 3 := rfl

theorem intRingAxioms_def : intRingAxioms d =
    { isIntF zeroIntT,
      isIntF oneIntT,
      ∀' (isIntF (bv0 (n := 0)) ⟹ isIntF (negIntT bv0)),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ isIntF (addIntT bv0 bv1)),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ isIntF (mulIntT bv0 bv1)),
      ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
        (addIntT (addIntT bv0 bv1) bv2 =' addIntT bv0 (addIntT bv1 bv2))),
      ∀' (isIntF (bv0 (n := 0)) ⟹ (addIntT zeroIntT bv0 =' bv0)),
      ∀' (isIntF (bv0 (n := 0)) ⟹ (addIntT (negIntT bv0) bv0 =' zeroIntT)),
      ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
        (mulIntT (mulIntT bv0 bv1) bv2 =' mulIntT bv0 (mulIntT bv1 bv2))),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ (mulIntT bv0 bv1 =' mulIntT bv1 bv0)),
      ∀' (isIntF (bv0 (n := 0)) ⟹ (mulIntT oneIntT bv0 =' bv0)),
      ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
        (mulIntT bv0 (addIntT bv1 bv2) =' addIntT (mulIntT bv0 bv1) (mulIntT bv0 bv2))) } :=
  rfl

theorem intOrderAxioms_def : intOrderAxioms d =
    { ∀' (isIntF (bv0 (n := 0)) ⟹ leIntF bv0 bv0),
      ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
        leIntF bv0 bv1 ⟹ leIntF bv1 bv2 ⟹ leIntF bv0 bv2),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹
        leIntF bv0 bv1 ⟹ leIntF bv1 bv0 ⟹ (bv0 =' bv1)),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ (leIntF bv0 bv1 ⊔ leIntF bv1 bv0)),
      ∼(leIntF oneIntT zeroIntT),
      ∀' ∀' ∀' (isIntF (bv0 (n := 2)) ⟹ isIntF bv1 ⟹ isIntF bv2 ⟹
        leIntF bv0 bv1 ⟹ leIntF (addIntT bv2 bv0) (addIntT bv2 bv1)),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹
        ltIntF zeroIntT bv0 ⟹ ltIntF zeroIntT bv1 ⟹ ltIntF zeroIntT (mulIntT bv0 bv1)),
      ∀' (isIntF (bv0 (n := 0)) ⟹ ltIntF zeroIntT bv0 ⟹ leIntF oneIntT bv0),
      ∀' ∀' (isIntF (bv0 (n := 1)) ⟹ isIntF bv1 ⟹ ltIntF zeroIntT bv1 ⟹
        ∃' ∃' (isIntF (bv2 (n := 1)) ⊓ isIntF bv3 ⊓
          (bv0 =' addIntT (mulIntT bv1 bv2) bv3) ⊓ leIntF zeroIntT bv3 ⊓ ltIntF bv3 bv1)) } :=
  rfl

theorem intIndAxioms_def : intIndAxioms d =
    { σ | ∃ (n : ℕ) (φ : (TilingLang d).BoundedFormula Empty (n + 1)),
      let m : (TilingLang d).Term (Empty ⊕ Fin (n + 1)) := bvTerm (Fin.last n)
      let φ0 : (TilingLang d).BoundedFormula Empty n := φ.substLast zeroIntT
      let φStep : (TilingLang d).BoundedFormula Empty n :=
        ∀' (isIntF m ⟹ leIntF zeroIntT m ⟹ φ ⟹
          ((φ.liftAt 1 n).substLast (addIntT m oneIntT)))
      let φConcl : (TilingLang d).BoundedFormula Empty n :=
        ∀' (isIntF m ⟹ leIntF zeroIntT m ⟹ φ)
      σ = (φ0 ⟹ φStep ⟹ φConcl).alls } :=
  rfl

theorem zvecAxioms_def : zvecAxioms d =
    { (listConj (List.ofFn fun i : Fin d ↦ isIntF (bvTerm i)) ⟹
        isZVecF (mkVecT bvTerm)).alls,
      ∀' (isZVecF (bv0 (n := 0)) ⟹
        listConj (List.ofFn fun i : Fin d ↦ isIntF (coordT i bv0))),
      (listConj (List.ofFn fun i : Fin d ↦ isIntF (bvTerm i)) ⟹
        listConj (List.ofFn fun i : Fin d ↦ (coordT i (mkVecT bvTerm) =' bvTerm i))).alls,
      ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
        listConj (List.ofFn fun i : Fin d ↦ (coordT i bv0 =' coordT i bv1)) ⟹ (bv0 =' bv1)) } :=
  rfl

theorem grpAxioms_def : grpAxioms d =
    { isGrpF zeroGrpT,
      ∀' (isGrpF (bv0 (n := 0)) ⟹ isGrpF (negGrpT bv0)),
      ∀' ∀' (isGrpF (bv0 (n := 1)) ⟹ isGrpF bv1 ⟹ isGrpF (addGrpT bv0 bv1)),
      ∀' (isZVecF (bv0 (n := 0)) ⟹ isGrpF (piT bv0)),
      ∀' ∀' ∀' (isGrpF (bv0 (n := 2)) ⟹ isGrpF bv1 ⟹ isGrpF bv2 ⟹
        (addGrpT (addGrpT bv0 bv1) bv2 =' addGrpT bv0 (addGrpT bv1 bv2))),
      ∀' (isGrpF (bv0 (n := 0)) ⟹ (addGrpT zeroGrpT bv0 =' bv0)),
      ∀' (isGrpF (bv0 (n := 0)) ⟹ (addGrpT (negGrpT bv0) bv0 =' zeroGrpT)),
      ∀' ∀' (isGrpF (bv0 (n := 1)) ⟹ isGrpF bv1 ⟹ (addGrpT bv0 bv1 =' addGrpT bv1 bv0)),
      ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
        (piT (vecAddT bv0 bv1) =' addGrpT (piT bv0) (piT bv1))),
      ∀' (isGrpF (bv0 (n := 0)) ⟹ ∃' (isZVecF (bv1 (n := 0)) ⊓ (piT bv1 =' bv0))) } :=
  rfl

theorem compAxioms_def : compAxioms d =
    { σ | ∃ (n : ℕ) (φ : (TilingLang d).BoundedFormula Empty (n + 1)),
      let sVar := bvTerm (d := d) (n := n + 1) (Fin.last n)
      let sVar2 := bvTerm (d := d) (n := n + 2) (Fin.castSucc (Fin.last n))
      let elVar := bvTerm (d := d) (n := n + 2) (Fin.last (n + 1))
      σ = (∃' (isZSetF sVar ⊓
        ∀' (isZVecF elVar ⟹ (memZSetF elVar sVar2 ⇔ φ.liftAt 1 n)))).alls } ∪
    { σ | ∃ (n : ℕ) (φ : (TilingLang d).BoundedFormula Empty (n + 1)),
      let sVar := bvTerm (d := d) (n := n + 1) (Fin.last n)
      let sVar2 := bvTerm (d := d) (n := n + 2) (Fin.castSucc (Fin.last n))
      let elVar := bvTerm (d := d) (n := n + 2) (Fin.last (n + 1))
      σ = (∃' (isGSetF sVar ⊓
        ∀' (isGrpF elVar ⟹ (memGSetF elVar sVar2 ⇔ φ.liftAt 1 n)))).alls } :=
  rfl

theorem kerDomainAxioms_def {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) :
    kerDomainAxioms d π hD =
      let r := kerRank π
      let w := kerBasis π
      { σ | ∃ l : Fin r, σ = (piT (vecTerm (w l)) =' zeroGrpT) } ∪
      { ∀' (isZVecF (bv0 (n := 0)) ⟹ (piT bv0 =' zeroGrpT) ⟹
          exsLoop r (n := 1)
            (listConj (List.ofFn fun l : Fin r ↦ isIntF (bvTerm (Fin.natAdd 1 l))) ⊓
              (bvTerm (Fin.castAdd r 0) ='
                vecSumT fun l ↦ vecSmulT (bvTerm (Fin.natAdd 1 l)) (vecTerm (w l))))),
        ∀' (memDF (bv0 (n := 0)) ⟹ isZVecF bv0),
        ∀' ∀' ∀' ∀' (memDF (bv0 (n := 3)) ⟹ memDF bv1 ⟹ isZVecF bv2 ⟹ isZVecF bv3 ⟹
          (piT bv2 =' zeroGrpT) ⟹ (piT bv3 =' zeroGrpT) ⟹
          (vecAddT bv0 bv2 =' vecAddT bv1 bv3) ⟹ ((bv0 =' bv1) ⊓ (bv2 =' bv3))),
        ∀' (isZVecF (bv0 (n := 0)) ⟹
          ∃' ∃' (memDF (bv1 (n := 1)) ⊓ isZVecF bv2 ⊓ (piT bv2 =' zeroGrpT) ⊓
            (bv0 =' vecAddT bv1 bv2))) } ∪
      { σ | ∃ v : Fin d → ℤ, v ∈ D ∧ σ = memDF (vecTerm v) } :=
  rfl

section Subsets

variable {Γ : Type*} [AddCommGroup Γ] (π : (Fin d → ℤ) →+ Γ)
  {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)

theorem intRingAxioms_subset : intRingAxioms d ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inl (.inl (.inl (.inl (.inl (.inl h)))))

theorem intOrderAxioms_subset : intOrderAxioms d ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inl (.inl (.inl (.inl (.inl (.inr h)))))

theorem intIndAxioms_subset : intIndAxioms d ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inl (.inl (.inl (.inl (.inr h))))

theorem zvecAxioms_subset : zvecAxioms d ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inl (.inl (.inl (.inr h)))

theorem grpAxioms_subset : grpAxioms d ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inl (.inl (.inr h))

theorem compAxioms_subset : compAxioms d ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inl (.inr h)

theorem kerDomainAxioms_subset : kerDomainAxioms d π hD ⊆ tilingBaseTheory d π hD :=
  fun _ h ↦ .inr h

end Subsets

end TheoryAPI

end Papers.arxiv_2211_07140
