module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Core Algebraic Structures for Malcev Yang–Baxter Equations and Post-Malcev Algebras

Foundational definitions, algebraic typeclasses, morphisms, and projection/unfolding APIs under
standard Lean axioms for Malcev representations, weighted $\mathcal{O}$-operators, pre-Malcev
algebras, and post-Malcev algebras in Harrathi, Mabrouk, Ncib, and Silvestrov
(`arXiv:2206.03629v1`):

1. **Malcev representations, module-algebras, and weighted semidirect products**: `IsMalcevRep`,
   `adRep`, `dualRep`, `AbelianMalcev`, `ScaledMalcev`, `IsMalcevModuleAlgebra`, and
   `MalcevSemidirect` (`MalcevSemidirectUnweighted`).
2. **Pre-Malcev algebras, invariant forms, Rota–Baxter, weighted $\mathcal{O}$-, and Nijenhuis
   operators**: `PreMalcevRing`, `PreMalcevAlgebra`, `IsInvariantBilinForm`,
   `IsMalcevRotaBaxterOp`, `IsMalcevOOp`, `IsWeightedMalcevOOp`, `WeightedMalcevOOpHom`,
   `WeightedMalcevOOpEquiv`, `IsMalcevNijenhuisOp`, and `semidirectNijenhuisMap`.
3. **Post-Malcev algebras, morphisms, sub-adjacent Malcev wrapper, and compatibility**:
   `PostMalcevRing`, `PostMalcevAlgebra`, `SatisfiesLiteralPostMalcevFour`, `PostMalcevHom`,
   `PostMalcevEquiv`, `SubAdjacentMalcev`, and `CompatiblePostMalcev`.

## Main declarations

- `Papers.arxiv_2206_03629.IsMalcevRep`, `Papers.arxiv_2206_03629.adRep`,
  `Papers.arxiv_2206_03629.dualRep`, `Papers.arxiv_2206_03629.AbelianMalcev`,
  `Papers.arxiv_2206_03629.ScaledMalcev`, `Papers.arxiv_2206_03629.IsMalcevModuleAlgebra`,
  `Papers.arxiv_2206_03629.MalcevSemidirect`,
  `Papers.arxiv_2206_03629.MalcevSemidirectUnweighted`
- `Papers.arxiv_2206_03629.PreMalcevRing`, `Papers.arxiv_2206_03629.PreMalcevAlgebra`,
  `Papers.arxiv_2206_03629.IsInvariantBilinForm`,
  `Papers.arxiv_2206_03629.IsMalcevRotaBaxterOp`,
  `Papers.arxiv_2206_03629.IsMalcevOOp`, `Papers.arxiv_2206_03629.IsWeightedMalcevOOp`,
  `Papers.arxiv_2206_03629.WeightedMalcevOOpHom`,
  `Papers.arxiv_2206_03629.WeightedMalcevOOpEquiv`,
  `Papers.arxiv_2206_03629.IsMalcevNijenhuisOp`,
  `Papers.arxiv_2206_03629.semidirectNijenhuisMap`
- `Papers.arxiv_2206_03629.PostMalcevRing`, `Papers.arxiv_2206_03629.PostMalcevAlgebra`,
  `Papers.arxiv_2206_03629.SatisfiesLiteralPostMalcevFour`,
  `Papers.arxiv_2206_03629.PostMalcevHom`, `Papers.arxiv_2206_03629.PostMalcevEquiv`,
  `Papers.arxiv_2206_03629.SubAdjacentMalcev`, `Papers.arxiv_2206_03629.CompatiblePostMalcev`

## Source correspondence

- `main.tex`:
  - Section 1, Definition 1.2 (Eq. (1.3)) — `PreMalcevRing`, `PreMalcevAlgebra`
  - Section 1, notation item (e) (Eq. (1.24)) and Section 2, Definition 2.1 (Eq. (2.1)) —
    `IsMalcevRep`, `adRep`, `dualRep`
  - Section 2, Definitions 2.3–2.5 — `IsInvariantBilinForm`, `IsMalcevRotaBaxterOp`, `IsMalcevOOp`
  - Section 4.1, Definitions 4.1–4.2 (Eqs. (4.1)–(4.3), Eq. (4.5)), Proposition 4.1 (Eq. (4.4)),
    lines 1153–1158 (Eqs. (4.6)–(4.7)), and Proposition 4.5 — `AbelianMalcev`,
    `ScaledMalcev`, `IsMalcevModuleAlgebra`, `MalcevSemidirect`, `IsWeightedMalcevOOp`,
    `WeightedMalcevOOpHom`, `WeightedMalcevOOpEquiv`, `IsMalcevNijenhuisOp`,
    `semidirectNijenhuisMap`
  - Section 4.2, Definition 4.3 (Eqs. (4.8)–(4.11)), Proposition 4.6, Proposition 4.10, and
    Corollary 4.3 — `PostMalcevRing`, `PostMalcevAlgebra`,
    `SatisfiesLiteralPostMalcevFour`, `PostMalcevHom`, `PostMalcevEquiv`, `SubAdjacentMalcev`,
    `CompatiblePostMalcev`
-/

public section

namespace Papers.arxiv_2206_03629

universe u v w w₁

private lemma zero_op_of_biadd {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op (x + y) z = op x z + op y z) (x : M) : op 0 x = 0 :=
  add_left_cancel (by rw [← h 0 0 x, zero_add, add_zero])

private lemma op_zero_of_biadd {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op x (y + z) = op x y + op x z) (x : M) : op x 0 = 0 :=
  add_left_cancel (by rw [← h x 0 0, zero_add, add_zero])

private lemma neg_op_of_biadd {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op (x + y) z = op x z + op y z) (x y : M) : op (-x) y = -op x y :=
  eq_neg_of_add_eq_zero_left (by rw [← h (-x) x y, neg_add_cancel, zero_op_of_biadd op h])

private lemma op_neg_of_biadd {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op x (y + z) = op x y + op x z) (x y : M) : op x (-y) = -op x y :=
  eq_neg_of_add_eq_zero_left (by rw [← h x (-y) y, neg_add_cancel, op_zero_of_biadd op h])

private lemma sub_op_of_biadd {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op (x + y) z = op x z + op y z) (x y z : M) :
    op (x - y) z = op x z - op y z := by
  rw [sub_eq_add_neg, h, neg_op_of_biadd op h, ← sub_eq_add_neg]

private lemma op_sub_of_biadd {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op x (y + z) = op x y + op x z) (x y z : M) :
    op x (y - z) = op x y - op x z := by
  rw [sub_eq_add_neg, h, op_neg_of_biadd op h, ← sub_eq_add_neg]

/-! ### 1. Malcev representations, module-algebras, and weighted semidirect products -/

section MalcevRep

/-- A *representation* (or *module*) of a Malcev `R`-algebra `A` on an `R`-module `V` is an
`R`-linear map `ρ : A →ₗ[R] Module.End R V` satisfying Kuzmin's operator identity
`ρ ⁅⁅x, y⁆, z⁆ = ρ x ∘ₗ ρ y ∘ₗ ρ z - ρ z ∘ₗ ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ ⁅z, x⁆ - ρ ⁅y, z⁆ ∘ₗ ρ x`. -/
@[expose] def IsMalcevRep (R : Type*) {A V : Type*} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y z : A,
    ρ ⁅⁅x, y⁆, z⁆ = ρ x ∘ₗ ρ y ∘ₗ ρ z - ρ z ∘ₗ ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ ⁅z, x⁆ - ρ ⁅y, z⁆ ∘ₗ ρ x

theorem isMalcevRep_def (R : Type*) {A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
    [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) :
    IsMalcevRep R ρ = ∀ x y z : A,
      ρ ⁅⁅x, y⁆, z⁆ =
        ρ x ∘ₗ ρ y ∘ₗ ρ z - ρ z ∘ₗ ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ ⁅z, x⁆ - ρ ⁅y, z⁆ ∘ₗ ρ x := rfl
@[simp, grind =] theorem isMalcevRep_iff {R A V : Type*} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [AddCommGroup V] [Module R V] {ρ : A →ₗ[R] Module.End R V} :
    IsMalcevRep R ρ ↔ ∀ x y z : A,
      ρ ⁅⁅x, y⁆, z⁆ =
        ρ x ∘ₗ ρ y ∘ₗ ρ z - ρ z ∘ₗ ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ ⁅z, x⁆ - ρ ⁅y, z⁆ ∘ₗ ρ x := Iff.rfl

/-- Pointwise evaluation of the Malcev representation identity on an element `v : V`. -/
theorem IsMalcevRep.apply_eq {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
    [AddCommGroup V] [Module R V] {ρ : A →ₗ[R] Module.End R V} (hρ : IsMalcevRep R ρ)
    (x y z : A) (v : V) :
    ρ ⁅⁅x, y⁆, z⁆ v =
      ρ x (ρ y (ρ z v)) - ρ z (ρ x (ρ y v)) + ρ y (ρ ⁅z, x⁆ v) - ρ ⁅y, z⁆ (ρ x v) := by
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
    congrArg (fun f : Module.End R V ↦ f v) (hρ x y z)

theorem isMalcevRep_iff_apply {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
    [AddCommGroup V] [Module R V] {ρ : A →ₗ[R] Module.End R V} :
    IsMalcevRep R ρ ↔ ∀ (x y z : A) (v : V),
      ρ ⁅⁅x, y⁆, z⁆ v =
        ρ x (ρ y (ρ z v)) - ρ z (ρ x (ρ y v)) + ρ y (ρ ⁅z, x⁆ v) - ρ ⁅y, z⁆ (ρ x v) :=
  ⟨fun h x y z v ↦ h.apply_eq x y z v, fun h x y z ↦ LinearMap.ext fun v ↦ by
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using h x y z v⟩

/-- The adjoint map `adRep R A : A →ₗ[R] Module.End R A` sending `x` to `y ↦ ⁅x, y⁆`. -/
@[expose] def adRep (R A : Type*) [CommRing R] [MalcevRing A] [MalcevAlgebra R A] :
    A →ₗ[R] Module.End R A where
  toFun x := ⟨⟨fun y ↦ ⁅x, y⁆, MalcevRing.lie_add x⟩, fun r y ↦ MalcevAlgebra.lie_smul r x y⟩
  map_add' x y := LinearMap.ext fun z ↦ MalcevRing.add_lie x y z
  map_smul' r x := LinearMap.ext fun z ↦ MalcevAlgebra.smul_lie r x z

theorem adRep_def (R A : Type*) [CommRing R] [MalcevRing A] [MalcevAlgebra R A] (x : A) :
    ⇑(adRep R A x) = fun y ↦ ⁅x, y⁆ := rfl
@[simp, grind =] theorem adRep_apply (R A : Type*) [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
    (x y : A) : adRep R A x y = ⁅x, y⁆ := rfl

/-- The dual map `dualRep ρ : A →ₗ[R] Module.End R (Module.Dual R V)` defined by
`(dualRep ρ x α) b = - α (ρ x b)`. -/
@[expose] def dualRep {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V]
    [Module R V] (ρ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x := -(ρ x).dualMap
  map_add' x y := LinearMap.ext fun α ↦ LinearMap.ext fun b ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]; abel
  map_smul' r x := LinearMap.ext fun α ↦ LinearMap.ext fun b ↦ by simp

theorem dualRep_def {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V]
    [Module R V] (ρ : A →ₗ[R] Module.End R V) (x : A) : dualRep ρ x = -(ρ x).dualMap := rfl
@[simp, grind =] theorem dualRep_apply {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) (x : A) (α : Module.Dual R V)
    (b : V) : dualRep ρ x α b = -α (ρ x b) := rfl

end MalcevRep

/-- Type wrapper equipping an additive commutative group (or `R`-module) `V` with the trivial zero
Malcev bracket `⁅x, y⁆ = 0`. -/
@[expose] def AbelianMalcev (V : Type v) : Type v := V

namespace AbelianMalcev

/-- Wraps an element of `V` into `AbelianMalcev V`. -/
@[expose] def of {V : Type v} (x : V) : AbelianMalcev V := x
/-- Extracts the underlying element of `V` from `AbelianMalcev V`. -/
@[expose] def toMod {V : Type v} (x : AbelianMalcev V) : V := x

@[simp] theorem toMod_of {V : Type v} (x : V) : toMod (of x) = x := rfl
@[simp] theorem of_toMod {V : Type v} (x : AbelianMalcev V) : of (toMod x) = x := rfl

/-- `Nonempty` instance on `AbelianMalcev V`. -/
instance instNonempty {V : Type v} [Nonempty V] : Nonempty (AbelianMalcev V) :=
  ‹Nonempty V›
/-- `Nontrivial` instance on `AbelianMalcev V`. -/
instance instNontrivial {V : Type v} [Nontrivial V] : Nontrivial (AbelianMalcev V) :=
  ‹Nontrivial V›
/-- `Inhabited` instance on `AbelianMalcev V`. -/
instance instInhabited {V : Type v} [Inhabited V] : Inhabited (AbelianMalcev V) :=
  ‹Inhabited V›
/-- Underlying `AddCommGroup` structure on `AbelianMalcev V`. -/
instance instAddCommGroup {V : Type v} [AddCommGroup V] :
    AddCommGroup (AbelianMalcev V) :=
  inferInstanceAs (AddCommGroup V)
/-- Underlying `Module R` structure on `AbelianMalcev V`. -/
instance instModule {R : Type u} {V : Type v} [Semiring R] [AddCommGroup V] [Module R V] :
    Module R (AbelianMalcev V) := inferInstanceAs (Module R V)
/-- `Module.Finite` transfers to `AbelianMalcev V`. -/
instance instModuleFinite {R : Type u} {V : Type v} [Semiring R] [AddCommGroup V]
    [Module R V] [Module.Finite R V] : Module.Finite R (AbelianMalcev V) :=
  inferInstanceAs (Module.Finite R V)
/-- `Module.Free` transfers to `AbelianMalcev V`. -/
instance instModuleFree {R : Type u} {V : Type v} [Semiring R] [AddCommGroup V]
    [Module R V] [Module.Free R V] : Module.Free R (AbelianMalcev V) :=
  inferInstanceAs (Module.Free R V)
/-- `IsAddTorsionFree` transfers to `AbelianMalcev V`. -/
instance instIsAddTorsionFree {V : Type v} [AddCommGroup V] [IsAddTorsionFree V] :
    IsAddTorsionFree (AbelianMalcev V) := inferInstanceAs (IsAddTorsionFree V)

section GroupSimp
variable {V : Type v} [AddCommGroup V]
@[simp] theorem of_zero : of (0 : V) = 0 := rfl
@[simp] theorem toMod_zero : toMod (0 : AbelianMalcev V) = 0 := rfl
@[simp] theorem of_add (x y : V) : of (x + y) = of x + of y := rfl
@[simp] theorem toMod_add (x y : AbelianMalcev V) : toMod (x + y) = toMod x + toMod y := rfl
@[simp] theorem of_neg (x : V) : of (-x) = -of x := rfl
@[simp] theorem toMod_neg (x : AbelianMalcev V) : toMod (-x) = -toMod x := rfl
@[simp] theorem of_sub (x y : V) : of (x - y) = of x - of y := rfl
@[simp] theorem toMod_sub (x y : AbelianMalcev V) : toMod (x - y) = toMod x - toMod y := rfl
end GroupSimp

@[simp] theorem of_smul {R : Type u} {V : Type v} [Semiring R] [AddCommGroup V] [Module R V]
    (r : R) (x : V) : of (r • x) = r • of x := rfl
@[simp] theorem toMod_smul {R : Type u} {V : Type v} [Semiring R] [AddCommGroup V] [Module R V]
    (r : R) (x : AbelianMalcev V) : toMod (r • x) = r • toMod x := rfl

/-- The `R`-linear equivalence between `V` and `AbelianMalcev V`. -/
@[expose] def linearEquiv (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V] :
    V ≃ₗ[R] AbelianMalcev V :=
  ⟨⟨⟨of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, toMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem linearEquiv_apply (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V]
    (x : V) : linearEquiv R V x = of x := rfl
@[simp] theorem linearEquiv_symm_apply (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V]
    (x : AbelianMalcev V) : (linearEquiv R V).symm x = toMod x := rfl

/-- Trivial zero bracket `⁅x, y⁆ = 0` on `AbelianMalcev V`. -/
instance instBracket {V : Type v} [AddCommGroup V] :
    Bracket (AbelianMalcev V) (AbelianMalcev V) :=
  ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem lie_eq_zero {V : Type v} [AddCommGroup V] (x y : AbelianMalcev V) :
    ⁅x, y⁆ = 0 := rfl

/-- Abelian `MalcevRing` instance on `AbelianMalcev V`. -/
instance instMalcevRing {V : Type v} [AddCommGroup V] : MalcevRing (AbelianMalcev V) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  malcev_jacobi _ _ _ := by simp [malcevJacobian_apply]

/-- Abelian `MalcevAlgebra` instance on `AbelianMalcev V`. -/
instance instMalcevAlgebra {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V]
    [Module R V] : MalcevAlgebra R (AbelianMalcev V) where
  smul_lie _ _ _ := by simp
  lie_smul _ _ _ := by simp

/-- Every abelian Malcev ring satisfies Sagle's four-variable identity. -/
theorem satisfiesSagle (V : Type v) [AddCommGroup V] : SatisfiesSagle (AbelianMalcev V) :=
  fun _ _ _ _ ↦ by simp [sagleDefect_apply]

end AbelianMalcev

/-- Linear equivalence identifying endomorphisms of `V` with endomorphisms of `AbelianMalcev V`. -/
@[expose] def abelianizeEnd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] :
    Module.End R V ≃ₗ[R] Module.End R (AbelianMalcev V) where
  toFun f := ⟨⟨fun v ↦ AbelianMalcev.of (f v.toMod), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  invFun g := ⟨⟨fun v ↦ (g (AbelianMalcev.of v)).toMod, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  left_inv _ := LinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem abelianizeEnd_apply {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (f : Module.End R V) (v : AbelianMalcev V) :
    abelianizeEnd f v = AbelianMalcev.of (f (AbelianMalcev.toMod v)) := rfl
@[simp, grind =] theorem abelianizeEnd_symm_apply {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (g : Module.End R (AbelianMalcev V)) (v : V) :
    abelianizeEnd.symm g v = AbelianMalcev.toMod (g (AbelianMalcev.of v)) := rfl

/-- Transports a linear map `ρ : A →ₗ[R] Module.End R V` to an action on `AbelianMalcev V`. -/
@[expose] def abelianizeRep {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (AbelianMalcev V) :=
  abelianizeEnd.toLinearMap.comp ρ

theorem abelianizeRep_def {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) (x : A) :
    abelianizeRep ρ x = abelianizeEnd (ρ x) := rfl
@[simp, grind =] theorem abelianizeRep_apply {R A V : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) (x : A)
    (v : AbelianMalcev V) :
    abelianizeRep ρ x v = AbelianMalcev.of (ρ x (AbelianMalcev.toMod v)) := rfl
theorem isMalcevRep_abelianizeRep_iff {R A V : Type*} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) :
    IsMalcevRep R (abelianizeRep ρ) ↔ IsMalcevRep R ρ := by
  simp only [isMalcevRep_iff_apply]
  exact ⟨fun h x y z v ↦ by simpa using congrArg AbelianMalcev.toMod (h x y z (.of v)),
    fun h x y z v ↦ congrArg AbelianMalcev.of (h x y z v.toMod)⟩

/-- An *$A$-module Malcev algebra* over a commutative ring `R` consists of a Malcev `R`-algebra
`V` equipped with a Malcev representation `ρ : A →ₗ[R] Module.End R V` satisfying the three
bracket-action compatibility identities. -/
structure IsMalcevModuleAlgebra (R : Type*) {A V : Type*} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [MalcevRing V] [MalcevAlgebra R V] (ρ : A →ₗ[R] Module.End R V) : Prop where
  /-- The underlying linear map `ρ` is a Malcev representation of `A` on `V`. -/
  isMalcevRep : IsMalcevRep R ρ
  /-- Action of a Malcev bracket in `A` on a Malcev bracket in `V`. -/
  lie_act_lie : ∀ (x y : A) (a b : V),
    ρ ⁅x, y⁆ ⁅a, b⁆ = ρ x ⁅ρ y a, b⁆ - ⁅ρ y (ρ x a), b⁆ - ⁅ρ x (ρ y b), a⁆ + ρ y ⁅ρ x b, a⁆
  /-- Malcev bracket in `V` of two `A`-acted elements. -/
  act_lie_act : ∀ (x y : A) (a b : V),
    ⁅ρ x a, ρ y b⁆ = ⁅ρ ⁅x, y⁆ a, b⁆ - ρ x ⁅ρ y a, b⁆ + ρ y (ρ x ⁅a, b⁆) + ⁅ρ y (ρ x b), a⁆
  /-- Malcev bracket in `V` of an `A`-acted element with a Malcev bracket in `V`. -/
  act_lie_inner : ∀ (x : A) (a b c : V),
    ⁅ρ x a, ⁅b, c⁆⁆ = ⁅⁅ρ x b, a⁆, c⁆ - ρ x ⁅⁅b, a⁆, c⁆ - ⁅ρ x ⁅a, c⁆, b⁆ - ⁅⁅ρ x c, b⁆, a⁆

theorem isMalcevModuleAlgebra_iff {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
    [MalcevRing V] [MalcevAlgebra R V] {ρ : A →ₗ[R] Module.End R V} :
    IsMalcevModuleAlgebra R ρ ↔
      IsMalcevRep R ρ ∧
      (∀ (x y : A) (a b : V),
        ρ ⁅x, y⁆ ⁅a, b⁆ =
          ρ x ⁅ρ y a, b⁆ - ⁅ρ y (ρ x a), b⁆ - ⁅ρ x (ρ y b), a⁆ + ρ y ⁅ρ x b, a⁆) ∧
      (∀ (x y : A) (a b : V),
        ⁅ρ x a, ρ y b⁆ =
          ⁅ρ ⁅x, y⁆ a, b⁆ - ρ x ⁅ρ y a, b⁆ + ρ y (ρ x ⁅a, b⁆) + ⁅ρ y (ρ x b), a⁆) ∧
      (∀ (x : A) (a b c : V),
        ⁅ρ x a, ⁅b, c⁆⁆ =
          ⁅⁅ρ x b, a⁆, c⁆ - ρ x ⁅⁅b, a⁆, c⁆ - ⁅ρ x ⁅a, c⁆, b⁆ - ⁅⁅ρ x c, b⁆, a⁆) :=
  ⟨fun h ↦ ⟨h.isMalcevRep, h.lie_act_lie, h.act_lie_act, h.act_lie_inner⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every Malcev representation `ρ` on a module `V` turns `AbelianMalcev V` into an `A`-module
Malcev algebra via `abelianizeRep ρ`. -/
theorem IsMalcevRep.isMalcevModuleAlgebra_abelian {R A V : Type*} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [AddCommGroup V] [Module R V] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) :
    IsMalcevModuleAlgebra R (V := AbelianMalcev V) (abelianizeRep ρ) where
  isMalcevRep := (isMalcevRep_abelianizeRep_iff ρ).mpr hρ
  lie_act_lie _ _ _ _ := by simp
  act_lie_act _ _ _ _ := by simp
  act_lie_inner _ _ _ _ := by simp

/-- Type wrapper equipping a Malcev `R`-algebra `V` with the `wt`-rescaled bracket
`⁅x, y⁆ = wt • ⁅x, y⁆_V`. -/
@[expose] def ScaledMalcev {R : Type u} (_wt : R) (V : Type v) : Type v := V

namespace ScaledMalcev

/-- Wraps an element of `V` into `ScaledMalcev wt V`. -/
@[expose] def of {R : Type u} (wt : R) {V : Type v} (x : V) : ScaledMalcev wt V := x
/-- Extracts the underlying element of `V` from `ScaledMalcev wt V`. -/
@[expose] def toMalcev {R : Type u} {wt : R} {V : Type v} (x : ScaledMalcev wt V) : V := x

@[simp] theorem toMalcev_of {R : Type u} (wt : R) {V : Type v} (x : V) :
    toMalcev (of wt x) = x := rfl
@[simp] theorem of_toMalcev {R : Type u} {wt : R} {V : Type v} (x : ScaledMalcev wt V) :
    of wt (toMalcev x) = x := rfl

/-- Underlying `AddCommGroup` structure on `ScaledMalcev wt V`. -/
instance instAddCommGroup {R : Type u} {wt : R} {V : Type v} [AddCommGroup V] :
    AddCommGroup (ScaledMalcev wt V) := inferInstanceAs (AddCommGroup V)
/-- Underlying `Module R` structure on `ScaledMalcev wt V`. -/
instance instModule {R : Type u} {wt : R} {V : Type v} [Semiring R] [AddCommGroup V]
    [Module R V] : Module R (ScaledMalcev wt V) := inferInstanceAs (Module R V)

section Simp
variable {R : Type u} (wt : R) {V : Type v} [AddCommGroup V]
@[simp] theorem of_zero : of wt (0 : V) = 0 := rfl
@[simp] theorem toMalcev_zero : toMalcev (0 : ScaledMalcev wt V) = 0 := rfl
@[simp] theorem of_add (x y : V) : of wt (x + y) = of wt x + of wt y := rfl
@[simp] theorem toMalcev_add (x y : ScaledMalcev wt V) :
    toMalcev (x + y) = toMalcev x + toMalcev y := rfl
@[simp] theorem of_neg (x : V) : of wt (-x) = -of wt x := rfl
@[simp] theorem toMalcev_neg (x : ScaledMalcev wt V) : toMalcev (-x) = -toMalcev x := rfl
@[simp] theorem of_sub (x y : V) : of wt (x - y) = of wt x - of wt y := rfl
@[simp] theorem toMalcev_sub (x y : ScaledMalcev wt V) :
    toMalcev (x - y) = toMalcev x - toMalcev y := rfl
end Simp

@[simp] theorem of_smul {R : Type u} (wt : R) {V : Type v} [Semiring R] [AddCommGroup V]
    [Module R V] (r : R) (x : V) : of wt (r • x) = r • of wt x := rfl
@[simp] theorem toMalcev_smul {R : Type u} {wt : R} {V : Type v} [Semiring R] [AddCommGroup V]
    [Module R V] (r : R) (x : ScaledMalcev wt V) : toMalcev (r • x) = r • toMalcev x := rfl

/-- Rescaled bracket `⁅x, y⁆ = of wt (wt • ⁅x.toMalcev, y.toMalcev⁆)` on `ScaledMalcev wt V`. -/
instance instBracket {R : Type u} {wt : R} {V : Type v} [SMul R V] [Bracket V V] :
    Bracket (ScaledMalcev wt V) (ScaledMalcev wt V) :=
  ⟨fun x y ↦ of wt (wt • ⁅x.toMalcev, y.toMalcev⁆)⟩

@[simp, grind =] theorem lie_def {R : Type u} {wt : R} {V : Type v} [SMul R V] [Bracket V V]
    (x y : ScaledMalcev wt V) : ⁅x, y⁆ = of wt (wt • ⁅toMalcev x, toMalcev y⁆) := rfl

/-- `MalcevRing` instance on `ScaledMalcev wt V` for any Malcev `R`-algebra `V`. -/
instance instMalcevRing {R : Type u} {wt : R} {V : Type v} [CommRing R] [MalcevRing V]
    [MalcevAlgebra R V] : MalcevRing (ScaledMalcev wt V) where
  add_lie x y z := by
    change of wt (wt • ⁅x.toMalcev + y.toMalcev, z.toMalcev⁆) =
      of wt (wt • ⁅x.toMalcev, z.toMalcev⁆ + wt • ⁅y.toMalcev, z.toMalcev⁆)
    rw [MalcevRing.add_lie, smul_add]
  lie_add x y z := by
    change of wt (wt • ⁅x.toMalcev, y.toMalcev + z.toMalcev⁆) =
      of wt (wt • ⁅x.toMalcev, y.toMalcev⁆ + wt • ⁅x.toMalcev, z.toMalcev⁆)
    rw [MalcevRing.lie_add, smul_add]
  lie_self x := by
    change of wt (wt • ⁅x.toMalcev, x.toMalcev⁆) = of wt 0
    rw [MalcevRing.lie_self, smul_zero]
  malcev_jacobi x y z := by
    have hj (a b c : ScaledMalcev wt V) :
        malcevJacobian a b c =
          of wt ((wt * wt) • malcevJacobian a.toMalcev b.toMalcev c.toMalcev) := by
      change of wt (wt • ⁅wt • ⁅a.toMalcev, b.toMalcev⁆, c.toMalcev⁆ +
          wt • ⁅wt • ⁅b.toMalcev, c.toMalcev⁆, a.toMalcev⁆ +
          wt • ⁅wt • ⁅c.toMalcev, a.toMalcev⁆, b.toMalcev⁆) = _
      simp [malcevJacobian_apply, smul_add, smul_smul]
    rw [hj, hj, lie_def, lie_def, toMalcev_of, toMalcev_of]
    change of wt ((wt * wt) •
        malcevJacobian x.toMalcev y.toMalcev (wt • ⁅x.toMalcev, z.toMalcev⁆)) =
      of wt (wt • ⁅(wt * wt) • malcevJacobian x.toMalcev y.toMalcev z.toMalcev, x.toMalcev⁆)
    congr 1
    have hmr : malcevJacobian x.toMalcev y.toMalcev (wt • ⁅x.toMalcev, z.toMalcev⁆) =
        wt • malcevJacobian x.toMalcev y.toMalcev ⁅x.toMalcev, z.toMalcev⁆ := by
      simp [malcevJacobian_apply, smul_add]
    rw [hmr, MalcevAlgebra.smul_lie, smul_smul, smul_smul, MalcevRing.malcev_jacobi_eq, mul_comm]

/-- `MalcevAlgebra R` instance on `ScaledMalcev wt V`. -/
instance instMalcevAlgebra {R : Type u} {wt : R} {V : Type v} [CommRing R] [MalcevRing V]
    [MalcevAlgebra R V] : MalcevAlgebra R (ScaledMalcev wt V) where
  smul_lie r x y := by
    change of wt (wt • ⁅r • x.toMalcev, y.toMalcev⁆) = of wt (r • (wt • ⁅x.toMalcev, y.toMalcev⁆))
    rw [MalcevAlgebra.smul_lie, smul_comm]
  lie_smul r x y := by
    change of wt (wt • ⁅x.toMalcev, r • y.toMalcev⁆) = of wt (r • (wt • ⁅x.toMalcev, y.toMalcev⁆))
    rw [MalcevAlgebra.lie_smul, smul_comm]

/-- Sagle's four-variable identity transfers from `V` to `ScaledMalcev wt V`. -/
theorem satisfiesSagle {R : Type u} (wt : R) {V : Type v} [CommRing R] [MalcevRing V]
    [MalcevAlgebra R V] (hV : SatisfiesSagle V) : SatisfiesSagle (ScaledMalcev wt V) := by
  intro x y z t
  let x' := x.toMalcev; let y' := y.toMalcev; let z' := z.toMalcev; let t' := t.toMalcev
  change of wt (wt • ⁅wt • ⁅x', z'⁆, wt • ⁅y', t'⁆⁆ -
      (wt • ⁅wt • ⁅wt • ⁅x', y'⁆, z'⁆, t'⁆ + wt • ⁅wt • ⁅wt • ⁅y', z'⁆, t'⁆, x'⁆ +
       wt • ⁅wt • ⁅wt • ⁅z', t'⁆, x'⁆, y'⁆ + wt • ⁅wt • ⁅wt • ⁅t', x'⁆, y'⁆, z'⁆)) = of wt 0
  congr 1
  have hd := hV x' y' z' t'; rw [sagleDefect_apply] at hd
  have hfactor : wt • ⁅wt • ⁅x', z'⁆, wt • ⁅y', t'⁆⁆ -
      (wt • ⁅wt • ⁅wt • ⁅x', y'⁆, z'⁆, t'⁆ + wt • ⁅wt • ⁅wt • ⁅y', z'⁆, t'⁆, x'⁆ +
       wt • ⁅wt • ⁅wt • ⁅z', t'⁆, x'⁆, y'⁆ + wt • ⁅wt • ⁅wt • ⁅t', x'⁆, y'⁆, z'⁆) =
      (wt * (wt * wt)) • (⁅⁅x', z'⁆, ⁅y', t'⁆⁆ -
        (⁅⁅⁅x', y'⁆, z'⁆, t'⁆ + ⁅⁅⁅y', z'⁆, t'⁆, x'⁆ +
         ⁅⁅⁅z', t'⁆, x'⁆, y'⁆ + ⁅⁅⁅t', x'⁆, y'⁆, z'⁆)) := by
    simp [smul_sub, smul_add, smul_smul]
  rw [hfactor, hd, smul_zero]

end ScaledMalcev

/-- Transports an action `ρ : A →ₗ[R] Module.End R V` unchanged onto `ScaledMalcev wt V`. -/
@[expose] def scaledRep {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V]
    [Module R V] (wt : R) (ρ : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (ScaledMalcev wt V) where
  toFun x := ⟨⟨fun v ↦ .of wt (ρ x v.toMalcev), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem scaledRep_apply {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (wt : R) (ρ : A →ₗ[R] Module.End R V) (x : A)
    (v : ScaledMalcev wt V) :
    scaledRep wt ρ x v = ScaledMalcev.of wt (ρ x v.toMalcev) := rfl

/-- Rescaling the bracket of `V` by `wt` preserves `IsMalcevModuleAlgebra`. -/
theorem IsMalcevModuleAlgebra.scaleBracket {R A V : Type*} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [MalcevRing V] [MalcevAlgebra R V] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevModuleAlgebra R ρ) (wt : R) :
    IsMalcevModuleAlgebra R (V := ScaledMalcev wt V) (scaledRep wt ρ) where
  isMalcevRep := isMalcevRep_iff_apply.mpr fun x y z v ↦
    congrArg (ScaledMalcev.of wt) (hρ.isMalcevRep.apply_eq x y z v.toMalcev)
  lie_act_lie x y a b := by
    let a' := a.toMalcev; let b' := b.toMalcev
    change ScaledMalcev.of wt (ρ ⁅x, y⁆ (wt • ⁅a', b'⁆)) =
      ScaledMalcev.of wt (ρ x (wt • ⁅ρ y a', b'⁆) - wt • ⁅ρ y (ρ x a'), b'⁆ -
        wt • ⁅ρ x (ρ y b'), a'⁆ + ρ y (wt • ⁅ρ x b', a'⁆))
    congr 1; simp only [map_smul, ← smul_sub, ← smul_add]
    exact congrArg (wt • ·) (hρ.lie_act_lie x y a' b')
  act_lie_act x y a b := by
    let a' := a.toMalcev; let b' := b.toMalcev
    change ScaledMalcev.of wt (wt • ⁅ρ x a', ρ y b'⁆) =
      ScaledMalcev.of wt (wt • ⁅ρ ⁅x, y⁆ a', b'⁆ - ρ x (wt • ⁅ρ y a', b'⁆) +
        ρ y (ρ x (wt • ⁅a', b'⁆)) + wt • ⁅ρ y (ρ x b'), a'⁆)
    congr 1; simp only [map_smul, ← smul_sub, ← smul_add]
    exact congrArg (wt • ·) (hρ.act_lie_act x y a' b')
  act_lie_inner x a b c := by
    let a' := a.toMalcev; let b' := b.toMalcev; let c' := c.toMalcev
    change ScaledMalcev.of wt (wt • ⁅ρ x a', wt • ⁅b', c'⁆⁆) =
      ScaledMalcev.of wt (wt • ⁅wt • ⁅ρ x b', a'⁆, c'⁆ - ρ x (wt • ⁅wt • ⁅b', a'⁆, c'⁆) -
        wt • ⁅ρ x (wt • ⁅a', c'⁆), b'⁆ - wt • ⁅wt • ⁅ρ x c', b'⁆, a'⁆)
    congr 1
    simp only [MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, map_smul, smul_smul, ← smul_sub]
    exact congrArg ((wt * wt) • ·) (hρ.act_lie_inner x a' b' c')

/-- Underlying carrier of the $\lambda$-weighted Malcev semidirect product `A ⋉_{ρ, wt} V`,
equipped with `⁅p, q⁆ = ⟨⁅p.fst, q.fst⁆, ρ p.fst q.snd - ρ q.fst p.snd + wt • ⁅p.snd, q.snd⁆⟩`. -/
@[ext] structure MalcevSemidirect {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (_ρ : A →ₗ[R] Module.End R V) (_wt : R) where
  /-- First (`A`) component of an element of `MalcevSemidirect ρ wt`. -/
  fst : A
  /-- Second (`V`) component of an element of `MalcevSemidirect ρ wt`. -/
  snd : V

namespace MalcevSemidirect

section Module

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {ρ : A →ₗ[R] Module.End R V} {wt : R}

/-- Zero element `⟨0, 0⟩` of `MalcevSemidirect ρ wt`. -/
instance instZero : Zero (MalcevSemidirect ρ wt) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `MalcevSemidirect ρ wt`. -/
instance instAdd : Add (MalcevSemidirect ρ wt) :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
/-- Componentwise negation on `MalcevSemidirect ρ wt`. -/
instance instNeg : Neg (MalcevSemidirect ρ wt) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩
/-- Componentwise subtraction on `MalcevSemidirect ρ wt`. -/
instance instSub : Sub (MalcevSemidirect ρ wt) :=
  ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩
/-- Componentwise scalar multiplication on `MalcevSemidirect ρ wt`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S V] : SMul S (MalcevSemidirect ρ wt) :=
  ⟨fun s p ↦ ⟨s • p.fst, s • p.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : MalcevSemidirect ρ wt).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : MalcevSemidirect ρ wt).snd = 0 := rfl
@[simp, grind =] theorem add_fst (p q : MalcevSemidirect ρ wt) : (p + q).fst = p.fst + q.fst := rfl
@[simp, grind =] theorem add_snd (p q : MalcevSemidirect ρ wt) : (p + q).snd = p.snd + q.snd := rfl
@[simp, grind =] theorem neg_fst (p : MalcevSemidirect ρ wt) : (-p).fst = -p.fst := rfl
@[simp, grind =] theorem neg_snd (p : MalcevSemidirect ρ wt) : (-p).snd = -p.snd := rfl
@[simp, grind =] theorem sub_fst (p q : MalcevSemidirect ρ wt) : (p - q).fst = p.fst - q.fst := rfl
@[simp, grind =] theorem sub_snd (p q : MalcevSemidirect ρ wt) : (p - q).snd = p.snd - q.snd := rfl
@[simp, grind =] theorem smul_fst {S : Type*} [SMul S A] [SMul S V] (s : S)
    (p : MalcevSemidirect ρ wt) : (s • p).fst = s • p.fst := rfl
@[simp, grind =] theorem smul_snd {S : Type*} [SMul S A] [SMul S V] (s : S)
    (p : MalcevSemidirect ρ wt) : (s • p).snd = s • p.snd := rfl

/-- Componentwise `AddCommGroup` structure on `MalcevSemidirect ρ wt`. -/
instance instAddCommGroup : AddCommGroup (MalcevSemidirect ρ wt) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z p := ⟨z • p.fst, z • p.snd⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- `Inhabited` instance on `MalcevSemidirect ρ wt`. -/
instance instInhabited : Inhabited (MalcevSemidirect ρ wt) := ⟨0⟩

/-- Componentwise `Module R` structure on `MalcevSemidirect ρ wt`. -/
instance instModule : Module R (MalcevSemidirect ρ wt) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul r s _ := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r _ _ := by ext <;> exact smul_add r _ _
  add_smul r s _ := by ext <;> exact add_smul r s _
  zero_smul _ := by ext <;> exact zero_smul R _

variable (ρ wt)

/-- Canonical `R`-linear inclusion `A →ₗ[R] MalcevSemidirect ρ wt` (`x ↦ ⟨x, 0⟩`). -/
@[expose] def inl : A →ₗ[R] MalcevSemidirect ρ wt :=
  ⟨⟨fun x ↦ ⟨x, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Canonical `R`-linear inclusion `V →ₗ[R] MalcevSemidirect ρ wt` (`v ↦ ⟨0, v⟩`). -/
@[expose] def inr : V →ₗ[R] MalcevSemidirect ρ wt :=
  ⟨⟨fun v ↦ ⟨0, v⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Canonical `R`-linear first projection `MalcevSemidirect ρ wt →ₗ[R] A`. -/
@[expose] def fstLinearMap : MalcevSemidirect ρ wt →ₗ[R] A :=
  ⟨⟨fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Canonical `R`-linear second projection `MalcevSemidirect ρ wt →ₗ[R] V`. -/
@[expose] def sndLinearMap : MalcevSemidirect ρ wt →ₗ[R] V :=
  ⟨⟨snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- `R`-linear equivalence between `MalcevSemidirect ρ wt` and `A × V`. -/
@[expose] def prodEquiv : MalcevSemidirect ρ wt ≃ₗ[R] A × V :=
  ⟨⟨⟨fun p ↦ (p.fst, p.snd), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {ρ wt}

@[simp, grind =] theorem inl_fst (x : A) : (inl ρ wt x).fst = x := rfl
@[simp, grind =] theorem inl_snd (x : A) : (inl ρ wt x).snd = 0 := rfl
@[simp, grind =] theorem inr_fst (v : V) : (inr ρ wt v).fst = 0 := rfl
@[simp, grind =] theorem inr_snd (v : V) : (inr ρ wt v).snd = v := rfl
@[simp, grind =] theorem fstLinearMap_apply (p : MalcevSemidirect ρ wt) :
    fstLinearMap ρ wt p = p.fst := rfl
@[simp, grind =] theorem sndLinearMap_apply (p : MalcevSemidirect ρ wt) :
    sndLinearMap ρ wt p = p.snd := rfl
@[simp, grind =] theorem prodEquiv_apply (p : MalcevSemidirect ρ wt) :
    prodEquiv ρ wt p = (p.fst, p.snd) := rfl
@[simp, grind =] theorem prodEquiv_symm_fst (q : A × V) :
    ((prodEquiv ρ wt).symm q).fst = q.1 := rfl
@[simp, grind =] theorem prodEquiv_symm_snd (q : A × V) :
    ((prodEquiv ρ wt).symm q).snd = q.2 := rfl

/-- Decomposition of any element of `MalcevSemidirect ρ wt` as `inl p.fst + inr p.snd`. -/
theorem inl_fst_add_inr_snd (p : MalcevSemidirect ρ wt) :
    inl ρ wt p.fst + inr ρ wt p.snd = p := by
  rcases p with ⟨x, v⟩
  ext <;> simp

/-- `Module.Finite` instance on `MalcevSemidirect ρ wt` transferred from `A × V`. -/
instance instModuleFinite [Module.Finite R A] [Module.Finite R V] :
    Module.Finite R (MalcevSemidirect ρ wt) := Module.Finite.equiv (prodEquiv ρ wt).symm

/-- `Module.Free` instance on `MalcevSemidirect ρ wt` transferred from `A × V`. -/
instance instModuleFree [Module.Free R A] [Module.Free R V] :
    Module.Free R (MalcevSemidirect ρ wt) := Module.Free.of_equiv (prodEquiv ρ wt).symm

end Module

section Bracket

variable {R A V : Type*} [CommRing R]

/-- Semidirect bracket `⁅p, q⁆ = ⟨⁅p.fst, q.fst⁆, ρ p.fst q.snd - ρ q.fst p.snd +
wt • ⁅p.snd, q.snd⁆⟩` on `MalcevSemidirect ρ wt`. -/
instance instBracket [AddCommGroup A] [Module R A] [Bracket A A] [AddCommGroup V]
    [Module R V] [Bracket V V] {ρ : A →ₗ[R] Module.End R V} {wt : R} :
    Bracket (MalcevSemidirect ρ wt) (MalcevSemidirect ρ wt) :=
  ⟨fun p q ↦ ⟨⁅p.fst, q.fst⁆, ρ p.fst q.snd - ρ q.fst p.snd + wt • ⁅p.snd, q.snd⁆⟩⟩

theorem lie_def [AddCommGroup A] [Module R A] [Bracket A A] [AddCommGroup V] [Module R V]
    [Bracket V V] {ρ : A →ₗ[R] Module.End R V} {wt : R} (p q : MalcevSemidirect ρ wt) :
    ⁅p, q⁆ = ⟨⁅p.fst, q.fst⁆, ρ p.fst q.snd - ρ q.fst p.snd + wt • ⁅p.snd, q.snd⁆⟩ := rfl
@[simp, grind =] theorem lie_fst [AddCommGroup A] [Module R A] [Bracket A A] [AddCommGroup V]
    [Module R V] [Bracket V V] {ρ : A →ₗ[R] Module.End R V} {wt : R}
    (p q : MalcevSemidirect ρ wt) : ⁅p, q⁆.fst = ⁅p.fst, q.fst⁆ := rfl
@[simp, grind =] theorem lie_snd [AddCommGroup A] [Module R A] [Bracket A A] [AddCommGroup V]
    [Module R V] [Bracket V V] {ρ : A →ₗ[R] Module.End R V} {wt : R}
    (p q : MalcevSemidirect ρ wt) :
    ⁅p, q⁆.snd = ρ p.fst q.snd - ρ q.fst p.snd + wt • ⁅p.snd, q.snd⁆ := rfl

section MalcevInlInr
variable [MalcevRing A] [MalcevAlgebra R A] [MalcevRing V] [MalcevAlgebra R V]
variable {ρ : A →ₗ[R] Module.End R V} {wt : R}

@[simp, grind =] theorem lie_inl_inl (x y : A) :
    ⁅inl ρ wt x, inl ρ wt y⁆ = inl ρ wt ⁅x, y⁆ := by ext <;> simp

@[simp, grind =] theorem lie_inl_inr (x : A) (b : V) :
    ⁅inl ρ wt x, inr ρ wt b⁆ = inr ρ wt (ρ x b) := by ext <;> simp

@[simp, grind =] theorem lie_inr_inl (a : V) (y : A) :
    ⁅inr ρ wt a, inl ρ wt y⁆ = -inr ρ wt (ρ y a) := by ext <;> simp

@[simp, grind =] theorem lie_inr_inr (a b : V) :
    ⁅inr ρ wt a, inr ρ wt b⁆ = wt • inr ρ wt ⁅a, b⁆ := by ext <;> simp
end MalcevInlInr

end Bracket

end MalcevSemidirect

/-- The unweighted Malcev semidirect product `A ⋉_ρ V := MalcevSemidirect ρ 1`. -/
abbrev MalcevSemidirectUnweighted {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V) :=
  MalcevSemidirect ρ (1 : R)

/-! ### 2. Pre-Malcev algebras, Rota–Baxter, weighted $\mathcal{O}$-, and Nijenhuis operators -/

/-- A *pre-Malcev ring* is an additive commutative group `A` equipped with a bi-additive binary
product `tri` (`x ▷ y`) satisfying Madariaga's four-variable pre-Malcev identity with respect to
the commutator `c u v = tri u v - tri v u`. -/
class PreMalcevRing (A : Type v) extends AddCommGroup A where
  /-- Binary product `x ▷ y` of the pre-Malcev ring. -/
  tri : A → A → A
  /-- Left additivity of `tri`. -/
  protected add_tri : ∀ x y z : A, tri (x + y) z = tri x z + tri y z
  /-- Right additivity of `tri`. -/
  protected tri_add : ∀ x y z : A, tri x (y + z) = tri x y + tri x z
  /-- Madariaga's four-variable pre-Malcev identity. -/
  protected preMalcev_id : ∀ x y z t : A,
    let c := fun u v ↦ tri u v - tri v u
    tri (c y z) (tri x t) + tri (c (c x y) z) t + tri y (tri (c x z) t) -
      tri x (tri y (tri z t)) + tri z (tri x (tri y t)) = 0

/-- A *pre-Malcev algebra* over a commutative ring `R` is a pre-Malcev ring carrying an `R`-module
structure for which `tri` is `R`-bilinear. -/
class PreMalcevAlgebra (R : Type u) (A : Type v) [CommRing R] [PreMalcevRing A]
    extends Module R A where
  /-- Left scalar compatibility of `PreMalcevRing.tri`. -/
  protected smul_tri : ∀ (r : R) (x y : A), PreMalcevRing.tri (r • x) y = r • PreMalcevRing.tri x y
  /-- Right scalar compatibility of `PreMalcevRing.tri`. -/
  protected tri_smul : ∀ (r : R) (x y : A), PreMalcevRing.tri x (r • y) = r • PreMalcevRing.tri x y

attribute [local simp] PreMalcevRing.add_tri PreMalcevRing.tri_add
attribute [local simp] PreMalcevAlgebra.smul_tri PreMalcevAlgebra.tri_smul

namespace PreMalcevRing

variable {A : Type v} [PreMalcevRing A]

@[simp, grind =] theorem zero_tri (x : A) : tri (0 : A) x = 0 :=
  zero_op_of_biadd tri PreMalcevRing.add_tri x
@[simp, grind =] theorem tri_zero (x : A) : tri x (0 : A) = 0 :=
  op_zero_of_biadd tri PreMalcevRing.tri_add x
@[simp, grind =] theorem neg_tri (x y : A) : tri (-x) y = -tri x y :=
  neg_op_of_biadd tri PreMalcevRing.add_tri x y
@[simp, grind =] theorem tri_neg (x y : A) : tri x (-y) = -tri x y :=
  op_neg_of_biadd tri PreMalcevRing.tri_add x y
@[simp, grind =] theorem sub_tri (x y z : A) : tri (x - y) z = tri x z - tri y z :=
  sub_op_of_biadd tri PreMalcevRing.add_tri x y z
@[simp, grind =] theorem tri_sub (x y z : A) : tri x (y - z) = tri x y - tri x z :=
  op_sub_of_biadd tri PreMalcevRing.tri_add x y z

/-- Commutator `preComm x y = tri x y - tri y x` of a pre-Malcev ring. -/
@[expose] def preComm (x y : A) : A := tri x y - tri y x

theorem preComm_def (x y : A) : preComm x y = tri x y - tri y x := rfl
@[simp, grind =] theorem preComm_self (x : A) : preComm x x = 0 := sub_self _
/-- Skew-symmetry of `preComm`. -/
theorem preComm_skew (x y : A) : preComm x y = -preComm y x := (neg_sub _ _).symm
@[simp, grind =] theorem zero_preComm (x : A) : preComm (0 : A) x = 0 := by simp [preComm]
@[simp, grind =] theorem preComm_zero (x : A) : preComm x (0 : A) = 0 := by simp [preComm]
@[simp] theorem add_preComm (x y z : A) : preComm (x + y) z = preComm x z + preComm y z := by
  simp only [preComm, PreMalcevRing.add_tri, PreMalcevRing.tri_add]; abel
@[simp] theorem preComm_add (x y z : A) : preComm x (y + z) = preComm x y + preComm x z := by
  simp only [preComm, PreMalcevRing.add_tri, PreMalcevRing.tri_add]; abel
@[simp] theorem neg_preComm (x y : A) : preComm (-x) y = -preComm x y := by
  simp only [preComm, neg_tri, tri_neg]; abel
@[simp] theorem preComm_neg (x y : A) : preComm x (-y) = -preComm x y := by
  simp only [preComm, neg_tri, tri_neg]; abel
@[simp] theorem sub_preComm (x y z : A) : preComm (x - y) z = preComm x z - preComm y z := by
  simp only [preComm, sub_tri, tri_sub]; abel
@[simp] theorem preComm_sub (x y z : A) : preComm x (y - z) = preComm x y - preComm x z := by
  simp only [preComm, sub_tri, tri_sub]; abel
@[simp] theorem smul_preComm {R : Type u} [CommRing R] [PreMalcevAlgebra R A] (r : R) (x y : A) :
    preComm (r • x) y = r • preComm x y := by simp [preComm, smul_sub]
@[simp] theorem preComm_smul {R : Type u} [CommRing R] [PreMalcevAlgebra R A] (r : R) (x y : A) :
    preComm x (r • y) = r • preComm x y := by simp [preComm, smul_sub]

/-- Madariaga's four-variable pre-Malcev identity expressed in terms of `preComm`. -/
theorem preMalcev_eq (x y z t : A) :
    tri (preComm y z) (tri x t) + tri (preComm (preComm x y) z) t +
      tri y (tri (preComm x z) t) - tri x (tri y (tri z t)) + tri z (tri x (tri y t)) = 0 :=
  PreMalcevRing.preMalcev_id x y z t

end PreMalcevRing

section Operators

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]

/-- Predicate asserting that an `R`-bilinear form `B` on `A` is *invariant*:
`B ⁅x, y⁆ z = B x ⁅y, z⁆` for all `x, y, z : A`. -/
@[expose] def IsInvariantBilinForm (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A, B ⁅x, y⁆ z = B x ⁅y, z⁆

theorem isInvariantBilinForm_def (B : LinearMap.BilinForm R A) :
    IsInvariantBilinForm B = ∀ x y z : A, B ⁅x, y⁆ z = B x ⁅y, z⁆ := rfl
@[simp, grind =] theorem isInvariantBilinForm_iff {B : LinearMap.BilinForm R A} :
    IsInvariantBilinForm B ↔ ∀ x y z : A, B ⁅x, y⁆ z = B x ⁅y, z⁆ := Iff.rfl

/-- Predicate asserting that `P : A →ₗ[R] A` is a *Rota–Baxter operator of weight `wt`*:
`⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆)` for all `x, y : A`. -/
@[expose] def IsMalcevRotaBaxterOp (wt : R) (P : A →ₗ[R] A) : Prop :=
  ∀ x y : A, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆)

theorem isMalcevRotaBaxterOp_def (wt : R) (P : A →ₗ[R] A) :
    IsMalcevRotaBaxterOp wt P =
      ∀ x y : A, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆) := rfl
@[simp, grind =] theorem isMalcevRotaBaxterOp_iff {wt : R} {P : A →ₗ[R] A} :
    IsMalcevRotaBaxterOp wt P ↔
      ∀ x y : A, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + wt • ⁅x, y⁆) := Iff.rfl

/-- Simplified weight-zero characterization of `IsMalcevRotaBaxterOp 0 P`. -/
theorem isMalcevRotaBaxterOp_zero_iff {P : A →ₗ[R] A} :
    IsMalcevRotaBaxterOp (0 : R) P ↔ ∀ x y : A, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆) := by
  simp [IsMalcevRotaBaxterOp]

/-- Predicate asserting that `T : V →ₗ[R] A` is an (unweighted) *$\mathcal{O}$-operator* on `A`
associated to `ρ : A →ₗ[R] Module.End R V`: `⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a)`. -/
@[expose] def IsMalcevOOp [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) : Prop :=
  ∀ a b : V, ⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a)

theorem isMalcevOOp_def [AddCommGroup V] [Module R V] (ρ : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) : IsMalcevOOp ρ T = ∀ a b : V, ⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a) := rfl
@[simp, grind =] theorem isMalcevOOp_iff [AddCommGroup V] [Module R V]
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A} :
    IsMalcevOOp ρ T ↔ ∀ a b : V, ⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a) := Iff.rfl

/-- Predicate asserting that `T : V →ₗ[R] A` is a *`wt`-weighted $\mathcal{O}$-operator* on `A`
associated to `(V, ρ)`: `⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a + wt • ⁅a, b⁆)`. -/
@[expose] def IsWeightedMalcevOOp [MalcevRing V] [MalcevAlgebra R V] (ρ : A →ₗ[R] Module.End R V)
    (wt : R) (T : V →ₗ[R] A) : Prop :=
  ∀ a b : V, ⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a + wt • ⁅a, b⁆)

theorem isWeightedMalcevOOp_def [MalcevRing V] [MalcevAlgebra R V] (ρ : A →ₗ[R] Module.End R V)
    (wt : R) (T : V →ₗ[R] A) :
    IsWeightedMalcevOOp ρ wt T =
      ∀ a b : V, ⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a + wt • ⁅a, b⁆) := rfl
@[simp, grind =] theorem isWeightedMalcevOOp_iff [MalcevRing V] [MalcevAlgebra R V]
    {ρ : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A} :
    IsWeightedMalcevOOp ρ wt T ↔
      ∀ a b : V, ⁅T a, T b⁆ = T (ρ (T a) b - ρ (T b) a + wt • ⁅a, b⁆) := Iff.rfl

/-- A `0`-weighted $\mathcal{O}$-operator is an unweighted $\mathcal{O}$-operator. -/
theorem isWeightedMalcevOOp_zero_iff [MalcevRing V] [MalcevAlgebra R V]
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsWeightedMalcevOOp ρ 0 T ↔ IsMalcevOOp ρ T := by simp [IsWeightedMalcevOOp, IsMalcevOOp]

/-- A `wt`-weighted Rota–Baxter operator on `A` is equivalently a `wt`-weighted
$\mathcal{O}$-operator associated to `adRep R A`. -/
theorem isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep (wt : R) (P : A →ₗ[R] A) :
    IsMalcevRotaBaxterOp wt P ↔ IsWeightedMalcevOOp (adRep R A) wt P := by
  simp only [IsMalcevRotaBaxterOp, IsWeightedMalcevOOp, adRep_apply]
  exact forall₂_congr fun x y ↦ by rw [MalcevRing.lie_skew (P y) x, sub_neg_eq_add]

/-- Predicate asserting that `N : A →ₗ[R] A` is a *Nijenhuis operator* on `A`:
`⁅N x, N y⁆ = N (⁅N x, y⁆ - ⁅N y, x⁆ - N ⁅x, y⁆)` for all `x, y : A`. -/
@[expose] def IsMalcevNijenhuisOp (N : A →ₗ[R] A) : Prop :=
  ∀ x y : A, ⁅N x, N y⁆ = N (⁅N x, y⁆ - ⁅N y, x⁆ - N ⁅x, y⁆)

theorem isMalcevNijenhuisOp_def (N : A →ₗ[R] A) :
    IsMalcevNijenhuisOp N = ∀ x y : A, ⁅N x, N y⁆ = N (⁅N x, y⁆ - ⁅N y, x⁆ - N ⁅x, y⁆) := rfl
@[simp, grind =] theorem isMalcevNijenhuisOp_iff {N : A →ₗ[R] A} :
    IsMalcevNijenhuisOp N ↔ ∀ x y : A, ⁅N x, N y⁆ = N (⁅N x, y⁆ - ⁅N y, x⁆ - N ⁅x, y⁆) := Iff.rfl

end Operators

section WeightedMalcevOOpMorphisms

variable {R A V A' V' A'' V'' : Type*} [CommRing R]
variable [MalcevRing A] [MalcevAlgebra R A] [MalcevRing V] [MalcevAlgebra R V]
variable [MalcevRing A'] [MalcevAlgebra R A'] [MalcevRing V'] [MalcevAlgebra R V']
variable [MalcevRing A''] [MalcevAlgebra R A''] [MalcevRing V''] [MalcevAlgebra R V'']

/-- A *homomorphism of weighted Malcev $\mathcal{O}$-operators* from `(ρ, T)` to `(ρ', T')`
consists of `algHom : MalcevHom R A A'` and `modHom : MalcevHom R V V'` intertwining `T, T'` and
`ρ, ρ'`. -/
@[ext] structure WeightedMalcevOOpHom (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (ρ' : A' →ₗ[R] Module.End R V') (T' : V' →ₗ[R] A') where
  /-- Malcev algebra homomorphism on the target algebras. -/
  algHom : MalcevHom R A A'
  /-- Malcev algebra homomorphism on the module-algebras. -/
  modHom : MalcevHom R V V'
  /-- Intertwining relation `algHom (T a) = T' (modHom a)`. -/
  comm : ∀ a : V, algHom (T a) = T' (modHom a)
  /-- Equivariance relation `modHom (ρ x a) = ρ' (algHom x) (modHom a)`. -/
  equivar : ∀ (x : A) (a : V), modHom (ρ x a) = ρ' (algHom x) (modHom a)

namespace WeightedMalcevOOpHom

/-- Identity homomorphism of a weighted Malcev $\mathcal{O}$-operator. -/
@[expose] def id (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    WeightedMalcevOOpHom ρ T ρ T := ⟨MalcevHom.id, MalcevHom.id, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of homomorphisms of weighted Malcev $\mathcal{O}$-operators. -/
@[expose] def comp {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    {ρ' : A' →ₗ[R] Module.End R V'} {T' : V' →ₗ[R] A'}
    {ρ'' : A'' →ₗ[R] Module.End R V''} {T'' : V'' →ₗ[R] A''}
    (g : WeightedMalcevOOpHom ρ' T' ρ'' T'') (f : WeightedMalcevOOpHom ρ T ρ' T') :
    WeightedMalcevOOpHom ρ T ρ'' T'' where
  algHom := g.algHom.comp f.algHom
  modHom := g.modHom.comp f.modHom
  comm a := by change g.algHom (f.algHom (T a)) = T'' (g.modHom (f.modHom a)); rw [f.comm, g.comm]
  equivar x a := by
    change g.modHom (f.modHom (ρ x a)) = ρ'' (g.algHom (f.algHom x)) (g.modHom (f.modHom a))
    rw [f.equivar, g.equivar]

end WeightedMalcevOOpHom

/-- An *isomorphism of weighted Malcev $\mathcal{O}$-operators* from `(ρ, T)` to `(ρ', T')`
consists of `algEquiv : MalcevEquiv R A A'` and `modEquiv : MalcevEquiv R V V'` intertwining
`T, T'` and `ρ, ρ'`. -/
@[ext] structure WeightedMalcevOOpEquiv (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (ρ' : A' →ₗ[R] Module.End R V') (T' : V' →ₗ[R] A') where
  /-- Malcev algebra equivalence on the target algebras. -/
  algEquiv : MalcevEquiv R A A'
  /-- Malcev algebra equivalence on the module-algebras. -/
  modEquiv : MalcevEquiv R V V'
  /-- Intertwining relation `algEquiv (T a) = T' (modEquiv a)`. -/
  comm : ∀ a : V, algEquiv (T a) = T' (modEquiv a)
  /-- Equivariance relation `modEquiv (ρ x a) = ρ' (algEquiv x) (modEquiv a)`. -/
  equivar : ∀ (x : A) (a : V), modEquiv (ρ x a) = ρ' (algEquiv x) (modEquiv a)

namespace WeightedMalcevOOpEquiv

/-- Reinterprets an isomorphism of weighted Malcev $\mathcal{O}$-operators as a homomorphism. -/
@[expose] def toHom {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    {ρ' : A' →ₗ[R] Module.End R V'} {T' : V' →ₗ[R] A'}
    (e : WeightedMalcevOOpEquiv ρ T ρ' T') : WeightedMalcevOOpHom ρ T ρ' T' :=
  ⟨e.algEquiv.toMalcevHom, e.modEquiv.toMalcevHom, e.comm, e.equivar⟩

/-- Identity isomorphism of a weighted Malcev $\mathcal{O}$-operator. -/
@[expose] def id (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    WeightedMalcevOOpEquiv ρ T ρ T :=
  ⟨MalcevEquiv.refl, MalcevEquiv.refl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Inverse of an isomorphism of weighted Malcev $\mathcal{O}$-operators. -/
@[expose] def symm {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    {ρ' : A' →ₗ[R] Module.End R V'} {T' : V' →ₗ[R] A'}
    (e : WeightedMalcevOOpEquiv ρ T ρ' T') : WeightedMalcevOOpEquiv ρ' T' ρ T where
  algEquiv := e.algEquiv.symm
  modEquiv := e.modEquiv.symm
  comm a' := e.algEquiv.injective <| by
    change e.algEquiv (e.algEquiv.symm (T' a')) = e.algEquiv (T (e.modEquiv.symm a'))
    rw [MalcevEquiv.apply_symm_apply, e.comm, MalcevEquiv.apply_symm_apply]
  equivar x' a' := e.modEquiv.injective <| by
    change e.modEquiv (e.modEquiv.symm (ρ' x' a')) =
      e.modEquiv (ρ (e.algEquiv.symm x') (e.modEquiv.symm a'))
    rw [MalcevEquiv.apply_symm_apply, e.equivar, MalcevEquiv.apply_symm_apply,
      MalcevEquiv.apply_symm_apply]

/-- Composition of isomorphisms of weighted Malcev $\mathcal{O}$-operators. -/
@[expose] def comp {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    {ρ' : A' →ₗ[R] Module.End R V'} {T' : V' →ₗ[R] A'}
    {ρ'' : A'' →ₗ[R] Module.End R V''} {T'' : V'' →ₗ[R] A''}
    (g : WeightedMalcevOOpEquiv ρ' T' ρ'' T'') (f : WeightedMalcevOOpEquiv ρ T ρ' T') :
    WeightedMalcevOOpEquiv ρ T ρ'' T'' where
  algEquiv := f.algEquiv.trans g.algEquiv
  modEquiv := f.modEquiv.trans g.modEquiv
  comm a := by simp [f.comm, g.comm]
  equivar x a := by simp [f.equivar, g.equivar]

end WeightedMalcevOOpEquiv

end WeightedMalcevOOpMorphisms

section SemidirectNijenhuis

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Block operator `N_T = [[id, T], [0, 0]]` on `MalcevSemidirect ρ wt` sending `p` to
`⟨p.fst + T p.snd, 0⟩`. -/
@[expose] def semidirectNijenhuisMap (ρ : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A) :
    MalcevSemidirect ρ wt →ₗ[R] MalcevSemidirect ρ wt where
  toFun p := ⟨p.fst + T p.snd, 0⟩
  map_add' p q := by
    ext
    · simp only [MalcevSemidirect.add_fst, MalcevSemidirect.add_snd, map_add]; abel
    · simp
  map_smul' r p := by ext <;> simp [smul_add]

theorem semidirectNijenhuisMap_def (ρ : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A)
    (p : MalcevSemidirect ρ wt) :
    semidirectNijenhuisMap ρ wt T p = ⟨p.fst + T p.snd, 0⟩ := rfl
@[simp, grind =] theorem semidirectNijenhuisMap_fst (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (T : V →ₗ[R] A) (p : MalcevSemidirect ρ wt) :
    (semidirectNijenhuisMap ρ wt T p).fst = p.fst + T p.snd := rfl
@[simp, grind =] theorem semidirectNijenhuisMap_snd (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (T : V →ₗ[R] A) (p : MalcevSemidirect ρ wt) :
    (semidirectNijenhuisMap ρ wt T p).snd = 0 := rfl
@[simp] theorem semidirectNijenhuisMap_idem (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (T : V →ₗ[R] A) (p : MalcevSemidirect ρ wt) :
    semidirectNijenhuisMap ρ wt T (semidirectNijenhuisMap ρ wt T p) =
      semidirectNijenhuisMap ρ wt T p := by
  rcases p with ⟨x, v⟩
  ext <;> simp

end SemidirectNijenhuis

/-! ### 3. Post-Malcev algebras, morphisms, sub-adjacent Malcev wrapper, and compatibility -/

/-- A *post-Malcev ring* is a Malcev ring `(A, ⁅·, ·⁆)` equipped with a bi-additive binary
operation `tri` (`x ▷ y`) satisfying the four post-Malcev identities with respect to the
sub-adjacent bracket `s u v = tri u v - tri v u + ⁅u, v⁆`. -/
class PostMalcevRing (A : Type v) extends MalcevRing A where
  /-- Binary operation `x ▷ y` of the post-Malcev ring. -/
  tri : A → A → A
  /-- Left additivity of `tri`. -/
  protected add_tri : ∀ x y z : A, tri (x + y) z = tri x z + tri y z
  /-- Right additivity of `tri`. -/
  protected tri_add : ∀ x y z : A, tri x (y + z) = tri x y + tri x z
  /-- First post-Malcev identity (`{x, z} ▷ ⁅y, t⁆`). -/
  protected postMalcev_one : ∀ x y z t : A,
    let s := fun u v ↦ tri u v - tri v u + ⁅u, v⁆
    tri (s x z) ⁅y, t⁆ =
      tri x ⁅tri z y, t⁆ - ⁅tri z (tri x y), t⁆ - ⁅tri x (tri z t), y⁆ + tri z ⁅tri x t, y⁆
  /-- Second post-Malcev identity (`⁅x ▷ z, y ▷ t⁆`). -/
  protected postMalcev_two : ∀ x y z t : A,
    let s := fun u v ↦ tri u v - tri v u + ⁅u, v⁆
    ⁅tri x z, tri y t⁆ =
      ⁅tri (s x y) z, t⁆ - tri x ⁅tri y z, t⁆ + tri y (tri x ⁅z, t⁆) + ⁅tri y (tri x t), z⁆
  /-- Third post-Malcev identity (`⁅x ▷ z, ⁅y, t⁆⁆`). -/
  protected postMalcev_three : ∀ x y z t : A,
    ⁅tri x z, ⁅y, t⁆⁆ =
      ⁅⁅tri x y, z⁆, t⁆ - tri x ⁅⁅y, z⁆, t⁆ - ⁅tri x ⁅z, t⁆, y⁆ - ⁅⁅tri x t, y⁆, z⁆
  /-- Fourth post-Malcev identity (`{y, z} ▷ (x ▷ t)`). -/
  protected postMalcev_four : ∀ x y z t : A,
    let s := fun u v ↦ tri u v - tri v u + ⁅u, v⁆
    tri (s y z) (tri x t) =
      -tri (s (s x y) z) t - tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
        tri z (tri x (tri y t))

/-- A *post-Malcev algebra* over a commutative ring `R` is a post-Malcev ring carrying a Malcev
`R`-algebra structure for which `tri` is `R`-bilinear. -/
class PostMalcevAlgebra (R : Type u) (A : Type v) [CommRing R] [PostMalcevRing A]
    extends MalcevAlgebra R A where
  /-- Left scalar compatibility of `PostMalcevRing.tri`. -/
  protected smul_tri : ∀ (r : R) (x y : A),
    PostMalcevRing.tri (r • x) y = r • PostMalcevRing.tri x y
  /-- Right scalar compatibility of `PostMalcevRing.tri`. -/
  protected tri_smul : ∀ (r : R) (x y : A),
    PostMalcevRing.tri x (r • y) = r • PostMalcevRing.tri x y

attribute [local simp] PostMalcevRing.add_tri PostMalcevRing.tri_add
attribute [local simp] PostMalcevAlgebra.smul_tri PostMalcevAlgebra.tri_smul

namespace PostMalcevRing

variable {A : Type v} [PostMalcevRing A]

@[simp, grind =] theorem zero_tri (x : A) : tri (0 : A) x = 0 :=
  zero_op_of_biadd tri PostMalcevRing.add_tri x
@[simp, grind =] theorem tri_zero (x : A) : tri x (0 : A) = 0 :=
  op_zero_of_biadd tri PostMalcevRing.tri_add x
@[simp, grind =] theorem neg_tri (x y : A) : tri (-x) y = -tri x y :=
  neg_op_of_biadd tri PostMalcevRing.add_tri x y
@[simp, grind =] theorem tri_neg (x y : A) : tri x (-y) = -tri x y :=
  op_neg_of_biadd tri PostMalcevRing.tri_add x y
@[simp, grind =] theorem sub_tri (x y z : A) : tri (x - y) z = tri x z - tri y z :=
  sub_op_of_biadd tri PostMalcevRing.add_tri x y z
@[simp, grind =] theorem tri_sub (x y z : A) : tri x (y - z) = tri x y - tri x z :=
  op_sub_of_biadd tri PostMalcevRing.tri_add x y z

/-- Sub-adjacent bracket `subAdj x y = tri x y - tri y x + ⁅x, y⁆` of a post-Malcev ring. -/
@[expose] def subAdj (x y : A) : A := tri x y - tri y x + ⁅x, y⁆

theorem subAdj_def (x y : A) : subAdj x y = tri x y - tri y x + ⁅x, y⁆ := rfl
@[simp, grind =] theorem subAdj_self (x : A) : subAdj x x = 0 := by simp [subAdj]
/-- Skew-symmetry of `subAdj`. -/
theorem subAdj_skew (x y : A) : subAdj x y = -subAdj y x := by
  simp only [subAdj, MalcevRing.lie_skew x y]; abel
@[simp, grind =] theorem zero_subAdj (x : A) : subAdj (0 : A) x = 0 := by simp [subAdj]
@[simp, grind =] theorem subAdj_zero (x : A) : subAdj x (0 : A) = 0 := by simp [subAdj]
@[simp] theorem add_subAdj (x y z : A) : subAdj (x + y) z = subAdj x z + subAdj y z := by
  simp only [subAdj, PostMalcevRing.add_tri, PostMalcevRing.tri_add, MalcevRing.add_lie]; abel
@[simp] theorem subAdj_add (x y z : A) : subAdj x (y + z) = subAdj x y + subAdj x z := by
  simp only [subAdj, PostMalcevRing.add_tri, PostMalcevRing.tri_add, MalcevRing.lie_add]; abel
@[simp] theorem neg_subAdj (x y : A) : subAdj (-x) y = -subAdj x y := by
  simp only [subAdj, neg_tri, tri_neg, MalcevRing.neg_lie]; abel
@[simp] theorem subAdj_neg (x y : A) : subAdj x (-y) = -subAdj x y := by
  simp only [subAdj, neg_tri, tri_neg, MalcevRing.lie_neg]; abel
@[simp] theorem sub_subAdj (x y z : A) : subAdj (x - y) z = subAdj x z - subAdj y z := by
  simp only [subAdj, sub_tri, tri_sub, MalcevRing.sub_lie]; abel
@[simp] theorem subAdj_sub (x y z : A) : subAdj x (y - z) = subAdj x y - subAdj x z := by
  simp only [subAdj, sub_tri, tri_sub, MalcevRing.lie_sub]; abel
@[simp] theorem smul_subAdj {R : Type u} [CommRing R] [PostMalcevAlgebra R A] (r : R) (x y : A) :
    subAdj (r • x) y = r • subAdj x y := by simp [subAdj, smul_add, smul_sub]
@[simp] theorem subAdj_smul {R : Type u} [CommRing R] [PostMalcevAlgebra R A] (r : R) (x y : A) :
    subAdj x (r • y) = r • subAdj x y := by simp [subAdj, smul_add, smul_sub]

/-- First post-Malcev identity expressed in terms of `subAdj`. -/
theorem postMalcev_one_eq (x y z t : A) :
    tri (subAdj x z) ⁅y, t⁆ =
      tri x ⁅tri z y, t⁆ - ⁅tri z (tri x y), t⁆ - ⁅tri x (tri z t), y⁆ + tri z ⁅tri x t, y⁆ :=
  PostMalcevRing.postMalcev_one x y z t

/-- Second post-Malcev identity expressed in terms of `subAdj`. -/
theorem postMalcev_two_eq (x y z t : A) :
    ⁅tri x z, tri y t⁆ =
      ⁅tri (subAdj x y) z, t⁆ - tri x ⁅tri y z, t⁆ + tri y (tri x ⁅z, t⁆) +
        ⁅tri y (tri x t), z⁆ :=
  PostMalcevRing.postMalcev_two x y z t

/-- Third post-Malcev identity. -/
theorem postMalcev_three_eq (x y z t : A) :
    ⁅tri x z, ⁅y, t⁆⁆ =
      ⁅⁅tri x y, z⁆, t⁆ - tri x ⁅⁅y, z⁆, t⁆ - ⁅tri x ⁅z, t⁆, y⁆ - ⁅⁅tri x t, y⁆, z⁆ :=
  PostMalcevRing.postMalcev_three x y z t

/-- Fourth post-Malcev identity expressed in terms of `subAdj`. -/
theorem postMalcev_four_eq (x y z t : A) :
    tri (subAdj y z) (tri x t) =
      -tri (subAdj (subAdj x y) z) t - tri y (tri (subAdj x z) t) +
        tri x (tri y (tri z t)) - tri z (tri x (tri y t)) :=
  PostMalcevRing.postMalcev_four x y z t

end PostMalcevRing

/-- Left `tri`-multiplication operator `leftTriRep R A : A →ₗ[R] Module.End R A` sending `x` to
`y ↦ PostMalcevRing.tri x y`. -/
@[expose] def leftTriRep (R A : Type*) [CommRing R] [PostMalcevRing A] [PostMalcevAlgebra R A] :
    A →ₗ[R] Module.End R A where
  toFun x := ⟨⟨fun y ↦ PostMalcevRing.tri x y, PostMalcevRing.tri_add x⟩,
    fun r y ↦ PostMalcevAlgebra.tri_smul r x y⟩
  map_add' x y := LinearMap.ext fun z ↦ PostMalcevRing.add_tri x y z
  map_smul' r x := LinearMap.ext fun z ↦ PostMalcevAlgebra.smul_tri r x z

theorem leftTriRep_def (R A : Type*) [CommRing R] [PostMalcevRing A] [PostMalcevAlgebra R A]
    (x : A) : ⇑(leftTriRep R A x) = fun y ↦ PostMalcevRing.tri x y := rfl
@[simp, grind =] theorem leftTriRep_apply (R A : Type*) [CommRing R] [PostMalcevRing A]
    [PostMalcevAlgebra R A] (x y : A) : leftTriRep R A x y = PostMalcevRing.tri x y := rfl

/-- Predicate recording the literal unamended fourth post-Malcev equation from the compiled source
(with `+` signs on the first two right-hand terms instead of `-` signs). -/
@[expose] def SatisfiesLiteralPostMalcevFour {A : Type*} [AddCommGroup A] [Bracket A A]
    (tri : A → A → A) : Prop :=
  ∀ x y z t : A,
    let s := fun u v ↦ tri u v - tri v u + ⁅u, v⁆
    tri (s y z) (tri x t) =
      tri (s (s x y) z) t + tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
        tri z (tri x (tri y t))

theorem satisfiesLiteralPostMalcevFour_def {A : Type*} [AddCommGroup A] [Bracket A A]
    (tri : A → A → A) :
    SatisfiesLiteralPostMalcevFour tri = ∀ x y z t : A,
      let s := fun u v ↦ tri u v - tri v u + ⁅u, v⁆
      tri (s y z) (tri x t) =
        tri (s (s x y) z) t + tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
          tri z (tri x (tri y t)) := rfl
@[simp, grind =] theorem satisfiesLiteralPostMalcevFour_iff {A : Type*} [AddCommGroup A]
    [Bracket A A] {tri : A → A → A} :
    SatisfiesLiteralPostMalcevFour tri ↔ ∀ x y z t : A,
      let s := fun u v ↦ tri u v - tri v u + ⁅u, v⁆
      tri (s y z) (tri x t) =
        tri (s (s x y) z) t + tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
          tri z (tri x (tri y t)) := Iff.rfl

/-- An `R`-linear homomorphism of post-Malcev algebras preserving both `⁅·, ·⁆` and `tri`. -/
structure PostMalcevHom (R : Type u) (A : Type v) (B : Type w) [CommRing R]
    [PostMalcevRing A] [PostMalcevAlgebra R A] [PostMalcevRing B] [PostMalcevAlgebra R B]
    extends MalcevHom R A B where
  /-- Compatibility of the underlying map with `PostMalcevRing.tri`. -/
  map_tri' : ∀ x y : A, toFun (PostMalcevRing.tri x y) = PostMalcevRing.tri (toFun x) (toFun y)

namespace PostMalcevHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [PostMalcevRing A] [PostMalcevAlgebra R A]
variable [PostMalcevRing B] [PostMalcevAlgebra R B]
variable [PostMalcevRing C] [PostMalcevAlgebra R C]

attribute [coe] PostMalcevHom.toMalcevHom

/-- Coercion from `PostMalcevHom` to `MalcevHom`. -/
instance instCoeToMalcevHom : CoeOut (PostMalcevHom R A B) (MalcevHom R A B) :=
  ⟨PostMalcevHom.toMalcevHom⟩

/-- `FunLike` instance on `PostMalcevHom`. -/
instance instFunLike : FunLike (PostMalcevHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact MalcevHom.ext (congrFun h)

/-- `LinearMapClass` instance on `PostMalcevHom`. -/
instance instLinearMapClass : LinearMapClass (PostMalcevHom R A B) R A B where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem coe_toMalcevHom (f : PostMalcevHom R A B) : ⇑f.toMalcevHom = f := rfl
@[simp] theorem coe_toLinearMap (f : PostMalcevHom R A B) : ⇑f.toLinearMap = f := rfl
@[simp, grind =] theorem map_lie (f : PostMalcevHom R A B) (x y : A) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y
@[simp, grind =] theorem map_tri (f : PostMalcevHom R A B) (x y : A) :
    f (PostMalcevRing.tri x y) = PostMalcevRing.tri (f x) (f y) := f.map_tri' x y
@[simp, grind =] theorem map_subAdj (f : PostMalcevHom R A B) (x y : A) :
    f (PostMalcevRing.subAdj x y) = PostMalcevRing.subAdj (f x) (f y) := by
  simp [PostMalcevRing.subAdj]
@[ext] theorem ext {f g : PostMalcevHom R A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity post-Malcev algebra homomorphism. -/
@[expose] def id : PostMalcevHom R A A := ⟨MalcevHom.id, fun _ _ ↦ rfl⟩
@[simp] theorem id_apply (x : A) : (id : PostMalcevHom R A A) x = x := rfl

/-- Composition of post-Malcev algebra homomorphisms. -/
@[expose] def comp (g : PostMalcevHom R B C) (f : PostMalcevHom R A B) : PostMalcevHom R A C :=
  ⟨g.toMalcevHom.comp f.toMalcevHom, fun x y ↦ by
    change g (f (PostMalcevRing.tri x y)) = PostMalcevRing.tri (g (f x)) (g (f y)); simp⟩

@[simp] theorem comp_apply (g : PostMalcevHom R B C) (f : PostMalcevHom R A B) (x : A) :
    g.comp f x = g (f x) := rfl

end PostMalcevHom

/-- An `R`-linear equivalence of post-Malcev algebras preserving both `⁅·, ·⁆` and `tri`. -/
structure PostMalcevEquiv (R : Type u) (A : Type v) (B : Type w) [CommRing R]
    [PostMalcevRing A] [PostMalcevAlgebra R A] [PostMalcevRing B] [PostMalcevAlgebra R B]
    extends MalcevEquiv R A B where
  /-- Compatibility of the underlying equivalence with `PostMalcevRing.tri`. -/
  map_tri' : ∀ x y : A, toFun (PostMalcevRing.tri x y) = PostMalcevRing.tri (toFun x) (toFun y)

namespace PostMalcevEquiv

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [PostMalcevRing A] [PostMalcevAlgebra R A]
variable [PostMalcevRing B] [PostMalcevAlgebra R B]
variable [PostMalcevRing C] [PostMalcevAlgebra R C]

/-- Reinterprets a `PostMalcevEquiv` as a `PostMalcevHom`. -/
@[expose] def toPostMalcevHom (e : PostMalcevEquiv R A B) : PostMalcevHom R A B :=
  ⟨e.toMalcevEquiv.toMalcevHom, e.map_tri'⟩

/-- `EquivLike` instance on `PostMalcevEquiv`. -/
instance instEquivLike : EquivLike (PostMalcevEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact MalcevEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `PostMalcevEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (PostMalcevEquiv R A B) R A B where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem coe_toPostMalcevHom (e : PostMalcevEquiv R A B) : ⇑e.toPostMalcevHom = e := rfl
@[simp, grind =] theorem map_lie (e : PostMalcevEquiv R A B) (x y : A) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie' x y
@[simp, grind =] theorem map_tri (e : PostMalcevEquiv R A B) (x y : A) :
    e (PostMalcevRing.tri x y) = PostMalcevRing.tri (e x) (e y) := e.map_tri' x y
@[simp, grind =] theorem map_subAdj (e : PostMalcevEquiv R A B) (x y : A) :
    e (PostMalcevRing.subAdj x y) = PostMalcevRing.subAdj (e x) (e y) :=
  e.toPostMalcevHom.map_subAdj x y
@[ext] theorem ext {e₁ e₂ : PostMalcevEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity post-Malcev algebra equivalence. -/
@[expose] def refl : PostMalcevEquiv R A A := ⟨MalcevEquiv.refl, fun _ _ ↦ rfl⟩
@[simp] theorem refl_apply (x : A) : (refl : PostMalcevEquiv R A A) x = x := rfl

/-- Inverse of a post-Malcev algebra equivalence. -/
@[expose, symm] def symm (e : PostMalcevEquiv R A B) : PostMalcevEquiv R B A where
  toMalcevEquiv := e.toMalcevEquiv.symm
  map_tri' x y := e.toMalcevEquiv.injective <| by
    have hx : e (e.toMalcevEquiv.symm x) = x := e.toMalcevEquiv.apply_symm_apply x
    have hy : e (e.toMalcevEquiv.symm y) = y := e.toMalcevEquiv.apply_symm_apply y
    have hxy : e (e.toMalcevEquiv.symm (PostMalcevRing.tri x y)) = PostMalcevRing.tri x y :=
      e.toMalcevEquiv.apply_symm_apply _
    change e (e.toMalcevEquiv.symm (PostMalcevRing.tri x y)) =
      e (PostMalcevRing.tri (e.toMalcevEquiv.symm x) (e.toMalcevEquiv.symm y))
    rw [hxy, map_tri, hx, hy]

@[simp] theorem symm_apply_apply (e : PostMalcevEquiv R A B) (x : A) : e.symm (e x) = x :=
  e.toMalcevEquiv.symm_apply_apply x
@[simp] theorem apply_symm_apply (e : PostMalcevEquiv R A B) (x : B) : e (e.symm x) = x :=
  e.toMalcevEquiv.apply_symm_apply x

/-- Composition of post-Malcev algebra equivalences. -/
@[expose, trans] def trans (e₁ : PostMalcevEquiv R A B) (e₂ : PostMalcevEquiv R B C) :
    PostMalcevEquiv R A C :=
  ⟨e₁.toMalcevEquiv.trans e₂.toMalcevEquiv, fun x y ↦ by
    change e₂ (e₁ (PostMalcevRing.tri x y)) = PostMalcevRing.tri (e₂ (e₁ x)) (e₂ (e₁ y)); simp⟩

@[simp] theorem trans_apply (e₁ : PostMalcevEquiv R A B) (e₂ : PostMalcevEquiv R B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end PostMalcevEquiv

/-- Type wrapper equipping a post-Malcev ring `A` with its sub-adjacent bracket
`⁅x, y⁆ = of (PostMalcevRing.subAdj x.toPost y.toPost)`. -/
@[expose] def SubAdjacentMalcev (A : Type v) : Type v := A

namespace SubAdjacentMalcev

/-- Wraps an element of `A` into `SubAdjacentMalcev A`. -/
@[expose] def of {A : Type v} (x : A) : SubAdjacentMalcev A := x
/-- Extracts the underlying element of `A` from `SubAdjacentMalcev A`. -/
@[expose] def toPost {A : Type v} (x : SubAdjacentMalcev A) : A := x

@[simp] theorem toPost_of {A : Type v} (x : A) : toPost (of x) = x := rfl
@[simp] theorem of_toPost {A : Type v} (x : SubAdjacentMalcev A) : of (toPost x) = x := rfl

/-- `Nonempty` instance on `SubAdjacentMalcev A`. -/
instance instNonempty {A : Type v} [Nonempty A] : Nonempty (SubAdjacentMalcev A) :=
  ‹Nonempty A›
/-- `Nontrivial` instance on `SubAdjacentMalcev A`. -/
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (SubAdjacentMalcev A) :=
  ‹Nontrivial A›
/-- `Inhabited` instance on `SubAdjacentMalcev A`. -/
instance instInhabited {A : Type v} [Inhabited A] : Inhabited (SubAdjacentMalcev A) :=
  ‹Inhabited A›
/-- Underlying `AddCommGroup` structure on `SubAdjacentMalcev A`. -/
instance instAddCommGroup {A : Type v} [AddCommGroup A] :
    AddCommGroup (SubAdjacentMalcev A) :=
  inferInstanceAs (AddCommGroup A)
/-- Underlying `Module R` structure on `SubAdjacentMalcev A`. -/
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (SubAdjacentMalcev A) := inferInstanceAs (Module R A)
/-- `IsAddTorsionFree` transfers to `SubAdjacentMalcev A`. -/
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (SubAdjacentMalcev A) := inferInstanceAs (IsAddTorsionFree A)

section GroupSimp
variable {A : Type v} [AddCommGroup A]
@[simp] theorem of_zero : of (0 : A) = 0 := rfl
@[simp] theorem toPost_zero : toPost (0 : SubAdjacentMalcev A) = 0 := rfl
@[simp] theorem of_add (x y : A) : of (x + y) = of x + of y := rfl
@[simp] theorem toPost_add (x y : SubAdjacentMalcev A) : toPost (x + y) = toPost x + toPost y := rfl
@[simp] theorem of_neg (x : A) : of (-x) = -of x := rfl
@[simp] theorem toPost_neg (x : SubAdjacentMalcev A) : toPost (-x) = -toPost x := rfl
@[simp] theorem of_sub (x y : A) : of (x - y) = of x - of y := rfl
@[simp] theorem toPost_sub (x y : SubAdjacentMalcev A) : toPost (x - y) = toPost x - toPost y := rfl
@[simp] theorem of_nsmul (n : ℕ) (x : A) : of (n • x) = n • of x := rfl
@[simp] theorem toPost_nsmul (n : ℕ) (x : SubAdjacentMalcev A) :
    toPost (n • x) = n • toPost x := rfl
end GroupSimp

@[simp] theorem of_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : A) : of (r • x) = r • of x := rfl
@[simp] theorem toPost_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : SubAdjacentMalcev A) : toPost (r • x) = r • toPost x := rfl

/-- Sub-adjacent bracket `⁅x, y⁆ = of (PostMalcevRing.subAdj x.toPost y.toPost)`. -/
instance instBracket {A : Type v} [PostMalcevRing A] :
    Bracket (SubAdjacentMalcev A) (SubAdjacentMalcev A) :=
  ⟨fun x y ↦ of (PostMalcevRing.subAdj x.toPost y.toPost)⟩

@[simp, grind =] theorem lie_def {A : Type v} [PostMalcevRing A] (x y : SubAdjacentMalcev A) :
    ⁅x, y⁆ = of (PostMalcevRing.subAdj (toPost x) (toPost y)) := rfl

end SubAdjacentMalcev

/-- A *compatible post-Malcev algebra structure* on a Malcev `R`-algebra `(A, ⁅·, ·⁆)` consists of
an `R`-bilinear bracket `br` and an `R`-bilinear product `tri` on `A` forming a post-Malcev
`R`-algebra whose sub-adjacent bracket recovers `⁅x, y⁆`:
`∀ x y : A, tri x y - tri y x + br x y = ⁅x, y⁆`. -/
structure CompatiblePostMalcev (R : Type u) (A : Type v) [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] where
  /-- Underlying `R`-bilinear post-Malcev bracket `{·, ·}` on `A`. -/
  br : A →ₗ[R] A →ₗ[R] A
  /-- Underlying `R`-bilinear post-Malcev product `▷` on `A`. -/
  tri : A →ₗ[R] A →ₗ[R] A
  /-- Diagonal vanishing of `br`. -/
  br_self : ∀ x : A, br x x = 0
  /-- Malcev identity for `br`. -/
  br_malcev_jacobi : ∀ x y z : A,
    let J := fun u v w ↦ br (br u v) w + br (br v w) u + br (br w u) v
    J x y (br x z) = br (J x y z) x
  /-- First post-Malcev identity for `(br, tri)` with sub-adjacent bracket `⁅·, ·⁆`. -/
  postMalcev_one : ∀ x y z t : A,
    tri ⁅x, z⁆ (br y t) =
      tri x (br (tri z y) t) - br (tri z (tri x y)) t - br (tri x (tri z t)) y +
        tri z (br (tri x t) y)
  /-- Second post-Malcev identity for `(br, tri)` with sub-adjacent bracket `⁅·, ·⁆`. -/
  postMalcev_two : ∀ x y z t : A,
    br (tri x z) (tri y t) =
      br (tri ⁅x, y⁆ z) t - tri x (br (tri y z) t) + tri y (tri x (br z t)) +
        br (tri y (tri x t)) z
  /-- Third post-Malcev identity for `(br, tri)`. -/
  postMalcev_three : ∀ x y z t : A,
    br (tri x z) (br y t) =
      br (br (tri x y) z) t - tri x (br (br y z) t) - br (tri x (br z t)) y -
        br (br (tri x t) y) z
  /-- Fourth post-Malcev identity for `(br, tri)` with sub-adjacent bracket `⁅·, ·⁆`. -/
  postMalcev_four : ∀ x y z t : A,
    tri ⁅y, z⁆ (tri x t) =
      -tri ⁅⁅x, y⁆, z⁆ t - tri y (tri ⁅x, z⁆ t) + tri x (tri y (tri z t)) -
        tri z (tri x (tri y t))
  /-- Compatibility equation `tri x y - tri y x + br x y = ⁅x, y⁆`. -/
  subAdj_eq_lie : ∀ x y : A, tri x y - tri y x + br x y = ⁅x, y⁆

namespace CompatiblePostMalcev

section Carrier
variable {R : Type u} {A : Type v} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]

/-- Carrier wrapper equipping `A` with the `PostMalcevAlgebra R` structure of `C`. -/
@[expose] def Carrier (_C : CompatiblePostMalcev R A) : Type v := A
/-- Wraps an element of `A` into `C.Carrier`. -/
@[expose] def toCarrier (C : CompatiblePostMalcev R A) (x : A) : C.Carrier := x
/-- Extracts the underlying element of `A` from `C.Carrier`. -/
@[expose] def ofCarrier {C : CompatiblePostMalcev R A} (x : C.Carrier) : A := x

@[simp] theorem ofCarrier_toCarrier (C : CompatiblePostMalcev R A) (x : A) :
    ofCarrier (C.toCarrier x) = x := rfl
@[simp] theorem toCarrier_ofCarrier {C : CompatiblePostMalcev R A} (x : C.Carrier) :
    C.toCarrier (ofCarrier x) = x := rfl

/-- Underlying `AddCommGroup` structure on `C.Carrier`. -/
instance instAddCommGroupCarrier (C : CompatiblePostMalcev R A) :
    AddCommGroup C.Carrier :=
  inferInstanceAs (AddCommGroup A)
/-- Underlying `Module R` structure on `C.Carrier`. -/
instance instModuleCarrier (C : CompatiblePostMalcev R A) : Module R C.Carrier :=
  inferInstanceAs (Module R A)
/-- Bracket `{x, y} = C.br x y` on `C.Carrier`. -/
instance instBracketCarrier (C : CompatiblePostMalcev R A) :
    Bracket C.Carrier C.Carrier :=
  ⟨fun x y ↦ C.toCarrier (C.br (ofCarrier x) (ofCarrier y))⟩

@[simp] theorem carrier_lie_def (C : CompatiblePostMalcev R A) (x y : C.Carrier) :
    ⁅x, y⁆ = C.toCarrier (C.br (ofCarrier x) (ofCarrier y)) := rfl

/-- `PostMalcevRing` instance on `C.Carrier`. -/
instance instPostMalcevRingCarrier (C : CompatiblePostMalcev R A) :
    PostMalcevRing C.Carrier where
  add_lie x y z :=
    congrArg C.toCarrier (by simp only [ofCarrier]; exact congrArg (· z) (C.br.map_add x y))
  lie_add x y z := congrArg C.toCarrier (by simp only [ofCarrier]; exact (C.br x).map_add y z)
  lie_self x := C.br_self (ofCarrier x)
  malcev_jacobi x y z := C.br_malcev_jacobi (ofCarrier x) (ofCarrier y) (ofCarrier z)
  tri x y := C.toCarrier (C.tri (ofCarrier x) (ofCarrier y))
  add_tri x y z :=
    congrArg C.toCarrier (by simp only [ofCarrier]; exact congrArg (· z) (C.tri.map_add x y))
  tri_add x y z := congrArg C.toCarrier (by simp only [ofCarrier]; exact (C.tri x).map_add y z)
  postMalcev_one x y z t := by
    let x' := ofCarrier x; let y' := ofCarrier y; let z' := ofCarrier z; let t' := ofCarrier t
    change C.toCarrier (C.tri (C.tri x' z' - C.tri z' x' + C.br x' z') (C.br y' t')) =
      C.toCarrier (C.tri x' (C.br (C.tri z' y') t') - C.br (C.tri z' (C.tri x' y')) t' -
        C.br (C.tri x' (C.tri z' t')) y' + C.tri z' (C.br (C.tri x' t') y'))
    rw [C.subAdj_eq_lie]; exact congrArg C.toCarrier (C.postMalcev_one x' y' z' t')
  postMalcev_two x y z t := by
    let x' := ofCarrier x; let y' := ofCarrier y; let z' := ofCarrier z; let t' := ofCarrier t
    change C.toCarrier (C.br (C.tri x' z') (C.tri y' t')) =
      C.toCarrier (C.br (C.tri (C.tri x' y' - C.tri y' x' + C.br x' y') z') t' -
        C.tri x' (C.br (C.tri y' z') t') + C.tri y' (C.tri x' (C.br z' t')) +
        C.br (C.tri y' (C.tri x' t')) z')
    rw [C.subAdj_eq_lie]; exact congrArg C.toCarrier (C.postMalcev_two x' y' z' t')
  postMalcev_three x y z t := congrArg C.toCarrier
    (C.postMalcev_three (ofCarrier x) (ofCarrier y) (ofCarrier z) (ofCarrier t))
  postMalcev_four x y z t := by
    let x' := ofCarrier x; let y' := ofCarrier y; let z' := ofCarrier z; let t' := ofCarrier t
    change C.toCarrier (C.tri (C.tri y' z' - C.tri z' y' + C.br y' z') (C.tri x' t')) =
      C.toCarrier (-C.tri (C.tri (C.tri x' y' - C.tri y' x' + C.br x' y') z' -
          C.tri z' (C.tri x' y' - C.tri y' x' + C.br x' y') +
          C.br (C.tri x' y' - C.tri y' x' + C.br x' y') z') t' -
        C.tri y' (C.tri (C.tri x' z' - C.tri z' x' + C.br x' z') t') +
        C.tri x' (C.tri y' (C.tri z' t')) - C.tri z' (C.tri x' (C.tri y' t')))
    simp only [C.subAdj_eq_lie]; exact congrArg C.toCarrier (C.postMalcev_four x' y' z' t')
@[simp, grind =] theorem carrier_tri_def (C : CompatiblePostMalcev R A) (x y : C.Carrier) :
    PostMalcevRing.tri x y = C.toCarrier (C.tri (ofCarrier x) (ofCarrier y)) := rfl
/-- `PostMalcevAlgebra R` instance on `C.Carrier`. -/
instance instPostMalcevAlgebraCarrier (C : CompatiblePostMalcev R A) :
    PostMalcevAlgebra R C.Carrier where
  smul_lie r x y :=
    congrArg C.toCarrier (by simp only [ofCarrier]; exact congrArg (· y) (C.br.map_smul r x))
  lie_smul r x y := congrArg C.toCarrier (by simp only [ofCarrier]; exact (C.br x).map_smul r y)
  smul_tri r x y :=
    congrArg C.toCarrier (by simp only [ofCarrier]; exact congrArg (· y) (C.tri.map_smul r x))
  tri_smul r x y := congrArg C.toCarrier (by simp only [ofCarrier]; exact (C.tri x).map_smul r y)
@[simp] theorem carrier_subAdj_eq (C : CompatiblePostMalcev R A) (x y : C.Carrier) :
    PostMalcevRing.subAdj x y = C.toCarrier ⁅ofCarrier x, ofCarrier y⁆ :=
  congrArg C.toCarrier (C.subAdj_eq_lie (ofCarrier x) (ofCarrier y))

/-- Constructs a `CompatiblePostMalcev R A` from any post-Malcev `R`-algebra `P` and an `R`-linear
equivalence `e : P ≃ₗ[R] A` transporting `PostMalcevRing.subAdj` to `⁅·, ·⁆` on `A`. -/
@[expose] def ofPostMalcevEquiv {P : Type w} [PostMalcevRing P] [PostMalcevAlgebra R P]
    (e : P ≃ₗ[R] A) (hsub : ∀ p q : P, e (PostMalcevRing.subAdj p q) = ⁅e p, e q⁆) :
    CompatiblePostMalcev R A where
  br :=
    { toFun := fun x ↦ ⟨⟨fun y ↦ e ⁅e.symm x, e.symm y⁆, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  tri :=
    { toFun := fun x ↦
        ⟨⟨fun y ↦ e (PostMalcevRing.tri (e.symm x) (e.symm y)), fun _ _ ↦ by simp⟩,
          fun _ _ ↦ by simp⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  br_self _ := by simp
  br_malcev_jacobi x y z := by
    simpa [malcevJacobian_apply] using
      congrArg e (MalcevRing.malcev_jacobi_eq (e.symm x) (e.symm y) (e.symm z))
  postMalcev_one x y z t := by
    have hs (u v : A) : e.symm ⁅u, v⁆ = PostMalcevRing.subAdj (e.symm u) (e.symm v) :=
      e.injective (by rw [e.apply_symm_apply, hsub, e.apply_symm_apply, e.apply_symm_apply])
    simpa [hs] using
      congrArg e (PostMalcevRing.postMalcev_one_eq (e.symm x) (e.symm y) (e.symm z) (e.symm t))
  postMalcev_two x y z t := by
    have hs (u v : A) : e.symm ⁅u, v⁆ = PostMalcevRing.subAdj (e.symm u) (e.symm v) :=
      e.injective (by rw [e.apply_symm_apply, hsub, e.apply_symm_apply, e.apply_symm_apply])
    simpa [hs] using
      congrArg e (PostMalcevRing.postMalcev_two_eq (e.symm x) (e.symm y) (e.symm z) (e.symm t))
  postMalcev_three x y z t := by
    simpa using
      congrArg e (PostMalcevRing.postMalcev_three_eq (e.symm x) (e.symm y) (e.symm z) (e.symm t))
  postMalcev_four x y z t := by
    have hs (u v : A) : e.symm ⁅u, v⁆ = PostMalcevRing.subAdj (e.symm u) (e.symm v) :=
      e.injective (by rw [e.apply_symm_apply, hsub, e.apply_symm_apply, e.apply_symm_apply])
    simpa [hs] using
      congrArg e (PostMalcevRing.postMalcev_four_eq (e.symm x) (e.symm y) (e.symm z) (e.symm t))
  subAdj_eq_lie x y := by simpa [PostMalcevRing.subAdj] using hsub (e.symm x) (e.symm y)

end Carrier

end CompatiblePostMalcev

end Papers.arxiv_2206_03629
