module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Primitive ideals and
   Jacobson's structure spaces of noncommutative semigroups", arXiv:2209.12507,
   https://arxiv.org/abs/2209.12507. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Definitions for Semigroup Modules, Prime Ideals, and Primitive Ideals

This module defines the foundational algebraic structures of Amartya Goswami's
*Primitive ideals and Jacobson's structure spaces of noncommutative semigroups*
(`arXiv:2209.12507`): left actions of a semigroup on an abelian group (`DistribSemigroupAction`),
semigroup submodules (`SemigroupSubmodule`), simple semigroup modules (`IsSimpleSemigroupModule`),
annihilators (`annihilator`, `elemAnnihilator`), generated two-sided ideals (`idealGenerated`),
prime and primitive two-sided ideals (`IsPrimeIdeal`, `IsPrimitiveIdeal`), the type `Prim S` of
primitive ideals, minimal primitive ideals (`IsMinimalPrimitive`), and Noetherian semigroups
(`IsNoetherianSemigroup`).

All two-sided ideals are represented by the canonical carrier `Semigroup.TwoSidedIdeal S` from
`PaperLib.GroupTheory.Semigroup.ReesMatrix`.

## Main declarations

- `Papers.arxiv_2209_12507.DistribSemigroupAction`
- `Papers.arxiv_2209_12507.SemigroupSubmodule`
- `Papers.arxiv_2209_12507.IsSimpleSemigroupModule`
- `Papers.arxiv_2209_12507.annihilator`, `Papers.arxiv_2209_12507.elemAnnihilator`
- `Papers.arxiv_2209_12507.idealGenerated`, `Papers.arxiv_2209_12507.coe_idealGenerated`
- `Papers.arxiv_2209_12507.IsPrimeIdeal`, `Papers.arxiv_2209_12507.IsPrimitiveIdeal`
- `Papers.arxiv_2209_12507.isPrimitiveIdeal_of_simple`
- `Papers.arxiv_2209_12507.Prim`, `Papers.arxiv_2209_12507.IsMinimalPrimitive`
- `Papers.arxiv_2209_12507.IsNoetherianSemigroup`

## Source correspondence

- `main.tex` (`arXiv:2209.12507`), Section 1 (lines 76–118) and
  Section 2 (lines 222–234): definitions of two-sided ideal, generated ideal $\langle X \rangle$,
  finite character, left $S$-module, $S$-submodule, $\mathfrak{a}M$, simple $S$-module, annihilator
  $\mathrm{Ann}_S(M)$, primitive ideal, $\mathrm{Prim}(S)$, prime ideal, minimal primitive ideal,
  and Noetherian semigroup. See `README.md#formalization-notes` for notes on generated ideals and
  possibly empty annihilators.
-/

public section

universe u v

namespace Papers.arxiv_2209_12507

open Set
open scoped Pointwise

/-! ### 1. Distributive Semigroup Actions (Left $S$-Modules) -/

/-- A left $S$-module structure on an additive monoid $M$: a semigroup action of $S$ on $M$ by
additive endomorphisms ($s \cdot (m + m') = s \cdot m + s \cdot m'$, $(s s') \cdot m =
s \cdot (s' \cdot m)$, and $s \cdot 0 = 0$). -/
class DistribSemigroupAction (S M : Type*) [Semigroup S] [AddMonoid M]
    extends SemigroupAction S M where
  /-- Scalar multiplication preserves $0$. -/
  smul_zero : ∀ s : S, s • (0 : M) = 0
  /-- Scalar multiplication distributes over addition. -/
  smul_add : ∀ (s : S) (m m' : M), s • (m + m') = s • m + s • m'

section DistribSemigroupAction

variable {S M : Type*} [Semigroup S]

/-- Scalar multiplication by a semigroup element sends $0$ to $0$. -/
@[simp]
theorem dsa_smul_zero [AddMonoid M] [DistribSemigroupAction S M] (s : S) : s • (0 : M) = 0 :=
  DistribSemigroupAction.smul_zero s

/-- Scalar multiplication by a semigroup element distributes over addition. -/
theorem dsa_smul_add [AddMonoid M] [DistribSemigroupAction S M] (s : S) (m m' : M) :
    s • (m + m') = s • m + s • m' :=
  DistribSemigroupAction.smul_add s m m'

/-- Scalar multiplication by a semigroup element is associative. -/
theorem dsa_mul_smul [AddMonoid M] [DistribSemigroupAction S M] (s t : S) (m : M) :
    (s * t) • m = s • (t • m) :=
  SemigroupAction.mul_smul s t m

/-- The additive monoid endomorphism of $M$ induced by left multiplication by $s \in S$. -/
def DistribSemigroupAction.toAddMonoidHom [AddMonoid M] [DistribSemigroupAction S M] (s : S) :
    M →+ M where
  toFun m := s • m
  map_zero' := dsa_smul_zero s
  map_add' := dsa_smul_add s

@[simp]
theorem DistribSemigroupAction.toAddMonoidHom_apply [AddMonoid M] [DistribSemigroupAction S M]
    (s : S) (m : M) :
    DistribSemigroupAction.toAddMonoidHom s m = s • m := by rfl

/-- Scalar multiplication commutes with negation on an additive commutative group. -/
@[simp]
theorem dsa_smul_neg [AddCommGroup M] [DistribSemigroupAction S M] (s : S) (m : M) :
    s • (-m) = -(s • m) :=
  (DistribSemigroupAction.toAddMonoidHom s).map_neg m

/-- Scalar multiplication distributes over subtraction on an additive commutative group. -/
theorem dsa_smul_sub [AddCommGroup M] [DistribSemigroupAction S M] (s : S) (m m' : M) :
    s • (m - m') = s • m - s • m' :=
  (DistribSemigroupAction.toAddMonoidHom s).map_sub m m'

/-- Scalar multiplication commutes with $\mathbb{Z}$-scalar multiplication. -/
theorem dsa_smul_zsmul [AddCommGroup M] [DistribSemigroupAction S M] (s : S) (k : ℤ) (m : M) :
    s • (k • m) = k • (s • m) :=
  map_zsmul (DistribSemigroupAction.toAddMonoidHom s) k m

/-- Pull back a `DistribSemigroupAction` along a semigroup homomorphism $\varphi : S \to T$. -/
@[expose, instance_reducible]
def DistribSemigroupAction.compMulHom {T : Type*} [Semigroup T] [AddMonoid M]
    [DistribSemigroupAction T M] (φ : S →ₙ* T) : DistribSemigroupAction S M where
  smul s m := φ s • m
  mul_smul s t m := by
    change φ (s * t) • m = φ s • (φ t • m)
    rw [map_mul, dsa_mul_smul]
  smul_zero s := dsa_smul_zero (φ s)
  smul_add s m m' := dsa_smul_add (φ s) m m'

end DistribSemigroupAction

/-- A homomorphism of left $S$-modules: an additive group homomorphism commuting with the
$S$-action. -/
structure SemigroupModuleHom (S M N : Type*) [Semigroup S] [AddCommGroup M] [AddCommGroup N]
    [DistribSemigroupAction S M] [DistribSemigroupAction S N] extends M →+ N where
  /-- Compatibility with left $S$-scalar multiplication. -/
  map_smul' : ∀ (s : S) (m : M), toFun (s • m) = s • toFun m

/-! ### 2. Semigroup Submodules and Simple $S$-Modules -/

/-- An $S$-submodule of a left $S$-module $M$: an additive subgroup of $M$ closed under the left
action of $S$. -/
structure SemigroupSubmodule (S M : Type*) [Semigroup S] [AddCommGroup M]
    [DistribSemigroupAction S M] extends AddSubgroup M where
  /-- Closure under left scalar multiplication by elements of $S$. -/
  smul_mem' : ∀ (s : S) ⦃m : M⦄, m ∈ carrier → s • m ∈ carrier

namespace SemigroupSubmodule

variable {S M : Type*} [Semigroup S] [AddCommGroup M] [DistribSemigroupAction S M]

/-- `SetLike` instance on `SemigroupSubmodule S M`. -/
instance instSetLike : SetLike (SemigroupSubmodule S M) M where
  coe N := N.carrier
  coe_injective N₁ N₂ h := by
    cases N₁
    cases N₂
    congr
    exact SetLike.coe_injective h

/-- Partial order on `SemigroupSubmodule S M` by inclusion. -/
instance instPartialOrder : PartialOrder (SemigroupSubmodule S M) :=
  .ofSetLike (SemigroupSubmodule S M)

/-- Extensionality for `SemigroupSubmodule`. -/
@[ext]
theorem ext {N₁ N₂ : SemigroupSubmodule S M} (h : ∀ m : M, m ∈ N₁ ↔ m ∈ N₂) : N₁ = N₂ :=
  SetLike.ext h

@[simp]
theorem mem_toAddSubgroup {N : SemigroupSubmodule S M} {m : M} :
    m ∈ N.toAddSubgroup ↔ m ∈ N := Iff.rfl

/-- An $S$-submodule contains $0$. -/
theorem zero_mem (N : SemigroupSubmodule S M) : (0 : M) ∈ N :=
  N.toAddSubgroup.zero_mem

/-- An $S$-submodule is closed under addition. -/
theorem add_mem (N : SemigroupSubmodule S M) {x y : M} (hx : x ∈ N) (hy : y ∈ N) : x + y ∈ N :=
  N.toAddSubgroup.add_mem hx hy

/-- An $S$-submodule is closed under negation. -/
theorem neg_mem (N : SemigroupSubmodule S M) {x : M} (hx : x ∈ N) : -x ∈ N :=
  N.toAddSubgroup.neg_mem hx

/-- An $S$-submodule is closed under left multiplication by $S$. -/
theorem smul_mem (N : SemigroupSubmodule S M) (s : S) {m : M} (hm : m ∈ N) : s • m ∈ N :=
  N.smul_mem' s hm

/-- The zero $S$-submodule $\{0\}$. -/
instance instBot : Bot (SemigroupSubmodule S M) where
  bot :=
    { toAddSubgroup := ⊥
      smul_mem' := fun s m hm ↦ by
        rw [AddSubgroup.mem_carrier, AddSubgroup.mem_bot] at hm ⊢
        rw [hm, dsa_smul_zero] }

/-- The whole $S$-module $M$ as an $S$-submodule. -/
instance instTop : Top (SemigroupSubmodule S M) where
  top :=
    { toAddSubgroup := ⊤
      smul_mem' := fun _ _ _ ↦ trivial }

@[simp]
theorem mem_bot {m : M} : m ∈ (⊥ : SemigroupSubmodule S M) ↔ m = 0 :=
  AddSubgroup.mem_bot

@[simp]
theorem mem_top (m : M) : m ∈ (⊤ : SemigroupSubmodule S M) :=
  trivial

/-- Given a left ideal (in particular a two-sided ideal) $\mathfrak{a}$ of $S$, the additive
subgroup $\mathfrak{a}M$ generated by $\{a \cdot m \mid a \in \mathfrak{a}, m \in M\}$ is an
$S$-submodule of $M$. -/
def idealSMul (a : Semigroup.TwoSidedIdeal S) : SemigroupSubmodule S M where
  toAddSubgroup := AddSubgroup.closure {x : M | ∃ s ∈ a, ∃ m : M, s • m = x}
  smul_mem' s x hx := by
    change x ∈ AddSubgroup.closure {y : M | ∃ t ∈ a, ∃ m : M, t • m = y} at hx
    change s • x ∈ AddSubgroup.closure {y : M | ∃ t ∈ a, ∃ m : M, t • m = y}
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨t, ht, m, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨s * t, a.mul_left_mem s ht, m, dsa_mul_smul s t m⟩
    | zero =>
      rw [dsa_smul_zero]
      exact AddSubgroup.zero_mem _
    | add y z _ _ ihy ihz =>
      rw [dsa_smul_add]
      exact AddSubgroup.add_mem _ ihy ihz
    | neg y _ ihy =>
      rw [dsa_smul_neg]
      exact AddSubgroup.neg_mem _ ihy

@[simp]
theorem mem_idealSMul_iff {a : Semigroup.TwoSidedIdeal S} {x : M} :
    x ∈ idealSMul (M := M) a ↔
      x ∈ AddSubgroup.closure {y : M | ∃ s ∈ a, ∃ m : M, s • m = y} := by
  rfl

variable (S M) in
/-- The $S$-submodule $SM$ generated by $\{s \cdot m \mid s \in S, m \in M\}$. -/
def smulTop : SemigroupSubmodule S M :=
  idealSMul (Semigroup.TwoSidedIdeal.ofSet Set.univ Semigroup.isTwoSidedIdeal_univ)

theorem smulTop_ne_bot_iff :
    smulTop S M ≠ ⊥ ↔ ∃ (s : S) (m : M), s • m ≠ 0 := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext x
    simp only [mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (smulTop S M).zero_mem⟩
    change x ∈ AddSubgroup.closure {y : M | ∃ s ∈ (Set.univ : Set S), ∃ m : M, s • m = y} at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨s, -, m, rfl⟩ := hy
      exact h s m
    | zero => rfl
    | add _ _ _ _ ihy ihz => simp [ihy, ihz]
    | neg _ _ ihy => simp [ihy]
  · rintro ⟨s, m, hsm⟩ hbot
    have hmem : s • m ∈ smulTop S M :=
      AddSubgroup.subset_closure ⟨s, trivial, m, rfl⟩
    rw [hbot, mem_bot] at hmem
    exact hsm hmem

end SemigroupSubmodule

/-- A left $S$-module $M$ is *simple* (or *irreducible*) if $SM \neq 0$ and the only
$S$-submodules of $M$ are $0$ and $M$. -/
def IsSimpleSemigroupModule (S M : Type*) [Semigroup S] [AddCommGroup M]
    [DistribSemigroupAction S M] : Prop :=
  SemigroupSubmodule.smulTop S M ≠ ⊥ ∧
    ∀ N : SemigroupSubmodule S M, N = ⊥ ∨ N = ⊤

lemma isSimpleSemigroupModule_def (S M : Type*) [Semigroup S] [AddCommGroup M]
    [DistribSemigroupAction S M] :
    IsSimpleSemigroupModule S M =
      (SemigroupSubmodule.smulTop S M ≠ ⊥ ∧ ∀ N : SemigroupSubmodule S M, N = ⊥ ∨ N = ⊤) := by
  rfl

@[simp]
theorem isSimpleSemigroupModule_iff {S M : Type*} [Semigroup S] [AddCommGroup M]
    [DistribSemigroupAction S M] :
    IsSimpleSemigroupModule S M ↔
      (∃ (s : S) (m : M), s • m ≠ 0) ∧ ∀ N : SemigroupSubmodule S M, N = ⊥ ∨ N = ⊤ := by
  rw [isSimpleSemigroupModule_def, SemigroupSubmodule.smulTop_ne_bot_iff]

/-! ### 3. Annihilators and Generated Two-Sided Ideals -/

section IdealsAndAnnihilators

/-- The (left) annihilator $\mathrm{Ann}_S(M) = \{s \in S \mid \forall m \in M,\, s \cdot m = 0\}$
of a left $S$-module $M$, bundled as a (possibly empty) two-sided ideal of $S$. -/
def annihilator (S : Type*) (M : Type*) [Semigroup S] [AddCommGroup M]
    [DistribSemigroupAction S M] : Semigroup.TwoSidedIdeal S where
  carrier := {s : S | ∀ m : M, s • m = 0}
  mul_mem' {a b} _ hb m := by
    rw [dsa_mul_smul, hb m, dsa_smul_zero]
  mul_left_mem' s {x} hx m := by
    rw [dsa_mul_smul, hx m, dsa_smul_zero]
  mul_right_mem' {x} s hx m := by
    rw [dsa_mul_smul]
    exact hx (s • m)

/-- The element annihilator $\mathrm{Ann}_S(m) = \{s \in S \mid s \cdot m = 0\}$. -/
def elemAnnihilator (S : Type*) {M : Type*} [Semigroup S] [AddCommGroup M]
    [DistribSemigroupAction S M] (m : M) : Set S :=
  {s : S | s • m = 0}

/-- The universal two-sided ideal $S$ of a semigroup $S$. -/
def topIdeal (S : Type*) [Semigroup S] : Semigroup.TwoSidedIdeal S :=
  Semigroup.TwoSidedIdeal.ofSet Set.univ Semigroup.isTwoSidedIdeal_univ

/-- The empty two-sided ideal of a semigroup $S$. -/
def botIdeal (S : Type*) [Semigroup S] : Semigroup.TwoSidedIdeal S :=
  Semigroup.TwoSidedIdeal.ofSet ∅ Semigroup.isTwoSidedIdeal_empty

variable {S : Type*} [Semigroup S]

@[simp]
theorem mem_annihilator_iff {M : Type*} [AddCommGroup M] [DistribSemigroupAction S M] {s : S} :
    s ∈ annihilator S M ↔ ∀ m : M, s • m = 0 := by rfl

lemma elemAnnihilator_def {M : Type*} [AddCommGroup M] [DistribSemigroupAction S M] (m : M) :
    elemAnnihilator S m = {s : S | s • m = 0} := by rfl

@[simp]
theorem mem_elemAnnihilator_iff {M : Type*} [AddCommGroup M] [DistribSemigroupAction S M]
    {m : M} {s : S} :
    s ∈ elemAnnihilator S m ↔ s • m = 0 := by rfl

@[simp]
theorem coe_topIdeal : (topIdeal S : Set S) = Set.univ := by rfl

@[simp]
theorem mem_topIdeal (s : S) : s ∈ topIdeal S := by
  change s ∈ (Set.univ : Set S)
  trivial

@[simp]
theorem coe_botIdeal : (botIdeal S : Set S) = ∅ := by rfl

/-- The two-sided ideal $\langle X \rangle$ generated by a subset $X \subseteq S$, defined as the
intersection of all two-sided ideals containing $X$. -/
def idealGenerated (X : Set S) : Semigroup.TwoSidedIdeal S :=
  Semigroup.TwoSidedIdeal.ofSet
    (⋂ (I : Semigroup.TwoSidedIdeal S) (_ : X ⊆ (I : Set S)), (I : Set S))
    (Semigroup.isTwoSidedIdeal_sInter fun _ h ↦ by
      rcases h with ⟨I, rfl⟩
      exact Semigroup.isTwoSidedIdeal_sInter fun _ h' ↦ by
        rcases h' with ⟨_, rfl⟩
        exact I.isTwoSidedIdeal)

theorem mem_idealGenerated_iff_forall {X : Set S} {x : S} :
    x ∈ idealGenerated X ↔ ∀ I : Semigroup.TwoSidedIdeal S, X ⊆ (I : Set S) → x ∈ I := by
  change x ∈ ⋂ (I : Semigroup.TwoSidedIdeal S) (_ : X ⊆ (I : Set S)), (I : Set S) ↔ _
  simp

theorem subset_idealGenerated (X : Set S) : X ⊆ (idealGenerated X : Set S) := fun _ hx ↦
  mem_idealGenerated_iff_forall.mpr fun _ hI ↦ hI hx

theorem idealGenerated_le_iff {X : Set S} {I : Semigroup.TwoSidedIdeal S} :
    idealGenerated X ≤ I ↔ X ⊆ (I : Set S) :=
  ⟨fun h ↦ (subset_idealGenerated X).trans h,
   fun h _ hx ↦ mem_idealGenerated_iff_forall.mp hx I h⟩

/-- Explicit description of the two-sided ideal generated by $X \subseteq S$:
$\langle X \rangle = X \cup XS \cup SX \cup SXS$ (correcting the typo $XSX$ in the source). -/
theorem coe_idealGenerated (X : Set S) :
    (idealGenerated X : Set S) =
      X ∪ X * Set.univ ∪ Set.univ * X ∪ Set.univ * X * Set.univ := by
  let Jset : Set S := X ∪ X * Set.univ ∪ Set.univ * X ∪ Set.univ * X * Set.univ
  have hJ : Semigroup.IsTwoSidedIdeal Jset := by
    rw [Semigroup.isTwoSidedIdeal_iff]
    constructor
    · intro s y hy
      rcases hy with (((hy | ⟨x, hx, t, -, rfl⟩) | ⟨t, -, x, hx, rfl⟩) |
          ⟨_, ⟨t, -, x, hx, rfl⟩, u, -, rfl⟩)
      · exact Or.inl (Or.inr ⟨s, trivial, y, hy, rfl⟩)
      · exact Or.inr ⟨s * x, ⟨s, trivial, x, hx, rfl⟩, t, trivial, mul_assoc s x t⟩
      · exact Or.inl (Or.inr ⟨s * t, trivial, x, hx, mul_assoc s t x⟩)
      · exact Or.inr ⟨(s * t) * x, ⟨s * t, trivial, x, hx, rfl⟩, u, trivial,
          by simp only [mul_assoc]⟩
    · intro y s hy
      rcases hy with (((hy | ⟨x, hx, t, -, rfl⟩) | ⟨t, -, x, hx, rfl⟩) |
          ⟨_, ⟨t, -, x, hx, rfl⟩, u, -, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨y, hy, s, trivial, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨x, hx, t * s, trivial, (mul_assoc x t s).symm⟩))
      · exact Or.inr ⟨t * x, ⟨t, trivial, x, hx, rfl⟩, s, trivial, rfl⟩
      · exact Or.inr ⟨t * x, ⟨t, trivial, x, hx, rfl⟩, u * s, trivial,
          (mul_assoc (t * x) u s).symm⟩
  have hsub : X ⊆ Jset := fun x hx ↦ Or.inl (Or.inl (Or.inl hx))
  refine Set.Subset.antisymm ?_ ?_
  · exact (idealGenerated_le_iff (I := Semigroup.TwoSidedIdeal.ofSet Jset hJ)).mpr hsub
  · rintro y (((hy | ⟨x, hx, t, -, rfl⟩) | ⟨t, -, x, hx, rfl⟩) |
        ⟨_, ⟨t, -, x, hx, rfl⟩, u, -, rfl⟩)
    · exact subset_idealGenerated X hy
    · exact (idealGenerated X).mul_right_mem (subset_idealGenerated X hx) t
    · exact (idealGenerated X).mul_left_mem t (subset_idealGenerated X hx)
    · exact (idealGenerated X).mul_right_mem
        ((idealGenerated X).mul_left_mem t (subset_idealGenerated X hx)) u

/-- Every two-sided ideal of a semigroup automatically has finite character:
$\langle X \rangle = \bigcup_{F \subseteq X\text{ finite}} \langle F \rangle$. -/
theorem coe_idealGenerated_eq_biUnion_finite (X : Set S) :
    (idealGenerated X : Set S) =
      ⋃ (F : Set S) (_ : F ⊆ X) (_ : F.Finite), (idealGenerated F : Set S) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    rw [coe_idealGenerated] at hy
    simp only [Set.mem_iUnion]
    rcases hy with (((hy | ⟨x, hx, t, -, rfl⟩) | ⟨t, -, x, hx, rfl⟩) |
        ⟨_, ⟨t, -, x, hx, rfl⟩, u, -, rfl⟩)
    · exact ⟨{y}, Set.singleton_subset_iff.mpr hy, Set.finite_singleton y,
        subset_idealGenerated {y} rfl⟩
    · exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
        (idealGenerated {x}).mul_right_mem (subset_idealGenerated {x} rfl) t⟩
    · exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
        (idealGenerated {x}).mul_left_mem t (subset_idealGenerated {x} rfl)⟩
    · exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
        (idealGenerated {x}).mul_right_mem
          ((idealGenerated {x}).mul_left_mem t (subset_idealGenerated {x} rfl)) u⟩
  · refine Set.iUnion₂_subset fun F hFX ↦ Set.iUnion_subset fun _ ↦ ?_
    exact idealGenerated_le_iff.mpr (hFX.trans (subset_idealGenerated X))

/-- The two-sided ideal generated by an existing two-sided ideal is itself. -/
@[simp]
theorem idealGenerated_coe (I : Semigroup.TwoSidedIdeal S) : idealGenerated (I : Set S) = I :=
  le_antisymm (idealGenerated_le_iff.mpr Set.Subset.rfl) (subset_idealGenerated (I : Set S))

/-- `idealGenerated` is monotone. -/
theorem idealGenerated_mono {X Y : Set S} (h : X ⊆ Y) : idealGenerated X ≤ idealGenerated Y :=
  idealGenerated_le_iff.mpr (h.trans (subset_idealGenerated Y))

end IdealsAndAnnihilators

/-! ### 4. Prime Ideals, Primitive Ideals, and Universe Polymorphism -/

section PrimeAndPrimitive

variable {S : Type u} [Semigroup S]

/-- A two-sided ideal $\mathfrak{q}$ of a semigroup $S$ is *prime* if it is nonempty and proper,
and whenever $\mathfrak{a}\mathfrak{b} \subseteq \mathfrak{q}$ for nonempty two-sided ideals
$\mathfrak{a}, \mathfrak{b}$ of $S$, either $\mathfrak{a} \subseteq \mathfrak{q}$ or
$\mathfrak{b} \subseteq \mathfrak{q}$. -/
def IsPrimeIdeal (q : Semigroup.TwoSidedIdeal S) : Prop :=
  (q : Set S).Nonempty ∧ (q : Set S) ≠ Set.univ ∧
    ∀ a b : Semigroup.TwoSidedIdeal S,
      (a : Set S).Nonempty → (b : Set S).Nonempty →
      (a : Set S) * (b : Set S) ⊆ (q : Set S) → a ≤ q ∨ b ≤ q

lemma isPrimeIdeal_def (q : Semigroup.TwoSidedIdeal S) :
    IsPrimeIdeal q =
      ((q : Set S).Nonempty ∧ (q : Set S) ≠ Set.univ ∧
        ∀ a b : Semigroup.TwoSidedIdeal S,
          (a : Set S).Nonempty → (b : Set S).Nonempty →
          (a : Set S) * (b : Set S) ⊆ (q : Set S) → a ≤ q ∨ b ≤ q) := by rfl

theorem isPrimeIdeal_iff {q : Semigroup.TwoSidedIdeal S} :
    IsPrimeIdeal q ↔
      (q : Set S).Nonempty ∧ (q : Set S) ≠ Set.univ ∧
        ∀ a b : Semigroup.TwoSidedIdeal S,
          (a : Set S).Nonempty → (b : Set S).Nonempty →
          (a : Set S) * (b : Set S) ⊆ (q : Set S) → a ≤ q ∨ b ≤ q := by rfl

/-- A two-sided ideal $\mathfrak{p}$ of $S : \mathrm{Type}\ u$ is *primitive* if it is nonempty and
proper and equals $\mathrm{Ann}_S(M)$ for some simple left $S$-module $M : \mathrm{Type}\ u$.
By `isPrimitiveIdeal_of_simple`, allowing $M$ in any universe $\mathrm{Type}\ v$ gives the same
predicate. -/
def IsPrimitiveIdeal (p : Semigroup.TwoSidedIdeal S) : Prop :=
  (p : Set S).Nonempty ∧ (p : Set S) ≠ Set.univ ∧
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : DistribSemigroupAction S M),
      IsSimpleSemigroupModule S M ∧ p = annihilator S M

lemma isPrimitiveIdeal_def (p : Semigroup.TwoSidedIdeal S) :
    IsPrimitiveIdeal p =
      ((p : Set S).Nonempty ∧ (p : Set S) ≠ Set.univ ∧
        ∃ (M : Type u) (_ : AddCommGroup M) (_ : DistribSemigroupAction S M),
          IsSimpleSemigroupModule S M ∧ p = annihilator S M) := by rfl

theorem isPrimitiveIdeal_iff {p : Semigroup.TwoSidedIdeal S} :
    IsPrimitiveIdeal p ↔
      (p : Set S).Nonempty ∧ (p : Set S) ≠ Set.univ ∧
        ∃ (M : Type u) (_ : AddCommGroup M) (_ : DistribSemigroupAction S M),
          IsSimpleSemigroupModule S M ∧ p = annihilator S M := by rfl

/-- The canonical additive homomorphism $\mathbb{Z}[S] \to M$ sending $e_s \mapsto s \cdot x$. -/
private def evalFree {M : Type v} [AddCommGroup M] [DistribSemigroupAction S M] (x : M) :
    (S →₀ ℤ) →+ M where
  toFun f := f.sum fun s k ↦ k • (s • x)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)

private lemma evalFree_single {M : Type v} [AddCommGroup M] [DistribSemigroupAction S M]
    (x : M) (s : S) (k : ℤ) :
    evalFree x (Finsupp.single s k) = k • (s • x) := by
  change (Finsupp.single s k).sum (fun t n ↦ n • (t • x)) = k • (s • x)
  exact Finsupp.sum_single_index (zero_zsmul _)

/-- For a simple left $S$-module $M$ and any nonzero $x \in M$, the additive subgroup generated by
$S \cdot x$ equals $M$. -/
theorem smul_closure_eq_top_of_simple {M : Type v} [AddCommGroup M]
    [DistribSemigroupAction S M] (hM : IsSimpleSemigroupModule S M) {x : M} (hx : x ≠ 0) :
    AddSubgroup.closure {y : M | ∃ s : S, s • x = y} = ⊤ := by
  let K : SemigroupSubmodule S M :=
    { carrier := {y : M | ∀ s : S, s • y = 0}
      zero_mem' := fun s ↦ dsa_smul_zero s
      add_mem' := fun hy hz s ↦ by rw [dsa_smul_add, hy s, hz s, add_zero]
      neg_mem' := fun hy s ↦ by rw [dsa_smul_neg, hy s, neg_zero]
      smul_mem' := fun t y hy s ↦ by rw [← dsa_mul_smul, hy (s * t)] }
  have hK : K = ⊥ := by
    rcases (isSimpleSemigroupModule_iff.mp hM).2 K with h | h
    · exact h
    · obtain ⟨s, m, hsm⟩ := (isSimpleSemigroupModule_iff.mp hM).1
      have hmK : m ∈ K := h.symm ▸ SemigroupSubmodule.mem_top m
      exact False.elim (hsm (hmK s))
  have hxK : x ∉ K := by
    rw [hK, SemigroupSubmodule.mem_bot]
    exact hx
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, s₀ • x ≠ 0 := by
    by_contra h
    push Not at h
    exact hxK h
  let N : SemigroupSubmodule S M :=
    { toAddSubgroup := AddSubgroup.closure {y : M | ∃ s : S, s • x = y}
      smul_mem' := fun s y hy ↦ by
        change y ∈ AddSubgroup.closure {z : M | ∃ t : S, t • x = z} at hy
        change s • y ∈ AddSubgroup.closure {z : M | ∃ t : S, t • x = z}
        induction hy using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨t, rfl⟩ := hz
          exact AddSubgroup.subset_closure ⟨s * t, dsa_mul_smul s t x⟩
        | zero =>
          rw [dsa_smul_zero]
          exact AddSubgroup.zero_mem _
        | add a b _ _ iha ihb =>
          rw [dsa_smul_add]
          exact AddSubgroup.add_mem _ iha ihb
        | neg a _ iha =>
          rw [dsa_smul_neg]
          exact AddSubgroup.neg_mem _ iha }
  have hNne : N ≠ ⊥ := by
    intro hbot
    have hmem : s₀ • x ∈ N := AddSubgroup.subset_closure ⟨s₀, rfl⟩
    rw [hbot, SemigroupSubmodule.mem_bot] at hmem
    exact hs₀ hmem
  rcases (isSimpleSemigroupModule_iff.mp hM).2 N with hbot | htop
  · exact False.elim (hNne hbot)
  · ext y
    have hy : y ∈ N := htop.symm ▸ SemigroupSubmodule.mem_top y
    exact ⟨fun _ ↦ trivial, fun _ ↦ hy⟩

/-- Universe-polymorphic constructor for `IsPrimitiveIdeal`: if $\mathfrak{p} = \mathrm{Ann}_S(M)$
for a simple left $S$-module $M : \mathrm{Type}\ v$ in *any* universe $v$, then $\mathfrak{p}$ is
primitive (realized by a quotient of $\mathbb{Z}[S]$ in the same universe as $S$). -/
theorem isPrimitiveIdeal_of_simple {M : Type v} [AddCommGroup M] [DistribSemigroupAction S M]
    (hM : IsSimpleSemigroupModule S M)
    (hne : (annihilator S M : Set S).Nonempty)
    (hproper : (annihilator S M : Set S) ≠ Set.univ) :
    IsPrimitiveIdeal (annihilator S M) := by
  obtain ⟨s₀, m₀, hs₀m₀⟩ := (isSimpleSemigroupModule_iff.mp hM).1
  have hm₀ : m₀ ≠ 0 := fun h ↦ hs₀m₀ (by rw [h, dsa_smul_zero])
  let φ : (S →₀ ℤ) →+ M := evalFree m₀
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y ∈ AddSubgroup.closure {z : M | ∃ s : S, s • m₀ = z} := by
      rw [smul_closure_eq_top_of_simple hM hm₀]
      trivial
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨s, rfl⟩ := hz
      exact ⟨Finsupp.single s 1, by simp [φ, evalFree_single]⟩
    | zero =>
      exact ⟨0, map_zero φ⟩
    | add a b _ _ iha ihb =>
      obtain ⟨f, rfl⟩ := iha
      obtain ⟨g, rfl⟩ := ihb
      exact ⟨f + g, map_add φ f g⟩
    | neg a _ iha =>
      obtain ⟨f, rfl⟩ := iha
      exact ⟨-f, map_neg φ f⟩
  let Q : Type u := (S →₀ ℤ) ⧸ φ.ker
  let e : Q ≃+ M := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  let dsaQ : DistribSemigroupAction S Q :=
    { smul := fun s q ↦ e.symm (s • e q)
      mul_smul := fun s t q ↦ by
        change e.symm ((s * t) • e q) = e.symm (s • e (e.symm (t • e q)))
        rw [e.apply_symm_apply, dsa_mul_smul]
      smul_zero := fun s ↦ by
        change e.symm (s • e 0) = 0
        rw [map_zero, dsa_smul_zero, map_zero]
      smul_add := fun s q₁ q₂ ↦ by
        change e.symm (s • e (q₁ + q₂)) = e.symm (s • e q₁) + e.symm (s • e q₂)
        rw [map_add, dsa_smul_add, map_add] }
  have hsmul_e : ∀ (s : S) (q : Q), e (s • q) = s • e q := fun s q ↦
    e.apply_symm_apply (s • e q)
  refine ⟨hne, hproper, Q, inferInstance, dsaQ, ?_, ?_⟩
  · rw [isSimpleSemigroupModule_iff]
    constructor
    · refine ⟨s₀, e.symm m₀, fun h0 ↦ hs₀m₀ ?_⟩
      have h1 := congrArg e h0
      rw [hsmul_e, e.apply_symm_apply, map_zero] at h1
      exact h1
    · intro N
      let N' : SemigroupSubmodule S M :=
        { carrier := {y : M | e.symm y ∈ N}
          zero_mem' := by
            change e.symm 0 ∈ N
            rw [map_zero]
            exact N.zero_mem
          add_mem' := fun {a b} ha hb ↦ by
            change e.symm (a + b) ∈ N
            rw [map_add]
            exact N.add_mem ha hb
          neg_mem' := fun {a} ha ↦ by
            change e.symm (-a) ∈ N
            rw [map_neg]
            exact N.neg_mem ha
          smul_mem' := fun s a ha ↦ by
            change e.symm (s • a) ∈ N
            have hEq : e.symm (s • a) = s • (e.symm a) := by
              change e.symm (s • a) = e.symm (s • e (e.symm a))
              rw [e.apply_symm_apply]
            rw [hEq]
            exact N.smul_mem s ha }
      rcases (isSimpleSemigroupModule_iff.mp hM).2 N' with hbot | htop
      · left
        ext q
        simp only [SemigroupSubmodule.mem_bot]
        refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ N.zero_mem⟩
        have heq : e q ∈ N' := by
          change e.symm (e q) ∈ N
          rwa [e.symm_apply_apply]
        rw [hbot, SemigroupSubmodule.mem_bot] at heq
        exact e.injective (heq.trans (map_zero e).symm)
      · right
        ext q
        refine ⟨fun _ ↦ SemigroupSubmodule.mem_top q, fun _ ↦ ?_⟩
        have heq : e q ∈ N' := htop.symm ▸ SemigroupSubmodule.mem_top (e q)
        change e.symm (e q) ∈ N at heq
        rwa [e.symm_apply_apply] at heq
  · ext s
    simp only [mem_annihilator_iff]
    constructor
    · intro hs q
      change e.symm (s • e q) = 0
      rw [hs (e q), map_zero]
    · intro hs m
      have h1 := hs (e.symm m)
      have h2 := congrArg e h1
      rw [hsmul_e, e.apply_symm_apply, map_zero] at h2
      exact h2

end PrimeAndPrimitive

/-- The type $\mathrm{Prim}(S)$ of primitive ideals of a semigroup $S$. -/
@[ext]
structure Prim (S : Type u) [Semigroup S] where
  /-- The underlying two-sided ideal of $S$. -/
  asIdeal : Semigroup.TwoSidedIdeal S
  /-- Proof that `asIdeal` is a primitive ideal. -/
  isPrimitive : IsPrimitiveIdeal asIdeal

section Prim

variable {S : Type u} [Semigroup S]

namespace Prim

/-- Partial order on $\mathrm{Prim}(S)$ induced by inclusion of two-sided ideals. -/
instance instPartialOrder : PartialOrder (Prim S) :=
  PartialOrder.lift Prim.asIdeal fun _ _ h ↦ Prim.ext h

@[simp]
theorem le_iff {p q : Prim S} : p ≤ q ↔ p.asIdeal ≤ q.asIdeal := by rfl

/-- Every primitive ideal is nonempty. -/
theorem nonempty (p : Prim S) : (p.asIdeal : Set S).Nonempty :=
  (isPrimitiveIdeal_iff.mp p.isPrimitive).1

/-- Every primitive ideal is a proper subset of $S$. -/
theorem coe_ne_univ (p : Prim S) : (p.asIdeal : Set S) ≠ Set.univ :=
  (isPrimitiveIdeal_iff.mp p.isPrimitive).2.1

end Prim

/-- A primitive ideal $\mathfrak{p} \in \mathrm{Prim}(S)$ is *minimal primitive* if no primitive
ideal of $S$ is strictly contained in $\mathfrak{p}$. -/
def IsMinimalPrimitive (p : Prim S) : Prop :=
  Minimal (fun _ : Prim S ↦ True) p

lemma isMinimalPrimitive_def (p : Prim S) :
    IsMinimalPrimitive p = Minimal (fun _ : Prim S ↦ True) p := by rfl

@[simp]
theorem isMinimalPrimitive_iff {p : Prim S} :
    IsMinimalPrimitive p ↔ ∀ q : Prim S, q ≤ p → p ≤ q := by
  simp [isMinimalPrimitive_def, Minimal]

end Prim

section Noetherian

/-- A semigroup $S$ is *Noetherian* if it satisfies the ascending chain condition on two-sided
ideals. -/
def IsNoetherianSemigroup (S : Type*) [Semigroup S] : Prop :=
  WellFoundedGT (Semigroup.TwoSidedIdeal S)

lemma isNoetherianSemigroup_def (S : Type*) [Semigroup S] :
    IsNoetherianSemigroup S = WellFoundedGT (Semigroup.TwoSidedIdeal S) := by rfl

/-- A semigroup is Noetherian if and only if every ascending chain of two-sided ideals
stabilizes. -/
theorem isNoetherianSemigroup_iff_monotone_stabilizes {S : Type*} [Semigroup S] :
    IsNoetherianSemigroup S ↔
      ∀ f : ℕ →o Semigroup.TwoSidedIdeal S, ∃ n, ∀ m, n ≤ m → f m = f n := by
  rw [isNoetherianSemigroup_def, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h f
    obtain ⟨n, hn⟩ := h f
    exact ⟨n, fun m hm ↦ (hn m hm).symm⟩
  · intro h f
    obtain ⟨n, hn⟩ := h f
    exact ⟨n, fun m hm ↦ (hn m hm).symm⟩

end Noetherian

end Papers.arxiv_2209_12507
