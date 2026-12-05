module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Price, Kasper Peeters, Marija
   Zamaklar, "Hiding canonicalisation in tensor computer algebra", arXiv:2208.11946,
   https://arxiv.org/abs/2208.11946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Tableau
public import TauCeti.RepresentationTheory.SubgroupCharSum
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Core Definitions for Hiding Canonicalisation in Tensor Computer Algebra

This module defines the shared mathematical carriers for the Lean 4 formalization of
Dominic Price, Kasper Peeters, and Marija Zamaklar, *"Hiding canonicalisation in tensor computer
algebra"* (`arXiv:2208.11946`):

* `MonoRiemannTensor`, `AlgebraicRiemannTensor`, and `CovDeriv2RiemannTensor`: algebraic curvature
  tensors satisfying mono-term symmetries, the first Bianchi identity, and the `(4, 2)` second
  covariant-derivative symmetries (Sections 2.2, 2.4, 2.6, and 3.2).
* `youngProjectorPos`, `youngProjectorNeg`, `symmetrizerOn`, and `youngTermCount`: normalised
  Young projection operators `P⁺(Λ)` and `P⁻(Λ)`, slot-set symmetrizers `S(X)`, and the Young
  symmetrization term count `N(Y)` built directly on `Mathlib` and `TauCeti` Young tableaux
  (Sections 2.3, 2.7.4, and 2.8).
* `Adjacency` and `adjacencyRep`: dummy-index-agnostic contraction adjacency representations with
  their symmetric-group action and group-algebra representation (Sections 2.7.1–2.7.2).
* `WeightedTerm`, `evalTerms`, `meldStep`, `meld`, and `meldPruned`: the `meld` simplification
  algorithm over any field and linear canonicalisation operator (Sections 2.5 and 2.7.3).
-/

public section

namespace Papers.arxiv_2208_11946

open scoped BigOperators

/-! ### Algebraic Curvature Tensors (Sections 2.2, 2.4, 2.6, 3.2) -/

/-- A four-index tensor satisfying the mono-term symmetries of the Riemann curvature tensor
(Section 2.2 of `arXiv:2208.11946`): antisymmetry in the first index pair and exchange symmetry
between the two index pairs. Antisymmetry in the second pair is derived in `antisymm_right`. -/
@[ext]
structure MonoRiemannTensor (ι R : Type*) [AddCommGroup R] where
  /-- The four-index components `R_{a b c d}`. -/
  val : ι → ι → ι → ι → R
  /-- Antisymmetry in the first pair: `R_{b a c d} = -R_{a b c d}`. -/
  antisymm_left : ∀ a b c d, val b a c d = -val a b c d
  /-- Pair-exchange symmetry: `R_{c d a b} = R_{a b c d}`. -/
  pair_symm : ∀ a b c d, val c d a b = val a b c d

namespace MonoRiemannTensor

variable {ι R : Type*} [AddCommGroup R]

/-- Antisymmetry in the second index pair (`R_{a b d c} = -R_{a b c d}`) follows from the two
generating mono-term symmetries `antisymm_left` and `pair_symm` (Section 2.2, `main.tex:255-257`).
-/
theorem antisymm_right (T : MonoRiemannTensor ι R) (a b c d : ι) :
    T.val a b d c = -T.val a b c d := by
  rw [← T.pair_symm a b d c, T.antisymm_left, T.pair_symm]

/-- Swapping both index pairs simultaneously preserves the component:
`R_{b a d c} = R_{a b c d}`. -/
theorem swap_both (T : MonoRiemannTensor ι R) (a b c d : ι) :
    T.val b a d c = T.val a b c d := by
  rw [T.antisymm_left, T.antisymm_right, neg_neg]

/-- The Ricci contraction `R_{a b} = ∑_c R_{c a c b}` of a mono-term Riemann tensor on a finite
index set `ι`. -/
def ricci [Fintype ι] (T : MonoRiemannTensor ι R) (a b : ι) : R :=
  ∑ c : ι, T.val c a c b

/-- The Ricci tensor is symmetric (`R_{b a} = R_{a b}`) by pair-exchange symmetry. -/
theorem ricci_symm [Fintype ι] (T : MonoRiemannTensor ι R) (a b : ι) :
    T.ricci b a = T.ricci a b := by
  unfold ricci
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (T.pair_symm c b c a).symm

/-- The scalar curvature `R = ∑_a R_{a a}` of a mono-term Riemann tensor on a finite index set. -/
def scalarCurvature [Fintype ι] (T : MonoRiemannTensor ι R) : R :=
  ∑ a : ι, T.ricci a a

/-- Expanding `ricci` into a sum over the contracted index. -/
theorem ricci_apply [Fintype ι] (T : MonoRiemannTensor ι R) (a b : ι) :
    T.ricci a b = ∑ c : ι, T.val c a c b := by rfl

/-- Expanding `scalarCurvature` as the trace of the Ricci tensor. -/
theorem scalarCurvature_eq_sum_ricci [Fintype ι] (T : MonoRiemannTensor ι R) :
    T.scalarCurvature = ∑ a : ι, T.ricci a a := by rfl

end MonoRiemannTensor

/-- An algebraic Riemann curvature tensor on an index type `ι` over an additive commutative group
`R`, extending `MonoRiemannTensor` with the first Bianchi identity (Sections 2.2 and 2.4 of
`arXiv:2208.11946`). -/
@[ext]
structure AlgebraicRiemannTensor (ι R : Type*) [AddCommGroup R]
    extends MonoRiemannTensor ι R where
  /-- The first Bianchi identity: `R_{a b c d} + R_{a c d b} + R_{a d b c} = 0`. -/
  first_bianchi : ∀ a b c d, val a b c d + val a c d b + val a d b c = 0

/-- A six-index tensor representing the second covariant derivative `∇_e ∇_f R_{a b c d}` with
commuting derivatives and the `(4, 2)` Young-tableau symmetries (Section 2.6.4 of
`arXiv:2208.11946`). -/
@[ext]
structure CovDeriv2RiemannTensor (ι R : Type*) [AddCommGroup R] where
  /-- The six-index components `T_{a b c d ; e f}`. -/
  val : ι → ι → ι → ι → ι → ι → R
  /-- Antisymmetry in the first Riemann index pair. -/
  antisymm_left : ∀ a b c d e f, val b a c d e f = -val a b c d e f
  /-- Pair-exchange symmetry between the two Riemann index pairs. -/
  pair_symm : ∀ a b c d e f, val c d a b e f = val a b c d e f
  /-- Symmetry in the two covariant-derivative indices. -/
  deriv_symm : ∀ a b c d e f, val a b c d f e = val a b c d e f
  /-- First Bianchi identity in the four Riemann indices. -/
  first_bianchi : ∀ a b c d e f,
    val a b c d e f + val a c d b e f + val a d b c e f = 0
  /-- Second Bianchi identity cycling `(c, d, e)` in the last Riemann pair and a derivative slot. -/
  second_bianchi : ∀ a b c d e f,
    val a b c d e f + val a b d e c f + val a b e c d f = 0

namespace CovDeriv2RiemannTensor

variable {ι R : Type*} [AddCommGroup R]

/-- Antisymmetry in the second Riemann index pair (`c, d`). -/
theorem antisymm_right (T : CovDeriv2RiemannTensor ι R) (a b c d e f : ι) :
    T.val a b d c e f = -T.val a b c d e f := by
  rw [← T.pair_symm a b d c e f, T.antisymm_left, T.pair_symm]

/-- Second Bianchi identity in the first Riemann index pair `(a, b)` and first derivative `e`. -/
theorem second_bianchi_left (T : CovDeriv2RiemannTensor ι R) (a b c d e f : ι) :
    T.val a b c d e f + T.val b e c d a f + T.val e a c d b f = 0 := by
  rw [← T.pair_symm a b c d e f, ← T.pair_symm b e c d a f, ← T.pair_symm e a c d b f]
  exact T.second_bianchi c d a b e f

end CovDeriv2RiemannTensor

/-! ### Normalised Young Projectors, Slot Symmetrizers, and Term Counts (Sections 2.3, 2.7.4, 2.8)
-/

/-- The normalised Young projection operator `P⁺(Λ) = (1 / N) S(r) A(c)` in `ℚ[Sₙ]` for a Young
tableau `t` of shape `μ`, where `N = ∏_{c ∈ μ} h(c)` is the product of hook lengths
(Section 2.3, Eq. (9) of `arXiv:2208.11946`). -/
noncomputable def youngProjectorPos {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card)) :=
  (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ • TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t

/-- Formula for `youngProjectorPos` in terms of `TauCeti.YoungTableau.youngSymmetrizer` and
hook lengths. -/
theorem youngProjectorPos_eq {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    youngProjectorPos t =
      (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ •
        TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t := by rfl

/-- The reversed normalised Young projection operator `P⁻(Λ) = (1 / N) A(c) S(r)` in `ℚ[Sₙ]`
(Section 2.3, `main.tex:405-409` of `arXiv:2208.11946`). -/
noncomputable def youngProjectorNeg {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card)) :=
  (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ •
    (TauCeti.YoungTableau.columnAntisymmetrizer (R := ℚ) t *
      TauCeti.YoungTableau.rowSymmetrizer (R := ℚ) t)

/-- Formula for `youngProjectorNeg` in terms of column antisymmetrizer and row symmetrizer. -/
theorem youngProjectorNeg_eq {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    youngProjectorNeg t =
      (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ •
        (TauCeti.YoungTableau.columnAntisymmetrizer (R := ℚ) t *
          TauCeti.YoungTableau.rowSymmetrizer (R := ℚ) t) := by rfl

/-- Classical decidability of membership in the fixing subgroup of `Xᶜ`. -/
noncomputable local instance instDecidablePredMemFixingCompl {α : Type*} (X : Finset α) :
    DecidablePred (· ∈ fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ)) :=
  Classical.decPred _

/-- The **symmetrizer** `S(X) = ∑_{σ ∈ Sym(X)} σ` of a finite set `X` of slots in the group algebra
of `Equiv.Perm α` over a commutative ring `R`, dual to `TauCeti.antisymmetrizerOn`
(Sections 2.3 and 2.7.4 of `arXiv:2208.11946`). -/
noncomputable def symmetrizerOn (R : Type*) [CommRing R] {α : Type*} [DecidableEq α] [Fintype α]
    (X : Finset α) : MonoidAlgebra R (Equiv.Perm α) :=
  TauCeti.subgroupCharSum 1 (fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ))

/-- The coefficient of a permutation in `symmetrizerOn R X` is `1` if it fixes everything outside
`X` and `0` otherwise. -/
@[simp]
theorem symmetrizerOn_coeff {R : Type*} [CommRing R] {α : Type*} [DecidableEq α] [Fintype α]
    (X : Finset α) (σ : Equiv.Perm α) :
    (symmetrizerOn R X).coeff σ = if ∀ k ∉ X, σ k = k then 1 else 0 := by
  classical
  rw [symmetrizerOn, TauCeti.subgroupCharSum_coeff]
  simp [mem_fixingSubgroup_iff]

/-- Right multiplication by a permutation supported in `X` fixes `symmetrizerOn R X`. -/
@[simp]
theorem symmetrizerOn_mul_single {R : Type*} [CommRing R] {α : Type*} [DecidableEq α] [Fintype α]
    {X : Finset α} {p : Equiv.Perm α} (hp : ∀ k ∉ X, p k = k) :
    symmetrizerOn R X * MonoidAlgebra.single p (1 : R) = symmetrizerOn R X := by
  rw [symmetrizerOn, TauCeti.subgroupCharSum_mul_single _ _
    ⟨p, (mem_fixingSubgroup_iff _).mpr fun k hk ↦ hp k (by simpa using hk)⟩]
  simp

/-- Left multiplication by a permutation supported in `X` fixes `symmetrizerOn R X`. -/
@[simp]
theorem single_mul_symmetrizerOn {R : Type*} [CommRing R] {α : Type*} [DecidableEq α] [Fintype α]
    {X : Finset α} {p : Equiv.Perm α} (hp : ∀ k ∉ X, p k = k) :
    MonoidAlgebra.single p (1 : R) * symmetrizerOn R X = symmetrizerOn R X := by
  rw [symmetrizerOn, TauCeti.single_mul_subgroupCharSum _ _
    ⟨p, (mem_fixingSubgroup_iff _).mpr fun k hk ↦ hp k (by simpa using hk)⟩]
  simp

/-- Action of `symmetrizerOn R X` on a representation unfolds as the sum over permutations fixing
everything outside `X`. -/
theorem asAlgebraHom_symmetrizerOn_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {α : Type*} [DecidableEq α] [Fintype α]
    (V : Representation R (Equiv.Perm α) M) (X : Finset α)
    [DecidablePred fun σ : Equiv.Perm α ↦ ∀ k ∉ X, σ k = k] (v : M) :
    V.asAlgebraHom (symmetrizerOn R X) v =
      ∑ σ ∈ {σ : Equiv.Perm α | ∀ k ∉ X, σ k = k}, V σ v := by
  classical
  have hmem : ∀ σ : Equiv.Perm α,
      σ ∈ ({σ : Equiv.Perm α | ∀ k ∉ X, σ k = k} : Finset (Equiv.Perm α)) ↔
        σ ∈ fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ) := by
    intro σ
    simp [mem_fixingSubgroup_iff]
  rw [symmetrizerOn, TauCeti.asAlgebraHom_subgroupCharSum_apply,
    ← Finset.sum_subtype _ hmem (fun σ ↦ (1 : Equiv.Perm α →* R) σ • V σ v)]
  simp

/-- The total number of permutation terms `N(Y) = (∏_k r_k!) (∏_k c_k!)` generated by the Young
symmetrizer of a Young diagram `μ` (Section 2.8, Eq. (32) of `arXiv:2208.11946`). -/
def youngTermCount (μ : YoungDiagram) : ℕ :=
  (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i).factorial) *
    (∏ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).factorial)

/-- Unfolding `youngTermCount` into the product of row-length and column-length factorials. -/
theorem youngTermCount_eq (μ : YoungDiagram) :
    youngTermCount μ =
      (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i).factorial) *
        (∏ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).factorial) := by rfl

/-! ### Dummy-Agnostic Adjacency Representations (Sections 2.7.1–2.7.2) -/

/-- An adjacency representation of the index structure of an `m`-slot tensor monomial with free
indices in `F` (Section 2.7.1 of `arXiv:2208.11946`). Each slot either holds a free index
`Sum.inl f` or points to a distinct partner slot `Sum.inr j` such that `slot j = Sum.inr i`. -/
@[ext]
structure Adjacency (m : ℕ) (F : Type*) where
  /-- Assignment of each slot to either a free index (`Sum.inl`) or its contracted partner slot
  (`Sum.inr`). -/
  slot : Fin m → F ⊕ Fin m
  /-- A contracted slot never points to itself. -/
  ne_self : ∀ i j, slot i = Sum.inr j → j ≠ i
  /-- Contraction pointers are involutive: if `i` points to `j`, then `j` points to `i`. -/
  invol : ∀ i j, slot i = Sum.inr j → slot j = Sum.inr i

namespace Adjacency

variable {m : ℕ} {F : Type*}

/-- Left action of a slot permutation `σ ∈ S_m` on an adjacency representation: slot `σ u` receives
the free index of slot `u` or the relocated partner `σ v` of `u`'s partner `v`
(Section 2.7.2 of `arXiv:2208.11946`). -/
def permAct (σ : Equiv.Perm (Fin m)) (a : Adjacency m F) : Adjacency m F where
  slot u := Sum.map id σ (a.slot (σ.symm u))
  ne_self i j h := by
    cases hslot : a.slot (σ.symm i) with
    | inl f =>
      rw [hslot] at h
      simp at h
    | inr k =>
      rw [hslot] at h
      simp only [Sum.map_inr, Sum.inr.injEq] at h
      subst h
      intro heq
      exact a.ne_self (σ.symm i) k hslot (by simpa using congrArg σ.symm heq)
  invol i j h := by
    cases hslot : a.slot (σ.symm i) with
    | inl f =>
      rw [hslot] at h
      simp at h
    | inr k =>
      rw [hslot] at h
      simp only [Sum.map_inr, Sum.inr.injEq] at h
      subst h
      simp [a.invol (σ.symm i) k hslot]

/-- The symmetric group `Equiv.Perm (Fin m)` acts on `Adjacency m F` via `permAct`. -/
instance instMulAction : MulAction (Equiv.Perm (Fin m)) (Adjacency m F) where
  smul := permAct
  one_smul a := by
    ext u
    change Sum.map id (1 : Equiv.Perm (Fin m))
      (a.slot ((1 : Equiv.Perm (Fin m)).symm u)) = a.slot u
    have h1 : (1 : Equiv.Perm (Fin m)).symm u = u := rfl
    rw [h1]
    cases a.slot u <;> simp
  mul_smul σ τ a := by
    ext u
    change Sum.map id (σ * τ) (a.slot ((σ * τ).symm u)) =
      Sum.map id σ (Sum.map id τ (a.slot (τ.symm (σ.symm u))))
    have hsymm : (σ * τ).symm u = τ.symm (σ.symm u) := rfl
    rw [hsymm]
    cases a.slot (τ.symm (σ.symm u)) <;> simp

/-- Slot evaluation formula for the symmetric-group action on `Adjacency m F`. -/
@[simp]
theorem smul_slot (σ : Equiv.Perm (Fin m)) (a : Adjacency m F) (u : Fin m) :
    (σ • a).slot u = Sum.map id σ (a.slot (σ.symm u)) := by rfl

/-- Evaluating `(σ • a).slot (σ u)` maps `a.slot u` by `Sum.map id σ`. -/
theorem smul_slot_apply (σ : Equiv.Perm (Fin m)) (a : Adjacency m F) (u : Fin m) :
    (σ • a).slot (σ u) = Sum.map id σ (a.slot u) := by
  simp [smul_slot]

/-- The permutation representation of `S_m` on formal `R`-linear combinations of adjacency lists
(Sections 2.7.1–2.7.2 of `arXiv:2208.11946`). -/
noncomputable abbrev adjacencyRep (R : Type*) [CommRing R] (m : ℕ) (F : Type*) :
    Representation R (Equiv.Perm (Fin m)) (MonoidAlgebra R (Adjacency m F)) :=
  Representation.ofMulAction R (Equiv.Perm (Fin m)) (Adjacency m F)

end Adjacency

/-! ### The `meld` Simplification Algorithm (Sections 2.5 and 2.7.3) -/

/-- A scalar-weighted term `(coeff, term)` in a formal sum of tensor expressions
(Section 2.5 of `arXiv:2208.11946`). -/
@[ext]
structure WeightedTerm (K V : Type*) where
  /-- The scalar prefactor attached to the term. -/
  coeff : K
  /-- The underlying tensor term. -/
  term : V

/-- Evaluates a list of weighted terms as a linear combination `∑ cᵢ • tᵢ` in `V`. -/
def evalTerms {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] :
    List (WeightedTerm K V) → V
  | [] => 0
  | w :: ws => w.coeff • w.term + evalTerms ws

@[simp]
theorem evalTerms_nil {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] :
    evalTerms (K := K) (V := V) [] = 0 := by rfl

@[simp]
theorem evalTerms_cons {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (w : WeightedTerm K V) (ws : List (WeightedTerm K V)) :
    evalTerms (w :: ws) = w.coeff • w.term + evalTerms ws := by rfl

/-- Evaluating a concatenated list of weighted terms adds the two evaluations. -/
@[simp]
theorem evalTerms_append {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (xs ys : List (WeightedTerm K V)) :
    evalTerms (xs ++ ys) = evalTerms xs + evalTerms ys := by
  induction xs with
  | nil => simp
  | cons w ws ih => simp [ih, add_assoc]

/-- Evaluating a single-element list of weighted terms. -/
theorem evalTerms_singleton {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (w : WeightedTerm K V) :
    evalTerms [w] = w.coeff • w.term := by
  simp

/-- Evaluating a list of weighted terms indexed by `Fin l.length` as a `Fintype` sum. -/
theorem evalTerms_eq_sum {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (l : List (WeightedTerm K V)) :
    evalTerms l = ∑ i : Fin l.length, (l.get i).coeff • (l.get i).term := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    rw [evalTerms_cons, ih]
    symm
    let e : Fin (w :: ws).length ≃ Fin (ws.length + 1) := finCongr (List.length_cons)
    rw [Fintype.sum_equiv e (fun i ↦ ((w :: ws).get i).coeff • ((w :: ws).get i).term)
      (fun j ↦ ((w :: ws).get (e.symm j)).coeff • ((w :: ws).get (e.symm j)).term)
      (fun i ↦ by simp)]
    rw [Fin.sum_univ_succ]
    rfl

/-- Evaluating `List.ofFn f` as a `Fintype` sum over `Fin n`. -/
theorem evalTerms_ofFn {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {n : ℕ} (f : Fin n → WeightedTerm K V) :
    evalTerms (List.ofFn f) = ∑ i : Fin n, (f i).coeff • (f i).term := by
  rw [evalTerms_eq_sum]
  let e : Fin (List.ofFn f).length ≃ Fin n := finCongr (List.length_ofFn)
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  have hget : (List.ofFn f).get i = f (e i) := by
    simp only [List.get_eq_getElem, List.getElem_ofFn, e, finCongr_apply]
    rfl
  rw [hget]

/-- One step of the `meld` algorithm (Section 2.5, Figure 1, and Section 2.7.3 of
`arXiv:2208.11946`): given a linear canonicalisation operator `P : V →ₗ[K] W`, a list `seen` of
accumulated basis terms, and the next unseen term `w`, test whether `P w.term` is a `K`-linear
combination `∑ᵢ Lᵢ • P (seen[i].term)`. If so, fold `w.coeff * Lᵢ` into each seen prefactor;
otherwise append `w` to `seen`. -/
noncomputable def meldStep {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (seen : List (WeightedTerm K V)) (w : WeightedTerm K V) :
    List (WeightedTerm K V) := by
  classical
  exact if h : ∃ L : Fin seen.length → K,
      ∑ i : Fin seen.length, L i • P (seen.get i).term = P w.term then
    let L := Classical.choose h
    List.ofFn fun i : Fin seen.length ↦
      ⟨(seen.get i).coeff + w.coeff * L i, (seen.get i).term⟩
  else
    seen ++ [w]

/-- The `meld` simplification algorithm (Section 2.5 of `arXiv:2208.11946`): processes all unseen
weighted terms sequentially starting from an empty `seen` list, keeping only a linearly independent
subset of the original input terms with updated scalar prefactors. -/
noncomputable def meld {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) : List (WeightedTerm K V) :=
  unseen.foldl (meldStep P) []

/-- The pruned `meld` output obtained by discarding basis terms whose accumulated scalar prefactor
cancels to zero. -/
noncomputable def meldPruned {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [DecidableEq K]
    (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) : List (WeightedTerm K V) :=
  (meld P unseen).filter fun w ↦ w.coeff ≠ 0

/-- Deterministic characterization of `meldStep` when `P w.term` is a linear combination of
linearly independent projected `seen` terms: the unique coefficient vector `L` updates the scalar
prefactors without appending `w`. -/
theorem meldStep_of_linearCombination {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (seen : List (WeightedTerm K V)) (w : WeightedTerm K V)
    (hli : LinearIndependent K fun i : Fin seen.length ↦ P (seen.get i).term)
    (L : Fin seen.length → K)
    (hL : ∑ i : Fin seen.length, L i • P (seen.get i).term = P w.term) :
    meldStep P seen w =
      List.ofFn fun i : Fin seen.length ↦
        ⟨(seen.get i).coeff + w.coeff * L i, (seen.get i).term⟩ := by
  classical
  have hex : ∃ L' : Fin seen.length → K,
      ∑ i : Fin seen.length, L' i • P (seen.get i).term = P w.term := ⟨L, hL⟩
  unfold meldStep
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : Classical.choose hex = L := by
    have hdiff :
        ∑ i : Fin seen.length, (Classical.choose hex i - L i) • P (seen.get i).term = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Classical.choose_spec hex, hL, sub_self]
    funext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff i)
  rw [huniq]

/-- Deterministic characterization of `meldStep` when `P w.term` is not in the span of the projected
`seen` terms: `w` is appended to `seen`. -/
theorem meldStep_of_not_exists {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (seen : List (WeightedTerm K V)) (w : WeightedTerm K V)
    (hno : ¬ ∃ L : Fin seen.length → K,
      ∑ i : Fin seen.length, L i • P (seen.get i).term = P w.term) :
    meldStep P seen w = seen ++ [w] := by
  classical
  unfold meldStep
  exact dite_eq_right_of_eq_false (eq_false hno)

/-- Exhaustive case split on `meldStep P seen w`: either `P w.term` is a linear combination
`∑ᵢ Lᵢ • P (seen[i].term)` and `meldStep` folds `w.coeff * Lᵢ` into the existing prefactors,
or no such combination exists and `meldStep` appends `w` to `seen`. -/
theorem meldStep_cases {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (seen : List (WeightedTerm K V)) (w : WeightedTerm K V) :
    (∃ L : Fin seen.length → K,
      (∑ i : Fin seen.length, L i • P (seen.get i).term = P w.term) ∧
      meldStep P seen w =
        List.ofFn fun i : Fin seen.length ↦
          ⟨(seen.get i).coeff + w.coeff * L i, (seen.get i).term⟩) ∨
    ((¬ ∃ L : Fin seen.length → K,
      ∑ i : Fin seen.length, L i • P (seen.get i).term = P w.term) ∧
      meldStep P seen w = seen ++ [w]) := by
  classical
  by_cases h : ∃ L : Fin seen.length → K,
      ∑ i : Fin seen.length, L i • P (seen.get i).term = P w.term
  · left
    refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
    unfold meldStep
    exact dite_eq_left_of_eq_true (eq_true h)
  · exact Or.inr ⟨h, meldStep_of_not_exists P seen w h⟩

/-- Running `meld` on an empty expression returns the empty list. -/
@[simp]
theorem meld_nil {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (P : V →ₗ[K] W) :
    meld P [] = [] := by rfl

/-- Unfolding `meld` as a left fold of `meldStep`. -/
theorem meld_eq_foldl {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) :
    meld P unseen = unseen.foldl (meldStep P) [] := by rfl

/-- Unfolding `meldPruned` as filtering nonzero coefficients from `meld`. -/
theorem meldPruned_eq_filter {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [DecidableEq K]
    (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) :
    meldPruned P unseen = (meld P unseen).filter fun w ↦ w.coeff ≠ 0 := by rfl

end Papers.arxiv_2208_11946
