module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Erkko Lehtonen, "Galois
   theory for analogical classifiers", arXiv:2205.04593 (v1), https://arxiv.org/abs/2205.04593.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Galois Theory for Analogical Classifiers: Core Structures and Operations

This module defines the foundational data structures and operations for multi-argument functions,
relational constraints, preservation, the $\mathrm{Pol}$–$\mathrm{Inv}$ polarity maps, quaternary
analogy relations, analogical classifiers $\mathsf{AP}(R, S)$, and derived relations $S'$ from
Miguel Couceiro and Erkko Lehtonen, *Galois theory for analogical classifiers*
(`arXiv:2205.04593v1`). All proofs are carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_04593.MultiFunc`, `Papers.arxiv_2205_04593.MultiOp`: functions of several
  arguments $f \colon A^n \to B$ with positive arity $n \in \mathbb{N}_+$ ($\mathcal{F}_{AB}$ and
  $\mathcal{O}_A$).
- `Papers.arxiv_2205_04593.compFunc`, `Papers.arxiv_2205_04593.compMultiFunc`,
  `Papers.arxiv_2205_04593.compSet`: functional composition of multi-argument functions and sets
  of functions ($CK$).
- `Papers.arxiv_2205_04593.projOp`, `Papers.arxiv_2205_04593.projections`: projections
  $\mathrm{pr}_i^{(n)}$ and the set $\mathcal{J}_A$ of all projections on $A$.
- `Papers.arxiv_2205_04593.Rel`, `Papers.arxiv_2205_04593.MultiRel`,
  `Papers.arxiv_2205_04593.RelConstraint`: relations on $A$ and relational constraints
  $(R, S) \in \mathcal{R}_{AB}$.
- `Papers.arxiv_2205_04593.evalMatrix`, `Papers.arxiv_2205_04593.Preserves`,
  `Papers.arxiv_2205_04593.PreservesRel`, `Papers.arxiv_2205_04593.pol`,
  `Papers.arxiv_2205_04593.inv`, `Papers.arxiv_2205_04593.polRel`,
  `Papers.arxiv_2205_04593.invRel`: componentwise evaluation, preservation
  $f \triangleright (R, S)$, and the $\mathrm{Pol}$–$\mathrm{Inv}$ polarities.
- `Papers.arxiv_2205_04593.QuatRel`, `Papers.arxiv_2205_04593.quatTuple`,
  `Papers.arxiv_2205_04593.LiftQuatRel`, `Papers.arxiv_2205_04593.IsSolvable`,
  `Papers.arxiv_2205_04593.IsAnalogyPreserving`,
  `Papers.arxiv_2205_04593.analogicalClassifiers`,
  `Papers.arxiv_2205_04593.derivedRel`,
  `Papers.arxiv_2205_04593.constraintOfQuat`: quaternary analogy relations, analogical
  classifiers $\mathsf{AP}(R, S)$, and derived quaternary relations $S'$.

## Source correspondence

- Section 2, lines 186–206 & 224–258: `MultiFunc`, `MultiOp`, `naryPart`,
  `compFunc`, `compMultiFunc`, `compSet`, `projOp`, `projections`, `Rel`, `MultiRel`,
  `RelConstraint`, `evalMatrix`, `Preserves`, `PreservesRel`, `pol`, `inv`, `polRel`, `invRel`.
- Section 4, Definition 6 and Proposition 7: `QuatRel`, `quatTuple`, `LiftQuatRel`,
  `IsSolvable`, `IsAnalogyPreserving`, `analogicalClassifiers`, `derivedRel`, `constraintOfQuat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

/-! ### Functions of several arguments, composition, and projections -/

/-- A function of several arguments from $A$ to $B$, consisting of a positive integer arity
$n \in \mathbb{N}_+$ and a mapping $A^n \to B$. The type `MultiFunc A B` represents
$\mathcal{F}_{AB} = \bigcup_{n \in \mathbb{N}_+} \mathcal{F}_{AB}^{(n)}$. -/
@[ext]
structure MultiFunc (A B : Type*) where
  /-- The positive arity $n \in \mathbb{N}_+$ of the function. -/
  arity : ℕ+
  /-- The underlying map `(Fin arity → A) → B`. -/
  toFun : (Fin arity → A) → B

/-- Coercion of a `MultiFunc A B` to its underlying function `(Fin f.arity → A) → B`. -/
instance instCoeFunMultiFunc {A B : Type*} :
    CoeFun (MultiFunc A B) (fun f ↦ (Fin f.arity → A) → B) where
  coe f := f.toFun

@[simp]
theorem MultiFunc.mk_apply {A B : Type*} (n : ℕ+) (f : (Fin n → A) → B) (a : Fin n → A) :
    (⟨n, f⟩ : MultiFunc A B).toFun a = f a := rfl

/-- An operation of several arguments on $A$, representing $\mathcal{O}_A = \mathcal{F}_{AA}$. -/
abbrev MultiOp (A : Type*) := MultiFunc A A

/-- The $n$-ary part $C^{(n)} = \{f \colon A^n \to B \mid \langle n, f \rangle \in C\}$ of a set
$C \subseteq \mathcal{F}_{AB}$. -/
def naryPart {A B : Type*} (C : Set (MultiFunc A B)) (n : ℕ+) : Set ((Fin n → A) → B) :=
  {f | ⟨n, f⟩ ∈ C}

@[simp]
theorem mem_naryPart_iff {A B : Type*} (C : Set (MultiFunc A B)) (n : ℕ+)
    (f : (Fin n → A) → B) :
    f ∈ naryPart C n ↔ (⟨n, f⟩ : MultiFunc A B) ∈ C := Iff.rfl

/-- Composition $f(g_1, \dots, g_n) \colon A^m \to D$ of an $n$-ary function $f \colon B^n \to D$
with $n$ functions $g_1, \dots, g_n \colon A^m \to B$. -/
def compFunc {A B D : Type*} {n m : ℕ+} (f : (Fin n → B) → D)
    (g : Fin n → (Fin m → A) → B) : (Fin m → A) → D :=
  fun a ↦ f (fun i ↦ g i a)

@[simp]
theorem compFunc_apply {A B D : Type*} {n m : ℕ+} (f : (Fin n → B) → D)
    (g : Fin n → (Fin m → A) → B) (a : Fin m → A) :
    compFunc f g a = f (fun i ↦ g i a) := rfl

/-- Composition of an $n$-ary function $f \colon B^n \to D$ with $m$-ary functions
$g_1, \dots, g_n \colon A^m \to B$, packaged as a `MultiFunc A D` of arity $m$. -/
def compMultiFunc {A B D : Type*} {n m : ℕ+} (f : (Fin n → B) → D)
    (g : Fin n → (Fin m → A) → B) : MultiFunc A D :=
  ⟨m, compFunc f g⟩

@[simp]
theorem compMultiFunc_arity {A B D : Type*} {n m : ℕ+} (f : (Fin n → B) → D)
    (g : Fin n → (Fin m → A) → B) :
    (compMultiFunc f g).arity = m := rfl

@[simp]
theorem compMultiFunc_toFun {A B D : Type*} {n m : ℕ+} (f : (Fin n → B) → D)
    (g : Fin n → (Fin m → A) → B) :
    (compMultiFunc f g).toFun = compFunc f g := rfl

/-- The composition $CK \subseteq \mathcal{F}_{AD}$ of sets of multi-argument functions
$C \subseteq \mathcal{F}_{BD}$ and $K \subseteq \mathcal{F}_{AB}$. -/
def compSet {A B D : Type*} (C : Set (MultiFunc B D)) (K : Set (MultiFunc A B)) :
    Set (MultiFunc A D) :=
  {h | ∃ (n : ℕ+) (f : (Fin n → B) → D) (g : Fin n → (Fin h.arity → A) → B),
    ⟨n, f⟩ ∈ C ∧ (∀ i, ⟨h.arity, g i⟩ ∈ K) ∧ h.toFun = compFunc f g}

@[simp]
theorem mem_compSet_iff {A B D : Type*} (C : Set (MultiFunc B D)) (K : Set (MultiFunc A B))
    (h : MultiFunc A D) :
    h ∈ compSet C K ↔
      ∃ (n : ℕ+) (f : (Fin n → B) → D) (g : Fin n → (Fin h.arity → A) → B),
        ⟨n, f⟩ ∈ C ∧ (∀ i, ⟨h.arity, g i⟩ ∈ K) ∧ h.toFun = compFunc f g := Iff.rfl

/-- The $i$-th $n$-ary projection operation $\mathrm{pr}_i^{(n)} \in \mathcal{O}_A^{(n)}$, mapping
$(a_1, \dots, a_n) \mapsto a_i$. -/
def projOp (A : Type*) (n : ℕ+) (i : Fin n) : MultiOp A :=
  ⟨n, fun a ↦ a i⟩

@[simp]
theorem projOp_arity (A : Type*) (n : ℕ+) (i : Fin n) :
    (projOp A n i).arity = n := rfl

@[simp]
theorem projOp_toFun (A : Type*) (n : ℕ+) (i : Fin n) (a : Fin n → A) :
    (projOp A n i).toFun a = a i := rfl

/-- The set $\mathcal{J}_A \subseteq \mathcal{O}_A$ of all projections on $A$. -/
def projections (A : Type*) : Set (MultiOp A) :=
  {f | ∃ i : Fin f.arity, f = projOp A f.arity i}

@[simp]
theorem projOp_mem_projections (A : Type*) (n : ℕ+) (i : Fin n) :
    projOp A n i ∈ projections A :=
  ⟨i, rfl⟩

/-! ### Relations, relational constraints, preservation, and polarities -/

/-- An $m$-ary relation on $A$, i.e., a subset of $A^m$ ($\mathcal{R}_A^{(m)}$). -/
abbrev Rel (A : Type*) (m : ℕ+) := Set (Fin m → A)

/-- A relation of arbitrary positive arity on $A$, representing
$\mathcal{R}_A = \bigcup_{m \in \mathbb{N}_+} \mathcal{R}_A^{(m)}$. -/
@[ext]
structure MultiRel (A : Type*) where
  /-- The positive arity $m \in \mathbb{N}_+$ of the relation. -/
  arity : ℕ+
  /-- The underlying $m$-ary relation on $A$. -/
  rel : Rel A arity

/-- A relational constraint from $A$ to $B$ of positive arity $m \in \mathbb{N}_+$, consisting of
an antecedent relation $R \subseteq A^m$ and a consequent relation $S \subseteq B^m$
($\mathcal{R}_{AB}$). -/
@[ext]
structure RelConstraint (A B : Type*) where
  /-- The common positive arity $m \in \mathbb{N}_+$ of the antecedent and consequent. -/
  arity : ℕ+
  /-- The antecedent relation $R \subseteq A^m$. -/
  antecedent : Rel A arity
  /-- The consequent relation $S \subseteq B^m$. -/
  consequent : Rel B arity

/-- Componentwise application $f(\mathbf{a}_1, \dots, \mathbf{a}_n) \in B^m$ of an $n$-ary function
$f \colon A^n \to B$ to $n$ column tuples $\mathbf{a}_1, \dots, \mathbf{a}_n \in A^m$. -/
def evalMatrix {A B : Type*} {n m : ℕ+} (f : (Fin n → A) → B)
    (cols : Fin n → Fin m → A) : Fin m → B :=
  fun j ↦ f (fun i ↦ cols i j)

@[simp]
theorem evalMatrix_apply {A B : Type*} {n m : ℕ+} (f : (Fin n → A) → B)
    (cols : Fin n → Fin m → A) (j : Fin m) :
    evalMatrix f cols j = f (fun i ↦ cols i j) := rfl

@[simp]
theorem evalMatrix_compFunc {A B D : Type*} {n m k : ℕ+} (f : (Fin n → B) → D)
    (g : Fin n → (Fin m → A) → B) (cols : Fin m → Fin k → A) :
    evalMatrix (compFunc f g) cols = evalMatrix f (fun i ↦ evalMatrix (g i) cols) := rfl

@[simp]
theorem evalMatrix_proj {A : Type*} {n m : ℕ+} (i : Fin n) (cols : Fin n → Fin m → A) :
    evalMatrix (fun a : Fin n → A ↦ a i) cols = cols i := rfl

/-- A function $f \in \mathcal{F}_{AB}^{(n)}$ preserves a relational constraint
$(R, S) \in \mathcal{R}_{AB}^{(m)}$ ($f \triangleright (R, S)$) if for all column tuples
$\mathbf{a}_1, \dots, \mathbf{a}_n \in R$ we have $f(\mathbf{a}_1, \dots, \mathbf{a}_n) \in S$. -/
def Preserves {A B : Type*} (f : MultiFunc A B) (Q : RelConstraint A B) : Prop :=
  ∀ cols : Fin f.arity → Fin Q.arity → A,
    (∀ i, cols i ∈ Q.antecedent) → evalMatrix f.toFun cols ∈ Q.consequent

theorem preserves_iff {A B : Type*} (f : MultiFunc A B) (Q : RelConstraint A B) :
    Preserves f Q ↔
      ∀ cols : Fin f.arity → Fin Q.arity → A,
        (∀ i, cols i ∈ Q.antecedent) → evalMatrix f.toFun cols ∈ Q.consequent := Iff.rfl

theorem preserves_mk_iff {A B : Type*} (f : MultiFunc A B) (m : ℕ+) (R : Rel A m) (S : Rel B m) :
    Preserves f ⟨m, R, S⟩ ↔
      ∀ cols : Fin f.arity → Fin m → A, (∀ i, cols i ∈ R) → evalMatrix f.toFun cols ∈ S :=
  Iff.rfl

/-- An operation $f \in \mathcal{O}_A^{(n)}$ preserves a relation $R \in \mathcal{R}_A^{(m)}$
($f \triangleright R$) if it preserves the diagonal relational constraint $(R, R)$. -/
def PreservesRel {A : Type*} (f : MultiOp A) (R : MultiRel A) : Prop :=
  Preserves f ⟨R.arity, R.rel, R.rel⟩

/-- The polymorphism polarity $\mathrm{Pol}\ \mathcal{Q} \subseteq \mathcal{F}_{AB}$ of a set of
relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$. -/
def pol {A B : Type*} (Q : Set (RelConstraint A B)) : Set (MultiFunc A B) :=
  {f | ∀ c ∈ Q, Preserves f c}

@[simp]
theorem mem_pol_iff {A B : Type*} (Q : Set (RelConstraint A B)) (f : MultiFunc A B) :
    f ∈ pol Q ↔ ∀ c ∈ Q, Preserves f c := Iff.rfl

/-- The invariant constraint polarity $\mathrm{Inv}\ \mathcal{F} \subseteq \mathcal{R}_{AB}$ of a
set of functions $\mathcal{F} \subseteq \mathcal{F}_{AB}$. -/
def inv {A B : Type*} (F : Set (MultiFunc A B)) : Set (RelConstraint A B) :=
  {c | ∀ f ∈ F, Preserves f c}

@[simp]
theorem mem_inv_iff {A B : Type*} (F : Set (MultiFunc A B)) (c : RelConstraint A B) :
    c ∈ inv F ↔ ∀ f ∈ F, Preserves f c := Iff.rfl

/-- The operation polymorphism polarity $\mathrm{Pol}\ \mathcal{R} \subseteq \mathcal{O}_A$ of a
set of relations $\mathcal{R} \subseteq \mathcal{R}_A$. -/
def polRel {A : Type*} (R : Set (MultiRel A)) : Set (MultiOp A) :=
  {f | ∀ r ∈ R, PreservesRel f r}

@[simp]
theorem mem_polRel_iff {A : Type*} (R : Set (MultiRel A)) (f : MultiOp A) :
    f ∈ polRel R ↔ ∀ r ∈ R, PreservesRel f r := Iff.rfl

/-- The invariant relation polarity $\mathrm{Inv}\ \mathcal{F} \subseteq \mathcal{R}_A$ of a set of
operations $\mathcal{F} \subseteq \mathcal{O}_A$. -/
def invRel {A : Type*} (F : Set (MultiOp A)) : Set (MultiRel A) :=
  {r | ∀ f ∈ F, PreservesRel f r}

@[simp]
theorem mem_invRel_iff {A : Type*} (F : Set (MultiOp A)) (r : MultiRel A) :
    r ∈ invRel F ↔ ∀ f ∈ F, PreservesRel f r := Iff.rfl

/-! ### Quaternary analogy relations, analogical classifiers, and derived relations -/

/-- A quaternary relation on $A$ (representing a formal model of analogy $R \subseteq A^4$). -/
abbrev QuatRel (A : Type*) := Rel A 4

/-- Helper constructor for a quadruple $(a, b, c, d) \in A^4$ represented as
`Fin (4 : ℕ+) → A`. -/
def quatTuple {A : Type*} (a b c d : A) : Fin (4 : ℕ+) → A :=
  ![a, b, c, d]

@[simp]
theorem quatTuple_zero {A : Type*} (a b c d : A) : quatTuple a b c d 0 = a := rfl

@[simp]
theorem quatTuple_one {A : Type*} (a b c d : A) : quatTuple a b c d 1 = b := rfl

@[simp]
theorem quatTuple_two {A : Type*} (a b c d : A) : quatTuple a b c d 2 = c := rfl

@[simp]
theorem quatTuple_three {A : Type*} (a b c d : A) : quatTuple a b c d 3 = d := rfl

@[simp]
theorem quatTuple_inj {A : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A} :
    quatTuple a₁ b₁ c₁ d₁ = quatTuple a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Every tuple $t \in A^4$ decomposes as `quatTuple (t 0) (t 1) (t 2) (t 3)`. -/
theorem eq_quatTuple {A : Type*} (t : Fin (4 : ℕ+) → A) :
    t = quatTuple (t 0) (t 1) (t 2) (t 3) := by
  funext (i : Fin 4)
  fin_cases i <;> rfl

/-- Universal quantification over `Fin (4 : ℕ+) → A` reduces to universal quantification over four
elements of $A$. -/
theorem forall_quatTuple {A : Type*} {P : (Fin (4 : ℕ+) → A) → Prop} :
    (∀ t : Fin (4 : ℕ+) → A, P t) ↔ ∀ a b c d : A, P (quatTuple a b c d) :=
  ⟨fun h a b c d ↦ h (quatTuple a b c d),
   fun h t ↦ eq_quatTuple t ▸ h (t 0) (t 1) (t 2) (t 3)⟩

/-- Coordinatewise lifting $R(\mathbf{a}, \mathbf{b}, \mathbf{c}, \mathbf{d})$ of a quaternary
relation $R \subseteq A^4$ to $n$-tuples
$\mathbf{a}, \mathbf{b}, \mathbf{c}, \mathbf{d} \in A^n$. -/
def LiftQuatRel {A : Type*} {n : ℕ+} (R : QuatRel A) (a b c d : Fin n → A) : Prop :=
  ∀ i : Fin n, quatTuple (a i) (b i) (c i) (d i) ∈ R

/-- Solvability $\mathrm{Sol}_S(u, v, w)$ of the analogical equation $S(u, v, w, x)$ in
$x \in B$. -/
def IsSolvable {B : Type*} (S : QuatRel B) (u v w : B) : Prop :=
  ∃ x : B, quatTuple u v w x ∈ S

@[simp]
theorem isSolvable_iff {B : Type*} (S : QuatRel B) (u v w : B) :
    IsSolvable S u v w ↔ ∃ x : B, quatTuple u v w x ∈ S := Iff.rfl

/-- A function $f \colon A^n \to B$ is analogy-preserving relative to $(R, S)$ if for all
$\mathbf{a}, \mathbf{b}, \mathbf{c}, \mathbf{d} \in A^n$, whenever
$R(\mathbf{a}, \mathbf{b}, \mathbf{c}, \mathbf{d})$ holds and
$(f(\mathbf{a}), f(\mathbf{b}), f(\mathbf{c}))$ is solvable in $S$, we have
$(f(\mathbf{a}), f(\mathbf{b}), f(\mathbf{c}), f(\mathbf{d})) \in S$. -/
def IsAnalogyPreserving {A B : Type*} (R : QuatRel A) (S : QuatRel B)
    (f : MultiFunc A B) : Prop :=
  ∀ a b c d : Fin f.arity → A,
    LiftQuatRel R a b c d →
    IsSolvable S (f.toFun a) (f.toFun b) (f.toFun c) →
    quatTuple (f.toFun a) (f.toFun b) (f.toFun c) (f.toFun d) ∈ S

theorem isAnalogyPreserving_iff {A B : Type*} (R : QuatRel A) (S : QuatRel B)
    (f : MultiFunc A B) :
    IsAnalogyPreserving R S f ↔
      ∀ a b c d : Fin f.arity → A,
        LiftQuatRel R a b c d →
        IsSolvable S (f.toFun a) (f.toFun b) (f.toFun c) →
        quatTuple (f.toFun a) (f.toFun b) (f.toFun c) (f.toFun d) ∈ S := Iff.rfl

/-- The class $\mathsf{AP}(R, S) \subseteq \mathcal{F}_{AB}$ of all analogy-preserving functions
(analogical classifiers) relative to $(R, S)$. -/
def analogicalClassifiers {A B : Type*} (R : QuatRel A) (S : QuatRel B) :
    Set (MultiFunc A B) :=
  {f | IsAnalogyPreserving R S f}

@[simp]
theorem mem_analogicalClassifiers_iff {A B : Type*} (R : QuatRel A) (S : QuatRel B)
    (f : MultiFunc A B) :
    f ∈ analogicalClassifiers R S ↔ IsAnalogyPreserving R S f := Iff.rfl

/-- The derived quaternary relation
$S' = S \cup \{(a, b, c, d) \in B^4 \mid \neg \exists x \in B,\ (a, b, c, x) \in S\}$. -/
def derivedRel {B : Type*} (S : QuatRel B) : QuatRel B :=
  S ∪ {t : Fin (4 : ℕ+) → B | ¬ ∃ x : B, quatTuple (t 0) (t 1) (t 2) x ∈ S}

@[simp]
theorem mem_derivedRel_iff {B : Type*} (S : QuatRel B) (t : Fin (4 : ℕ+) → B) :
    t ∈ derivedRel S ↔ t ∈ S ∨ ¬ IsSolvable S (t 0) (t 1) (t 2) := Iff.rfl

@[simp]
theorem quatTuple_mem_derivedRel_iff {B : Type*} (S : QuatRel B) (a b c d : B) :
    quatTuple a b c d ∈ derivedRel S ↔ quatTuple a b c d ∈ S ∨ ¬ IsSolvable S a b c := Iff.rfl

/-- Every relation $S \subseteq B^4$ is contained in its derived relation $S'$. -/
theorem subset_derivedRel {B : Type*} (S : QuatRel B) : S ⊆ derivedRel S :=
  Set.subset_union_left

/-- The quaternary relational constraint $(R, S) \in \mathcal{R}_{AB}^{(4)}$ associated to a pair
of quaternary relations $R \subseteq A^4$ and $S \subseteq B^4$. -/
def constraintOfQuat {A B : Type*} (R : QuatRel A) (S : QuatRel B) : RelConstraint A B :=
  ⟨4, R, S⟩

@[simp]
theorem constraintOfQuat_arity {A B : Type*} (R : QuatRel A) (S : QuatRel B) :
    (constraintOfQuat R S).arity = 4 := rfl

@[simp]
theorem constraintOfQuat_antecedent {A B : Type*} (R : QuatRel A) (S : QuatRel B) :
    (constraintOfQuat R S).antecedent = R := rfl

@[simp]
theorem constraintOfQuat_consequent {A B : Type*} (R : QuatRel A) (S : QuatRel B) :
    (constraintOfQuat R S).consequent = S := rfl

theorem preserves_constraintOfQuat_iff {A B : Type*} (f : MultiFunc A B)
    (R : QuatRel A) (S : QuatRel B) :
    Preserves f (constraintOfQuat R S) ↔
      ∀ cols : Fin f.arity → Fin (4 : ℕ+) → A,
        (∀ i, cols i ∈ R) → evalMatrix f.toFun cols ∈ S :=
  Iff.rfl

end Papers.arxiv_2205_04593
