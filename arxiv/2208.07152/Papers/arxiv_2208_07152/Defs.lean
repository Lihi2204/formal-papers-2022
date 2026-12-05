module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import PaperLib.Order.Lattice.TriangularNormDuality
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Sets.Compacts

/-!
# Core Definitions for t-Normed Integrals on Compacta (`arXiv:2208.07152`)

Shared definitions and basic simp/extensionality API for the formalization of Taras Radul,
*Some remarks on characterization of t-normed integrals on compacta* (`arXiv:2208.07152`,
`2022-08-15`):

- Pointwise t-norm scalar actions `tNormConstMul`, `constInf`, `constMul`, superlevel sets
  `levelSet`, and `[0, 1]`-valued characteristic functions `charFun`.
- Comonotonicity `FunComonotone` (on `X → I`) and `Comonotone` (on `C(X, I)`).
- Upper-semicontinuous normed capacities `USCCapacity` (Definition 1).
- t-normed and Sugeno integrals `tNormIntegral`, `sugenoIntegral`.
- Functional axiom classes `IsNormed`, `IsComonotoneMaxitive`, `IsTHomogeneous`,
  `IsInfHomogeneous`, `IsMulHomogeneous`, `IsJoinHomogeneous`, `InClassT`, `InClassT1`, `InClassB`.
- Upper-envelope test sets `Upsilon` and $(\vee, \cdot)$-subspaces `SupMulSubspace` (Definition 2).
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

/-! ### Pointwise actions, superlevel sets, and characteristic functions -/

section Actions

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise left action $(c_X \ast \varphi)(x) = T(c, \varphi(x))$ of $c \in [0, 1]$ on
$\varphi \in C(X, I)$ via a continuous t-norm $T$. -/
@[expose] def tNormConstMul (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I)
    (φ : C(X, I)) : C(X, I) :=
  ⟨fun x ↦ T c (φ x), hT.comp (continuous_const.prodMk φ.continuous)⟩

lemma tNormConstMul_def (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I)
    (φ : C(X, I)) : tNormConstMul T hT c φ =
      ⟨fun x ↦ T c (φ x), hT.comp (continuous_const.prodMk φ.continuous)⟩ := rfl

@[simp] lemma tNormConstMul_apply (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (c : I) (φ : C(X, I)) (x : X) : tNormConstMul T hT c φ x = T c (φ x) := rfl

@[simp] lemma coe_tNormConstMul (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (c : I) (φ : C(X, I)) : ⇑(tNormConstMul T hT c φ) = fun x ↦ T c (φ x) := rfl

/-- Pointwise minimum $c_X \wedge \varphi$ of $c \in [0, 1]$ and $\varphi \in C(X, I)$. -/
@[expose] def constInf (c : I) (φ : C(X, I)) : C(X, I) := ContinuousMap.const X c ⊓ φ

lemma constInf_def (c : I) (φ : C(X, I)) : constInf c φ = ContinuousMap.const X c ⊓ φ := rfl

@[simp] lemma constInf_apply (c : I) (φ : C(X, I)) (x : X) : constInf c φ x = c ⊓ φ x := rfl

@[simp] lemma tNormConstMul_godel (hT : Continuous fun p : I × I ↦ TNorm.godel p.1 p.2)
    (c : I) (φ : C(X, I)) : tNormConstMul TNorm.godel hT c φ = constInf c φ := by ext x; rfl

/-- Pointwise product $c_X \cdot \varphi$ of $c \in [0, 1]$ and $\varphi \in C(X, I)$. -/
@[expose] def constMul (c : I) (φ : C(X, I)) : C(X, I) :=
  ⟨fun x ↦ c * φ x, Continuous.subtype_mk (continuous_const.mul φ.continuous.subtype_val) _⟩

lemma constMul_def (c : I) (φ : C(X, I)) : constMul c φ =
    ⟨fun x ↦ c * φ x, Continuous.subtype_mk (continuous_const.mul φ.continuous.subtype_val) _⟩ :=
  rfl

@[simp] lemma constMul_apply (c : I) (φ : C(X, I)) (x : X) : constMul c φ x = c * φ x := rfl

@[simp] lemma tNormConstMul_product (hT : Continuous fun p : I × I ↦ TNorm.product p.1 p.2)
    (c : I) (φ : C(X, I)) : tNormConstMul TNorm.product hT c φ = constMul c φ := by ext x; rfl

/-- Closed superlevel set $\varphi_t = \varphi^{-1}([t, 1])$ of $\varphi \in C(X, I)$ at threshold
$t \in [0, 1]$. -/
@[expose] def levelSet (φ : C(X, I)) (t : I) : Closeds X :=
  ⟨φ ⁻¹' Ici t, isClosed_Ici.preimage φ.continuous⟩

lemma levelSet_def (φ : C(X, I)) (t : I) :
    levelSet φ t = ⟨φ ⁻¹' Ici t, isClosed_Ici.preimage φ.continuous⟩ := rfl

@[simp] lemma coe_levelSet (φ : C(X, I)) (t : I) : (levelSet φ t : Set X) = φ ⁻¹' Ici t := rfl

@[simp] lemma mem_levelSet_iff {φ : C(X, I)} {t : I} {x : X} :
    x ∈ levelSet φ t ↔ t ≤ φ x := Iff.rfl

/-- `[0, 1]`-valued characteristic function $\chi_A : X \to [0, 1]$ of a subset $A \subseteq X$. -/
@[expose] noncomputable def charFun {Y : Type*} (A : Set Y) : Y → I :=
  A.indicator (fun _ ↦ 1)

lemma charFun_def {Y : Type*} (A : Set Y) : charFun A = A.indicator (fun _ ↦ 1) := rfl

@[simp] lemma charFun_apply {Y : Type*} (A : Set Y) (x : Y) [Decidable (x ∈ A)] :
    charFun A x = if x ∈ A then 1 else 0 := by
  classical simp [charFun, Set.indicator]

end Actions

/-! ### Comonotone functions -/

section Comonotone

/-- Two functions $\varphi, \psi : X \to [0, 1]$ are comonotone (equiordered) if
$(\varphi(x_1) - \varphi(x_2)) \cdot (\psi(x_1) - \psi(x_2)) \ge 0$ for all $x_1, x_2 \in X$. -/
@[expose] def FunComonotone {X : Type*} (φ ψ : X → I) : Prop :=
  ∀ x₁ x₂ : X, 0 ≤ ((φ x₁ : ℝ) - φ x₂) * ((ψ x₁ : ℝ) - ψ x₂)

lemma funComonotone_def {X : Type*} (φ ψ : X → I) :
    FunComonotone φ ψ ↔ ∀ x₁ x₂ : X, 0 ≤ ((φ x₁ : ℝ) - φ x₂) * ((ψ x₁ : ℝ) - ψ x₂) := Iff.rfl

/-- Two continuous maps $\varphi, \psi \in C(X, I)$ are comonotone if their underlying functions
are comonotone. -/
@[expose] def Comonotone {X : Type*} [TopologicalSpace X] (φ ψ : C(X, I)) : Prop :=
  FunComonotone φ ψ

lemma comonotone_def {X : Type*} [TopologicalSpace X] (φ ψ : C(X, I)) :
    Comonotone φ ψ ↔ FunComonotone φ ψ := Iff.rfl

lemma comonotone_iff {X : Type*} [TopologicalSpace X] {φ ψ : C(X, I)} :
    Comonotone φ ψ ↔ ∀ x₁ x₂ : X, 0 ≤ ((φ x₁ : ℝ) - φ x₂) * ((ψ x₁ : ℝ) - ψ x₂) := Iff.rfl

end Comonotone

/-! ### Upper-semicontinuous capacities (Definition 1) and t-normed integrals -/

section Capacities

/-- An upper-semicontinuous capacity $\nu : \mathcal{F}(X) \to [0, 1]$ on a $T_2$ space $X$,
normalized by $\nu(X) = 1$ and $\nu(\emptyset) = 0$, monotone under inclusion, and outer-regular
with respect to open neighborhoods and compact subsets (Definition 1). -/
structure USCCapacity (X : Type*) [TopologicalSpace X] [T2Space X] where
  /-- Underlying set function on closed subsets of $X$. -/
  toFun : Closeds X → I
  /-- Normalization on the whole space: $\nu(X) = 1$. -/
  map_top' : toFun ⊤ = 1
  /-- Normalization on the empty set: $\nu(\emptyset) = 0$. -/
  map_bot' : toFun ⊥ = 0
  /-- Monotonicity with respect to inclusion of closed sets. -/
  mono' : Monotone toFun
  /-- Upper-semicontinuity: if $\nu(F) < a$, some open $O \supseteq F$ satisfies $\nu(B) < a$ for
  every compact $B \subseteq O$. -/
  upperSemicontinuous' :
    ∀ (F : Closeds X) (a : I), toFun F < a →
      ∃ O : Opens X, (F : Set X) ⊆ O ∧ ∀ B : Compacts X, (B : Set X) ⊆ O → toFun B.toCloseds < a

namespace USCCapacity
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- `FunLike` instance coercing an upper-semicontinuous capacity to a map `Closeds X → I`. -/
instance instFunLike : FunLike (USCCapacity X) (Closeds X) I where
  coe ν := ν.toFun
  coe_injective ν₁ ν₂ h := by cases ν₁; cases ν₂; congr

@[simp] lemma toFun_eq_coe (ν : USCCapacity X) : ν.toFun = ⇑ν := rfl

/-- Two upper-semicontinuous capacities are equal iff they agree on every closed subset of $X$. -/
@[ext] lemma ext {ν₁ ν₂ : USCCapacity X} (h : ∀ F : Closeds X, ν₁ F = ν₂ F) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

@[simp] lemma map_top (ν : USCCapacity X) : ν ⊤ = 1 := ν.map_top'
@[simp] lemma map_bot (ν : USCCapacity X) : ν ⊥ = 0 := ν.map_bot'
lemma mono (ν : USCCapacity X) : Monotone ν := ν.mono'
lemma upperSemicontinuous (ν : USCCapacity X) (F : Closeds X) (a : I) (h : ν F < a) :
    ∃ O : Opens X, (F : Set X) ⊆ O ∧ ∀ B : Compacts X, (B : Set X) ⊆ O → ν B.toCloseds < a :=
  ν.upperSemicontinuous' F a h

end USCCapacity

/-- The t-normed integral $\int_X^{\vee\ast} f\,d\nu = \sup_{t \in [0, 1]} T(\nu(f_t), t)$ of a
continuous function $f \in C(X, I)$ with respect to an upper-semicontinuous capacity $\nu$ and a
t-norm $T$. -/
@[expose] noncomputable def tNormIntegral {X : Type*} [TopologicalSpace X] [T2Space X]
    (T : TNorm) (ν : USCCapacity X) (f : C(X, I)) : I :=
  sSup (range fun t : I ↦ T (ν (levelSet f t)) t)

lemma tNormIntegral_def {X : Type*} [TopologicalSpace X] [T2Space X]
    (T : TNorm) (ν : USCCapacity X) (f : C(X, I)) :
    tNormIntegral T ν f = sSup (range fun t : I ↦ T (ν (levelSet f t)) t) := rfl

/-- The Sugeno integral $\int_X^{\vee\wedge} f\,d\nu = \sup_{t \in [0, 1]} (\nu(f_t) \wedge t)$,
obtained by specializing `tNormIntegral` to the Gödel (minimum) t-norm. -/
@[expose] noncomputable def sugenoIntegral {X : Type*} [TopologicalSpace X] [T2Space X]
    (ν : USCCapacity X) (f : C(X, I)) : I :=
  tNormIntegral TNorm.godel ν f

lemma sugenoIntegral_def {X : Type*} [TopologicalSpace X] [T2Space X]
    (ν : USCCapacity X) (f : C(X, I)) :
    sugenoIntegral ν f = tNormIntegral TNorm.godel ν f := rfl

end Capacities

/-! ### Functional axiom classes and upper-envelope sets -/

section FunctionalClasses

variable {X : Type*} [TopologicalSpace X]

/-- A functional $\mu : C(X, I) \to I$ is normed if $\mu(1_X) = 1$. -/
@[expose] def IsNormed (μ : C(X, I) → I) : Prop := μ 1 = 1
@[simp] lemma isNormed_iff {μ : C(X, I) → I} : IsNormed μ ↔ μ 1 = 1 := Iff.rfl

/-- A functional $\mu : C(X, I) \to I$ is comonotonically maxitive if
$\mu(\varphi \vee \psi) = \mu(\varphi) \vee \mu(\psi)$ for all comonotone $\varphi, \psi$. -/
@[expose] def IsComonotoneMaxitive (μ : C(X, I) → I) : Prop :=
  ∀ ⦃φ ψ : C(X, I)⦄, Comonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ
@[simp] lemma isComonotoneMaxitive_iff {μ : C(X, I) → I} :
    IsComonotoneMaxitive μ ↔ ∀ ⦃φ ψ : C(X, I)⦄, Comonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ := Iff.rfl

/-- A functional $\mu : C(X, I) \to I$ is $T$-homogeneous with respect to a continuous t-norm $T$
if $\mu(c_X \ast \varphi) = T(c, \mu(\varphi))$ for all $c \in [0, 1]$ and $\varphi \in C(X, I)$. -/
@[expose] def IsTHomogeneous (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (μ : C(X, I) → I) : Prop :=
  ∀ (c : I) (φ : C(X, I)), μ (tNormConstMul T hT c φ) = T c (μ φ)
@[simp] lemma isTHomogeneous_iff {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} :
    IsTHomogeneous T hT μ ↔ ∀ (c : I) (φ : C(X, I)), μ (tNormConstMul T hT c φ) = T c (μ φ) :=
  Iff.rfl

/-- A functional $\mu : C(X, I) \to I$ is $\wedge$-homogeneous if
$\mu(c_X \wedge \varphi) = c \wedge \mu(\varphi)$ for all $c \in [0, 1]$ and $\varphi$. -/
@[expose] def IsInfHomogeneous (μ : C(X, I) → I) : Prop :=
  ∀ (c : I) (φ : C(X, I)), μ (constInf c φ) = c ⊓ μ φ
@[simp] lemma isInfHomogeneous_iff {μ : C(X, I) → I} :
    IsInfHomogeneous μ ↔ ∀ (c : I) (φ : C(X, I)), μ (constInf c φ) = c ⊓ μ φ := Iff.rfl

/-- A functional $\mu : C(X, I) \to I$ is $\cdot$-homogeneous if
$\mu(c_X \cdot \varphi) = c \cdot \mu(\varphi)$ for all $c \in [0, 1]$ and $\varphi$. -/
@[expose] def IsMulHomogeneous (μ : C(X, I) → I) : Prop :=
  ∀ (c : I) (φ : C(X, I)), μ (constMul c φ) = c * μ φ
@[simp] lemma isMulHomogeneous_iff {μ : C(X, I) → I} :
    IsMulHomogeneous μ ↔ ∀ (c : I) (φ : C(X, I)), μ (constMul c φ) = c * μ φ := Iff.rfl

/-- A functional $\mu : C(X, I) \to I$ is $\vee$-homogeneous if
$\mu(c_X \vee \varphi) = c \vee \mu(\varphi)$ for all $c \in [0, 1]$ and $\varphi$. -/
@[expose] def IsJoinHomogeneous (μ : C(X, I) → I) : Prop :=
  ∀ (c : I) (φ : C(X, I)), μ (ContinuousMap.const X c ⊔ φ) = c ⊔ μ φ
@[simp] lemma isJoinHomogeneous_iff {μ : C(X, I) → I} :
    IsJoinHomogeneous μ ↔ ∀ (c : I) (φ : C(X, I)), μ (ContinuousMap.const X c ⊔ φ) = c ⊔ μ φ :=
  Iff.rfl

/-- Class $\mathcal{T}^\ast(X)$ of normed, monotone, comonotonically maxitive, $T$-homogeneous
functionals on $C(X, I)$. -/
@[expose] def InClassT (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (μ : C(X, I) → I) : Prop :=
  IsNormed μ ∧ Monotone μ ∧ IsComonotoneMaxitive μ ∧ IsTHomogeneous T hT μ
@[simp] lemma inClassT_iff {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} : InClassT T hT μ ↔
      IsNormed μ ∧ Monotone μ ∧ IsComonotoneMaxitive μ ∧ IsTHomogeneous T hT μ := Iff.rfl

/-- Class $\mathcal{T}_1^\ast(X)$ of monotone, $\vee$-homogeneous, $T$-homogeneous functionals on
$C(X, I)$. -/
@[expose] def InClassT1 (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (μ : C(X, I) → I) : Prop :=
  Monotone μ ∧ IsJoinHomogeneous μ ∧ IsTHomogeneous T hT μ
@[simp] lemma inClassT1_iff {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} :
    InClassT1 T hT μ ↔ Monotone μ ∧ IsJoinHomogeneous μ ∧ IsTHomogeneous T hT μ := Iff.rfl

/-- Class $\mathcal{B}$ of normed, comonotonically maxitive, $T$-homogeneous functionals on
$C(X, I)$ (omitting global monotonicity). -/
@[expose] def InClassB (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (μ : C(X, I) → I) : Prop :=
  IsNormed μ ∧ IsComonotoneMaxitive μ ∧ IsTHomogeneous T hT μ
@[simp] lemma inClassB_iff {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} :
    InClassB T hT μ ↔ IsNormed μ ∧ IsComonotoneMaxitive μ ∧ IsTHomogeneous T hT μ := Iff.rfl

/-- The set $\Upsilon_A = \{\varphi \in C(X, I) \mid \forall a \in A,\ \varphi(a) = 1\}$ of
continuous $[0, 1]$-valued functions identically equal to $1$ on $A \subseteq X$. -/
@[expose] def Upsilon (A : Set X) : Set C(X, I) := {φ | ∀ a ∈ A, φ a = 1}
lemma Upsilon_def (A : Set X) : Upsilon A = {φ : C(X, I) | ∀ a ∈ A, φ a = 1} := rfl
@[simp] lemma mem_Upsilon_iff {A : Set X} {φ : C(X, I)} :
    φ ∈ Upsilon A ↔ ∀ a ∈ A, φ a = 1 := Iff.rfl

end FunctionalClasses

/-! ### $(\vee, \cdot)$-subspaces of $C(X, I)$ (Definition 2) -/

/-- A $(\vee, \cdot)$-subspace of $C(X, I)$: a subset containing all constant functions and closed
under taking pointwise suprema with constants and pointwise multiplication by scalars in
$[0, 1]$ (Definition 2). -/
structure SupMulSubspace (X : Type*) [TopologicalSpace X] where
  /-- Underlying set of continuous functions in $C(X, I)$. -/
  carrier : Set C(X, I)
  /-- Containment of all constant functions $c_X$ for $c \in [0, 1]$. -/
  const_mem' : ∀ c : I, ContinuousMap.const X c ∈ carrier
  /-- Closure under pointwise suprema $c_X \vee \psi$ for $c \in [0, 1]$ and $\psi$ in the
  subspace. -/
  const_sup_mem' : ∀ c : I, ∀ ⦃ψ : C(X, I)⦄, ψ ∈ carrier → ContinuousMap.const X c ⊔ ψ ∈ carrier
  /-- Closure under pointwise scalar multiplication $c_X \cdot \psi$ for $c \in [0, 1]$ and
  $\psi$ in the subspace. -/
  constMul_mem' : ∀ c : I, ∀ ⦃ψ : C(X, I)⦄, ψ ∈ carrier → constMul c ψ ∈ carrier

namespace SupMulSubspace
variable {X : Type*} [TopologicalSpace X]

/-- `SetLike` instance coercing a `SupMulSubspace X` to its underlying set in $C(X, I)$. -/
instance instSetLike : SetLike (SupMulSubspace X) C(X, I) where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `SupMulSubspace X` by inclusion of carriers. -/
instance instPartialOrder : PartialOrder (SupMulSubspace X) :=
  .ofSetLike (SupMulSubspace X)

/-- Extensionality for $(\vee, \cdot)$-subspaces: two subspaces are equal iff they have the same
elements. -/
@[ext] lemma ext {A B : SupMulSubspace X} (h : ∀ φ : C(X, I), φ ∈ A ↔ φ ∈ B) : A = B :=
  SetLike.ext h

/-- Definitional inclusion order on `SupMulSubspace X`. -/
lemma le_def {A B : SupMulSubspace X} : A ≤ B ↔ (A : Set C(X, I)) ⊆ B := Iff.rfl

@[simp] lemma mem_carrier {A : SupMulSubspace X} {φ : C(X, I)} : φ ∈ A.carrier ↔ φ ∈ A := Iff.rfl
@[simp] lemma const_mem (A : SupMulSubspace X) (c : I) : ContinuousMap.const X c ∈ A :=
  A.const_mem' c
@[simp] lemma const_sup_mem (A : SupMulSubspace X) (c : I) {ψ : C(X, I)} (hψ : ψ ∈ A) :
    ContinuousMap.const X c ⊔ ψ ∈ A := A.const_sup_mem' c hψ
@[simp] lemma constMul_mem (A : SupMulSubspace X) (c : I) {ψ : C(X, I)} (hψ : ψ ∈ A) :
    constMul c ψ ∈ A := A.constMul_mem' c hψ
@[simp] lemma one_mem (A : SupMulSubspace X) : (1 : C(X, I)) ∈ A := A.const_mem 1
@[simp] lemma zero_mem (A : SupMulSubspace X) : (0 : C(X, I)) ∈ A := A.const_mem 0

end SupMulSubspace

end Papers.arxiv_2208_07152
