module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugba Pakel, Tugce Pekacar Calci, Sait
   Halicioglu, Abdullah Harmanci, Burcu Ungor, "The Natural partial order on modules",
   arXiv:2210.00456, https://arxiv.org/abs/2210.00456. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.SimpleModule.DuoModule
public import PaperLib.RingTheory.SimpleRing.JordanPrime
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Core Definitions for the Natural Partial Order on Modules

Core definitions, bimodule pairings, annihilators, regularity notions, semigroup/ring/module
partial orders (`mitschLE`, `ringMitschLE`, `drazinRingMitschLE`, `rickartMinusLE`, `minusLE`,
`jonesLE`, `directSumLE`, `spaceLE`), duo and $1$-epi-retractable predicates, the standard
Morita context (`Algebra.MoritaPairing`), and the Higgins semigroup ring (`MitJonSemigroup`,
`MitJonRing`) for *The Natural partial order on modules* (`arXiv:2210.00456`).
-/

public section

namespace Papers.arxiv_2210_00456

section SemigroupOrders

variable {𝒮 : Type*} [Semigroup 𝒮]

/-- An element $a$ of a semigroup $\mathcal{S}$ is Hartwig plus-below $b$ ($a \le^+ b$) if
there is a reflexive inverse $a^+$ of $a$ satisfying $a^+ a = a^+ b$ and $a a^+ = b a^+$. -/
@[expose]
def semigroupPlusLE (a b : 𝒮) : Prop :=
  ∃ p : 𝒮, IsSemigroupInverse a p ∧ p * a = p * b ∧ a * p = b * p

/-- Definitional unfolding of `semigroupPlusLE`. -/
lemma semigroupPlusLE_def (a b : 𝒮) :
    semigroupPlusLE a b =
      (∃ p : 𝒮, IsSemigroupInverse a p ∧ p * a = p * b ∧ a * p = b * p) := rfl

/-- Characterization of `semigroupPlusLE`. -/
lemma semigroupPlusLE_iff {a b : 𝒮} :
    semigroupPlusLE a b ↔ ∃ p : 𝒮, IsSemigroupInverse a p ∧ p * a = p * b ∧ a * p = b * p :=
  Iff.rfl

/-- An element $a$ of a semigroup $\mathcal{S}$ is Hartwig minus-below $b$ ($a \le^- b$) if
there is an inner inverse $a^-$ of $a$ satisfying $a^- a = a^- b$ and $a a^- = b a^-$. -/
@[expose]
def semigroupMinusLE (a b : 𝒮) : Prop :=
  ∃ y : 𝒮, IsInnerInverse a y ∧ y * a = y * b ∧ a * y = b * y

/-- Definitional unfolding of `semigroupMinusLE`. -/
lemma semigroupMinusLE_def (a b : 𝒮) :
    semigroupMinusLE a b = (∃ y : 𝒮, IsInnerInverse a y ∧ y * a = y * b ∧ a * y = b * y) := rfl

/-- Characterization of `semigroupMinusLE`. -/
lemma semigroupMinusLE_iff {a b : 𝒮} :
    semigroupMinusLE a b ↔ ∃ y : 𝒮, IsInnerInverse a y ∧ y * a = y * b ∧ a * y = b * y :=
  Iff.rfl

end SemigroupOrders

section SemigroupMitschDefs

variable {𝒮 : Type*} [Semigroup 𝒮]

/-- Mitsch's natural partial order on an arbitrary semigroup $\mathcal{S}$: $a \le_M b$ if
there exist $x, y \in \mathcal{S}^1$ with $a = x b = b y$ and $x a = a$. -/
@[expose]
def semigroupMitschLE (a b : 𝒮) : Prop :=
  ∃ x y : WithOne 𝒮, (a : WithOne 𝒮) = x * b ∧ (a : WithOne 𝒮) = b * y ∧ x * a = a

/-- Definitional unfolding of `semigroupMitschLE`. -/
lemma semigroupMitschLE_def (a b : 𝒮) :
    semigroupMitschLE a b =
      (∃ x y : WithOne 𝒮, (a : WithOne 𝒮) = x * b ∧ (a : WithOne 𝒮) = b * y ∧ x * a = a) := rfl

/-- Characterization of `semigroupMitschLE`. -/
lemma semigroupMitschLE_iff {a b : 𝒮} :
    semigroupMitschLE a b ↔
      ∃ x y : WithOne 𝒮, (a : WithOne 𝒮) = x * b ∧ (a : WithOne 𝒮) = b * y ∧ x * a = a :=
  Iff.rfl

end SemigroupMitschDefs

section EndOpSelf

/-- Canonical ring isomorphism $\mathrm{End}_R(R_R) \simeq+* R$ mapping $f \mapsto f(1)$. -/
@[expose]
def endOpSelfRingEquiv (R : Type*) [Semiring R] : Module.End Rᵐᵒᵖ R ≃+* R where
  toFun f := f 1
  invFun r := LinearMap.mulLeft Rᵐᵒᵖ r
  left_inv f := LinearMap.ext fun x ↦ by
    change (f 1) * x = f x
    calc
      (f 1) * x = MulOpposite.op x • f 1 := rfl
      _ = f (MulOpposite.op x • 1) := (map_smul f (MulOpposite.op x) 1).symm
      _ = f x := by simp
  right_inv r := mul_one r
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    calc
      f (g 1) = f (MulOpposite.op (g 1) • 1) := by simp
      _ = MulOpposite.op (g 1) • f 1 := map_smul f (MulOpposite.op (g 1)) 1
      _ = f 1 * g 1 := rfl
  map_add' _ _ := rfl

/-- Evaluation of `endOpSelfRingEquiv`. -/
@[simp, grind =]
theorem endOpSelfRingEquiv_apply {R : Type*} [Semiring R] (f : Module.End Rᵐᵒᵖ R) :
    endOpSelfRingEquiv R f = f 1 := rfl

/-- Evaluation of the inverse of `endOpSelfRingEquiv`. -/
@[simp, grind =]
theorem endOpSelfRingEquiv_symm_apply {R : Type*} [Semiring R] (r x : R) :
    (endOpSelfRingEquiv R).symm r x = r * x := rfl

/-- Action of an endomorphism $f \in \mathrm{End}_R(R_R)$ via `endOpSelfRingEquiv`. -/
theorem end_apply_self {R : Type*} [Semiring R] (f : Module.End Rᵐᵒᵖ R) (x : R) :
    f x = endOpSelfRingEquiv R f * x := by
  have h := DFunLike.congr_fun ((endOpSelfRingEquiv R).left_inv f) x
  simpa using h.symm

end EndOpSelf

section BimoduleSetting

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The right $(S, R)$-endomorphism $m \varphi \in \mathrm{End}_R(M)$ given by
$(m \varphi)(x) = m \cdot \varphi(x)$ for $m \in M$ and $\varphi \in M^*$. -/
@[expose]
def rankOneEnd (m : M) (φ : M →ₗ[Rᵐᵒᵖ] R) : Module.End Rᵐᵒᵖ M where
  toFun x := MulOpposite.op (φ x) • m
  map_add' x y := by rw [map_add, MulOpposite.op_add, add_smul]
  map_smul' r x := by
    rw [map_smul, RingHom.id_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul,
      MulOpposite.op_unop, mul_smul]

/-- Evaluation formula for `rankOneEnd`. -/
@[simp, grind =]
theorem rankOneEnd_apply (m : M) (φ : M →ₗ[Rᵐᵒᵖ] R) (x : M) :
    rankOneEnd m φ x = MulOpposite.op (φ x) • m := rfl

/-- Left linearity in $m$ of `rankOneEnd`: $(m_1 + m_2) \varphi = m_1 \varphi + m_2 \varphi$. -/
@[simp]
theorem rankOneEnd_add_left (m₁ m₂ : M) (φ : M →ₗ[Rᵐᵒᵖ] R) :
    rankOneEnd (m₁ + m₂) φ = rankOneEnd m₁ φ + rankOneEnd m₂ φ := by
  ext x; simp [smul_add]

/-- Negation on $m$ in `rankOneEnd`: $(-m)\varphi = -(m\varphi)$. -/
@[simp]
theorem rankOneEnd_neg_left (m : M) (φ : M →ₗ[Rᵐᵒᵖ] R) :
    rankOneEnd (-m) φ = -rankOneEnd m φ := by
  ext x; simp [smul_neg]

/-- Zero vector in `rankOneEnd`: $0\varphi = 0$. -/
@[simp]
theorem rankOneEnd_zero_left (φ : M →ₗ[Rᵐᵒᵖ] R) :
    rankOneEnd (0 : M) φ = 0 := by
  ext x; simp

/-- Zero functional in `rankOneEnd`: $m \cdot 0 = 0$. -/
@[simp]
theorem rankOneEnd_zero_right (m : M) :
    rankOneEnd m (0 : M →ₗ[Rᵐᵒᵖ] R) = 0 := by
  ext x; simp

/-- Multiplication by a left $S$-endomorphism on `rankOneEnd`:
$s \cdot (m \varphi) = (s m)\varphi$. -/
@[simp]
theorem end_mul_rankOneEnd (s : Module.End Rᵐᵒᵖ M) (m : M) (φ : M →ₗ[Rᵐᵒᵖ] R) :
    s * rankOneEnd m φ = rankOneEnd (s m) φ := by
  ext x
  change s (MulOpposite.op (φ x) • m) = MulOpposite.op (φ x) • s m
  exact map_smul s (MulOpposite.op (φ x)) m

/-- Precomposition by a left $S$-endomorphism on `rankOneEnd`:
$(m \varphi) \cdot s = m (\varphi \circ s)$. -/
@[simp]
theorem rankOneEnd_mul_end (m : M) (φ : M →ₗ[Rᵐᵒᵖ] R) (s : Module.End Rᵐᵒᵖ M) :
    rankOneEnd m φ * s = rankOneEnd m (φ.comp s) := rfl

section Annihilators

variable (R)

/-- Left annihilator $l_S(m) = \{f \in S \mid f(m) = 0\}$ of $m \in M$ in $S = \mathrm{End}_R(M)$,
as a left ideal of $S$. -/
@[expose]
def leftAnnihilator (m : M) : Ideal (Module.End Rᵐᵒᵖ M) where
  carrier := { f : Module.End Rᵐᵒᵖ M | f m = 0 }
  zero_mem' := rfl
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' s f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    change s (f m) = 0
    rw [hf, map_zero]

/-- Left annihilator $l_S(T) = \{f \in S \mid \forall m \in T,\, f(m) = 0\}$ of a subset
$T \subseteq M$. -/
@[expose]
def leftAnnihilatorSet (T : Set M) : Ideal (Module.End Rᵐᵒᵖ M) where
  carrier := { f : Module.End Rᵐᵒᵖ M | ∀ m ∈ T, f m = 0 }
  zero_mem' _ _ := rfl
  add_mem' ha hb m hm := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at ha hb ⊢
    rw [ha m hm, hb m hm, add_zero]
  smul_mem' s f hf m hm := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    change s (f m) = 0
    rw [hf m hm, map_zero]

/-- Right annihilator $r_R(m) = \{r \in R \mid m \cdot r = 0\}$ of $m \in M$ in $R$, as a right
ideal of $R$. -/
@[expose]
def rightAnnihilator (m : M) : Submodule Rᵐᵒᵖ R where
  carrier := { r : R | MulOpposite.op r • m = 0 }
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, MulOpposite.op_add, add_smul] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' s r hr := by
    simp only [Set.mem_ofPred_eq] at hr ⊢
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, mul_smul, hr, smul_zero]

/-- Right annihilator $r_R(T) = \{r \in R \mid \forall m \in T,\, m \cdot r = 0\}$ of a subset
$T \subseteq M$. -/
@[expose]
def rightAnnihilatorSet (T : Set M) : Submodule Rᵐᵒᵖ R where
  carrier := { r : R | ∀ m ∈ T, MulOpposite.op r • m = 0 }
  zero_mem' _ _ := by simp
  add_mem' ha hb m hm := by
    simp only [Set.mem_ofPred_eq, MulOpposite.op_add, add_smul] at ha hb ⊢
    rw [ha m hm, hb m hm, add_zero]
  smul_mem' s r hr m hm := by
    simp only [Set.mem_ofPred_eq] at hr ⊢
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, mul_smul, hr m hm, smul_zero]

end Annihilators

/-- Membership in `leftAnnihilator R m`. -/
@[simp, grind =]
theorem mem_leftAnnihilator_iff {m : M} {f : Module.End Rᵐᵒᵖ M} :
    f ∈ leftAnnihilator R m ↔ f m = 0 := Iff.rfl

/-- Membership in `leftAnnihilatorSet R T`. -/
@[simp, grind =]
theorem mem_leftAnnihilatorSet_iff {T : Set M} {f : Module.End Rᵐᵒᵖ M} :
    f ∈ leftAnnihilatorSet R T ↔ ∀ m ∈ T, f m = 0 := Iff.rfl

/-- Membership in `rightAnnihilator R m`. -/
@[simp, grind =]
theorem mem_rightAnnihilator_iff {m : M} {r : R} :
    r ∈ rightAnnihilator R m ↔ MulOpposite.op r • m = 0 := Iff.rfl

/-- Membership in `rightAnnihilatorSet R T`. -/
@[simp, grind =]
theorem mem_rightAnnihilatorSet_iff {T : Set M} {r : R} :
    r ∈ rightAnnihilatorSet R T ↔ ∀ m ∈ T, MulOpposite.op r • m = 0 := Iff.rfl

/-- Scoped right $\mathrm{End}_R(M)$-scalar action on $M^* = \mathrm{Hom}_R(M, R)$ given by
precomposition $(\varphi \cdot s)(x) = \varphi(s x)$. -/
scoped instance instSMulEndOpDual :
    SMul (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ (M →ₗ[Rᵐᵒᵖ] R) where
  smul s φ := φ.comp s.unop

/-- Scoped right $\mathrm{End}_R(M)$-module structure on $M^* = \mathrm{Hom}_R(M, R)$ given by
precomposition $(\varphi \cdot s)(x) = \varphi(s x)$. -/
scoped instance instModuleEndOpDual :
    Module (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ (M →ₗ[Rᵐᵒᵖ] R) where
  smul s φ := φ.comp s.unop
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul s t φ := by
    ext x
    change φ (s.unop x + t.unop x) = φ (s.unop x) + φ (t.unop x)
    exact map_add φ _ _
  zero_smul φ := by
    ext x
    change φ 0 = 0
    exact map_zero φ

/-- Evaluation of the right action of $S$ on $M^*$. -/
@[simp, grind =]
theorem op_smul_dual_apply (s : Module.End Rᵐᵒᵖ M) (φ : M →ₗ[Rᵐᵒᵖ] R) (x : M) :
    (MulOpposite.op s • φ) x = φ (s x) := rfl

/-- Left $R$-action and right $S$-action commute on $M^*$, making ${}_R (M^*)_S$ a bimodule. -/
scoped instance instSMulCommClassDual :
    SMulCommClass R (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ (M →ₗ[Rᵐᵒᵖ] R) where
  smul_comm _ _ _ := rfl

end BimoduleSetting

section Regularity

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

section Defs

variable (R)

/-- An element $m \in M$ is Zelmanowitz regular if there exists $\varphi \in M^*$ such that
$m \cdot \varphi(m) = m$. -/
@[expose]
def IsZelmanowitzRegular (m : M) : Prop :=
  ∃ φ : M →ₗ[Rᵐᵒᵖ] R, MulOpposite.op (φ m) • m = m

end Defs

/-- Definitional unfolding of `IsZelmanowitzRegular`. -/
lemma isZelmanowitzRegular_def (m : M) :
    IsZelmanowitzRegular R m = (∃ φ : M →ₗ[Rᵐᵒᵖ] R, MulOpposite.op (φ m) • m = m) := rfl

/-- Characterization of `IsZelmanowitzRegular`. -/
lemma isZelmanowitzRegular_iff {m : M} :
    IsZelmanowitzRegular R m ↔ ∃ φ : M →ₗ[Rᵐᵒᵖ] R, MulOpposite.op (φ m) • m = m :=
  Iff.rfl

end Regularity

/-- A right $R$-module $M$ is regular (in the sense of Zelmanowitz) if every element of $M$ is
Zelmanowitz regular. -/
@[expose]
def IsRegularModule (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ m : M, IsZelmanowitzRegular R m

/-- Definitional unfolding of `IsRegularModule`. -/
lemma isRegularModule_def (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsRegularModule R M = (∀ m : M, IsZelmanowitzRegular R m) := rfl

/-- Characterization of `IsRegularModule`. -/
@[simp, grind =]
theorem isRegularModule_iff (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsRegularModule R M ↔ ∀ m : M, IsZelmanowitzRegular R m := Iff.rfl

section RingOrders

variable {R : Type*} [Ring R]

/-- The Mitsch order on a ring $R$: $a \le_M b$ if there exist $x, y \in R$ such that
$a = x b = b y$ and $a = x a$. -/
@[expose]
def ringMitschLE (a b : R) : Prop :=
  ∃ x y : R, a = x * b ∧ a = b * y ∧ a = x * a

/-- Definitional unfolding of `ringMitschLE`. -/
lemma ringMitschLE_def (a b : R) :
    ringMitschLE a b = (∃ x y : R, a = x * b ∧ a = b * y ∧ a = x * a) := rfl

/-- Characterization of `ringMitschLE`. -/
lemma ringMitschLE_iff {a b : R} :
    ringMitschLE a b ↔ ∃ x y : R, a = x * b ∧ a = b * y ∧ a = x * a := Iff.rfl

/-- Drazin's formulation of the natural partial order on a ring $R$: either $x = y$, or there
exist $p, q \in R$ with $p x = p y = x = x q = y q$. -/
@[expose]
def drazinRingMitschLE (x y : R) : Prop :=
  x = y ∨ ∃ p q : R, p * x = p * y ∧ p * y = x ∧ x = x * q ∧ x * q = y * q

/-- Definitional unfolding of `drazinRingMitschLE`. -/
lemma drazinRingMitschLE_def (x y : R) :
    drazinRingMitschLE x y =
      (x = y ∨ ∃ p q : R, p * x = p * y ∧ p * y = x ∧ x = x * q ∧ x * q = y * q) := rfl

/-- Characterization of `drazinRingMitschLE`. -/
lemma drazinRingMitschLE_iff {x y : R} :
    drazinRingMitschLE x y ↔
      x = y ∨ ∃ p q : R, p * x = p * y ∧ p * y = x ∧ x = x * q ∧ x * q = y * q := Iff.rfl

/-- The Rickart minus order $\le^-$ on a ring $R$: $a \le^- b$ if there exist idempotent
elements $p, q \in R$ such that $l_R(a) = R(1 - p)$, $r_R(a) = (1 - q)R$, $p a = p b$, and
$a q = b q$. -/
@[expose]
def rickartMinusLE (a b : R) : Prop :=
  ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
    Ring.elemLeftAnnihilator a = Submodule.span R ({1 - p} : Set R) ∧
    Ring.elemRightAnnihilator a = Submodule.span Rᵐᵒᵖ ({1 - q} : Set R) ∧
    p * a = p * b ∧ a * q = b * q

/-- Definitional unfolding of `rickartMinusLE`. -/
lemma rickartMinusLE_def (a b : R) :
    rickartMinusLE a b =
      (∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
        Ring.elemLeftAnnihilator a = Submodule.span R ({1 - p} : Set R) ∧
        Ring.elemRightAnnihilator a = Submodule.span Rᵐᵒᵖ ({1 - q} : Set R) ∧
        p * a = p * b ∧ a * q = b * q) := rfl

/-- Characterization of `rickartMinusLE`. -/
lemma rickartMinusLE_iff {a b : R} :
    rickartMinusLE a b ↔
      ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
        Ring.elemLeftAnnihilator a = Submodule.span R ({1 - p} : Set R) ∧
        Ring.elemRightAnnihilator a = Submodule.span Rᵐᵒᵖ ({1 - q} : Set R) ∧
        p * a = p * b ∧ a * q = b * q := Iff.rfl

end RingOrders

section OrderRelations

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

section ModuleOrders

variable (R)

/-- The Mitsch order $\le_M$ on a right $R$-module $M$: $m_1 \le_M m_2$ if there exist
$f \in \mathrm{End}_R(M)$ and $a \in R$ such that $m_1 = m_2 \cdot a = f(m_2)$ and $m_1 = f(m_1)$.
-/
@[expose]
def mitschLE (m₁ m₂ : M) : Prop :=
  ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = f m₁

/-- The minus order $\le^-$ on a right $R$-module $M$: $m_1 \le^- m_2$ if there exists
$\varphi \in M^*$ such that $m_1 \varphi(m_1) = m_1$, $m_1 \varphi = m_2 \varphi$, and
$\varphi(m_1) = \varphi(m_2)$. -/
@[expose]
def minusLE (m₁ m₂ : M) : Prop :=
  ∃ φ : M →ₗ[Rᵐᵒᵖ] R,
    MulOpposite.op (φ m₁) • m₁ = m₁ ∧ rankOneEnd m₁ φ = rankOneEnd m₂ φ ∧ φ m₁ = φ m₂

/-- The Jones order $\le_J$ on a right $R$-module $M$: $m_1 \le_J m_2$ if there exist idempotents
$f \in \mathrm{End}_R(M)$ and $a \in R$ with $m_1 = m_2 \cdot a = f(m_2)$. -/
@[expose]
def jonesLE (m₁ m₂ : M) : Prop :=
  ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
    IsIdempotentElem f ∧ IsIdempotentElem a ∧ m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂

/-- The direct sum order $\le^\oplus$ on a right $R$-module $M$: $m_1 \le^\oplus m_2$ if
$m_2 R = m_1 R \oplus (m_2 - m_1) R$. -/
@[expose]
def directSumLE (m₁ m₂ : M) : Prop :=
  Submodule.span Rᵐᵒᵖ ({m₂} : Set M) =
      Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ⊔ Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M) ∧
    Disjoint (Submodule.span Rᵐᵒᵖ ({m₁} : Set M)) (Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M))

/-- The space pre-order $\le_S$ on a right $R$-module $M$: $m_1 \le_S m_2$ if
$S m_1 \subseteq S m_2$ and $m_1 R \subseteq m_2 R$. -/
@[expose]
def spaceLE (m₁ m₂ : M) : Prop :=
  Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) ≤
      Submodule.span (Module.End Rᵐᵒᵖ M) ({m₂} : Set M) ∧
    Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set M)

end ModuleOrders

/-- Definitional unfolding of `mitschLE`. -/
lemma mitschLE_def (m₁ m₂ : M) :
    mitschLE R m₁ m₂ =
      (∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = f m₁) := rfl

/-- Characterization of `mitschLE`. -/
lemma mitschLE_iff {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ ∧ m₁ = f m₁ := Iff.rfl

/-- Definitional unfolding of `minusLE`. -/
lemma minusLE_def (m₁ m₂ : M) :
    minusLE R m₁ m₂ =
      (∃ φ : M →ₗ[Rᵐᵒᵖ] R,
        MulOpposite.op (φ m₁) • m₁ = m₁ ∧ rankOneEnd m₁ φ = rankOneEnd m₂ φ ∧ φ m₁ = φ m₂) :=
  rfl

/-- Characterization of `minusLE`. -/
lemma minusLE_iff {m₁ m₂ : M} :
    minusLE R m₁ m₂ ↔
      ∃ φ : M →ₗ[Rᵐᵒᵖ] R,
        MulOpposite.op (φ m₁) • m₁ = m₁ ∧ rankOneEnd m₁ φ = rankOneEnd m₂ φ ∧ φ m₁ = φ m₂ :=
  Iff.rfl

/-- Definitional unfolding of `jonesLE`. -/
lemma jonesLE_def (m₁ m₂ : M) :
    jonesLE R m₁ m₂ =
      (∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        IsIdempotentElem f ∧ IsIdempotentElem a ∧ m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂) := rfl

/-- Characterization of `jonesLE`. -/
lemma jonesLE_iff {m₁ m₂ : M} :
    jonesLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        IsIdempotentElem f ∧ IsIdempotentElem a ∧ m₁ = MulOpposite.op a • m₂ ∧ m₁ = f m₂ :=
  Iff.rfl

/-- Definitional unfolding of `directSumLE`. -/
lemma directSumLE_def (m₁ m₂ : M) :
    directSumLE R m₁ m₂ =
      (Submodule.span Rᵐᵒᵖ ({m₂} : Set M) =
          Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ⊔ Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M) ∧
        Disjoint (Submodule.span Rᵐᵒᵖ ({m₁} : Set M))
          (Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M))) := rfl

/-- Characterization of `directSumLE`. -/
lemma directSumLE_iff {m₁ m₂ : M} :
    directSumLE R m₁ m₂ ↔
      Submodule.span Rᵐᵒᵖ ({m₂} : Set M) =
          Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ⊔ Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M) ∧
        Disjoint (Submodule.span Rᵐᵒᵖ ({m₁} : Set M))
          (Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M)) := Iff.rfl

/-- Definitional unfolding of `spaceLE`. -/
lemma spaceLE_def (m₁ m₂ : M) :
    spaceLE R m₁ m₂ =
      (Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) ≤
          Submodule.span (Module.End Rᵐᵒᵖ M) ({m₂} : Set M) ∧
        Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set M)) := rfl

/-- Characterization of `spaceLE`. -/
lemma spaceLE_iff {m₁ m₂ : M} :
    spaceLE R m₁ m₂ ↔
      Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) ≤
          Submodule.span (Module.End Rᵐᵒᵖ M) ({m₂} : Set M) ∧
        Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set M) := Iff.rfl

end OrderRelations

section SectionFourPredicates

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

section InvAndMax

variable (R)

/-- An element $m \in M$ is left invertible (with respect to the standard Morita context) if
there exists $\varphi \in M^*$ such that $\varphi(m) = 1_R$. -/
@[expose]
def IsLeftInvertible (m : M) : Prop :=
  ∃ φ : M →ₗ[Rᵐᵒᵖ] R, φ m = 1

/-- An element $m \in M$ is right invertible (with respect to the standard Morita context) if
there exists $\varphi \in M^*$ such that $m \varphi = 1_S$. -/
@[expose]
def IsRightInvertible (m : M) : Prop :=
  ∃ φ : M →ₗ[Rᵐᵒᵖ] R, rankOneEnd m φ = 1

/-- An element $m \in M$ is maximal in the Mitsch poset $(M, \le_M)$ if $m \le_M n$ implies
$m = n$ for all $n \in M$. -/
@[expose]
def IsMitschMaximal (m : M) : Prop :=
  ∀ n : M, mitschLE R m n → m = n

end InvAndMax

/-- Definitional unfolding of `IsLeftInvertible`. -/
lemma isLeftInvertible_def (m : M) :
    IsLeftInvertible R m = (∃ φ : M →ₗ[Rᵐᵒᵖ] R, φ m = 1) := rfl

/-- Characterization of `IsLeftInvertible`. -/
lemma isLeftInvertible_iff {m : M} :
    IsLeftInvertible R m ↔ ∃ φ : M →ₗ[Rᵐᵒᵖ] R, φ m = 1 := Iff.rfl

/-- Definitional unfolding of `IsRightInvertible`. -/
lemma isRightInvertible_def (m : M) :
    IsRightInvertible R m = (∃ φ : M →ₗ[Rᵐᵒᵖ] R, rankOneEnd m φ = 1) := rfl

/-- Characterization of `IsRightInvertible`. -/
lemma isRightInvertible_iff {m : M} :
    IsRightInvertible R m ↔ ∃ φ : M →ₗ[Rᵐᵒᵖ] R, rankOneEnd m φ = 1 := Iff.rfl

/-- Definitional unfolding of `IsMitschMaximal`. -/
lemma isMitschMaximal_def (m : M) :
    IsMitschMaximal R m = (∀ n : M, mitschLE R m n → m = n) := rfl

/-- Characterization of `IsMitschMaximal`. -/
lemma isMitschMaximal_iff {m : M} :
    IsMitschMaximal R m ↔ ∀ n : M, mitschLE R m n → m = n := Iff.rfl

end SectionFourPredicates

/-- A ring $R$ is right duo if every right ideal of $R$ is a two-sided ideal, modeled directly as
`Module.IsDuo Rᵐᵒᵖ R`. -/
@[expose]
def IsRightDuoRing (R : Type*) [Ring R] : Prop :=
  Module.IsDuo Rᵐᵒᵖ R

/-- Definitional unfolding of `IsRightDuoRing`. -/
lemma isRightDuoRing_def (R : Type*) [Ring R] :
    IsRightDuoRing R = Module.IsDuo Rᵐᵒᵖ R := rfl

/-- A ring $R$ is left duo if every left ideal of $R$ is a two-sided ideal, modeled directly as
`Module.IsDuo R R`. -/
@[expose]
def IsLeftDuoRing (R : Type*) [Ring R] : Prop :=
  Module.IsDuo R R

/-- Definitional unfolding of `IsLeftDuoRing`. -/
lemma isLeftDuoRing_def (R : Type*) [Ring R] :
    IsLeftDuoRing R = Module.IsDuo R R := rfl

/-- A right $R$-module $M$ is $1$-epi-retractable if every cyclic submodule $m R$ is a homomorphic
image of $M$. -/
@[expose]
def IsOneEpiRetractable (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ m : M, ∃ f : M →ₗ[Rᵐᵒᵖ] Submodule.span Rᵐᵒᵖ ({m} : Set M), Function.Surjective f

/-- Definitional unfolding of `IsOneEpiRetractable`. -/
lemma isOneEpiRetractable_def (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsOneEpiRetractable R M =
      (∀ m : M, ∃ f : M →ₗ[Rᵐᵒᵖ] Submodule.span Rᵐᵒᵖ ({m} : Set M), Function.Surjective f) :=
  rfl

/-- Characterization of `IsOneEpiRetractable`. -/
lemma isOneEpiRetractable_iff (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsOneEpiRetractable R M ↔
      ∀ m : M, ∃ f : M →ₗ[Rᵐᵒᵖ] Submodule.span Rᵐᵒᵖ ({m} : Set M), Function.Surjective f :=
  Iff.rfl

section StandardMoritaContextSection

/-- The standard Morita context $(R, M^*, M, S)$ of a right $R$-module $M$ with endomorphism
ring $S = \mathrm{End}_R(M)$ and dual module $M^* = \mathrm{Hom}_R(M, R)$, instantiated on the
canonical `Algebra.MoritaPairing` carrier. -/
@[expose]
def standardMoritaContext (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    Algebra.MoritaPairing ℤ R (Module.End Rᵐᵒᵖ M) (M →ₗ[Rᵐᵒᵖ] R) M where
  fstPairing :=
    ({ toFun := fun φ ↦
        { toFun := fun m ↦ φ m
          map_add' := fun x y ↦ map_add φ x y
          map_smul' := fun n x ↦ by simp }
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (M →ₗ[Rᵐᵒᵖ] R) →ₗ[ℤ] M →ₗ[ℤ] R)
  sndPairing :=
    ({ toFun := fun m ↦
        { toFun := fun φ ↦ rankOneEnd m φ
          map_add' := fun φ₁ φ₂ ↦ by ext x; simp [MulOpposite.op_add, add_smul]
          map_smul' := fun n φ ↦ by
            ext x
            change (n • MulOpposite.op (φ x)) • m = n • (MulOpposite.op (φ x) • m)
            induction n using Int.induction_on with
            | zero => simp
            | succ k ih => simp only [one_zsmul, add_smul, ih]
            | pred k ih => simp only [one_zsmul, sub_smul, ih] }
       map_add' := fun _ _ ↦ by ext _ _; simp
       map_smul' := fun n m ↦ by
         ext φ x
         change MulOpposite.op (φ x) • (n • m) = n • (MulOpposite.op (φ x) • m)
         exact smul_comm (MulOpposite.op (φ x)) n m } :
      M →ₗ[ℤ] (M →ₗ[Rᵐᵒᵖ] R) →ₗ[ℤ] Module.End Rᵐᵒᵖ M)
  fstPairing_smul_left _ _ _ := rfl
  fstPairing_smul_right a φ m := by
    change φ (MulOpposite.op a • m) = φ m * a
    rw [map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  fstPairing_balance _ _ _ := rfl
  sndPairing_smul_left s m φ := (end_mul_rankOneEnd s m φ).symm
  sndPairing_smul_right _ _ _ := rfl
  sndPairing_balance a m φ := by
    ext x
    change MulOpposite.op (φ x) • (MulOpposite.op a • m) = MulOpposite.op (a * φ x) • m
    rw [MulOpposite.op_mul, mul_smul]
  fstPairing_smul_eq_sndPairing φ φ' m := by
    ext x
    change φ m * φ' x = φ (MulOpposite.op (φ' x) • m)
    rw [map_smul]
    rfl
  sndPairing_smul_eq_fstPairing _ _ _ := rfl

/-- Evaluation of the first pairing $M^* \times M \to R$ in `standardMoritaContext`. -/
@[simp]
theorem standardMoritaContext_fstPairing {R M : Type*} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (φ : M →ₗ[Rᵐᵒᵖ] R) (m : M) :
    (standardMoritaContext R M).fstPairing φ m = φ m := rfl

/-- Evaluation of the second pairing $M \times M^* \to \mathrm{End}_R(M)$ in
`standardMoritaContext`. -/
@[simp]
theorem standardMoritaContext_sndPairing {R M : Type*} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (m : M) (φ : M →ₗ[Rᵐᵒᵖ] R) :
    (standardMoritaContext R M).sndPairing m φ = rankOneEnd m φ := rfl

end StandardMoritaContextSection

section HigginsCounterexample

/-- The Higgins commutative semigroup $C = \langle a, b, c \mid ac = a = cb \rangle$, presented
in canonical normal form $\{a^n, b^n, c^n : n \in \mathbb{N}^+\}$. -/
inductive MitJonSemigroup : Type
  | a : ℕ+ → MitJonSemigroup
  | b : ℕ+ → MitJonSemigroup
  | c : ℕ+ → MitJonSemigroup
  deriving DecidableEq

namespace MitJonSemigroup

/-- Multiplication on `MitJonSemigroup`, encoding $ac = a = cb$ and $ab = a^2$. -/
@[expose, simp]
def mul : MitJonSemigroup → MitJonSemigroup → MitJonSemigroup
  | a m, a n => a (m + n)
  | a m, b n => a (m + n)
  | a m, c _ => a m
  | b m, a n => a (m + n)
  | b m, b n => b (m + n)
  | b m, c _ => a m
  | c _, a n => a n
  | c _, b n => a n
  | c m, c n => c (m + n)

instance instCommSemigroup : CommSemigroup MitJonSemigroup where
  mul := mul
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    cases x <;> cases y <;> cases z <;> simp [add_assoc]
  mul_comm x y := by
    change mul x y = mul y x
    cases x <;> cases y <;> simp [add_comm]

/-- Definitional unfolding of multiplication on `MitJonSemigroup`. -/
@[simp]
theorem mul_def_eq (x y : MitJonSemigroup) : x * y = mul x y := rfl

end MitJonSemigroup

/-- Generator $a = a^1$ of `MitJonSemigroup`. -/
abbrev mitJonA : MitJonSemigroup := MitJonSemigroup.a 1

/-- Generator $b = b^1$ of `MitJonSemigroup`. -/
abbrev mitJonB : MitJonSemigroup := MitJonSemigroup.b 1

/-- Generator $c = c^1$ of `MitJonSemigroup`. -/
abbrev mitJonC : MitJonSemigroup := MitJonSemigroup.c 1

/-- The monoid algebra $\mathbb{Z}_2[C^1]$ used to separate the Mitsch and Jones orders. -/
abbrev MitJonRing : Type := MonoidAlgebra (ZMod 2) (WithOne MitJonSemigroup)

end HigginsCounterexample

end Papers.arxiv_2210_00456

