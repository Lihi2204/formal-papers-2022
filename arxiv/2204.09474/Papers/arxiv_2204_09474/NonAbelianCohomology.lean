module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09474.GlobalCohomology

/-!
# Non-Abelian Cohomology $\mathbb{H}^2_{\mathrm{nab}}(A, (V, \cdot_V))$ and Classical Extensions

Section 2d and lines 160–164 of G. Militaru, *Crossed products of $4$-algebras. Applications*
(`main.tex`, lines 160–164 and 630–738).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Fiberwise (`\colabel{desccompcon}`, `\eqlabel{balsoi}`)**: `IsCrossedPair`, `crossedPairs`,
  `IsMulVCohomologous`, `crossedPairsSetoid`, `NonAbelianH2`, `globalH2EquivSigma`.
- **Extensions (`\eqlabel{clasextprob}`, lines 160–164)**: `AlgExtension`,
  `bijective_of_algExtensionHom`, `AlgExtensionEquiv`, `algExtensionSetoid`, `Ext`,
  `algExtensionOfCrossedPair`, `isMulVCohomologous_iff_algExtensionEquiv`, `nonAbelianH2EquivExt`.
- **Abelian kernel (`\colabel{cazuabspargere}`, `\eqlabel{cazslab}`, `\eqlabel{balsoi2}`)**:
  `IsAbelianTwoCocycle`, `abelianTwoCocycles`, `IsAbelianCohomologous`, `H2Act`,
  `isCrossedPair_zero_iff`, `nonAbelianH2AbelianEquivSigma`.
- **Rational witnesses**: `witnessCrossedPairZeroRat`, `witnessCrossedPairNonzeroRat`,
  `nontrivial_nonAbelianH2_rat`, `nontrivial_ext_rat`, `witnessAbelianCocycleZeroRat`,
  `witnessAbelianCocycleNonzeroRat`, `nontrivial_h2Act_rat`.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra

/-! ### 1. Fiberwise non-abelian cohomology `H²_nab(A, (V, ·_V))` and coproduct decomposition -/

section FiberwisePairs
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- A pair `(act, f)` is a *crossed pair* for `mulV` when `(act, f, mulV)` is a crossed system. -/
def IsCrossedPair (mulV : V →ₗ[R] V →ₗ[R] V)
    (p : (A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V)) : Prop := IsCrossedTriple p.1 p.2 mulV
theorem isCrossedPair_def (mulV : V →ₗ[R] V →ₗ[R] V)
    (p : (A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V)) :
    IsCrossedPair mulV p = IsCrossedTriple p.1 p.2 mulV := by rfl
@[simp, grind =] theorem isCrossedPair_iff (mulV : V →ₗ[R] V →ₗ[R] V)
    (p : (A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V)) :
    IsCrossedPair mulV p ↔ IsCrossedTriple p.1 p.2 mulV := Iff.rfl
end FiberwisePairs

/-- The set `CS_{·_V}(A, V)` of crossed pairs `(act, f)` for a fixed multiplication `mulV`. -/
def crossedPairs (R A : Type*) {V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V] (mulV : V →ₗ[R] V →ₗ[R] V) :
    Set ((A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V)) := {p | IsCrossedPair mulV p}
theorem crossedPairs_def (R A : Type*) {V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) : crossedPairs R A mulV = {p | IsCrossedPair mulV p} := by rfl
@[simp, grind =] theorem mem_crossedPairs_iff (R A : Type*) {V : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [AddCommMonoid V] [Module R V]
    [SMulCommClass R R V] (mulV : V →ₗ[R] V →ₗ[R] V)
    (p : (A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V)) :
    p ∈ crossedPairs R A mulV ↔ IsCrossedPair mulV p := Iff.rfl

section FiberwiseCohomology
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Two crossed pairs `p, p' ∈ crossedPairs R A mulV` are `mulV`-cohomologous
(`\eqlabel{compa2aa}`, `\eqlabel{compa3ab}`). -/
def IsMulVCohomologous (mulV : V →ₗ[R] V →ₗ[R] V) (p p' : crossedPairs R A mulV) : Prop :=
  ∃ r : A →ₗ[R] V, (∀ (a : A) (x : V), p.1.1 a x = p'.1.1 a x + mulV (r a) x) ∧
    (∀ a b : A, p.1.2 a b = p'.1.2 a b + p'.1.1 a (r b) + p'.1.1 b (r a) +
      mulV (r a) (r b) - r (a * b))
theorem isMulVCohomologous_def (mulV : V →ₗ[R] V →ₗ[R] V) (p p' : crossedPairs R A mulV) :
    IsMulVCohomologous mulV p p' = (∃ r : A →ₗ[R] V,
      (∀ (a : A) (x : V), p.1.1 a x = p'.1.1 a x + mulV (r a) x) ∧
      (∀ a b : A, p.1.2 a b = p'.1.2 a b + p'.1.1 a (r b) + p'.1.1 b (r a) +
        mulV (r a) (r b) - r (a * b))) := by rfl
@[simp, grind =] theorem isMulVCohomologous_iff (mulV : V →ₗ[R] V →ₗ[R] V)
    (p p' : crossedPairs R A mulV) :
    IsMulVCohomologous mulV p p' ↔ ∃ r : A →ₗ[R] V,
      (∀ (a : A) (x : V), p.1.1 a x = p'.1.1 a x + mulV (r a) x) ∧
      (∀ a b : A, p.1.2 a b = p'.1.2 a b + p'.1.1 a (r b) + p'.1.1 b (r a) +
        mulV (r a) (r b) - r (a * b)) := Iff.rfl

private def crossedSystemOfPair (mulV : V →ₗ[R] V →ₗ[R] V) (p : crossedPairs R A mulV) :
    crossedSystems R A V :=
  ⟨(p.1.1, p.1.2, mulV), (mem_crossedSystems_iff R A V _).mpr
    ((isCrossedPair_iff _ _).mp ((mem_crossedPairs_iff _ _ _ _).mp p.2))⟩
private theorem isMulVCohomologous_iff_isCohomologous (mulV : V →ₗ[R] V →ₗ[R] V)
    (p p' : crossedPairs R A mulV) :
    IsMulVCohomologous mulV p p' ↔
      IsCohomologous (crossedSystemOfPair mulV p) (crossedSystemOfPair mulV p') := by
  rw [isMulVCohomologous_iff, isCohomologous_iff]; exact ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- `IsMulVCohomologous mulV` is an equivalence relation on `crossedPairs R A mulV`. -/
theorem equivalence_isMulVCohomologous (mulV : V →ₗ[R] V →ₗ[R] V) :
    Equivalence (IsMulVCohomologous (R := R) (A := A) mulV) where
  refl p :=
    (isMulVCohomologous_iff_isCohomologous mulV p p).mpr (equivalence_isCohomologous.refl _)
  symm {p p'} h := (isMulVCohomologous_iff_isCohomologous mulV p' p).mpr
    (equivalence_isCohomologous.symm ((isMulVCohomologous_iff_isCohomologous mulV p p').mp h))
  trans {p₁ p₂ p₃} h₁₂ h₂₃ := (isMulVCohomologous_iff_isCohomologous mulV p₁ p₃).mpr
    (equivalence_isCohomologous.trans ((isMulVCohomologous_iff_isCohomologous mulV p₁ p₂).mp h₁₂)
      ((isMulVCohomologous_iff_isCohomologous mulV p₂ p₃).mp h₂₃))
end FiberwiseCohomology

/-- Setoid of `mulV`-cohomologous crossed pairs on `crossedPairs R A mulV`. -/
def crossedPairsSetoid (R A : Type*) {V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) : Setoid (crossedPairs R A mulV) :=
  ⟨IsMulVCohomologous mulV, equivalence_isMulVCohomologous mulV⟩
@[simp, grind =] theorem crossedPairsSetoid_r {R A V : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [AddCommGroup V] [Module R V]
    [SMulCommClass R R V] (mulV : V →ₗ[R] V →ₗ[R] V) (p₁ p₂ : crossedPairs R A mulV) :
    (crossedPairsSetoid R A mulV).r p₁ p₂ ↔ IsMulVCohomologous mulV p₁ p₂ := Iff.rfl

/-- Non-abelian cohomology `\mathbb{H}^2_{\mathrm{nab}}(A, (V, \cdot_V))`
(`\colabel{desccompcon}`). -/
@[expose] def NonAbelianH2 (R A : Type*) {V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) : Type _ := Quotient (crossedPairsSetoid R A mulV)
/-- Two crossed pairs represent the same class in `NonAbelianH2` iff `mulV`-cohomologous. -/
theorem nonAbelianH2_mk_eq_iff {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) (p₁ p₂ : crossedPairs R A mulV) :
    Quotient.mk (crossedPairsSetoid R A mulV) p₁ =
      Quotient.mk (crossedPairsSetoid R A mulV) p₂ ↔ IsMulVCohomologous mulV p₁ p₂ :=
  Quotient.eq (r := crossedPairsSetoid R A mulV)

section GlobalCoproduct
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Coproduct decomposition of global cohomology (`\colabel{desccompcon}`, `\eqlabel{balsoi}`):
`\mathbb{GH}^2(A, V)` is equivalent to the disjoint union over all `4`-algebra multiplications
`mulV` on `V` of `\mathbb{H}^2_{\mathrm{nab}}(A, (V, mulV))`. -/
def globalH2EquivSigma : GlobalH2 R A V ≃
    Σ mulV : {m : V →ₗ[R] V →ₗ[R] V // IsFourAlgMul m}, NonAbelianH2 R A mulV.1 where
  toFun := Quotient.lift
    (fun c ↦ ⟨⟨c.1.2.2, ((isCrossedTriple_iff _ _ _).mp
      ((mem_crossedSystems_iff R A V c.1).mp c.2)).1.1⟩,
      Quotient.mk (crossedPairsSetoid R A c.1.2.2)
        ⟨(c.1.1, c.1.2.1), (mem_crossedPairs_iff _ _ _ _).mpr ((isCrossedPair_iff _ _).mpr
          ((mem_crossedSystems_iff R A V c.1).mp c.2))⟩⟩)
    (fun c₁ c₂ h ↦ by
      obtain ⟨hV, r, h1, h2⟩ :=
        (isCohomologous_iff c₁ c₂).mp ((crossedSystemsSetoid_r c₁ c₂).mp h)
      rcases c₁ with ⟨⟨act₁, f₁, m₁⟩, hc₁⟩; rcases c₂ with ⟨⟨act₂, f₂, m₂⟩, hc₂⟩
      dsimp only at hV h1 h2 ⊢; subst hV; congr 1; exact Quotient.sound ⟨r, h1, h2⟩)
  invFun s := Quotient.lift
    (fun p ↦ Quotient.mk (crossedSystemsSetoid R A V) (crossedSystemOfPair s.1.1 p))
    (fun p₁ p₂ h ↦ Quotient.sound ((crossedSystemsSetoid_r _ _).mpr
      ((isMulVCohomologous_iff_isCohomologous s.1.1 p₁ p₂).mp h))) s.2
  left_inv := Quotient.ind fun _ ↦ by rfl
  right_inv s := by rcases s with ⟨⟨m, hm⟩, q⟩; exact Quotient.inductionOn q fun _ ↦ by rfl

@[simp, grind =] theorem globalH2EquivSigma_apply (c : crossedSystems R A V) :
    globalH2EquivSigma (Quotient.mk (crossedSystemsSetoid R A V) c) =
      ⟨⟨c.1.2.2, ((isCrossedTriple_iff _ _ _).mp
        ((mem_crossedSystems_iff R A V c.1).mp c.2)).1.1⟩,
        Quotient.mk (crossedPairsSetoid R A c.1.2.2)
          ⟨(c.1.1, c.1.2.1), (mem_crossedPairs_iff _ _ _ _).mpr ((isCrossedPair_iff _ _).mpr
            ((mem_crossedSystems_iff R A V c.1).mp c.2))⟩⟩ := by rfl
@[simp, grind =] theorem globalH2EquivSigma_symm_apply
    (m : {m : V →ₗ[R] V →ₗ[R] V // IsFourAlgMul m}) (p : crossedPairs R A m.1) :
    (globalH2EquivSigma (R := R) (A := A) (V := V)).symm
        ⟨m, Quotient.mk (crossedPairsSetoid R A m.1) p⟩ =
      Quotient.mk (crossedSystemsSetoid R A V)
        ⟨(p.1.1, p.1.2, m.1), (mem_crossedSystems_iff R A V _).mpr
          ((isCrossedPair_iff _ _).mp ((mem_crossedPairs_iff _ _ _ _).mp p.2))⟩ := by rfl
end GlobalCoproduct

/-! ### 2. Classical extensions `Ext(A, (V, ·_V))` and bijection (`\eqlabel{clasextprob}`) -/

section ClassicalExtensions
universe v u w

/-- A `4`-algebra extension `0 → LinearMap.BilinAlg mulV →[i] E →[π] A → 0` of `A` by
`(V, mulV)`. -/
structure AlgExtension (k : Type v) (A : Type u) {V : Type w} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] [AddCommGroup V] [Module k V]
    (mulV : V →ₗ[k] V →ₗ[k] V) where
  /-- Underlying `4`-algebra of the extension. -/ E : Type (max u w)
  /-- Non-associative ring structure on `E`. -/ [instRing : NonUnitalNonAssocRing E]
  /-- `k`-module structure on `E`. -/ [instModule : Module k E]
  /-- Left scalar compatibility on `E`. -/ [instIsScalarTower : IsScalarTower k E E]
  /-- Right scalar compatibility on `E`. -/ [instSMulCommClass : SMulCommClass k E E]
  /-- `E` is a `4`-algebra. -/ [instIsFourAlgebra : IsFourAlgebra E]
  /-- Canonical embedding `LinearMap.BilinAlg mulV →ₙₐ[k] E`. -/
  i : LinearMap.BilinAlg mulV →ₙₐ[k] E
  /-- Canonical projection `E →ₙₐ[k] A`. -/ π : E →ₙₐ[k] A
  /-- `i` is injective. -/ i_injective : Function.Injective i
  /-- `π` is surjective. -/ pi_surjective : Function.Surjective π
  /-- Exactness at `E`: `range i = ker π`. -/
  range_i_eq_ker_pi :
    LinearMap.range (i : LinearMap.BilinAlg mulV →ₗ[k] E) = LinearMap.ker (π : E →ₗ[k] A)

namespace AlgExtension
variable {k : Type v} {A : Type u} {V : Type w} [CommRing k] [NonUnitalNonAssocRing A]
  [Module k A] [AddCommGroup V] [Module k V] {mulV : V →ₗ[k] V →ₗ[k] V}
/-- `NonUnitalNonAssocRing` instance on `e.E`. -/
instance instNonUnitalNonAssocRing (e : AlgExtension k A mulV) : NonUnitalNonAssocRing e.E :=
  e.instRing
/-- `Module k` instance on `e.E`. -/
instance instModule' (e : AlgExtension k A mulV) : Module k e.E := e.instModule
/-- `IsScalarTower k e.E e.E` instance on `e.E`. -/
instance instIsScalarTower' (e : AlgExtension k A mulV) : IsScalarTower k e.E e.E :=
  e.instIsScalarTower
/-- `SMulCommClass k e.E e.E` instance on `e.E`. -/
instance instSMulCommClass' (e : AlgExtension k A mulV) : SMulCommClass k e.E e.E :=
  e.instSMulCommClass
/-- `IsFourAlgebra` instance on `e.E`. -/
instance instIsFourAlgebra' (e : AlgExtension k A mulV) : IsFourAlgebra e.E := e.instIsFourAlgebra
end AlgExtension

section ExtEquivalence
variable {k : Type v} {A : Type u} {V : Type w} [CommRing k] [NonUnitalNonAssocRing A]
  [Module k A] [AddCommGroup V] [Module k V] {mulV : V →ₗ[k] V →ₗ[k] V}

/-- Any algebra morphism between `4`-algebra extensions of `A` by `(V, mulV)` stabilizing `V`
and co-stabilizing `A` is bijective (`main.tex`, lines 162–163). -/
theorem bijective_of_algExtensionHom {E₁ E₂ : AlgExtension k A mulV}
    (φ : E₁.E →ₙₐ[k] E₂.E) (hstab : φ.comp E₁.i = E₂.i) (hcostab : E₂.π.comp φ = E₁.π) :
    Function.Bijective φ := by
  have hs (v : LinearMap.BilinAlg mulV) : φ (E₁.i v) = E₂.i v := NonUnitalAlgHom.congr_fun hstab v
  have hc (x : E₁.E) : E₂.π (φ x) = E₁.π x := NonUnitalAlgHom.congr_fun hcostab x
  refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hπ : x ∈ LinearMap.ker (E₁.π : E₁.E →ₗ[k] A) := by
      change E₁.π x = 0; rw [← hc x, hx, map_zero]
    obtain ⟨v, rfl⟩ := E₁.range_i_eq_ker_pi ▸ hπ
    have hv : E₂.i v = E₂.i 0 := by rw [← hs v, map_zero]; exact hx
    rw [E₂.i_injective hv, map_zero]
  · obtain ⟨x, hx⟩ := E₁.pi_surjective (E₂.π y)
    have hker : y - φ x ∈ LinearMap.ker (E₂.π : E₂.E →ₗ[k] A) := by
      change E₂.π (y - φ x) = 0; rw [map_sub, hc x, hx, sub_self]
    obtain ⟨v, hv⟩ := E₂.range_i_eq_ker_pi ▸ hker
    refine ⟨x + E₁.i v, ?_⟩
    rw [map_add, hs v]; change φ x + (E₂.i : LinearMap.BilinAlg mulV →ₗ[k] E₂.E) v = y
    rw [hv]; exact add_sub_cancel _ _

/-- Equivalence of two classical extensions `E₁, E₂ : AlgExtension k A mulV` (lines 162–163). -/
def AlgExtensionEquiv (E₁ E₂ : AlgExtension k A mulV) : Prop :=
  ∃ φ : E₁.E ≃ₙₐ[k] E₂.E,
    φ.toNonUnitalAlgHom.comp E₁.i = E₂.i ∧ E₂.π.comp φ.toNonUnitalAlgHom = E₁.π
theorem algExtensionEquiv_def (E₁ E₂ : AlgExtension k A mulV) :
    AlgExtensionEquiv E₁ E₂ = (∃ φ : E₁.E ≃ₙₐ[k] E₂.E,
      φ.toNonUnitalAlgHom.comp E₁.i = E₂.i ∧ E₂.π.comp φ.toNonUnitalAlgHom = E₁.π) := by rfl
@[simp, grind =] theorem algExtensionEquiv_iff (E₁ E₂ : AlgExtension k A mulV) :
    AlgExtensionEquiv E₁ E₂ ↔ ∃ φ : E₁.E ≃ₙₐ[k] E₂.E,
      φ.toNonUnitalAlgHom.comp E₁.i = E₂.i ∧ E₂.π.comp φ.toNonUnitalAlgHom = E₁.π := Iff.rfl

/-- Two extensions are equivalent iff there exists a stabilizing and co-stabilizing morphism. -/
theorem algExtensionEquiv_iff_exists_hom (E₁ E₂ : AlgExtension k A mulV) :
    AlgExtensionEquiv E₁ E₂ ↔
      ∃ φ : E₁.E →ₙₐ[k] E₂.E, φ.comp E₁.i = E₂.i ∧ E₂.π.comp φ = E₁.π :=
  ⟨fun ⟨φ, hs, hc⟩ ↦ ⟨φ.toNonUnitalAlgHom, hs, hc⟩, fun ⟨φ, hs, hc⟩ ↦
    ⟨{ Equiv.ofBijective φ (bijective_of_algExtensionHom φ hs hc) with
        map_mul' := φ.map_mul', map_add' := φ.map_add', map_smul' := φ.map_smul' }, hs, hc⟩⟩

/-- Equivalence of `4`-algebra extensions is an equivalence relation on `AlgExtension`. -/
theorem equivalence_algExtensionEquiv :
    Equivalence (AlgExtensionEquiv (k := k) (A := A) (mulV := mulV)) where
  refl E := ⟨NonUnitalAlgEquiv.refl k E.E, by ext; rfl, by ext; rfl⟩
  symm := fun ⟨φ, hs, hc⟩ ↦ ⟨φ.symm,
    NonUnitalAlgHom.ext fun v ↦ φ.symm_apply_eq.mpr (NonUnitalAlgHom.congr_fun hs v).symm,
    NonUnitalAlgHom.ext fun y ↦ (NonUnitalAlgHom.congr_fun hc (φ.symm y)).symm.trans
      (congrArg _ (φ.apply_symm_apply y))⟩
  trans := fun ⟨φ, hs₁, hc₁⟩ ⟨ψ, hs₂, hc₂⟩ ↦ ⟨φ.trans ψ,
    NonUnitalAlgHom.ext fun v ↦
      (congrArg ψ (NonUnitalAlgHom.congr_fun hs₁ v)).trans (NonUnitalAlgHom.congr_fun hs₂ v),
    NonUnitalAlgHom.ext fun x ↦
      (NonUnitalAlgHom.congr_fun hc₂ (φ x)).trans (NonUnitalAlgHom.congr_fun hc₁ x)⟩
end ExtEquivalence

/-- Setoid of equivalent classical extensions on `AlgExtension k A mulV`. -/
def algExtensionSetoid (k : Type v) (A : Type u) {V : Type w} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] [AddCommGroup V] [Module k V]
    (mulV : V →ₗ[k] V →ₗ[k] V) : Setoid (AlgExtension k A mulV) :=
  ⟨AlgExtensionEquiv, equivalence_algExtensionEquiv⟩
@[simp, grind =] theorem algExtensionSetoid_r {k : Type v} {A : Type u} {V : Type w} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] [AddCommGroup V] [Module k V]
    (mulV : V →ₗ[k] V →ₗ[k] V) (E₁ E₂ : AlgExtension k A mulV) :
    (algExtensionSetoid k A mulV).r E₁ E₂ ↔ AlgExtensionEquiv E₁ E₂ := Iff.rfl

/-- Classifying set `\mathrm{Ext}(A, (V, \cdot_V))` of extensions of `A` by `(V, mulV)`. -/
@[expose] def Ext (k : Type v) (A : Type u) {V : Type w} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] [AddCommGroup V] [Module k V]
    (mulV : V →ₗ[k] V →ₗ[k] V) : Type _ := Quotient (algExtensionSetoid k A mulV)
/-- Two extensions represent the same class in `Ext k A mulV` iff they are equivalent. -/
theorem ext_mk_eq_iff {k : Type v} {A : Type u} {V : Type w} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] [AddCommGroup V] [Module k V]
    (mulV : V →ₗ[k] V →ₗ[k] V) (E₁ E₂ : AlgExtension k A mulV) :
    Quotient.mk (algExtensionSetoid k A mulV) E₁ =
      Quotient.mk (algExtensionSetoid k A mulV) E₂ ↔ AlgExtensionEquiv E₁ E₂ :=
  Quotient.eq (r := algExtensionSetoid k A mulV)

section CrossedExtensionBridge
variable {k : Type v} {A : Type u} {V : Type w} [CommRing k] [NonUnitalNonAssocRing A]
  [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [IsFourAlgebra A]
  [AddCommGroup V] [Module k V]

/-- Construct a classical extension in `AlgExtension k A mulV` from a crossed pair `p`. -/
@[expose] def algExtensionOfCrossedPair {mulV : V →ₗ[k] V →ₗ[k] V} (p : crossedPairs k A mulV) :
    AlgExtension k A mulV where
  E := CrossedProduct p.1.1 p.1.2 mulV
  instIsFourAlgebra := ((isCrossedPair_iff _ _).mp
    ((mem_crossedPairs_iff _ _ _ _).mp p.2)).isFourAlgebra_crossedProduct
  i := CrossedProduct.inl; π := CrossedProduct.sndHom
  i_injective := CrossedProduct.inl_injective; pi_surjective := CrossedProduct.sndHom_surjective
  range_i_eq_ker_pi := CrossedProduct.ker_sndHom.symm
theorem algExtensionOfCrossedPair_def {mulV : V →ₗ[k] V →ₗ[k] V} (p : crossedPairs k A mulV) :
    algExtensionOfCrossedPair p =
      { E := CrossedProduct p.1.1 p.1.2 mulV
        instIsFourAlgebra := ((isCrossedPair_iff _ _).mp
          ((mem_crossedPairs_iff _ _ _ _).mp p.2)).isFourAlgebra_crossedProduct
        i := CrossedProduct.inl, π := CrossedProduct.sndHom
        i_injective := CrossedProduct.inl_injective
        pi_surjective := CrossedProduct.sndHom_surjective
        range_i_eq_ker_pi := CrossedProduct.ker_sndHom.symm } := by rfl

/-- Two crossed pairs in `crossedPairs k A mulV` are `mulV`-cohomologous iff their associated
crossed-product extensions are equivalent in `AlgExtension k A mulV`. -/
theorem isMulVCohomologous_iff_algExtensionEquiv {mulV : V →ₗ[k] V →ₗ[k] V}
    (hmulV : IsFourAlgMul mulV) (p₁ p₂ : crossedPairs k A mulV) :
    IsMulVCohomologous mulV p₁ p₂ ↔
      AlgExtensionEquiv (algExtensionOfCrossedPair p₁) (algExtensionOfCrossedPair p₂) := by
  constructor
  · rintro ⟨r, h1, h2⟩
    have hbij : Function.Bijective (NonUnitalAlgHom.id k A) := ⟨fun _ _ h ↦ h, fun a ↦ ⟨a, rfl⟩⟩
    let φ := crossedEquivOfPair ((isFourAlgMul_iff mulV).mp hmulV).1
      ((isStabilizingPair_iff _ _ _ _ _ _ _).mpr ⟨h1, h2⟩) hbij
    refine ⟨φ, NonUnitalAlgHom.ext fun x ↦ CrossedProduct.ext ?_ ?_,
      NonUnitalAlgHom.ext fun u ↦ ?_⟩
    · change (φ (CrossedProduct.inl x)).fst = (CrossedProduct.inl x).fst
      rw [crossedEquivOfPair_apply, CrossedProduct.inl_fst, CrossedProduct.inl_snd, map_zero,
        add_zero, CrossedProduct.inl_fst]
    · change (φ (CrossedProduct.inl x)).snd = (CrossedProduct.inl x).snd
      rw [crossedEquivOfPair_apply, CrossedProduct.inl_snd, CrossedProduct.inl_snd]; rfl
    · let u' : CrossedProduct p₁.1.1 p₁.1.2 mulV := u
      change CrossedProduct.sndHom (φ u') = CrossedProduct.sndHom u'
      rw [CrossedProduct.sndHom_apply, CrossedProduct.sndHom_apply, crossedEquivOfPair_apply]; rfl
  · rintro ⟨φ, hstab, hcostab⟩
    let c₁ := crossedSystemOfPair mulV p₁; let c₂ := crossedSystemOfPair mulV p₂
    let φ' : CrossedProduct c₁.1.1 c₁.1.2.1 c₁.1.2.2 ≃ₙₐ[k]
        CrossedProduct c₂.1.1 c₂.1.2.1 c₂.1.2.2 := φ
    refine (isMulVCohomologous_iff_isCohomologous mulV p₁ p₂).mpr
      ((isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c₁ c₂).mpr
        ⟨φ', fun x ↦ ?_, fun u ↦ ?_⟩)
    · have hu : (CrossedProduct.inl ⟨x⟩ : CrossedProduct c₁.1.1 c₁.1.2.1 c₁.1.2.2) = ⟨x, 0⟩ :=
        CrossedProduct.ext (CrossedProduct.inl_fst ⟨x⟩) (CrossedProduct.inl_snd ⟨x⟩)
      have hv : (CrossedProduct.inl ⟨x⟩ : CrossedProduct c₂.1.1 c₂.1.2.1 c₂.1.2.2) = ⟨x, 0⟩ :=
        CrossedProduct.ext (CrossedProduct.inl_fst ⟨x⟩) (CrossedProduct.inl_snd ⟨x⟩)
      have hs := NonUnitalAlgHom.congr_fun hstab ⟨x⟩
      change φ' (CrossedProduct.inl ⟨x⟩) = CrossedProduct.inl ⟨x⟩ at hs; rwa [hu, hv] at hs
    · have hc := NonUnitalAlgHom.congr_fun hcostab u
      change CrossedProduct.sndHom (φ' u) = CrossedProduct.sndHom u at hc
      simpa [CrossedProduct.sndHom_apply] using hc
end CrossedExtensionBridge

section ExtSectionTransfer
section Helpers
variable {k : Type v} {A : Type u} {V : Type w} [Field k]
  [NonUnitalNonAssocRing A] [Module k A] [AddCommGroup V] [Module k V]

private noncomputable def extKerEquiv {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) : V ≃ₗ[k] LinearMap.ker (ext.π : ext.E →ₗ[k] A) :=
  (LinearMap.toBilinAlg mulV).trans
    ((LinearEquiv.ofInjective (ext.i : LinearMap.BilinAlg mulV →ₗ[k] ext.E)
        ext.i_injective).trans
      (LinearEquiv.ofEq _ _ ext.range_i_eq_ker_pi))
private theorem extKerEquiv_val {mulV : V →ₗ[k] V →ₗ[k] V} (ext : AlgExtension k A mulV)
    (v : V) : (extKerEquiv ext v : ext.E) = ext.i ⟨v⟩ := by
  have h1 : (extKerEquiv ext v : ext.E) = (LinearEquiv.ofInjective
      (ext.i : LinearMap.BilinAlg mulV →ₗ[k] ext.E) ext.i_injective
      (LinearMap.toBilinAlg mulV v) : ext.E) := rfl
  have h2 : (LinearEquiv.ofInjective
      (ext.i : LinearMap.BilinAlg mulV →ₗ[k] ext.E) ext.i_injective
      (LinearMap.toBilinAlg mulV v) : ext.E) = ext.i (LinearMap.toBilinAlg mulV v) :=
    LinearEquiv.ofInjective_apply _ _
  rw [h1, h2]; rfl
private noncomputable def actOfExtension {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) : A →ₗ[k] V →ₗ[k] V where
  toFun a := (extKerEquiv ext).symm.toLinearMap.comp
    ((actOfSection ext.π s a).comp (extKerEquiv ext).toLinearMap)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
private theorem actOfExtension_apply {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (a : A) (x : V) :
    actOfExtension ext s a x =
      (extKerEquiv ext).symm (actOfSection ext.π s a (extKerEquiv ext x)) := rfl
private noncomputable def fOfExtension {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a) :
    A →ₗ[k] A →ₗ[k] V where
  toFun a := (extKerEquiv ext).symm.toLinearMap.comp (fOfSection ext.π s hs a)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
private theorem fOfExtension_apply {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a) (a b : A) :
    fOfExtension ext s hs a b = (extKerEquiv ext).symm (fOfSection ext.π s hs a b) := rfl

private noncomputable def extCrossedProductEquiv {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a) :
    CrossedProduct (actOfExtension ext s) (fOfExtension ext s hs) mulV ≃ₙₐ[k]
      CrossedProduct (actOfSection ext.π s) (fOfSection ext.π s hs) (mulKer ext.π) where
  toFun u := ⟨extKerEquiv ext u.fst, u.snd⟩
  invFun u := ⟨(extKerEquiv ext).symm u.fst, u.snd⟩
  left_inv u := CrossedProduct.ext ((extKerEquiv ext).symm_apply_apply u.fst) rfl
  right_inv u := CrossedProduct.ext ((extKerEquiv ext).apply_symm_apply u.fst) rfl
  map_mul' u v := by
    refine CrossedProduct.ext ?_ rfl; apply Subtype.ext
    have hxy : ({ val := mulV u.fst v.fst } : LinearMap.BilinAlg mulV) = ⟨u.fst⟩ * ⟨v.fst⟩ :=
      LinearMap.BilinAlg.ext (LinearMap.BilinAlg.mul_val ⟨u.fst⟩ ⟨v.fst⟩).symm
    have hmul : (extKerEquiv ext (mulV u.fst v.fst) : ext.E) =
        (extKerEquiv ext u.fst : ext.E) * (extKerEquiv ext v.fst : ext.E) := by
      rw [extKerEquiv_val, extKerEquiv_val, extKerEquiv_val, hxy, map_mul]
    rw [CrossedProduct.mul_fst, CrossedProduct.mul_fst, Submodule.coe_add, Submodule.coe_add,
      Submodule.coe_add, mulKer_apply, actOfSection_apply, actOfSection_apply, fOfSection_apply,
      map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, Submodule.coe_add,
      actOfExtension_apply, actOfExtension_apply, fOfExtension_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      hmul, actOfSection_apply, actOfSection_apply, fOfSection_apply]
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private noncomputable def extSectionEquiv {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a) :
    CrossedProduct (actOfExtension ext s) (fOfExtension ext s hs) mulV ≃ₙₐ[k] ext.E :=
  (extCrossedProductEquiv ext s hs).trans (sectionEquiv ext.π s hs)
private theorem extSectionEquiv_apply {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a)
    (u : CrossedProduct (actOfExtension ext s) (fOfExtension ext s hs) mulV) :
    extSectionEquiv ext s hs u = (extKerEquiv ext u.fst : ext.E) + s u.snd := by
  rw [extSectionEquiv, NonUnitalAlgEquiv.trans_apply, sectionEquiv_apply]; rfl
private noncomputable def sectionOfExtension (mulV : V →ₗ[k] V →ₗ[k] V)
    (ext : AlgExtension k A mulV) : {s : A →ₗ[k] ext.E // ∀ a : A, ext.π (s a) = a} :=
  let h := (ext.π : ext.E →ₗ[k] A).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ext.pi_surjective)
  ⟨Classical.choose h, LinearMap.congr_fun (Classical.choose_spec h)⟩
end Helpers

section Equivalence
variable {k : Type v} {A : Type u} {V : Type w} [Field k] [Invertible (2 : k)]
  [NonUnitalNonAssocRing A] [Module k A] [IsFourAlgebra A] [AddCommGroup V] [Module k V]

private noncomputable def crossedPairOfExtension {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a) :
    crossedPairs k A mulV :=
  ⟨(actOfExtension ext s, fOfExtension ext s hs), (mem_crossedPairs_iff _ _ _ _).mpr <| by
    rw [isCrossedPair_iff, ← isFourAlgebra_crossedProduct_iff]
    exact (isFourAlgebra_congr (extSectionEquiv ext s hs)).mpr inferInstance⟩
variable [IsScalarTower k A A] [SMulCommClass k A A]
private theorem algExtensionEquiv_of_section {mulV : V →ₗ[k] V →ₗ[k] V}
    (ext : AlgExtension k A mulV) (s : A →ₗ[k] ext.E) (hs : ∀ a : A, ext.π (s a) = a) :
    AlgExtensionEquiv (algExtensionOfCrossedPair (crossedPairOfExtension ext s hs)) ext := by
  refine ⟨extSectionEquiv ext s hs, ?_, ?_⟩
  · ext v; change extSectionEquiv ext s hs (CrossedProduct.inl v) = ext.i v
    rw [extSectionEquiv_apply, CrossedProduct.inl_fst, CrossedProduct.inl_snd, extKerEquiv_val,
      map_zero, add_zero]
  · ext u; let u' : CrossedProduct (actOfExtension ext s) (fOfExtension ext s hs) mulV := u
    change ext.π (extSectionEquiv ext s hs u') = CrossedProduct.sndHom u'
    rw [extSectionEquiv_apply, map_add]
    have hx : ext.π (extKerEquiv ext u'.fst : ext.E) = 0 := (extKerEquiv ext u'.fst).2
    rw [hx, zero_add, hs, CrossedProduct.sndHom_apply]

/-- Classical extension classification (`\colabel{desccompcon}`, `\eqlabel{clasextprob}`,
lines 671–685): `\mathbb{H}^2_{\mathrm{nab}}(A, (V, mulV)) ≃ \mathrm{Ext}(A, (V, mulV))`. -/
noncomputable def nonAbelianH2EquivExt (mulV : V →ₗ[k] V →ₗ[k] V) (hmulV : IsFourAlgMul mulV) :
    NonAbelianH2 k A mulV ≃ Ext k A mulV where
  toFun := Quotient.lift
    (fun p ↦ Quotient.mk (algExtensionSetoid k A mulV) (algExtensionOfCrossedPair p))
    (fun p₁ p₂ h ↦ Quotient.sound ((isMulVCohomologous_iff_algExtensionEquiv hmulV p₁ p₂).mp h))
  invFun := Quotient.lift
    (fun ext ↦ let s := sectionOfExtension mulV ext
      Quotient.mk (crossedPairsSetoid k A mulV) (crossedPairOfExtension ext s.1 s.2))
    (fun ext₁ ext₂ h ↦ Quotient.sound <| by
      let s₁ := sectionOfExtension mulV ext₁; let s₂ := sectionOfExtension mulV ext₂
      exact (isMulVCohomologous_iff_algExtensionEquiv hmulV _ _).mpr
        (equivalence_algExtensionEquiv.trans (algExtensionEquiv_of_section ext₁ s₁.1 s₁.2)
          (equivalence_algExtensionEquiv.trans h
            (equivalence_algExtensionEquiv.symm (algExtensionEquiv_of_section ext₂ s₂.1 s₂.2)))))
  left_inv := Quotient.ind fun p ↦ Quotient.sound <| by
    let ext := algExtensionOfCrossedPair p; let s := sectionOfExtension mulV ext
    exact (isMulVCohomologous_iff_algExtensionEquiv hmulV _ _).mpr
      (algExtensionEquiv_of_section ext s.1 s.2)
  right_inv := Quotient.ind fun ext ↦ Quotient.sound <| by
    let s := sectionOfExtension mulV ext; exact algExtensionEquiv_of_section ext s.1 s.2

@[simp, grind =] theorem nonAbelianH2EquivExt_apply (mulV : V →ₗ[k] V →ₗ[k] V)
    (hmulV : IsFourAlgMul mulV) (p : crossedPairs k A mulV) :
    nonAbelianH2EquivExt mulV hmulV (Quotient.mk (crossedPairsSetoid k A mulV) p) =
      Quotient.mk (algExtensionSetoid k A mulV) (algExtensionOfCrossedPair p) := by rfl

/-- Any class `⟦ext⟧` maps under `(nonAbelianH2EquivExt mulV hmulV).symm` to the class whose
crossed product is equivalent to `ext`. -/
theorem nonAbelianH2EquivExt_symm_spec (mulV : V →ₗ[k] V →ₗ[k] V) (hmulV : IsFourAlgMul mulV)
    (ext : AlgExtension k A mulV) (p : crossedPairs k A mulV) :
    (nonAbelianH2EquivExt mulV hmulV).symm (Quotient.mk (algExtensionSetoid k A mulV) ext) =
        Quotient.mk (crossedPairsSetoid k A mulV) p ↔
      AlgExtensionEquiv (algExtensionOfCrossedPair p) ext := by
  have h1 : (nonAbelianH2EquivExt mulV hmulV).symm
        (Quotient.mk (algExtensionSetoid k A mulV) ext) =
      Quotient.mk (crossedPairsSetoid k A mulV) p ↔
      (Quotient.mk (algExtensionSetoid k A mulV) ext : Ext k A mulV) =
        nonAbelianH2EquivExt mulV hmulV (Quotient.mk (crossedPairsSetoid k A mulV) p) :=
    (nonAbelianH2EquivExt mulV hmulV).symm_apply_eq
  rw [h1, nonAbelianH2EquivExt_apply, ext_mk_eq_iff]
  exact ⟨equivalence_algExtensionEquiv.symm, equivalence_algExtensionEquiv.symm⟩
end Equivalence
end ExtSectionTransfer
end ClassicalExtensions

/-! ### 3. Abelian kernel decomposition `H²_▷(A, V₀)` (`\colabel{cazuabspargere}`) -/

section AbelianTwoCocycleDefs
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- A bilinear map `f : A →ₗ[R] A →ₗ[R] V` is a *symmetric abelian `2`-cocycle* for `act`. -/
def IsAbelianTwoCocycle (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V) : Prop :=
  (∀ a b : A, f a b = f b a) ∧ ∀ a : A, f (a * a) (a * a) + (2 : R) • act (a * a) (f a a) = 0
theorem isAbelianTwoCocycle_def (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V) :
    IsAbelianTwoCocycle act f = ((∀ a b : A, f a b = f b a) ∧
      ∀ a : A, f (a * a) (a * a) + (2 : R) • act (a * a) (f a a) = 0) := by rfl
@[simp, grind =] theorem isAbelianTwoCocycle_iff (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) :
    IsAbelianTwoCocycle act f ↔ (∀ a b : A, f a b = f b a) ∧
      ∀ a : A, f (a * a) (a * a) + (2 : R) • act (a * a) (f a a) = 0 := Iff.rfl
end AbelianTwoCocycleDefs

/-- The set `Z²_▷(A, V₀)` of symmetric abelian `2`-cocycles for `act : A →ₗ[R] V →ₗ[R] V`. -/
def abelianTwoCocycles (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V] (act : A →ₗ[R] V →ₗ[R] V) :
    Set (A →ₗ[R] A →ₗ[R] V) := {f | IsAbelianTwoCocycle act f}
theorem abelianTwoCocycles_def (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommMonoid V] [Module R V] [SMulCommClass R R V] (act : A →ₗ[R] V →ₗ[R] V) :
    abelianTwoCocycles R A V act = {f | IsAbelianTwoCocycle act f} := by rfl
@[simp, grind =] theorem mem_abelianTwoCocycles_iff (R A V : Type*) [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [AddCommMonoid V] [Module R V]
    [SMulCommClass R R V] (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V) :
    f ∈ abelianTwoCocycles R A V act ↔ IsAbelianTwoCocycle act f := Iff.rfl

section AbelianCohomology
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Two symmetric abelian `2`-cocycles `f, f'` are `0`-cohomologous (`\eqlabel{cazslab}`). -/
def IsAbelianCohomologous (act : A →ₗ[R] V →ₗ[R] V) (f f' : abelianTwoCocycles R A V act) :
    Prop := ∃ r : A →ₗ[R] V, ∀ a b : A, f.1 a b = f'.1 a b + act a (r b) + act b (r a) - r (a * b)
theorem isAbelianCohomologous_def (act : A →ₗ[R] V →ₗ[R] V)
    (f f' : abelianTwoCocycles R A V act) :
    IsAbelianCohomologous act f f' = (∃ r : A →ₗ[R] V,
      ∀ a b : A, f.1 a b = f'.1 a b + act a (r b) + act b (r a) - r (a * b)) := by rfl
@[simp, grind =] theorem isAbelianCohomologous_iff (act : A →ₗ[R] V →ₗ[R] V)
    (f f' : abelianTwoCocycles R A V act) :
    IsAbelianCohomologous act f f' ↔ ∃ r : A →ₗ[R] V,
      ∀ a b : A, f.1 a b = f'.1 a b + act a (r b) + act b (r a) - r (a * b) := Iff.rfl

/-- `IsAbelianCohomologous act` is an equivalence relation on `abelianTwoCocycles R A V act`. -/
theorem equivalence_isAbelianCohomologous (act : A →ₗ[R] V →ₗ[R] V) :
    Equivalence (IsAbelianCohomologous (R := R) (A := A) (V := V) act) where
  refl f := ⟨0, fun a b ↦ by simp⟩
  symm := fun ⟨r, hr⟩ ↦ ⟨-r, fun a b ↦ by
    have h := hr a b; simp only [LinearMap.neg_apply, map_neg]; rw [h]; abel⟩
  trans := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, fun a b ↦ by
    have ha := h₁ a b; have hb := h₂ a b; simp only [LinearMap.add_apply, map_add]; rw [ha, hb]
    abel⟩
end AbelianCohomology

/-- Setoid of `0`-cohomologous symmetric abelian `2`-cocycles. -/
def abelianTwoCocyclesSetoid (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]
    (act : A →ₗ[R] V →ₗ[R] V) : Setoid (abelianTwoCocycles R A V act) :=
  ⟨IsAbelianCohomologous act, equivalence_isAbelianCohomologous act⟩
@[simp, grind =] theorem abelianTwoCocyclesSetoid_r {R A V : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [AddCommGroup V] [Module R V]
    [SMulCommClass R R V] (act : A →ₗ[R] V →ₗ[R] V) (f₁ f₂ : abelianTwoCocycles R A V act) :
    (abelianTwoCocyclesSetoid R A V act).r f₁ f₂ ↔ IsAbelianCohomologous act f₁ f₂ := Iff.rfl

/-- Second abelian cohomology group `\mathrm{H}^2_{\triangleright}(A, V_0)` (lines 725–727). -/
@[expose] def H2Act (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommGroup V] [Module R V] [SMulCommClass R R V] (act : A →ₗ[R] V →ₗ[R] V) : Type _ :=
  Quotient (abelianTwoCocyclesSetoid R A V act)
/-- Two abelian `2`-cocycles represent the same class in `H2Act` iff `0`-cohomologous. -/
theorem h2Act_mk_eq_iff {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommGroup V] [Module R V] [SMulCommClass R R V] (act : A →ₗ[R] V →ₗ[R] V)
    (f₁ f₂ : abelianTwoCocycles R A V act) :
    Quotient.mk (abelianTwoCocyclesSetoid R A V act) f₁ =
      Quotient.mk (abelianTwoCocyclesSetoid R A V act) f₂ ↔
      IsAbelianCohomologous act f₁ f₂ := Quotient.eq (r := abelianTwoCocyclesSetoid R A V act)

section AbelianKernelDecomposition
variable {R A V : Type*} [Semiring R] [Invertible (2 : R)] [NonUnitalNonAssocSemiring A]
  [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Characterization of crossed pairs for the trivial multiplication `0` (`\eqlabel{celmais}`). -/
theorem isCrossedPair_zero_iff (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V) :
    IsCrossedPair (0 : V →ₗ[R] V →ₗ[R] V) (act, f) ↔
      IsModule act ∧ IsAbelianTwoCocycle act f := by
  rw [isCrossedPair_iff, abelianKernel_isCrossedTriple_iff, isAbelianTwoCocycle_iff]

/-- Abelian kernel decomposition (`\colabel{cazuabspargere}`, `\eqlabel{balsoi2}`):
`\mathbb{H}^2_{\mathrm{nab}}(A, V₀)` is equivalent to the disjoint union over all `A`-module
structures `act` on `V` of `\mathrm{H}^2_{\triangleright}(A, V₀)`. -/
def nonAbelianH2AbelianEquivSigma : NonAbelianH2 R A (0 : V →ₗ[R] V →ₗ[R] V) ≃
    Σ act : {act : A →ₗ[R] V →ₗ[R] V // IsModule act}, H2Act R A V act.1 where
  toFun := Quotient.lift
    (fun p ↦ have hp : IsModule p.1.1 ∧ IsAbelianTwoCocycle p.1.1 p.1.2 :=
        (isCrossedPair_zero_iff p.1.1 p.1.2).mp ((mem_crossedPairs_iff _ _ _ _).mp p.2)
      ⟨⟨p.1.1, hp.1⟩, Quotient.mk (abelianTwoCocyclesSetoid R A V p.1.1)
        ⟨p.1.2, (mem_abelianTwoCocycles_iff _ _ _ _ _).mpr hp.2⟩⟩)
    (fun p₁ p₂ h ↦ by
      obtain ⟨r, h1, h2⟩ := (isMulVCohomologous_iff _ p₁ p₂).mp h
      have hact : p₁.1.1 = p₂.1.1 := by
        ext a x; simpa only [LinearMap.zero_apply, add_zero] using h1 a x
      rcases p₁ with ⟨⟨act₁, f₁⟩, hp₁⟩; rcases p₂ with ⟨⟨act₂, f₂⟩, hp₂⟩
      dsimp only at hact h2 ⊢; subst hact; congr 1
      exact Quotient.sound ⟨r, fun a b ↦ by
        simpa only [LinearMap.zero_apply, add_zero] using h2 a b⟩)
  invFun s := Quotient.lift
    (fun f ↦ Quotient.mk (crossedPairsSetoid R A (0 : V →ₗ[R] V →ₗ[R] V))
      ⟨(s.1.1, f.1), (mem_crossedPairs_iff _ _ _ _).mpr
        ((isCrossedPair_zero_iff s.1.1 f.1).mpr ⟨s.1.2,
          (mem_abelianTwoCocycles_iff _ _ _ _ _).mp f.2⟩)⟩)
    (fun f₁ f₂ h ↦ by
      obtain ⟨r, hr⟩ := (abelianTwoCocyclesSetoid_r _ _ _).mp h
      exact Quotient.sound ⟨r, fun a x ↦ by simp, fun a b ↦ by
        simpa only [LinearMap.zero_apply, add_zero] using hr a b⟩) s.2
  left_inv := Quotient.ind fun _ ↦ by rfl
  right_inv s := by rcases s with ⟨⟨act, hact⟩, q⟩; exact Quotient.inductionOn q fun _ ↦ by rfl

@[simp, grind =] theorem nonAbelianH2AbelianEquivSigma_apply
    (p : crossedPairs R A (0 : V →ₗ[R] V →ₗ[R] V)) :
    nonAbelianH2AbelianEquivSigma (Quotient.mk (crossedPairsSetoid R A _) p) =
      have hp : IsModule p.1.1 ∧ IsAbelianTwoCocycle p.1.1 p.1.2 :=
        (isCrossedPair_zero_iff p.1.1 p.1.2).mp ((mem_crossedPairs_iff _ _ _ _).mp p.2)
      ⟨⟨p.1.1, hp.1⟩, Quotient.mk (abelianTwoCocyclesSetoid R A V p.1.1)
        ⟨p.1.2, (mem_abelianTwoCocycles_iff _ _ _ _ _).mpr hp.2⟩⟩ := by rfl
@[simp, grind =] theorem nonAbelianH2AbelianEquivSigma_symm_apply
    (act : {act : A →ₗ[R] V →ₗ[R] V // IsModule act}) (f : abelianTwoCocycles R A V act.1) :
    (nonAbelianH2AbelianEquivSigma (R := R) (A := A) (V := V)).symm
        ⟨act, Quotient.mk (abelianTwoCocyclesSetoid R A V act.1) f⟩ =
      Quotient.mk (crossedPairsSetoid R A (0 : V →ₗ[R] V →ₗ[R] V))
        ⟨(act.1, f.1), (mem_crossedPairs_iff _ _ _ _).mpr
          ((isCrossedPair_zero_iff act.1 f.1).mpr ⟨act.2,
            (mem_abelianTwoCocycles_iff _ _ _ _ _).mp f.2⟩)⟩ := by rfl
end AbelianKernelDecomposition

/-! ### 4. Positive nontriviality witnesses over `ℚ` -/

section NontrivialWitnesses
private def witnessActRat : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).comp (toAbelianAlg ℚ ℚ).symm.toLinearMap
private theorem witnessActRat_isModule : IsModule witnessActRat := by
  rw [isModule_iff]; intro a x; rw [AbelianAlg.mul_eq_zero, map_zero, LinearMap.zero_apply]

/-- Zero crossed pair `(0, 0)` on `(AbelianAlg ℚ, ℚ)` for `mulV = 0`. -/
def witnessCrossedPairZeroRat : crossedPairs ℚ (AbelianAlg ℚ) (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) :=
  ⟨(0, 0), (mem_crossedPairs_iff _ _ _ _).mpr ((isCrossedPair_zero_iff 0 0).mpr
    ⟨(isModule_iff _).mpr fun _ _ ↦ rfl, ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩⟩)⟩
/-- Nonzero crossed pair `(witnessActRat, 0)` on `(AbelianAlg ℚ, ℚ)` for `mulV = 0`. -/
def witnessCrossedPairNonzeroRat : crossedPairs ℚ (AbelianAlg ℚ) (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) :=
  ⟨(witnessActRat, 0), (mem_crossedPairs_iff _ _ _ _).mpr
    ((isCrossedPair_zero_iff witnessActRat 0).mpr
      ⟨witnessActRat_isModule, ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩⟩)⟩

/-- `witnessCrossedPairNonzeroRat` and `witnessCrossedPairZeroRat` are not `0`-cohomologous. -/
theorem witnessCrossedPair_not_cohomologous_rat :
    ¬ IsMulVCohomologous (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)
      witnessCrossedPairNonzeroRat witnessCrossedPairZeroRat := by
  intro h; obtain ⟨_, hact, _⟩ := (isMulVCohomologous_iff _ _ _).mp h
  have h1 := hact (toAbelianAlg ℚ ℚ 1) 1
  simp only [witnessCrossedPairNonzeroRat, witnessCrossedPairZeroRat, LinearMap.zero_apply,
    add_zero] at h1
  change (LinearMap.mul ℚ ℚ ((toAbelianAlg ℚ ℚ).symm (toAbelianAlg ℚ ℚ 1))) 1 = 0 at h1
  rw [LinearEquiv.symm_apply_apply, LinearMap.mul_apply', mul_one] at h1; norm_num at h1
/-- `NonAbelianH2 ℚ (AbelianAlg ℚ) 0` has at least two distinct cohomology classes. -/
theorem nontrivial_nonAbelianH2_rat :
    Nontrivial (NonAbelianH2 ℚ (AbelianAlg ℚ) (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)) :=
  ⟨⟨_, _, (ne_eq _ _).symm ▸
    (nonAbelianH2_mk_eq_iff _ _ _).not.mpr witnessCrossedPair_not_cohomologous_rat⟩⟩
/-- `Ext ℚ (AbelianAlg ℚ) 0` has at least two distinct extension classes. -/
theorem nontrivial_ext_rat : Nontrivial (Ext ℚ (AbelianAlg ℚ) (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)) := by
  let e := nonAbelianH2EquivExt (A := AbelianAlg ℚ) (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)
    ((isFourAlgMul_iff _).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩)
  obtain ⟨x, y, hxy⟩ := nontrivial_nonAbelianH2_rat.exists_pair_ne
  exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩

private def witnessCocycleMapRat : AbelianAlg ℚ →ₗ[ℚ] AbelianAlg ℚ →ₗ[ℚ] ℚ :=
  ((LinearMap.mul ℚ ℚ).comp (toAbelianAlg ℚ ℚ).symm.toLinearMap).flip.comp
    (toAbelianAlg ℚ ℚ).symm.toLinearMap

/-- Zero symmetric abelian `2`-cocycle in `abelianTwoCocycles ℚ (AbelianAlg ℚ) ℚ 0`. -/
def witnessAbelianCocycleZeroRat : abelianTwoCocycles ℚ (AbelianAlg ℚ) ℚ 0 :=
  ⟨0, (mem_abelianTwoCocycles_iff _ _ _ _ _).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩⟩
/-- Nonzero symmetric abelian `2`-cocycle `(a, b) ↦ a * b` in `abelianTwoCocycles`. -/
def witnessAbelianCocycleNonzeroRat : abelianTwoCocycles ℚ (AbelianAlg ℚ) ℚ 0 :=
  ⟨witnessCocycleMapRat, (mem_abelianTwoCocycles_iff _ _ _ _ _).mpr
    ⟨fun a b ↦ by simp only [witnessCocycleMapRat, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.mul_apply']; exact mul_comm _ _,
      fun a ↦ by simp only [AbelianAlg.mul_eq_zero, map_zero, LinearMap.zero_apply, smul_zero,
        add_zero]⟩⟩

/-- `witnessAbelianCocycleNonzeroRat` and `witnessAbelianCocycleZeroRat` are not
`0`-cohomologous. -/
theorem witnessAbelianCocycle_not_cohomologous_rat :
    ¬ IsAbelianCohomologous (0 : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)
      witnessAbelianCocycleNonzeroRat witnessAbelianCocycleZeroRat := by
  intro h; obtain ⟨r, hr⟩ := (isAbelianCohomologous_iff _ _ _).mp h
  have h1 := hr (toAbelianAlg ℚ ℚ 1) (toAbelianAlg ℚ ℚ 1)
  simp only [witnessAbelianCocycleNonzeroRat, witnessAbelianCocycleZeroRat, LinearMap.zero_apply,
    add_zero, AbelianAlg.mul_eq_zero, map_zero, sub_zero] at h1
  change (toAbelianAlg ℚ ℚ).symm (toAbelianAlg ℚ ℚ 1) *
      (toAbelianAlg ℚ ℚ).symm (toAbelianAlg ℚ ℚ 1) = 0 at h1
  rw [LinearEquiv.symm_apply_apply, mul_one] at h1; norm_num at h1
/-- `H2Act ℚ (AbelianAlg ℚ) ℚ 0` has at least two distinct cohomology classes. -/
theorem nontrivial_h2Act_rat : Nontrivial (H2Act ℚ (AbelianAlg ℚ) ℚ 0) :=
  ⟨⟨_, _, (ne_eq _ _).symm ▸
    (h2Act_mk_eq_iff _ _ _).not.mpr witnessAbelianCocycle_not_cohomologous_rat⟩⟩
end NontrivialWitnesses

end Papers.arxiv_2204_09474
