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

public import Papers.arxiv_2204_09474.CrossedProduct

/-!
# Stabilizing Morphisms and the Galois Group of Crossed Products of $4$-Algebras

Section 2b of G. Militaru, *Crossed products of $4$-algebras. Applications*
(`main.tex`, lines 508–586).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsStabilizingPair`, `isStabilizingPair_def`, `isStabilizingPair_iff`,
  `not_exists_stabilizingHom_of_mul_ne`
- `crossedHomOfPair`, `crossedHomOfPair_apply`, `crossedHomOfPair_fst`, `crossedHomOfPair_snd`,
  `crossedHomOfPair_stabilizes`, `crossedHomOfPair_of_isCrossedTriple`
- `stabilizingHom_eq_crossedHomOfPair`, `stabilizingHomEquiv`,
  `stabilizingHomEquiv_of_isCrossedTriple`
- `crossedEquivOfPair`, `bijective_crossedHomOfPair_iff`, `costabilizes_crossedHomOfPair_iff`
- `galoisSubgroup`, `mem_galoisSubgroup_iff`, `algHomOfAut`, `crossedProductGaloisSubgroup`,
  `mem_crossedProductGaloisSubgroup_iff`, `galoisEquivSubgroup`,
  `galoisEquivSubgroup_of_isCrossedTriple`
- `witnessCrossedGaloisElem`, `witnessGaloisElem`,
  `nontrivial_crossedProductGaloisSubgroup_rat`, `nontrivial_galoisSubgroup_rat`

## Source correspondence

- `\lelabel{HHH}` (lines 512–563): `IsStabilizingPair`, `not_exists_stabilizingHom_of_mul_ne`,
  `crossedHomOfPair`, `stabilizingHom_eq_crossedHomOfPair`, `stabilizingHomEquiv`,
  `crossedEquivOfPair`, `bijective_crossedHomOfPair_iff`, `costabilizes_crossedHomOfPair_iff`.
- `\eqlabel{gal}` and `\colabel{galgr}` (lines 563–586): `galoisSubgroup`,
  `crossedProductGaloisSubgroup`, `galoisEquivSubgroup`.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra

/-! ### 1. Stabilizing morphisms between crossed products (`\lelabel{HHH}`) -/

section StabilizingPairs

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Compatibility equations `(M1)` and `(M2)` for a pair `(r, α)` to induce an algebra morphism
`CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV` stabilizing `V`. -/
def IsStabilizingPair (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (act' : A →ₗ[R] V →ₗ[R] V) (f' : A →ₗ[R] A →ₗ[R] V)
    (r : A →ₗ[R] V) (α : A →ₙₐ[R] A) : Prop :=
  (∀ (a : A) (x : V), act a x = act' (α a) x + mulV (r a) x) ∧
    (∀ a b : A, f a b = f' (α a) (α b) + act' (α a) (r b) + act' (α b) (r a) +
      mulV (r a) (r b) - r (a * b))

/-- Definitional unfolding of `IsStabilizingPair`. -/
theorem isStabilizingPair_def (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (act' : A →ₗ[R] V →ₗ[R] V) (f' : A →ₗ[R] A →ₗ[R] V)
    (r : A →ₗ[R] V) (α : A →ₙₐ[R] A) :
    IsStabilizingPair act f mulV act' f' r α =
      ((∀ (a : A) (x : V), act a x = act' (α a) x + mulV (r a) x) ∧
        (∀ a b : A, f a b = f' (α a) (α b) + act' (α a) (r b) + act' (α b) (r a) +
          mulV (r a) (r b) - r (a * b))) := by rfl

@[simp, grind =] theorem isStabilizingPair_iff (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) (act' : A →ₗ[R] V →ₗ[R] V)
    (f' : A →ₗ[R] A →ₗ[R] V) (r : A →ₗ[R] V) (α : A →ₙₐ[R] A) :
    IsStabilizingPair act f mulV act' f' r α ↔
      (∀ (a : A) (x : V), act a x = act' (α a) x + mulV (r a) x) ∧
        (∀ a b : A, f a b = f' (α a) (α b) + act' (α a) (r b) + act' (α b) (r a) +
          mulV (r a) (r b) - r (a * b)) := Iff.rfl

end StabilizingPairs

section NonExistence

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- If `mulV ≠ mulV'`, there is no non-unital `R`-algebra homomorphism
`CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV'` stabilizing `V`. -/
theorem not_exists_stabilizingHom_of_mul_ne (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (act' : A →ₗ[R] V →ₗ[R] V) (f' : A →ₗ[R] A →ₗ[R] V)
    (mulV' : V →ₗ[R] V →ₗ[R] V) (hmul : mulV ≠ mulV') :
    ¬ ∃ ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV',
      ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩ := by
  rintro ⟨ψ, hstab⟩; apply hmul; ext x y
  have h1 : (⟨x, 0⟩ * ⟨y, 0⟩ : CrossedProduct act f mulV) = ⟨mulV x y, 0⟩ := by ext <;> simp
  have h2 : (⟨x, 0⟩ * ⟨y, 0⟩ : CrossedProduct act' f' mulV') = ⟨mulV' x y, 0⟩ := by ext <;> simp
  have heq : (ψ ⟨mulV x y, 0⟩).fst = (⟨mulV' x y, 0⟩ : CrossedProduct act' f' mulV').fst := by
    rw [← h1, map_mul, hstab x, hstab y, h2]
  simpa [hstab (mulV x y)] using heq

end NonExistence

section StabilizingMorphisms

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

section PairMaps

variable {act act' : A →ₗ[R] V →ₗ[R] V} {f f' : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}
  {r : A →ₗ[R] V} {α : A →ₙₐ[R] A}

/-- The algebra homomorphism `CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV`
defined by `(x, a) ↦ (x + r a, α a)` from a stabilizing pair `(r, α)`. -/
def crossedHomOfPair (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) :
    CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV where
  toFun u := ⟨u.fst + r u.snd, α u.snd⟩
  map_mul' u v := by
    obtain ⟨hM1, hM2⟩ := (isStabilizingPair_iff act f mulV act' f' r α).mp hpair
    ext
    · simp only [CrossedProduct.mul_fst, CrossedProduct.mul_snd, map_add, LinearMap.add_apply]
      rw [hM1 u.snd v.fst, hM1 v.snd u.fst, hmul (r v.snd) u.fst, hM2 u.snd v.snd]; abel
    · simp only [CrossedProduct.mul_snd, map_mul]
  map_zero' := by ext <;> simp
  map_add' u v := by
    ext <;> [simp only [CrossedProduct.add_fst, CrossedProduct.add_snd, map_add];
      simp only [CrossedProduct.add_snd, map_add]]
    abel
  map_smul' c u := by
    ext <;> [simp only [CrossedProduct.smul_fst, CrossedProduct.smul_snd, map_smul, smul_add];
      simp only [CrossedProduct.smul_snd, map_smul]] <;> rfl

@[simp, grind =] theorem crossedHomOfPair_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (u : CrossedProduct act f mulV) :
    crossedHomOfPair hmul hpair u = ⟨u.fst + r u.snd, α u.snd⟩ := by rfl

@[grind =] theorem crossedHomOfPair_fst (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (u : CrossedProduct act f mulV) :
    (crossedHomOfPair hmul hpair u).fst = u.fst + r u.snd := by rfl

@[grind =] theorem crossedHomOfPair_snd (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (u : CrossedProduct act f mulV) :
    (crossedHomOfPair hmul hpair u).snd = α u.snd := by rfl

/-- Every `crossedHomOfPair` stabilizes `V`. -/
theorem crossedHomOfPair_stabilizes (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (x : V) :
    crossedHomOfPair hmul hpair ⟨x, 0⟩ = ⟨x, 0⟩ := by ext <;> simp

/-- Every crossed system `IsCrossedTriple act f mulV` has commutative `mulV`. -/
theorem IsCrossedTriple.mulV_comm (hCT : IsCrossedTriple act f mulV) :
    ∀ x y : V, mulV x y = mulV y x :=
  ((isFourAlgMul_iff mulV).mp ((isCrossedTriple_iff act f mulV).mp hCT).1.1).1

/-- Specialization of `crossedHomOfPair` when `(act, f, mulV)` is a crossed system. -/
def crossedHomOfPair_of_isCrossedTriple (hCT : IsCrossedTriple act f mulV)
    (hpair : IsStabilizingPair act f mulV act' f' r α) :
    CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV :=
  crossedHomOfPair hCT.mulV_comm hpair

@[simp, grind =] theorem crossedHomOfPair_of_isCrossedTriple_eq
    (hCT : IsCrossedTriple act f mulV) (hpair : IsStabilizingPair act f mulV act' f' r α) :
    crossedHomOfPair_of_isCrossedTriple hCT hpair = crossedHomOfPair hCT.mulV_comm hpair := by rfl

end PairMaps

section Classification

variable {act act' : A →ₗ[R] V →ₗ[R] V} {f f' : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}

private def linOfStabilizingHom
    (ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV) : A →ₗ[R] V where
  toFun a := (ψ ⟨0, a⟩).fst
  map_add' a b := by
    have h0 : (⟨0, a + b⟩ : CrossedProduct act f mulV) = ⟨0, a⟩ + ⟨0, b⟩ := by ext <;> simp
    rw [h0, map_add, CrossedProduct.add_fst]
  map_smul' c a := by
    have h0 : (⟨0, c • a⟩ : CrossedProduct act f mulV) = c • ⟨0, a⟩ := by ext <;> simp
    rw [h0, map_smul, CrossedProduct.smul_fst, RingHom.id_apply]

private def algHomOfStabilizingHom
    (ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV)
    (hstab : ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩) : A →ₙₐ[R] A where
  toFun a := (ψ ⟨0, a⟩).snd
  map_mul' a b := by
    have hmul : (⟨0, a⟩ * ⟨0, b⟩ : CrossedProduct act f mulV) = ⟨f a b, 0⟩ + ⟨0, a * b⟩ := by
      ext <;> simp
    have hs := congrArg CrossedProduct.snd (congrArg ψ hmul)
    rw [map_mul, map_add, hstab (f a b)] at hs; simpa using hs.symm
  map_zero' := by rw [show (⟨0, 0⟩ : CrossedProduct act f mulV) = 0 from rfl, map_zero]; rfl
  map_add' a b := by
    have h0 : (⟨0, a + b⟩ : CrossedProduct act f mulV) = ⟨0, a⟩ + ⟨0, b⟩ := by ext <;> simp
    rw [h0, map_add, CrossedProduct.add_snd]
  map_smul' c a := by
    have h0 : (⟨0, c • a⟩ : CrossedProduct act f mulV) = c • ⟨0, a⟩ := by ext <;> simp
    rw [h0, map_smul, CrossedProduct.smul_snd]; rfl

private theorem stabilizingHom_pair_valid
    (ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV)
    (hstab : ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩) :
    IsStabilizingPair act f mulV act' f' (linOfStabilizingHom ψ)
      (algHomOfStabilizingHom ψ hstab) := by
  rw [isStabilizingPair_iff]; refine ⟨fun a x ↦ ?_, fun a b ↦ ?_⟩
  · have hprod : (⟨0, a⟩ * ⟨x, 0⟩ : CrossedProduct act f mulV) = ⟨act a x, 0⟩ := by ext <;> simp
    have h1 := congrArg CrossedProduct.fst (congrArg ψ hprod)
    rw [map_mul, hstab (act a x), hstab x] at h1
    simpa [linOfStabilizingHom, algHomOfStabilizingHom, add_comm] using h1.symm
  · have hprod : (⟨0, a⟩ * ⟨0, b⟩ : CrossedProduct act f mulV) = ⟨f a b, 0⟩ + ⟨0, a * b⟩ := by
      ext <;> simp
    have h1 := congrArg CrossedProduct.fst (congrArg ψ hprod)
    rw [map_mul, map_add, hstab (f a b)] at h1
    have h1' : f a b + linOfStabilizingHom ψ (a * b) =
        mulV (linOfStabilizingHom ψ a) (linOfStabilizingHom ψ b) +
          act' (algHomOfStabilizingHom ψ hstab a) (linOfStabilizingHom ψ b) +
          act' (algHomOfStabilizingHom ψ hstab b) (linOfStabilizingHom ψ a) +
          f' (algHomOfStabilizingHom ψ hstab a) (algHomOfStabilizingHom ψ hstab b) := by
      simpa [linOfStabilizingHom, algHomOfStabilizingHom] using h1.symm
    apply eq_sub_of_add_eq; rw [h1']; abel

private theorem stabilizingHom_eq_of_pair (hmul : ∀ x y : V, mulV x y = mulV y x)
    (ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV)
    (hstab : ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩) :
    ψ = crossedHomOfPair hmul (stabilizingHom_pair_valid ψ hstab) := by
  have hu : ∀ u : CrossedProduct act f mulV, u = ⟨u.fst, 0⟩ + ⟨0, u.snd⟩ := fun u ↦ by
    ext <;> simp
  ext u
  · conv_lhs => rw [hu u, map_add, hstab u.fst]
    simp [linOfStabilizingHom]
  · conv_lhs => rw [hu u, map_add, hstab u.fst]
    simp [algHomOfStabilizingHom]

/-- Every stabilizing homomorphism `CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV`
is uniquely of the form `crossedHomOfPair hmul hp`. -/
theorem stabilizingHom_eq_crossedHomOfPair (hmul : ∀ x y : V, mulV x y = mulV y x)
    (ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV)
    (hstab : ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩) :
    ∃! p : (A →ₗ[R] V) × (A →ₙₐ[R] A),
      ∃ hp : IsStabilizingPair act f mulV act' f' p.1 p.2, ψ = crossedHomOfPair hmul hp := by
  refine ⟨(linOfStabilizingHom ψ, algHomOfStabilizingHom ψ hstab),
    ⟨stabilizingHom_pair_valid ψ hstab, stabilizingHom_eq_of_pair hmul ψ hstab⟩, ?_⟩
  rintro ⟨r, α⟩ ⟨hp, rfl⟩; ext a <;> simp [linOfStabilizingHom, algHomOfStabilizingHom]

/-- Bijection between algebra homomorphisms `CrossedProduct act f mulV →ₙₐ[R] CrossedProduct
act' f' mulV` stabilizing `V` and stabilizing pairs `(r, α)`. -/
def stabilizingHomEquiv (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (act' : A →ₗ[R] V →ₗ[R] V) (f' : A →ₗ[R] A →ₗ[R] V)
    (hmul : ∀ x y : V, mulV x y = mulV y x) :
    {ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV //
      ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩} ≃
      {p : (A →ₗ[R] V) × (A →ₙₐ[R] A) // IsStabilizingPair act f mulV act' f' p.1 p.2} where
  toFun ψ := ⟨(linOfStabilizingHom ψ.1, algHomOfStabilizingHom ψ.1 ψ.2),
    stabilizingHom_pair_valid ψ.1 ψ.2⟩
  invFun p := ⟨crossedHomOfPair hmul p.2, crossedHomOfPair_stabilizes hmul p.2⟩
  left_inv ψ := Subtype.ext (stabilizingHom_eq_of_pair hmul ψ.1 ψ.2).symm
  right_inv p := Subtype.ext (Prod.ext
    (by ext a; simp [linOfStabilizingHom]) (by ext a; simp [algHomOfStabilizingHom]))

@[simp, grind =] theorem stabilizingHomEquiv_apply_fst (hmul : ∀ x y : V, mulV x y = mulV y x)
    (ψ : {ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV //
      ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩}) (a : A) :
    (stabilizingHomEquiv act f mulV act' f' hmul ψ).1.1 a = (ψ.1 ⟨0, a⟩).fst := by rfl

@[simp, grind =] theorem stabilizingHomEquiv_apply_snd (hmul : ∀ x y : V, mulV x y = mulV y x)
    (ψ : {ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV //
      ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩}) (a : A) :
    (stabilizingHomEquiv act f mulV act' f' hmul ψ).1.2 a = (ψ.1 ⟨0, a⟩).snd := by rfl

theorem stabilizingHomEquiv_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (ψ : {ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV //
      ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩}) (a : A) :
    (stabilizingHomEquiv act f mulV act' f' hmul ψ).1.1 a = (ψ.1 ⟨0, a⟩).fst ∧
      (stabilizingHomEquiv act f mulV act' f' hmul ψ).1.2 a = (ψ.1 ⟨0, a⟩).snd := ⟨rfl, rfl⟩

@[simp, grind =] theorem stabilizingHomEquiv_symm_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (p : {p : (A →ₗ[R] V) × (A →ₙₐ[R] A) // IsStabilizingPair act f mulV act' f' p.1 p.2}) :
    ((stabilizingHomEquiv act f mulV act' f' hmul).symm p).1 = crossedHomOfPair hmul p.2 := by rfl

/-- Specialization of `stabilizingHomEquiv` when `(act, f, mulV)` is a crossed system. -/
def stabilizingHomEquiv_of_isCrossedTriple (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) (act' : A →ₗ[R] V →ₗ[R] V)
    (f' : A →ₗ[R] A →ₗ[R] V) (hCT : IsCrossedTriple act f mulV) :
    {ψ : CrossedProduct act f mulV →ₙₐ[R] CrossedProduct act' f' mulV //
      ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩} ≃
      {p : (A →ₗ[R] V) × (A →ₙₐ[R] A) // IsStabilizingPair act f mulV act' f' p.1 p.2} :=
  stabilizingHomEquiv act f mulV act' f' hCT.mulV_comm

@[simp, grind =] theorem stabilizingHomEquiv_of_isCrossedTriple_eq
    (hCT : IsCrossedTriple act f mulV) :
    stabilizingHomEquiv_of_isCrossedTriple act f mulV act' f' hCT =
      stabilizingHomEquiv act f mulV act' f' hCT.mulV_comm := by rfl

section Equivalences

variable {r : A →ₗ[R] V} {α : A →ₙₐ[R] A}

private def crossedEquivOfEquiv (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (eα : A ≃ₙₐ[R] A)
    (heα : eα.toNonUnitalAlgHom = α) :
    CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act' f' mulV where
  toFun u := crossedHomOfPair hmul hpair u
  invFun u := ⟨u.fst - r (eα.symm u.snd), eα.symm u.snd⟩
  left_inv u := by
    have hα : α u.snd = eα u.snd := (NonUnitalAlgHom.congr_fun heα u.snd).symm
    ext <;> simp [hα]
  right_inv u := by
    have hα : α (eα.symm u.snd) = u.snd := by
      rw [← NonUnitalAlgHom.congr_fun heα, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom,
        eα.apply_symm_apply]
    ext <;> simp [hα]
  map_mul' := (crossedHomOfPair hmul hpair).map_mul'
  map_add' := (crossedHomOfPair hmul hpair).map_add'
  map_smul' := (crossedHomOfPair hmul hpair).map_smul'

/-- Explicit algebra equivalence `CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act' f' mulV`
for a stabilizing pair `(r, α)` with `α` bijective, with inverse
`(x, a) ↦ (x - r (α⁻¹ a), α⁻¹ a)`. -/
noncomputable def crossedEquivOfPair (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (hα : Function.Bijective α) :
    CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act' f' mulV :=
  crossedEquivOfEquiv hmul hpair
    { Equiv.ofBijective α hα with
      map_mul' := α.map_mul', map_add' := α.map_add', map_smul' := α.map_smul' }
    (by ext a; rfl)

@[simp, grind =] theorem crossedEquivOfPair_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (hα : Function.Bijective α)
    (u : CrossedProduct act f mulV) :
    crossedEquivOfPair hmul hpair hα u = ⟨u.fst + r u.snd, α u.snd⟩ := by rfl

@[simp, grind =] theorem crossedEquivOfPair_symm_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) (hα : Function.Bijective α)
    (u : CrossedProduct act' f' mulV) :
    (crossedEquivOfPair hmul hpair hα).symm u =
      ⟨u.fst - r ((Equiv.ofBijective α hα).symm u.snd),
        (Equiv.ofBijective α hα).symm u.snd⟩ := by rfl

/-- `crossedHomOfPair hmul hpair` is bijective (an isomorphism of `4`-algebras) if and only if
`α` is bijective. -/
theorem bijective_crossedHomOfPair_iff (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) :
    Function.Bijective (crossedHomOfPair hmul hpair) ↔ Function.Bijective α := by
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩, fun hα ↦ ?_⟩
  · exact congrArg CrossedProduct.snd (hinj (a₁ := (⟨-r a, a⟩ : CrossedProduct act f mulV))
      (a₂ := ⟨-r b, b⟩) (by ext <;> simp [hab]))
  · obtain ⟨u, hu⟩ := hsurj ⟨0, b⟩; exact ⟨u.snd, congrArg CrossedProduct.snd hu⟩
  · exact (crossedEquivOfPair hmul hpair hα).bijective

/-- `crossedHomOfPair hmul hpair` co-stabilizes `A` iff `α = NonUnitalAlgHom.id R A`. -/
theorem costabilizes_crossedHomOfPair_iff (hmul : ∀ x y : V, mulV x y = mulV y x)
    (hpair : IsStabilizingPair act f mulV act' f' r α) :
    CrossedProduct.sndHom.comp (crossedHomOfPair hmul hpair) = CrossedProduct.sndHom ↔
      α = NonUnitalAlgHom.id R A := by
  refine ⟨fun h ↦ NonUnitalAlgHom.ext fun a ↦ ?_, fun h ↦ NonUnitalAlgHom.ext fun u ↦ ?_⟩
  · simpa using NonUnitalAlgHom.congr_fun h ⟨0, a⟩
  · simp [h]

end Equivalences

end Classification

end StabilizingMorphisms

/-! ### 2. Galois group `Gal(V # A / V)` (`\colabel{galgr}`, `\eqlabel{gal}`) -/

section GaloisSubgroupDef

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- The Galois group `Gal(V # A / V)` of automorphisms of `CrossedProduct act f mulV` fixing
`V` pointwise. -/
def galoisSubgroup (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    Subgroup (CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) where
  carrier := {φ | ∀ x : V, φ ⟨x, 0⟩ = ⟨x, 0⟩}
  one_mem' _ := rfl
  mul_mem' {φ ψ} hφ hψ x := by simp only [NonUnitalAlgEquiv.mul_apply, hψ x, hφ x]
  inv_mem' {φ} hφ x := by
    calc (φ⁻¹) ⟨x, 0⟩ = φ.symm ⟨x, 0⟩ := rfl
      _ = φ.symm (φ ⟨x, 0⟩) := by rw [hφ x]
      _ = ⟨x, 0⟩ := φ.symm_apply_apply ⟨x, 0⟩

/-- Definitional unfolding of `galoisSubgroup`. -/
theorem galoisSubgroup_def (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    (galoisSubgroup act f mulV :
      Set (CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV)) =
      {φ | ∀ x : V, φ ⟨x, 0⟩ = ⟨x, 0⟩} := by rfl

@[simp, grind =] theorem mem_galoisSubgroup_iff {act : A →ₗ[R] V →ₗ[R] V}
    {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}
    (φ : CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) :
    φ ∈ galoisSubgroup act f mulV ↔ ∀ x : V, φ ⟨x, 0⟩ = ⟨x, 0⟩ := Iff.rfl

end GaloisSubgroupDef

/-- Characterization of `galoisSubgroup` membership via `CrossedProduct.inl`. -/
theorem mem_galoisSubgroup_iff_inl {R A V : Type*} [CommRing R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommGroup V] [Module R V] {act : A →ₗ[R] V →ₗ[R] V}
    {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}
    (φ : CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) :
    φ ∈ galoisSubgroup act f mulV ↔
      ∀ x : LinearMap.BilinAlg mulV, φ (CrossedProduct.inl x) = CrossedProduct.inl x := by
  have hinl : ∀ x : LinearMap.BilinAlg mulV,
      CrossedProduct.inl (act := act) (f := f) x = ⟨x.val, 0⟩ := fun x ↦
    CrossedProduct.ext (CrossedProduct.inl_fst x) (CrossedProduct.inl_snd x)
  simp only [mem_galoisSubgroup_iff, hinl]
  exact ⟨fun h x ↦ h x.val, fun h x ↦ h ⟨x⟩⟩

section GaloisGroupIso

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Lift a multiplicative element of `GL_R(A)` to an algebra homomorphism `A →ₙₐ[R] A`. -/
def algHomOfAut (α : LinearMap.GeneralLinearGroup R A)
    (hα : ∀ a b : A, (α : A →ₗ[R] A) (a * b) = (α : A →ₗ[R] A) a * (α : A →ₗ[R] A) b) :
    A →ₙₐ[R] A where
  toFun := (α : A →ₗ[R] A); map_mul' := hα; map_zero' := (α : A →ₗ[R] A).map_zero
  map_add' := (α : A →ₗ[R] A).map_add; map_smul' := (α : A →ₗ[R] A).map_smul

@[simp, grind =] theorem algHomOfAut_apply (α : LinearMap.GeneralLinearGroup R A)
    (hα : ∀ a b : A, (α : A →ₗ[R] A) (a * b) = (α : A →ₗ[R] A) a * (α : A →ₗ[R] A) b) (a : A) :
    algHomOfAut α hα a = (α : A →ₗ[R] A) a := by rfl

private def algEquivOfAut (α : LinearMap.GeneralLinearGroup R A)
    (hα : ∀ a b : A, (α : A →ₗ[R] A) (a * b) = (α : A →ₗ[R] A) a * (α : A →ₗ[R] A) b) :
    A ≃ₙₐ[R] A where
  toFun := (α : A →ₗ[R] A); invFun := (↑α⁻¹ : A →ₗ[R] A)
  left_inv a := by
    change ((α⁻¹ * α : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) a = a
    rw [inv_mul_cancel]; rfl
  right_inv a := by
    change ((α * α⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) a = a
    rw [mul_inv_cancel]; rfl
  map_mul' := hα; map_add' := (α : A →ₗ[R] A).map_add; map_smul' := (α : A →ₗ[R] A).map_smul

private theorem aut_inv_map_mul (α : LinearMap.GeneralLinearGroup R A)
    (hα : ∀ a b : A, (α : A →ₗ[R] A) (a * b) = (α : A →ₗ[R] A) a * (α : A →ₗ[R] A) b)
    (a b : A) : (↑α⁻¹ : A →ₗ[R] A) (a * b) = (↑α⁻¹ : A →ₗ[R] A) a * (↑α⁻¹ : A →ₗ[R] A) b :=
  (algEquivOfAut α hα).symm.map_mul a b

private theorem aut_mul_map_mul (α β : LinearMap.GeneralLinearGroup R A)
    (hα : ∀ a b : A, (α : A →ₗ[R] A) (a * b) = (α : A →ₗ[R] A) a * (α : A →ₗ[R] A) b)
    (hβ : ∀ a b : A, (β : A →ₗ[R] A) (a * b) = (β : A →ₗ[R] A) a * (β : A →ₗ[R] A) b)
    (a b : A) :
    ((α * β : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) (a * b) =
      ((α * β : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) a *
        ((α * β : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) b := by
  change (α : A →ₗ[R] A) ((β : A →ₗ[R] A) (a * b)) =
    (α : A →ₗ[R] A) ((β : A →ₗ[R] A) a) * (α : A →ₗ[R] A) ((β : A →ₗ[R] A) b)
  rw [hβ a b, hα]

/-- The Galois subgroup `G_A^V(▷, f, ·_V)` inside `LinearSemidirectGroup R A V` when `mulV` is
commutative. -/
def crossedProductGaloisSubgroup (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (hmul : ∀ x y : V, mulV x y = mulV y x) :
    Subgroup (LinearSemidirectGroup R A V) where
  carrier := {p | ∃ hα : ∀ a b : A,
      (p.aut : A →ₗ[R] A) (a * b) = (p.aut : A →ₗ[R] A) a * (p.aut : A →ₗ[R] A) b,
    IsStabilizingPair act f mulV act f p.lin (algHomOfAut p.aut hα)}
  one_mem' := ⟨fun _ _ ↦ rfl, (isStabilizingPair_iff _ _ _ _ _ _ _).mpr
    ⟨fun a x ↦ by simp, fun a b ↦ by simp⟩⟩
  mul_mem' {p q} hp hq := by
    rcases hp with ⟨hα, hpS⟩; rcases hq with ⟨hβ, hqS⟩
    refine ⟨aut_mul_map_mul p.aut q.aut hα hβ, ?_⟩
    let ψ := (crossedHomOfPair hmul hpS).comp (crossedHomOfPair hmul hqS)
    have hstab : ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩ := fun x ↦ by simp [ψ]
    have hvalid := stabilizingHom_pair_valid ψ hstab
    have hlin : linOfStabilizingHom ψ = (p * q).lin := by
      ext a
      change (0 + q.lin a) + p.lin ((q.aut : A →ₗ[R] A) a) =
        q.lin a + p.lin ((q.aut : A →ₗ[R] A) a)
      rw [zero_add]
    have haut : algHomOfStabilizingHom ψ hstab =
        algHomOfAut (p * q).aut (aut_mul_map_mul p.aut q.aut hα hβ) := by ext a; rfl
    rwa [hlin, haut] at hvalid
  inv_mem' {p} hp := by
    rcases hp with ⟨hα, hpS⟩
    refine ⟨aut_inv_map_mul p.aut hα, ?_⟩
    let ep := crossedEquivOfEquiv hmul hpS (algEquivOfAut p.aut hα) (by ext a; rfl)
    let ψ := ep.symm.toNonUnitalAlgHom
    have hstab : ∀ x : V, ψ ⟨x, 0⟩ = ⟨x, 0⟩ := fun x ↦
      ep.symm_apply_eq.mpr (by ext <;> simp [ep, crossedEquivOfEquiv])
    have hvalid := stabilizingHom_pair_valid ψ hstab
    have hlin : linOfStabilizingHom ψ = p⁻¹.lin := by
      ext a
      change 0 - p.lin ((↑p.aut⁻¹ : A →ₗ[R] A) a) = -(p.lin ((↑p.aut⁻¹ : A →ₗ[R] A) a))
      rw [zero_sub]
    have haut : algHomOfStabilizingHom ψ hstab =
        algHomOfAut p⁻¹.aut (aut_inv_map_mul p.aut hα) := by ext a; rfl
    rwa [hlin, haut] at hvalid

section SubgroupLemmas

variable {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}

/-- Definitional unfolding of `crossedProductGaloisSubgroup`. -/
theorem crossedProductGaloisSubgroup_def (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V)
    (hmul : ∀ x y : V, mulV x y = mulV y x) :
    (crossedProductGaloisSubgroup act f mulV hmul : Set (LinearSemidirectGroup R A V)) =
      {p | ∃ hα : ∀ a b : A,
          (p.aut : A →ₗ[R] A) (a * b) = (p.aut : A →ₗ[R] A) a * (p.aut : A →ₗ[R] A) b,
        IsStabilizingPair act f mulV act f p.lin (algHomOfAut p.aut hα)} := by rfl

@[simp, grind =] theorem mem_crossedProductGaloisSubgroup_iff
    (hmul : ∀ x y : V, mulV x y = mulV y x) (p : LinearSemidirectGroup R A V) :
    p ∈ crossedProductGaloisSubgroup act f mulV hmul ↔
      ∃ hα : ∀ a b : A,
          (p.aut : A →ₗ[R] A) (a * b) = (p.aut : A →ₗ[R] A) a * (p.aut : A →ₗ[R] A) b,
        IsStabilizingPair act f mulV act f p.lin (algHomOfAut p.aut hα) := Iff.rfl

/-- Expanded membership characterization of `crossedProductGaloisSubgroup`. -/
theorem mem_crossedProductGaloisSubgroup_iff' (hmul : ∀ x y : V, mulV x y = mulV y x)
    (p : LinearSemidirectGroup R A V) :
    p ∈ crossedProductGaloisSubgroup act f mulV hmul ↔
      (∀ a b : A, (p.aut : A →ₗ[R] A) (a * b) = (p.aut : A →ₗ[R] A) a * (p.aut : A →ₗ[R] A) b) ∧
        (∀ (a : A) (x : V), act a x = act ((p.aut : A →ₗ[R] A) a) x + mulV (p.lin a) x) ∧
        (∀ a b : A, f a b = f ((p.aut : A →ₗ[R] A) a) ((p.aut : A →ₗ[R] A) b) +
          act ((p.aut : A →ₗ[R] A) a) (p.lin b) + act ((p.aut : A →ₗ[R] A) b) (p.lin a) +
          mulV (p.lin a) (p.lin b) - p.lin (a * b)) := by
  rw [mem_crossedProductGaloisSubgroup_iff]
  refine ⟨fun ⟨hα, hM⟩ ↦ ?_, fun ⟨hα, hM1, hM2⟩ ↦ ⟨hα, (isStabilizingPair_iff _ _ _ _ _ _ _).mpr
    ⟨hM1, hM2⟩⟩⟩
  obtain ⟨hM1, hM2⟩ := (isStabilizingPair_iff _ _ _ _ _ _ _).mp hM; exact ⟨hα, hM1, hM2⟩

end SubgroupLemmas

/-- The canonical group isomorphism `\vartheta : G_A^V(▷, f, ·_V) ≃* Gal(V # A / V)`
(`\colabel{galgr}`, `\eqlabel{gal}`). -/
def galoisEquivSubgroup (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (hmul : ∀ x y : V, mulV x y = mulV y x) :
    crossedProductGaloisSubgroup act f mulV hmul ≃* galoisSubgroup act f mulV where
  toFun p :=
    ⟨{ toFun := fun u ↦ ⟨u.fst + p.1.lin u.snd, (p.1.aut : A →ₗ[R] A) u.snd⟩
       invFun := fun u ↦
         ⟨u.fst - p.1.lin ((↑p.1.aut⁻¹ : A →ₗ[R] A) u.snd), (↑p.1.aut⁻¹ : A →ₗ[R] A) u.snd⟩
       left_inv := fun u ↦ by
         have h : (↑p.1.aut⁻¹ : A →ₗ[R] A) ((p.1.aut : A →ₗ[R] A) u.snd) = u.snd := by
           change ((p.1.aut⁻¹ * p.1.aut : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) u.snd =
             u.snd
           rw [inv_mul_cancel]; rfl
         ext <;> simp [h]
       right_inv := fun u ↦ by
         have h : (p.1.aut : A →ₗ[R] A) ((↑p.1.aut⁻¹ : A →ₗ[R] A) u.snd) = u.snd := by
           change ((p.1.aut * p.1.aut⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) u.snd =
             u.snd
           rw [mul_inv_cancel]; rfl
         ext <;> simp [h]
       map_mul' := fun u v ↦ by
         obtain ⟨_, hp⟩ := p.2; exact (crossedHomOfPair hmul hp).map_mul' u v
       map_add' := fun u v ↦ by ext <;> [simp [add_assoc, add_left_comm, add_comm]; simp]
       map_smul' := fun c u ↦ by ext <;> [simp [smul_add]; simp] },
      fun x ↦ by ext <;> simp⟩
  invFun φ :=
    let r := linOfStabilizingHom φ.1.toNonUnitalAlgHom
    let αh := algHomOfStabilizingHom φ.1.toNonUnitalAlgHom φ.2
    let αih := algHomOfStabilizingHom φ.1.symm.toNonUnitalAlgHom
      (fun x ↦ (galoisSubgroup act f mulV).inv_mem φ.2 x)
    let α : LinearMap.GeneralLinearGroup R A :=
      { val := (αh : A →ₗ[R] A), inv := (αih : A →ₗ[R] A)
        val_inv := LinearMap.ext fun a ↦ by
          have h1 : φ.1.symm ⟨0, a⟩ = ⟨(φ.1.symm ⟨0, a⟩).fst, 0⟩ + ⟨0, αih a⟩ := by
            ext <;> simp [αih, algHomOfStabilizingHom]
          have h2 : ⟨0, a⟩ = φ.1 ⟨(φ.1.symm ⟨0, a⟩).fst, 0⟩ + φ.1 ⟨0, αih a⟩ := by
            conv_lhs => rw [← φ.1.apply_symm_apply ⟨0, a⟩, h1, map_add]
          rw [φ.2] at h2; change αh (αih a) = a
          simpa [αh, algHomOfStabilizingHom] using (congrArg CrossedProduct.snd h2).symm
        inv_val := LinearMap.ext fun a ↦ by
          have h1 : φ.1 ⟨0, a⟩ = ⟨r a, 0⟩ + ⟨0, αh a⟩ := by
            ext <;> simp [r, αh, linOfStabilizingHom, algHomOfStabilizingHom]
          have h2 : ⟨0, a⟩ = φ.1.symm ⟨r a, 0⟩ + φ.1.symm ⟨0, αh a⟩ := by
            conv_lhs => rw [← φ.1.symm_apply_apply ⟨0, a⟩, h1, map_add]
          have hinv : φ.1.symm ⟨r a, 0⟩ = ⟨r a, 0⟩ :=
            (galoisSubgroup act f mulV).inv_mem φ.2 (r a)
          rw [hinv] at h2; change αih (αh a) = a
          simpa [αih, algHomOfStabilizingHom] using (congrArg CrossedProduct.snd h2).symm }
    have hα : ∀ a b : A,
        (α : A →ₗ[R] A) (a * b) = (α : A →ₗ[R] A) a * (α : A →ₗ[R] A) b :=
      fun a b ↦ αh.map_mul a b
    have hpair : IsStabilizingPair act f mulV act f r (algHomOfAut α hα) := by
      have hv : IsStabilizingPair act f mulV act f r αh :=
        stabilizingHom_pair_valid φ.1.toNonUnitalAlgHom φ.2
      rwa [show αh = algHomOfAut α hα from by ext a; rfl] at hv
    ⟨⟨r, α⟩, ⟨hα, hpair⟩⟩
  left_inv p := by apply Subtype.ext; ext a <;> [simp [linOfStabilizingHom]; rfl]
  right_inv φ := by
    apply Subtype.ext; ext u
    · have hu : u = ⟨u.fst, 0⟩ + ⟨0, u.snd⟩ := by ext <;> simp
      conv_rhs => rw [hu, map_add, φ.2 u.fst]
      rfl
    · have hu : u = ⟨u.fst, 0⟩ + ⟨0, u.snd⟩ := by ext <;> simp
      conv_rhs => rw [hu, map_add, φ.2 u.fst]
      simp [algHomOfStabilizingHom]
  map_mul' p q := by
    apply Subtype.ext; ext u
    · change u.fst + (q.1.lin u.snd + p.1.lin ((q.1.aut : A →ₗ[R] A) u.snd)) =
        (u.fst + q.1.lin u.snd) + p.1.lin ((q.1.aut : A →ₗ[R] A) u.snd)
      rw [add_assoc]
    · rfl

section EquivLemmas

variable {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}

@[simp, grind =] theorem galoisEquivSubgroup_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (p : crossedProductGaloisSubgroup act f mulV hmul) (u : CrossedProduct act f mulV) :
    (galoisEquivSubgroup act f mulV hmul p :
      CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) u =
      ⟨u.fst + p.1.lin u.snd, (p.1.aut : A →ₗ[R] A) u.snd⟩ := by rfl

@[simp, grind =] theorem galoisEquivSubgroup_symm_apply_lin
    (hmul : ∀ x y : V, mulV x y = mulV y x) (φ : galoisSubgroup act f mulV) (a : A) :
    ((galoisEquivSubgroup act f mulV hmul).symm φ).1.lin a =
      ((φ : CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) ⟨0, a⟩).fst := by rfl

@[simp, grind =] theorem galoisEquivSubgroup_symm_apply_aut
    (hmul : ∀ x y : V, mulV x y = mulV y x) (φ : galoisSubgroup act f mulV) (a : A) :
    (((galoisEquivSubgroup act f mulV hmul).symm φ).1.aut : A →ₗ[R] A) a =
      ((φ : CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) ⟨0, a⟩).snd := by rfl

theorem galoisEquivSubgroup_symm_apply (hmul : ∀ x y : V, mulV x y = mulV y x)
    (φ : galoisSubgroup act f mulV) (a : A) :
    ((galoisEquivSubgroup act f mulV hmul).symm φ).1.lin a =
        ((φ : CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) ⟨0, a⟩).fst ∧
      (((galoisEquivSubgroup act f mulV hmul).symm φ).1.aut : A →ₗ[R] A) a =
        ((φ : CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act f mulV) ⟨0, a⟩).snd :=
  ⟨rfl, rfl⟩

/-- Specialization of `galoisEquivSubgroup` when `(act, f, mulV)` is a crossed system. -/
def galoisEquivSubgroup_of_isCrossedTriple (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) (hCT : IsCrossedTriple act f mulV) :
    crossedProductGaloisSubgroup act f mulV hCT.mulV_comm ≃* galoisSubgroup act f mulV :=
  galoisEquivSubgroup act f mulV hCT.mulV_comm

@[simp, grind =] theorem galoisEquivSubgroup_of_isCrossedTriple_eq
    (hCT : IsCrossedTriple act f mulV) :
    galoisEquivSubgroup_of_isCrossedTriple act f mulV hCT =
      galoisEquivSubgroup act f mulV hCT.mulV_comm := by rfl

end EquivLemmas

end GaloisGroupIso

/-! ### 3. Nontrivial Galois group witness over `ℚ` -/

section NontrivialWitness

/-- Bilinear action of `LinearMap.BilinAlg metabelianTwoDimMul` on `Fin 2 → ℚ` by left
multiplication. -/
def metabelianTwoDimAct :
    LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  metabelianTwoDimMul.comp (LinearMap.ofBilinAlg metabelianTwoDimMul).toLinearMap

@[simp, grind =] theorem metabelianTwoDimAct_apply
    (a : LinearMap.BilinAlg metabelianTwoDimMul) (x : Fin 2 → ℚ) :
    metabelianTwoDimAct a x = ![0, a.val 0 * x 0] := by
  simp [metabelianTwoDimAct]

/-- Symmetric `2`-cocycle on `LinearMap.BilinAlg metabelianTwoDimMul` with values in
`Fin 2 → ℚ`. -/
def metabelianTwoDimCocycle :
    LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ]
      LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] (Fin 2 → ℚ) :=
  (metabelianTwoDimAct.flip.comp
    (LinearMap.ofBilinAlg metabelianTwoDimMul).toLinearMap).flip

@[simp, grind =] theorem metabelianTwoDimCocycle_apply
    (a b : LinearMap.BilinAlg metabelianTwoDimMul) :
    metabelianTwoDimCocycle a b = ![0, b.val 0 * a.val 0] := by
  simp [metabelianTwoDimCocycle]; ring

/-- `(metabelianTwoDimAct, metabelianTwoDimCocycle, metabelianTwoDimMul)` is a crossed system
over `ℚ`. -/
theorem isCrossedTriple_metabelianTwoDim :
    IsCrossedTriple metabelianTwoDimAct metabelianTwoDimCocycle metabelianTwoDimMul := by
  have hmul : IsFourAlgMul metabelianTwoDimMul :=
    (isFourAlgebra_bilinAlg_iff metabelianTwoDimMul).mp isFourAlgebra_metabelianTwoDim
  rw [isCrossedTriple_iff]
  refine ⟨⟨hmul, fun a b ↦ by ext i; fin_cases i <;> simp; ring⟩, fun a ↦ ?_, fun a x ↦ ?_⟩ <;>
    ext i <;> fin_cases i <;> simp

private def witnessFlipLin :
    LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] LinearMap.BilinAlg metabelianTwoDimMul where
  toFun a := ⟨![-a.val 0, a.val 1]⟩
  map_add' a b := LinearMap.BilinAlg.ext (by ext i; fin_cases i <;> simp; ring)
  map_smul' c a := LinearMap.BilinAlg.ext (by ext i; fin_cases i <;> simp)

private def witnessFlipAut :
    LinearMap.GeneralLinearGroup ℚ (LinearMap.BilinAlg metabelianTwoDimMul) :=
  { val := witnessFlipLin, inv := witnessFlipLin
    val_inv := LinearMap.ext fun a ↦
      LinearMap.BilinAlg.ext (by ext i; fin_cases i <;> simp [witnessFlipLin])
    inv_val := LinearMap.ext fun a ↦
      LinearMap.BilinAlg.ext (by ext i; fin_cases i <;> simp [witnessFlipLin]) }

private def witnessDoubleLin : LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun a := ![2 * a.val 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp; ring

/-- Explicit non-identity element in `crossedProductGaloisSubgroup` over `ℚ` on the crossed
product built from `LinearMap.BilinAlg metabelianTwoDimMul`. -/
def witnessCrossedGaloisElem :
    crossedProductGaloisSubgroup metabelianTwoDimAct metabelianTwoDimCocycle
      metabelianTwoDimMul isCrossedTriple_metabelianTwoDim.mulV_comm :=
  ⟨⟨witnessDoubleLin, witnessFlipAut⟩, by
    rw [mem_crossedProductGaloisSubgroup_iff']
    refine ⟨fun a b ↦ LinearMap.BilinAlg.ext
        (by ext i; fin_cases i <;> simp [witnessFlipAut, witnessFlipLin]),
      fun a x ↦ ?_, fun a b ↦ ?_⟩ <;>
      ext i <;> fin_cases i <;> simp [witnessFlipAut, witnessFlipLin, witnessDoubleLin] <;> ring⟩

/-- `witnessCrossedGaloisElem` is not the identity element of `crossedProductGaloisSubgroup`. -/
theorem witnessCrossedGaloisElem_ne_one : witnessCrossedGaloisElem ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun p : LinearSemidirectGroup ℚ (LinearMap.BilinAlg metabelianTwoDimMul)
      (Fin 2 → ℚ) ↦ p.lin ⟨![1, 0]⟩ 0) (congrArg Subtype.val h)
  simp [witnessCrossedGaloisElem, witnessDoubleLin] at h1

/-- Explicit non-identity automorphism in `galoisSubgroup` over `ℚ`. -/
def witnessGaloisElem :
    galoisSubgroup metabelianTwoDimAct metabelianTwoDimCocycle metabelianTwoDimMul :=
  galoisEquivSubgroup metabelianTwoDimAct metabelianTwoDimCocycle metabelianTwoDimMul
    isCrossedTriple_metabelianTwoDim.mulV_comm witnessCrossedGaloisElem

/-- `witnessGaloisElem` is not the identity automorphism in `galoisSubgroup`. -/
theorem witnessGaloisElem_ne_one : witnessGaloisElem ≠ 1 := fun h ↦
  witnessCrossedGaloisElem_ne_one ((galoisEquivSubgroup metabelianTwoDimAct
    metabelianTwoDimCocycle metabelianTwoDimMul
    isCrossedTriple_metabelianTwoDim.mulV_comm).injective (by simpa [witnessGaloisElem] using h))

/-- Positive nontriviality witness over `ℚ`: `crossedProductGaloisSubgroup` is nontrivial for
`(metabelianTwoDimAct, metabelianTwoDimCocycle, metabelianTwoDimMul)`. -/
theorem nontrivial_crossedProductGaloisSubgroup_rat :
    Nontrivial (crossedProductGaloisSubgroup metabelianTwoDimAct metabelianTwoDimCocycle
      metabelianTwoDimMul isCrossedTriple_metabelianTwoDim.mulV_comm) :=
  ⟨⟨witnessCrossedGaloisElem, 1, witnessCrossedGaloisElem_ne_one⟩⟩

/-- Positive nontriviality witness over `ℚ`: the Galois group
`galoisSubgroup metabelianTwoDimAct metabelianTwoDimCocycle metabelianTwoDimMul` is nontrivial. -/
theorem nontrivial_galoisSubgroup_rat :
    Nontrivial (galoisSubgroup metabelianTwoDimAct metabelianTwoDimCocycle
      metabelianTwoDimMul) :=
  ⟨⟨witnessGaloisElem, 1, witnessGaloisElem_ne_one⟩⟩

end NontrivialWitness

end Papers.arxiv_2204_09474
