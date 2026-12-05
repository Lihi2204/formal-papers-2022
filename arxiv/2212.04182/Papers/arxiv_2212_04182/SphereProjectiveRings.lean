module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lamiaux, Axel Ljungström, Anders
   Mörtberg, "Computing Cohomology Rings in Cubical Agda", arXiv:2212.04182 (v1),
   https://arxiv.org/abs/2212.04182, DOI: https://doi.org/10.1145/3573105.3575677. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.Cohomology.ProjectiveSpaceRing
public import PaperLib.AlgebraicTopology.Cohomology.WedgeSum.Product
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import PaperLib.AlgebraicTopology.Sphere.Suspension
public import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import Papers.arxiv_2212_04182.DirectSumGraded
public import Papers.arxiv_2212_04182.PolynomialModels
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import PaperLib.AlgebraicTopology.Cohomology.Reduced
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Disk

/-!
# Cohomology Rings of Spheres, $\mathbb{CP}^2$, and $S^2 \vee S^4$ (`arXiv:2212.04182v1`)

Formalizes Sections 2.3, 5.0, 5.1, and 5.2 of Lamiaux, Ljungström, and Mörtberg,
*"Computing Cohomology Rings in Cubical Agda"* (`arXiv:2212.04182v1`):

1. **Section 2.3 & 5.0**: graded cup-product laws, `CohomologyRingHIT X R := OplusHIT ℕ Hⁿ(X; R)`,
   canonical isomorphisms with `TopCat.SingularCohomologyRing`, homotopy invariance,
   `Hⁿ(Sⁿ; ℝ) ≃+ ℝ`, and constructive reductions `DecidableEq Hⁿ(Sⁿ; R) → DecidableEq R` and
   `DecidableEq (CohomologyRingHIT Sⁿ R) → DecidableEq R`.
2. **Section 5.1 (Spheres)**: `H^*(S¹; ℤ) ≃+* ℤ[X]/(X²)` on `SingularCohomologyRing` and
   `CohomologyRingHIT`/`PolyHIT` (Prop. 5.1), iterated suspension spheres `SuspSphere`, and
   `H^*(Sⁿ; R) ≃ₐ[R] R[X]/(X²)` for `n ≥ 1` (Prop. 5.2).
3. **Section 5.2 ($\mathbb{CP}^2$, $S^2 \vee S^4$, and Non-Equivalence)**: Table 2 and
   `H^*(\mathbb{CP}^2; ℤ) ≃+* ℤ[X]/(X³)` (Prop. 5.3), `BinaryWedge` and `S2WedgeS4`, additive
   cohomology agreement, `CupProductTrivial`, `H^*(S² ∨ S⁴; ℤ) ≃+* ℤ[X, Y]/(X², XY, Y²)`
   (Prop. 5.4), ring non-isomorphism, and Corollary 5.5 (`\mathbb{CP}^2 \not\simeq_h S² ∨ S⁴`).

## Source correspondence & errata

* `paper.tex` (lines 790–824, 1281–1543) & `agda/latex/Section5.tex`
  (Prop. 5.1–Cor. 5.5). **Source discrepancies**: None.
-/

public section

namespace Papers.arxiv_2212_04182

open CategoryTheory Limits MonoidalCategory
open scoped DirectSum Polynomial

/-! ### Graded cup-product laws and quotient-inductive cohomology rings -/

section CohomologyRingIntro

/-- Abelian group of degree-`n` singular cohomology classes `Hⁿ(X; R)`. -/
abbrev CohGroup (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ) : Type :=
  (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n : Type)

/-- Singular cup product `Hᵖ(X; R) → H^q(X; R) → Hⁿ(X; R)` along `p + q = n`. -/
noncomputable abbrev singularCupAt (X : TopCat.{0}) (R : Type) [CommRing R]
    {p q n : ℕ} (h : p + q = n) (a : CohGroup X R p) (b : CohGroup X R q) : CohGroup X R n :=
  X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h a b

/-- Left zero annihilation `0 ⌣ y = 0`. -/
theorem cup_zero_mul (X : TopCat.{0}) (R : Type) [CommRing R] {p q n : ℕ} (h : p + q = n)
    (b : CohGroup X R q) : singularCupAt X R h (0 : CohGroup X R p) b = 0 :=
  LinearMap.congr_fun (map_zero _) b

/-- Right zero annihilation `x ⌣ 0 = 0`. -/
theorem cup_mul_zero (X : TopCat.{0}) (R : Type) [CommRing R] {p q n : ℕ} (h : p + q = n)
    (a : CohGroup X R p) : singularCupAt X R h a (0 : CohGroup X R q) = 0 :=
  (X.singularCup R _ _ p q n h a).map_zero

/-- Left unit law `1 ⌣ y = y`. -/
theorem cup_one_mul (X : TopCat.{0}) (R : Type) [CommRing R] {q : ℕ} (h : 0 + q = q)
    (b : CohGroup X R q) : singularCupAt X R h (X.singularCohomologyOne R) b = b :=
  X.singularCup_singularCohomologyOne_left R h b

/-- Right unit law `x ⌣ 1 = x` up to `p + 0 = p`. -/
theorem cup_mul_one (X : TopCat.{0}) (R : Type) [CommRing R] {p : ℕ} (h : p + 0 = p)
    (a : CohGroup X R p) : singularCupAt X R h a (X.singularCohomologyOne R) = a := by simp

/-- Associativity `(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)`. -/
theorem cup_assoc (X : TopCat.{0}) (R : Type) [CommRing R] {p q r m m' n : ℕ} (h₁₂ : p + q = m)
    (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : CohGroup X R p) (b : CohGroup X R q) (c : CohGroup X R r) :
    singularCupAt X R h (singularCupAt X R h₁₂ a b) c =
      singularCupAt X R h' a (singularCupAt X R h₂₃ b c) :=
  X.singularCup_assoc R (by monoidal) (by monoidal) h₁₂ h h₂₃ h' a b c

/-- Left distributivity `a ⌣ (b + c) = a ⌣ b + a ⌣ c`. -/
theorem cup_mul_add (X : TopCat.{0}) (R : Type) [CommRing R] {p q n : ℕ} (h : p + q = n)
    (a : CohGroup X R p) (b c : CohGroup X R q) :
    singularCupAt X R h a (b + c) = singularCupAt X R h a b + singularCupAt X R h a c :=
  (X.singularCup R _ _ p q n h a).map_add b c

/-- Right distributivity `(a + b) ⌣ c = a ⌣ c + b ⌣ c`. -/
theorem cup_add_mul (X : TopCat.{0}) (R : Type) [CommRing R] {p q n : ℕ} (h : p + q = n)
    (a b : CohGroup X R p) (c : CohGroup X R q) :
    singularCupAt X R h (a + b) c = singularCupAt X R h a c + singularCupAt X R h b c :=
  LinearMap.congr_fun ((X.singularCup R _ _ p q n h).map_add a b) c

/-- Koszul graded commutativity `b ⌣ a = (-1)^{pq} • (a ⌣ b)`. -/
theorem cup_gradedComm (X : TopCat.{0}) (R : Type) [CommRing R] {p q n : ℕ} (h : p + q = n)
    (a : CohGroup X R p) (b : CohGroup X R q) :
    singularCupAt X R (by omega : q + p = n) b a =
      ((-1 : ℤ) ^ (p * q)) • singularCupAt X R h a b :=
  X.singularCup_gradedComm_tensorUnit R (by
    change (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom ≫ _ = _
    rw [braiding_tensorUnit_left, ← unitors_inv_equal, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]) h a b

/-- Strict commutativity `b ⌣ a = a ⌣ b` over `ZMod 2`. -/
theorem cup_comm_zmod2 (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (a : CohGroup X (ZMod 2) p) (b : CohGroup X (ZMod 2) q) :
    singularCupAt X (ZMod 2) (by omega : q + p = n) b a = singularCupAt X (ZMod 2) h a b := by
  rw [cup_gradedComm X (ZMod 2) h a b, ← Int.cast_smul_eq_zsmul (ZMod 2)]; simp [CharTwo.neg_eq]

/-- Heterogeneous equality between cup products indexed by two proofs of `p + q = n`. -/
theorem cast_cup_eq (X : TopCat.{0}) (R : Type) [CommRing R] {p q n₁ n₂ : ℕ}
    (h₁ : p + q = n₁) (h₂ : p + q = n₂) (a : CohGroup X R p) (b : CohGroup X R q) :
    HEq (singularCupAt X R h₁ a b) (singularCupAt X R h₂ a b) := by subst h₁ h₂; rfl

/-- Graded associativity on `GradedMonoid` elements built from `singularCupAt`. -/
theorem cup_sigma_assoc (X : TopCat.{0}) (R : Type) [CommRing R] {p q r : ℕ}
    (a : CohGroup X R p) (b : CohGroup X R q) (c : CohGroup X R r) :
    GradedMonoid.mk (p + (q + r)) (singularCupAt X R rfl a (singularCupAt X R rfl b c)) =
      GradedMonoid.mk (p + q + r) (singularCupAt X R rfl (singularCupAt X R rfl a b) c) :=
  Sigma.ext (Nat.add_assoc p q r).symm ((cast_cup_eq X R rfl _ a _).trans
    (heq_of_eq (cup_assoc X R rfl rfl rfl (Nat.add_assoc p q r).symm a b c).symm))

/-- Graded right-unit identity on `GradedMonoid` elements built from `singularCupAt`. -/
theorem cup_sigma_mul_one (X : TopCat.{0}) (R : Type) [CommRing R] {p : ℕ} (a : CohGroup X R p) :
    GradedMonoid.mk (p + 0) (singularCupAt X R rfl a (X.singularCohomologyOne R)) =
      GradedMonoid.mk p a :=
  Sigma.ext (Nat.add_zero p) ((cast_cup_eq X R rfl (Nat.add_zero p) a _).trans
    (heq_of_eq (cup_mul_one X R (Nat.add_zero p) a)))

/-- Graded left-unit identity on `GradedMonoid` elements built from `singularCupAt`. -/
theorem cup_sigma_one_mul (X : TopCat.{0}) (R : Type) [CommRing R] {q : ℕ} (b : CohGroup X R q) :
    GradedMonoid.mk (0 + q) (singularCupAt X R rfl (X.singularCohomologyOne R) b) =
      GradedMonoid.mk q b :=
  Sigma.ext (Nat.zero_add q) ((cast_cup_eq X R rfl (Nat.zero_add q) _ b).trans
    (heq_of_eq (cup_one_mul X R (Nat.zero_add q) b)))

/-- Explicit `DirectSum.GRing` packaging of `Hⁿ(X; R)` via `mkGRing`. -/
@[expose, instance_reducible]
noncomputable def cohomologyGradedRing (X : TopCat.{0}) (R : Type) [CommRing R] :
    DirectSum.GRing (CohGroup X R) :=
  mkGRing (CohGroup X R) (X.singularCohomologyOne R) (fun a b ↦ singularCupAt X R rfl a b)
    (fun b ↦ cup_zero_mul X R rfl b) (fun a ↦ cup_mul_zero X R rfl a) (cup_sigma_assoc X R)
    (cup_sigma_mul_one X R) (cup_sigma_one_mul X R)
    (fun a b c ↦ cup_mul_add X R rfl a b c) (fun a b c ↦ cup_add_mul X R rfl a b c)

/-- Explicit `DirectSum.GCommRing` packaging of `Hⁿ(X; ℤ/2ℤ)` via `mkGCommRing`. -/
@[expose, instance_reducible]
noncomputable def cohomologyGradedCommRingZMod2 (X : TopCat.{0}) :
    DirectSum.GCommRing (CohGroup X (ZMod 2)) :=
  mkGCommRing (CohGroup X (ZMod 2)) (X.singularCohomologyOne (ZMod 2))
    (fun a b ↦ singularCupAt X (ZMod 2) rfl a b) (fun b ↦ cup_zero_mul X (ZMod 2) rfl b)
    (fun a ↦ cup_mul_zero X (ZMod 2) rfl a) (cup_sigma_assoc X (ZMod 2))
    (cup_sigma_mul_one X (ZMod 2)) (cup_sigma_one_mul X (ZMod 2))
    (fun a b c ↦ cup_mul_add X (ZMod 2) rfl a b c) (fun a b c ↦ cup_add_mul X (ZMod 2) rfl a b c)
    (fun {p q} a b ↦ Sigma.ext (Nat.add_comm p q) ((cast_cup_eq X (ZMod 2) rfl
      (Nat.add_comm p q) a b).trans (heq_of_eq (cup_comm_zmod2 X (rfl : q + p = q + p) b a))))

/-- Quotient-inductive cohomology ring `H^*(X; R) := OplusHIT ℕ (fun n ↦ Hⁿ(X; R))`. -/
abbrev CohomologyRingHIT (X : TopCat.{0}) (R : Type) [CommRing R] : Type :=
  OplusHIT ℕ (CohGroup X R)

/-- Canonical `R`-algebra equiv `CohomologyRingHIT X R ≃ₐ[R] X.SingularCohomologyRing R`. -/
noncomputable def cohomologyRingHITAlgEquivSingularCohomologyRing (X : TopCat.{0}) (R : Type)
    [CommRing R] : CohomologyRingHIT X R ≃ₐ[R] X.SingularCohomologyRing R :=
  oplusHITAlgEquivDirectSum R ℕ (CohGroup X R)

/-- Canonical ring isomorphism `CohomologyRingHIT X R ≃+* X.SingularCohomologyRing R`. -/
noncomputable def cohomologyRingHITEquivSingularCohomologyRing (X : TopCat.{0}) (R : Type)
    [CommRing R] : CohomologyRingHIT X R ≃+* X.SingularCohomologyRing R :=
  (cohomologyRingHITAlgEquivSingularCohomologyRing X R).toRingEquiv

@[simp] theorem cohomologyRingHITEquivSingularCohomologyRing_base (X : TopCat.{0}) (R : Type)
    [CommRing R] (n : ℕ) (a : CohGroup X R n) :
    cohomologyRingHITEquivSingularCohomologyRing X R (OplusHIT.base n a) =
      DirectSum.of (CohGroup X R) n a := oplusHITAlgEquivDirectSum_base (R := R) n a

@[simp] theorem cohomologyRingHITEquivSingularCohomologyRing_symm_of (X : TopCat.{0})
    (R : Type) [CommRing R] (n : ℕ) (a : CohGroup X R n) :
    (cohomologyRingHITEquivSingularCohomologyRing X R).symm (DirectSum.of (CohGroup X R) n a) =
      OplusHIT.base n a := oplusHITAlgEquivDirectSum_symm_of (R := R) n a

/-- Contravariant `R`-algebra pullback `CohomologyRingHIT Y R →ₐ[R] CohomologyRingHIT X R`. -/
noncomputable def cohomologyRingHITMap {X Y : TopCat.{0}} (R : Type) [CommRing R] (f : X ⟶ Y) :
    CohomologyRingHIT Y R →ₐ[R] CohomologyRingHIT X R :=
  ((cohomologyRingHITAlgEquivSingularCohomologyRing X R).symm.toAlgHom.comp
    (TopCat.singularCohomologyRingMap R f)).comp
      (cohomologyRingHITAlgEquivSingularCohomologyRing Y R).toAlgHom

@[simp] theorem cohomologyRingHITMap_base {X Y : TopCat.{0}} (R : Type) [CommRing R] (f : X ⟶ Y)
    (n : ℕ) (a : CohGroup Y R n) :
    cohomologyRingHITMap R f (OplusHIT.base n a) =
      OplusHIT.base n (TopCat.singularCohomologyMap f n a) := by
  simp [cohomologyRingHITMap, cohomologyRingHITAlgEquivSingularCohomologyRing]

/-- Contravariant `R`-algebra equivalence on `CohomologyRingHIT` induced by `X ≃ₕ Y`. -/
noncomputable def cohomologyRingHITAlgEquivOfHomotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (R : Type) [CommRing R] (e : ContinuousMap.HomotopyEquiv X Y) :
    CohomologyRingHIT (TopCat.of Y) R ≃ₐ[R] CohomologyRingHIT (TopCat.of X) R :=
  (cohomologyRingHITAlgEquivSingularCohomologyRing (TopCat.of Y) R).trans
    ((TopCat.singularCohomologyRingEquivOfHomotopyEquiv R e).trans
      (cohomologyRingHITAlgEquivSingularCohomologyRing (TopCat.of X) R).symm)

/-- Homotopy equivalence induces a ring isomorphism on `CohomologyRingHIT`. -/
theorem homotopyEquiv_cohomologyRingHITEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : Type) [CommRing R] (e : ContinuousMap.HomotopyEquiv X Y) :
    Nonempty (CohomologyRingHIT (TopCat.of X) R ≃+* CohomologyRingHIT (TopCat.of Y) R) :=
  ⟨(cohomologyRingHITAlgEquivOfHomotopyEquiv R e).symm.toRingEquiv⟩

/-! ### Constructive non-decidable equality reduction -/

/-- `R`-linear isomorphism `Hⁿ(Sⁿ; R) ≃ₗ[R] R` for every `n ≥ 1` and commutative ring `R`. -/
noncomputable def sphereTopCohomologyLinearEquiv :
    ∀ (n : ℕ) [NeZero n] (R : Type) [CommRing R], CohGroup (TopCat.sphere.{0} n) R n ≃ₗ[R] R
  | 0, h, _, _ => False.elim (h.out rfl)
  | m + 1, _, R, _ => TauCeti.singularCohomologyTopCatSphereEquiv R (ModuleCat.of R R) m

/-- For every `n ≥ 1`, `Hⁿ(Sⁿ; ℝ)` is isomorphic as an additive group to `ℝ`. -/
noncomputable def sphereCohomologyRealAddEquiv (n : ℕ) [NeZero n] :
    CohGroup (TopCat.sphere.{0} n) ℝ n ≃+ ℝ :=
  (sphereTopCohomologyLinearEquiv n ℝ).toAddEquiv

/-- Constructive reduction from decidable equality on `Hⁿ(Sⁿ; R)` (`n ≥ 1`) to `R`. -/
noncomputable def decidableEqOfSphereCohomologyDecidableEq (n : ℕ) [NeZero n] (R : Type)
    [CommRing R] [h : DecidableEq (CohGroup (TopCat.sphere.{0} n) R n)] : DecidableEq R :=
  let e := (sphereTopCohomologyLinearEquiv n R).toEquiv
  fun a b ↦ match h (e.symm a) (e.symm b) with
    | isTrue hp => isTrue (e.symm.injective hp)
    | isFalse hn => isFalse fun hab ↦ hn (congrArg e.symm hab)

/-- Constructive reduction from decidable equality on `CohomologyRingHIT (Sⁿ) R` (`n ≥ 1`)
to `R`. -/
noncomputable def decidableEqOfCohomologyRingHITDecidableEq (n : ℕ) [NeZero n] (R : Type)
    [CommRing R] [h : DecidableEq (CohomologyRingHIT (TopCat.sphere.{0} n) R)] : DecidableEq R :=
  let e := (sphereTopCohomologyLinearEquiv n R).toEquiv
  fun a b ↦ match h (OplusHIT.base n (e.symm a)) (OplusHIT.base n (e.symm b)) with
    | isTrue hp => isTrue (e.symm.injective <| by
      simpa using congrArg
        (fun u ↦ cohomologyRingHITEquivSingularCohomologyRing (TopCat.sphere.{0} n) R u n) hp)
    | isFalse hn => isFalse fun hab ↦ hn (congrArg (fun r ↦ OplusHIT.base n (e.symm r)) hab)

end CohomologyRingIntro

/-! ### Shared helpers for path-connected `H⁰` and quotient polynomial rings -/

section Helpers

/-- For a path-connected space `X`, `H⁰(X; R) ≃ₗ[R] R` via `TopCat.singularCohomology₀η`. -/
noncomputable def pathConnectedCohomologyZeroEquiv (X : TopCat.{0}) [PathConnectedSpace X]
    (R : Type) [CommRing R] : CohGroup X R 0 ≃ₗ[R] R :=
  let _ := TopCat.isIso_singularCohomology₀η X (ModuleCat.of R R) R (ModuleCat.of R R)
  (asIso (X.singularCohomology₀η (ModuleCat.of R R) R (ModuleCat.of R R))).symm.toLinearEquiv.trans
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R))

@[simp] theorem pathConnectedCohomologyZeroEquiv_one (X : TopCat.{0}) [PathConnectedSpace X]
    (R : Type) [CommRing R] :
    pathConnectedCohomologyZeroEquiv X R (X.singularCohomologyOne R) = 1 := by
  let _ := TopCat.isIso_singularCohomology₀η X (ModuleCat.of R R) R (ModuleCat.of R R)
  let φ := asIso (X.singularCohomology₀η (ModuleCat.of R R) R (ModuleCat.of R R))
  have h0 : X.singularCohomologyOne R = φ.hom (𝟙 (ModuleCat.of R R)) := by
    dsimp [φ]; rw [TopCat.singularCohomology₀η_apply, TopCat.singularCohomologyOne_def]; rfl
  have h1 : φ.symm.hom (φ.hom (𝟙 (ModuleCat.of R R))) = 𝟙 (ModuleCat.of R R) :=
    ConcreteCategory.congr_hom φ.hom_inv_id (𝟙 (ModuleCat.of R R))
  change (LinearMap.ringLmapEquivSelf R R R)
    (ModuleCat.homLinearEquiv (φ.symm.hom (X.singularCohomologyOne R))) = 1
  rw [h0, h1]; rfl

@[simp] theorem pathConnectedCohomologyZeroEquiv_symm_apply (X : TopCat.{0}) [PathConnectedSpace X]
    (R : Type) [CommRing R] (r : R) :
    (pathConnectedCohomologyZeroEquiv X R).symm r = r • X.singularCohomologyOne R := by
  apply (pathConnectedCohomologyZeroEquiv X R).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, pathConnectedCohomologyZeroEquiv_one, smul_eq_mul,
    mul_one]

theorem pathConnectedCohomologyZeroEquiv_symm_one (X : TopCat.{0}) [PathConnectedSpace X]
    (R : Type) [CommRing R] :
    (pathConnectedCohomologyZeroEquiv X R).symm 1 = X.singularCohomologyOne R := by
  rw [pathConnectedCohomologyZeroEquiv_symm_apply, one_smul]

/-- Degree-`(0, 0)` cup product on a path-connected space acts as ring multiplication. -/
theorem cup_pathConnectedZero_zero (X : TopCat.{0}) [PathConnectedSpace X] (R : Type) [CommRing R]
    (a b : R) : singularCupAt X R (rfl : 0 + 0 = 0) ((pathConnectedCohomologyZeroEquiv X R).symm a)
      ((pathConnectedCohomologyZeroEquiv X R).symm b) =
      (pathConnectedCohomologyZeroEquiv X R).symm (a * b) := by
  dsimp only [singularCupAt]; rw [pathConnectedCohomologyZeroEquiv_symm_apply,
    pathConnectedCohomologyZeroEquiv_symm_apply, pathConnectedCohomologyZeroEquiv_symm_apply,
    LinearMap.map_smul₂, map_smul, X.singularCup_singularCohomologyOne_left R (rfl : 0 + 0 = 0),
    smul_smul, mul_comm]

/-- Left cup product with `H⁰` on a path-connected space acts by scalar multiplication. -/
theorem cup_pathConnectedZero_left (X : TopCat.{0}) [PathConnectedSpace X] (R : Type) [CommRing R]
    {q : ℕ} (h : 0 + q = q) (a b : R) (φ : R ≃ₗ[R] CohGroup X R q) :
    singularCupAt X R h ((pathConnectedCohomologyZeroEquiv X R).symm a) (φ b) = φ (a * b) := by
  dsimp only [singularCupAt]; rw [pathConnectedCohomologyZeroEquiv_symm_apply, LinearMap.map_smul₂,
    X.singularCup_singularCohomologyOne_left R h, ← map_smul, smul_eq_mul]

/-- Right cup product with `H⁰` on a path-connected space acts by scalar multiplication. -/
theorem cup_pathConnectedZero_right (X : TopCat.{0}) [PathConnectedSpace X] (R : Type) [CommRing R]
    {p : ℕ} (h : p + 0 = p) (a b : R) (φ : R ≃ₗ[R] CohGroup X R p) :
    singularCupAt X R h (φ a) ((pathConnectedCohomologyZeroEquiv X R).symm b) = φ (a * b) := by
  dsimp only [singularCupAt]; rw [pathConnectedCohomologyZeroEquiv_symm_apply, map_smul]
  change b • singularCupAt X R h (φ a) (X.singularCohomologyOne R) = _
  rw [cup_mul_one, ← map_smul, smul_eq_mul, mul_comm]

private noncomputable def quotRingEquivOfSpan {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {s₁ : Set A} {s₂ : Set B}
    (h₁ : ∀ a ∈ s₁, e a ∈ Ideal.span s₂) (h₂ : ∀ b ∈ s₂, e.symm b ∈ Ideal.span s₁) :
    (A ⧸ Ideal.span s₁) ≃+* (B ⧸ Ideal.span s₂) :=
  let mk₁ := Ideal.Quotient.mk (Ideal.span s₁); let mk₂ := Ideal.Quotient.mk (Ideal.span s₂)
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (Ideal.span s₁) (mk₂.comp e.toRingHom) fun _ hr ↦
      RingHom.mem_ker.1 <| (Ideal.span_le (I := RingHom.ker _)).2
        (fun x hx ↦ RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 (h₁ x hx))) hr)
    (Ideal.Quotient.lift (Ideal.span s₂) (mk₁.comp e.symm.toRingHom) fun _ hr ↦
      RingHom.mem_ker.1 <| (Ideal.span_le (I := RingHom.ker _)).2
        (fun x hx ↦ RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 (h₂ x hx))) hr)
    (RingHom.ext fun q ↦ Quotient.inductionOn q fun p ↦ congrArg mk₂ (e.apply_symm_apply p))
    (RingHom.ext fun q ↦ Quotient.inductionOn q fun u ↦ congrArg mk₁ (e.symm_apply_apply u))

/-- Ring isomorphism `PolyHIT R ⧸ (X ^ n) ≃+* Polynomial R ⧸ (X ^ n)`. -/
noncomputable def polyHITQuotEquivPolynomialQuot (R : Type) [CommRing R] (n : ℕ) :
    (PolyHIT R ⧸ Ideal.span {(PolyHIT.X : PolyHIT R) ^ n}) ≃+*
      (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n}) :=
  let e := polyHITAlgEquivPolynomial R
  quotRingEquivOfSpan e.toRingEquiv
    (by rintro _ rfl; change e (PolyHIT.X ^ n) ∈ _
        rw [map_pow, polyHITAlgEquivPolynomial_X]; exact Ideal.subset_span rfl)
    (by rintro _ rfl; change e.symm (Polynomial.X ^ n) ∈ _
        rw [map_pow, polyHITAlgEquivPolynomial_symm_X]; exact Ideal.subset_span rfl)

private theorem base_mul_base_coh {X : TopCat.{0}} (R : Type) [CommRing R] {i j : ℕ}
    (a : CohGroup X R i) (b : CohGroup X R j) :
    (OplusHIT.base i a : CohomologyRingHIT X R) * OplusHIT.base j b =
      OplusHIT.base (i + j) (singularCupAt X R rfl a b) := OplusHIT.base_mul_base i j a b

private theorem quot_symm_cup {X : TopCat.{0}} {p q : ℕ} {ι : Type} [AddCommMonoid ι]
    (I : Ideal (OplusHIT ι (fun _ ↦ ℤ))) {ep eq en : ι} (hen : ep + eq = en)
    (φp : ℤ ≃ₗ[ℤ] CohGroup X ℤ p) (φq : ℤ ≃ₗ[ℤ] CohGroup X ℤ q)
    (φn : ℤ ≃ₗ[ℤ] CohGroup X ℤ (p + q))
    (hcup : ∀ x y, singularCupAt X ℤ rfl (φp x) (φq y) = φn (x * y))
    (a : CohGroup X ℤ p) (b : CohGroup X ℤ q) :
    Ideal.Quotient.mk I (OplusHIT.base en (φn.symm (GradedMonoid.GMul.mul a b))) =
      Ideal.Quotient.mk I (OplusHIT.base ep (φp.symm a)) *
        Ideal.Quotient.mk I (OplusHIT.base eq (φq.symm b)) := by
  subst hen; rw [← map_mul (Ideal.Quotient.mk I), OplusHIT.base_mul_base]
  exact congrArg (fun z ↦ Ideal.Quotient.mk I (OplusHIT.base (ep + eq) z)) (by
    change φn.symm (singularCupAt X ℤ rfl a b) = φp.symm a * φq.symm b
    rw [← φp.apply_symm_apply a, ← φq.apply_symm_apply b, hcup, φn.symm_apply_apply,
      φp.symm_apply_apply, φq.symm_apply_apply])

private def intLinearEquivOfAddEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (e : A ≃+ B) : A ≃ₗ[ℤ] B :=
  { e with map_smul' := fun c x ↦ by have h := map_intCast_smul e ℤ ℤ c x; rwa [Int.cast_id] at h }

end Helpers

/-! ### Spheres and iterated suspensions -/

section Spheres

/-- Positive-dimensional Euclidean spheres `TopCat.sphere.{0} n` (`n ≥ 1`) are path-connected. -/
theorem pathConnectedSpace_topCatSphere {n : ℕ} (hn : 1 ≤ n) :
    PathConnectedSpace (TopCat.sphere.{0} n) :=
  match n with | 0 => absurd hn (by omega) | _ + 1 => TauCeti.TopCat.pathConnectedSpace_sphere _

local instance instPathConnectedSpaceS1 : PathConnectedSpace (TopCat.sphere.{0} 1) :=
  pathConnectedSpace_topCatSphere (by omega)

/-- Vanishing of `Hᵐ(Sⁿ; R)` outside degrees `0` and `n`. -/
theorem isZero_sphereCohomology_of_ne (n : ℕ) (R : Type) [CommRing R] {m : ℕ}
    (hm0 : m ≠ 0) (hmn : m ≠ n) :
    IsZero ((TopCat.sphere.{0} n).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) m) :=
  match m with
  | 0 => absurd rfl hm0
  | q + 1 => TauCeti.isZero_singularCohomology_topCatSphere_of_ne R (ModuleCat.of R R) n q hmn

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H⁰(S¹; ℤ)`. -/
noncomputable def sphereOnePhi0 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.sphere.{0} 1) ℤ 0 :=
  (pathConnectedCohomologyZeroEquiv (TopCat.sphere.{0} 1) ℤ).symm

/-- `sphereOnePhi0 1` equals the unit cohomology class in `H⁰(S¹; ℤ)`. -/
theorem sphereOnePhi0_one : sphereOnePhi0 1 = (TopCat.sphere.{0} 1).singularCohomologyOne ℤ :=
  pathConnectedCohomologyZeroEquiv_symm_one (TopCat.sphere.{0} 1) ℤ

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H¹(S¹; ℤ)`. -/
noncomputable def sphereOnePhi1 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.sphere.{0} 1) ℤ 1 :=
  (sphereTopCohomologyLinearEquiv 1 ℤ).symm

/-- Cup product on `H⁰(S¹; ℤ) × H⁰(S¹; ℤ)` matches integer multiplication. -/
theorem sphereOne_cup_phi0_phi0 (a b : ℤ) :
    singularCupAt (TopCat.sphere.{0} 1) ℤ (rfl : 0 + 0 = 0)
      (sphereOnePhi0 a) (sphereOnePhi0 b) = sphereOnePhi0 (a * b) :=
  cup_pathConnectedZero_zero (TopCat.sphere.{0} 1) ℤ a b

/-- Cup product on `H⁰(S¹; ℤ) × H¹(S¹; ℤ)` matches integer multiplication. -/
theorem sphereOne_cup_phi0_phi1 (a b : ℤ) :
    singularCupAt (TopCat.sphere.{0} 1) ℤ (rfl : 0 + 1 = 1)
      (sphereOnePhi0 a) (sphereOnePhi1 b) = sphereOnePhi1 (a * b) :=
  cup_pathConnectedZero_left (TopCat.sphere.{0} 1) ℤ rfl a b sphereOnePhi1

/-- Cup product on `H¹(S¹; ℤ) × H⁰(S¹; ℤ)` matches integer multiplication. -/
theorem sphereOne_cup_phi1_phi0 (a b : ℤ) :
    singularCupAt (TopCat.sphere.{0} 1) ℤ (rfl : 1 + 0 = 1)
      (sphereOnePhi1 a) (sphereOnePhi0 b) = sphereOnePhi1 (a * b) :=
  cup_pathConnectedZero_right (TopCat.sphere.{0} 1) ℤ rfl a b sphereOnePhi1

/-- Cohomology groups `H^k(S¹; ℤ)` are subsingletons for `k ≥ 2`. -/
theorem sphereOne_subsingleton_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (CohGroup (TopCat.sphere.{0} 1) ℤ k) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_sphereCohomology_of_ne 1 ℤ (m := k) (by omega) (by omega))

private noncomputable def sphereOneDegHom :
    ℕ → ℤ →+ CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ
  | 0 => (OplusHIT.baseAddHom 0).comp sphereOnePhi0.toAddMonoidHom
  | 1 => (OplusHIT.baseAddHom 1).comp sphereOnePhi1.toAddMonoidHom
  | _ + 2 => 0

private theorem sphereOneDegHom_eq_zero {n : ℕ} (hn : 2 ≤ n) (c : ℤ) :
    sphereOneDegHom n c = 0 := by rcases n with _ | _ | n <;> first | omega | rfl

/-- Explicit forward map `PolyHIT ℤ →+* CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ`. -/
noncomputable def sphereOnePolyHITForward :
    PolyHIT ℤ →+* CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ :=
  OplusHIT.liftRingHom sphereOneDegHom
    (by change OplusHIT.base 0 (sphereOnePhi0 1) = 1; rw [sphereOnePhi0_one]; rfl)
    (fun {i j} a b ↦ by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j
      · change OplusHIT.base 0 (sphereOnePhi0 (a * b)) =
          OplusHIT.base 0 (sphereOnePhi0 a) * OplusHIT.base 0 (sphereOnePhi0 b)
        rw [base_mul_base_coh, sphereOne_cup_phi0_phi0]
      · change OplusHIT.base 1 (sphereOnePhi1 (a * b)) =
          OplusHIT.base 0 (sphereOnePhi0 a) * OplusHIT.base 1 (sphereOnePhi1 b)
        rw [base_mul_base_coh, sphereOne_cup_phi0_phi1]
      · simp [sphereOneDegHom]
      · change OplusHIT.base 1 (sphereOnePhi1 (a * b)) =
          OplusHIT.base 1 (sphereOnePhi1 a) * OplusHIT.base 0 (sphereOnePhi0 b)
        rw [base_mul_base_coh, sphereOne_cup_phi1_phi0]
      · change 0 = OplusHIT.base 1 (sphereOnePhi1 a) * OplusHIT.base 1 (sphereOnePhi1 b)
        rw [OplusHIT.base_mul_base, (sphereOne_subsingleton_ge_two (by omega)).elim
          (GradedMonoid.GMul.mul _ _) 0, OplusHIT.base_zero]
      all_goals simp [sphereOneDegHom])

private theorem sphereOnePolyHITForward_base (n : ℕ) (c : ℤ) :
    sphereOnePolyHITForward (OplusHIT.base n c) = sphereOneDegHom n c :=
  OplusHIT.liftAddHom_base (G := fun _ : ℕ ↦ ℤ) sphereOneDegHom n c

private noncomputable def sphereOneBackHom : ∀ n : ℕ,
    CohGroup (TopCat.sphere.{0} 1) ℤ n →+
      (PolyHIT ℤ ⧸ Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 2})
  | 0 => (Ideal.Quotient.mk _).toAddMonoidHom.comp
      ((OplusHIT.baseAddHom 0).comp sphereOnePhi0.symm.toAddMonoidHom)
  | 1 => (Ideal.Quotient.mk _).toAddMonoidHom.comp
      ((OplusHIT.baseAddHom 1).comp sphereOnePhi1.symm.toAddMonoidHom)
  | _ + 2 => 0

/-- Explicit backward map `CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ →+* PolyHIT ℤ ⧸ (X²)`. -/
noncomputable def sphereOneCohomologyBackward :
    CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ →+*
      (PolyHIT ℤ ⧸ Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 2}) :=
  let I := Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 2}
  let mk : PolyHIT ℤ →+* PolyHIT ℤ ⧸ I := Ideal.Quotient.mk I
  OplusHIT.liftRingHom sphereOneBackHom
    (by change mk (OplusHIT.base 0
          (sphereOnePhi0.symm ((TopCat.sphere.{0} 1).singularCohomologyOne ℤ))) = 1
        rw [← sphereOnePhi0_one, sphereOnePhi0.symm_apply_apply]; exact map_one mk)
    (fun {i j} a b ↦ by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j
      · exact quot_symm_cup I (ep := 0) (eq := 0) rfl sphereOnePhi0 sphereOnePhi0
          sphereOnePhi0 sphereOne_cup_phi0_phi0 a b
      · exact quot_symm_cup I (ep := 0) (eq := 1) rfl sphereOnePhi0 sphereOnePhi1
          sphereOnePhi1 sphereOne_cup_phi0_phi1 a b
      · exact (mul_zero _).symm
      · exact quot_symm_cup I (ep := 1) (eq := 0) rfl sphereOnePhi1 sphereOnePhi0
          sphereOnePhi1 sphereOne_cup_phi1_phi0 a b
      · change 0 = mk (OplusHIT.base 1 _) * mk (OplusHIT.base 1 _)
        rw [← map_mul mk, OplusHIT.base_mul_base, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        change (OplusHIT.base 2 (sphereOnePhi1.symm a * sphereOnePhi1.symm b) : PolyHIT ℤ) ∈ I
        rw [← PolyHIT.C_mul_X_pow]; exact I.mul_mem_left _ (Ideal.subset_span rfl)
      · exact (mul_zero _).symm
      all_goals exact (zero_mul _).symm)

private theorem sphereOneCohomologyBackward_base (n : ℕ)
    (c : CohGroup (TopCat.sphere.{0} 1) ℤ n) :
    sphereOneCohomologyBackward (OplusHIT.base n c) = sphereOneBackHom n c :=
  OplusHIT.liftAddHom_base (G := CohGroup (TopCat.sphere.{0} 1) ℤ) sphereOneBackHom n c

/-- Integral cohomology ring of `S¹` via `CohomologyRingHIT` and `PolyHIT`:
`CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ ≃+* PolyHIT ℤ ⧸ (X²)`. -/
noncomputable def sphereOneCohomologyRingHITEquiv :
    CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ ≃+*
      (PolyHIT ℤ ⧸ Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 2}) :=
  let I := Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 2}
  let ψ : PolyHIT ℤ ⧸ I →+* CohomologyRingHIT (TopCat.sphere.{0} 1) ℤ :=
    Ideal.Quotient.lift I sphereOnePolyHITForward fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp; rw [map_mul, PolyHIT.X_pow,
        sphereOnePolyHITForward_base, sphereOneDegHom_eq_zero (by omega), zero_mul]
  RingEquiv.ofRingHom sphereOneCohomologyBackward ψ
    (RingHom.ext fun q ↦ Quotient.inductionOn q fun p ↦ by
      change sphereOneCohomologyBackward (sphereOnePolyHITForward p) = Ideal.Quotient.mk I p
      induction p using OplusHIT.indProp with
      | h0 => simp only [map_zero]
      | hbase n c =>
        rw [sphereOnePolyHITForward_base]
        rcases n with _ | _ | n
        · rw [show sphereOneDegHom 0 c = OplusHIT.base 0 (sphereOnePhi0 c) from rfl,
            sphereOneCohomologyBackward_base]; simp [sphereOneBackHom]; rfl
        · rw [show sphereOneDegHom 1 c = OplusHIT.base 1 (sphereOnePhi1 c) from rfl,
            sphereOneCohomologyBackward_base]; simp [sphereOneBackHom]; rfl
        · rw [sphereOneDegHom_eq_zero (by omega), map_zero, eq_comm,
            Ideal.Quotient.eq_zero_iff_mem, ← PolyHIT.C_mul_X_pow, show (PolyHIT.X : PolyHIT ℤ) ^
              (n + 1 + 1) = PolyHIT.X ^ n * PolyHIT.X ^ 2 by ring, ← mul_assoc]
          exact I.mul_mem_left _ (Ideal.subset_span rfl)
      | hadd x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy])
    (OplusHIT.ringHom_ext fun n c ↦ by
      change ψ (sphereOneCohomologyBackward (OplusHIT.base n c)) = OplusHIT.base n c
      rw [sphereOneCohomologyBackward_base]
      rcases n with _ | _ | n
      · change sphereOnePolyHITForward (OplusHIT.base 0 (sphereOnePhi0.symm c)) = _
        rw [sphereOnePolyHITForward_base]; simp [sphereOneDegHom]
      · change sphereOnePolyHITForward (OplusHIT.base 1 (sphereOnePhi1.symm c)) = _
        rw [sphereOnePolyHITForward_base]; simp [sphereOneDegHom]
      · change ψ 0 = OplusHIT.base (n + 2) c
        rw [map_zero, (sphereOne_subsingleton_ge_two (by omega)).elim c 0, OplusHIT.base_zero])

/-- Integral singular cohomology ring of `S¹`: `H^*(S¹; ℤ) ≃+* ℤ[X]/(X²)`. -/
noncomputable def sphereOneCohomologyRingEquiv :
    (TopCat.sphere.{0} 1).SingularCohomologyRing ℤ ≃+*
      (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}) :=
  (cohomologyRingHITEquivSingularCohomologyRing (TopCat.sphere.{0} 1) ℤ).symm.trans
    (sphereOneCohomologyRingHITEquiv.trans (polyHITQuotEquivPolynomialQuot ℤ 2))

/-! #### Iterated suspension spheres -/

/-- `k`-fold iterated unreduced suspension of `S¹`, representing `S^{k+1}`. -/
@[expose] noncomputable def SuspSphere : ℕ → Type
  | 0 => TopCat.sphere.{0} 1
  | n + 1 => TauCeti.UnreducedSuspension (SuspSphere n)

noncomputable instance instTopologicalSpaceSuspSphere : ∀ n : ℕ, TopologicalSpace (SuspSphere n)
  | 0 => inferInstanceAs (TopologicalSpace (TopCat.sphere.{0} 1))
  | k + 1 => @TauCeti.UnreducedSuspension.instTopologicalSpace (SuspSphere k)
      (instTopologicalSpaceSuspSphere k)

/-- Two-sphere `S² = Σ S¹` as the unreduced suspension of `S¹`. -/
abbrev SuspS2 : Type := SuspSphere 1
/-- Three-sphere `S³ = Σ S²` as the unreduced suspension of `S²`. -/
abbrev SuspS3 : Type := SuspSphere 2
/-- Four-sphere `S⁴ = Σ S³` as the unreduced suspension of `S³`. -/
abbrev SuspS4 : Type := SuspSphere 3

/-- Canonical homeomorphism `SuspSphere n ≃ₜ TopCat.sphere.{0} (n + 1)`. -/
noncomputable def suspSphereHomeomorph : ∀ n : ℕ, SuspSphere n ≃ₜ TopCat.sphere.{0} (n + 1)
  | 0 => Homeomorph.refl _
  | k + 1 =>
    (@Homeomorph.unreducedSuspensionCongr (SuspSphere k)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
      (instTopologicalSpaceSuspSphere k) inferInstance
      ((suspSphereHomeomorph k).trans Homeomorph.ulift)).trans
      ((TauCeti.sphereSuspensionHomeomorph (k + 2)).trans Homeomorph.ulift.symm)

/-- Homeomorphism identifying `SuspS2 = Σ S¹` with `TopCat.sphere.{0} 2`. -/
noncomputable def suspS2Homeomorph : SuspS2 ≃ₜ TopCat.sphere.{0} 2 := suspSphereHomeomorph 1
/-- Homeomorphism identifying `SuspS3 = Σ S²` with `TopCat.sphere.{0} 3`. -/
noncomputable def suspS3Homeomorph : SuspS3 ≃ₜ TopCat.sphere.{0} 3 := suspSphereHomeomorph 2
/-- Homeomorphism identifying `SuspS4 = Σ S³` with `TopCat.sphere.{0} 4`. -/
noncomputable def suspS4Homeomorph : SuspS4 ≃ₜ TopCat.sphere.{0} 4 := suspSphereHomeomorph 3

/-! #### General spheres over arbitrary coefficients -/

/-- Criterion showing `R[X]/(X^N) →ₐ[R] A` is bijective when `x^N = 0` and
`(1, x, …, x^{N-1})` is an `R`-basis of `A`. -/
theorem sphere_polyQuot_bijective {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    {x : A} {N : ℕ} (hx : x ^ N = 0)
    (hcoord : Function.Bijective (fun c : Fin N → R ↦ ∑ i : Fin N, c i • x ^ i.val)) :
    Function.Bijective (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial R) ^ N})
      (Polynomial.aeval x) (fun p hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
        rw [map_mul, map_pow, Polynomial.aeval_X, hx, zero_mul])) := by
  let I := Ideal.span {(Polynomial.X : Polynomial R) ^ N}
  let ψ := Ideal.Quotient.liftₐ I (Polynomial.aeval x) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp; simp [hx]
  let enc : (Fin N → R) → Polynomial R ⧸ I := fun c ↦
    Ideal.Quotient.mk I (∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.val)
  have hcomp : ψ ∘ enc = fun c : Fin N → R ↦ ∑ i : Fin N, c i • x ^ i.val := funext fun c ↦ by
    change Ideal.Quotient.lift I (Polynomial.aeval x).toRingHom _ (Ideal.Quotient.mk I _) = _
    rw [Ideal.Quotient.lift_mk]; simp [Algebra.smul_def]
  have hencSurj : Function.Surjective enc := fun q ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let r := p %ₘ ((Polynomial.X : Polynomial R) ^ N)
    refine ⟨fun i ↦ r.coeff i.val, ?_⟩
    have hsub : p - r ∈ I := Ideal.mem_span_singleton.2 ⟨p /ₘ (Polynomial.X ^ N), by
      dsimp only [r]
      linear_combination (Polynomial.modByMonic_add_div p ((Polynomial.X : Polynomial R) ^ N)).symm⟩
    have hrEq : ∑ i : Fin N, Polynomial.C (r.coeff i.val) * Polynomial.X ^ i.val = r := by
      ext m; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < N
      · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun _ _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext h.symm))
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · rw [Finset.sum_eq_zero (fun _ _ ↦ by rw [ite_eq_right]; omega)]
        rcases Nat.eq_zero_or_pos N with rfl | _; · simp [r]
        rcases subsingleton_or_nontrivial R with _ | _; · exact Subsingleton.elim _ _
        exact (Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.degree_modByMonic_lt p
          (Polynomial.monic_X_pow N)).trans_le ((Polynomial.degree_X_pow_le N).trans
            (WithBot.coe_le_coe.2 (Nat.le_of_not_lt hm))))).symm
    change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I p
    rw [hrEq]; exact (Ideal.Quotient.eq.2 hsub).symm
  exact (Function.Bijective.of_comp_iff ψ ⟨fun c₁ c₂ h ↦ hcoord.1
    ((congrFun hcomp c₁).symm.trans ((congrArg ψ h).trans (congrFun hcomp c₂))),
    hencSurj⟩).1 (hcomp.symm ▸ hcoord)

/-- For every `n ≥ 1` and commutative ring `R`, `H^*(Sⁿ; R) ≃ₐ[R] R[X]/(X²)`. -/
noncomputable def sphereCohomologyRingAlgEquiv (n : ℕ) (hn : 1 ≤ n) (R : Type) [CommRing R] :
    (TopCat.sphere.{0} n).SingularCohomologyRing R ≃ₐ[R]
      (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace (TopCat.sphere.{0} n) := pathConnectedSpace_topCatSphere hn
  let one := (TopCat.sphere.{0} n).singularCohomologyOne R
  let e0 := pathConnectedCohomologyZeroEquiv (TopCat.sphere.{0} n) R
  let en := sphereTopCohomologyLinearEquiv n R
  let a : CohGroup (TopCat.sphere.{0} n) R n := en.symm 1
  let x : (TopCat.sphere.{0} n).SingularCohomologyRing R := DirectSum.of (CohGroup _ R) n a
  have hx2 : x ^ 2 = 0 := by
    rw [sq, DirectSum.of_mul_of, (ModuleCat.subsingleton_of_isZero
      (isZero_sphereCohomology_of_ne n R (m := n + n) (by omega) (by omega))).elim
        (GradedMonoid.GMul.mul a a) 0, map_zero]
  have he0 : (fun c : R ↦ c • one) = e0.symm :=
    funext fun c ↦ (pathConnectedCohomologyZeroEquiv_symm_apply (TopCat.sphere.{0} n) R c).symm
  have he0Bij : Function.Bijective (fun c : R ↦ c • one) := he0 ▸ e0.symm.bijective
  have he1 : (fun c : R ↦ c • a) = en.symm :=
    funext fun c ↦ by dsimp only [a]; rw [← map_smul, smul_eq_mul, mul_one]
  have he1Bij : Function.Bijective (fun c : R ↦ c • a) := he1 ▸ en.symm.bijective
  have hsum (c : Fin 2 → R) : (∑ i : Fin 2, c i • x ^ i.val) =
      DirectSum.of (CohGroup _ R) 0 (c 0 • one) + DirectSum.of (CohGroup _ R) n (c 1 • a) := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      TopCat.singularCohomologyRing_one]
    change c 0 • DirectSum.lof R ℕ _ 0 one + c 1 • DirectSum.lof R ℕ _ n a =
      DirectSum.lof R ℕ _ 0 (c 0 • one) + DirectSum.lof R ℕ _ n (c 1 • a)
    rw [← map_smul, ← map_smul]
  have ev0 (c : Fin 2 → R) : (∑ i : Fin 2, c i • x ^ i.val) 0 = c 0 • one := by
    simp [hsum, DirectSum.of_apply, show n ≠ 0 by omega]
  have evn (c : Fin 2 → R) : (∑ i : Fin 2, c i • x ^ i.val) n = c 1 • a := by
    simp [hsum, DirectSum.of_apply, show (0 : ℕ) ≠ n by omega]
  have hcoord : Function.Bijective (fun c : Fin 2 → R ↦ ∑ i : Fin 2, c i • x ^ i.val) :=
    ⟨fun c₁ c₂ h ↦ funext fun i ↦ by
      fin_cases i
      · exact he0Bij.1 ((ev0 c₁).symm.trans ((congrArg (fun w ↦ w 0) h).trans (ev0 c₂)))
      · exact he1Bij.1 ((evn c₁).symm.trans ((congrArg (fun w ↦ w n) h).trans (evn c₂))),
    fun z ↦ ⟨![(he0Bij.2 (z 0)).choose, (he1Bij.2 (z n)).choose], DirectSum.ext fun m ↦ by
      by_cases hm : m = 0; · subst hm; rw [ev0]; exact (he0Bij.2 (z 0)).choose_spec
      by_cases hmn : m = n; · subst hmn; rw [evn]; exact (he1Bij.2 (z m)).choose_spec
      exact (ModuleCat.subsingleton_of_isZero (isZero_sphereCohomology_of_ne n R hm hmn)).elim _ _⟩⟩
  exact (AlgEquiv.ofBijective _ (sphere_polyQuot_bijective hx2 hcoord)).symm

/-- For every `n ≥ 1`, `H^*(Sⁿ; ℤ) ≃+* ℤ[X]/(X²)`. -/
noncomputable def sphereCohomologyRingIntEquiv (n : ℕ) (hn : 1 ≤ n) :
    (TopCat.sphere.{0} n).SingularCohomologyRing ℤ ≃+*
      (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}) :=
  (sphereCohomologyRingAlgEquiv n hn ℤ).toRingEquiv

/-- For every `n ≥ 1` and commutative ring `R`,
`CohomologyRingHIT (TopCat.sphere.{0} n) R ≃+* PolyHIT R ⧸ (X²)`. -/
noncomputable def sphereCohomologyRingHITEquiv (n : ℕ) (hn : 1 ≤ n) (R : Type) [CommRing R] :
    CohomologyRingHIT (TopCat.sphere.{0} n) R ≃+*
      (PolyHIT R ⧸ Ideal.span {(PolyHIT.X : PolyHIT R) ^ 2}) :=
  (cohomologyRingHITEquivSingularCohomologyRing _ R).trans
    ((sphereCohomologyRingAlgEquiv n hn R).toRingEquiv.trans
      (polyHITQuotEquivPolynomialQuot R 2).symm)

/-- Integral cohomology ring of `SuspSphere k`. -/
noncomputable def suspSphereCohomologyRingIntEquiv (k : ℕ) :
    CohomologyRingHIT (TopCat.of (SuspSphere k)) ℤ ≃+*
      (PolyHIT ℤ ⧸ Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 2}) :=
  (cohomologyRingHITAlgEquivOfHomotopyEquiv ℤ
    (suspSphereHomeomorph k).toHomotopyEquiv.symm).toRingEquiv.trans
      (sphereCohomologyRingHITEquiv (k + 1) (by omega) ℤ)

end Spheres

/-! ### Complex projective plane, `S² ∨ S⁴`, and non-equivalence -/

section ComplexProjectivePlane

attribute [local instance high] ModuleCat.instLinear

/-- Build `R ≃ₗ[R] M` from a bijective scalar action `c ↦ c • g` on a generator `g : M`. -/
@[expose] noncomputable def equivOfBijectiveSMul (R : Type) [CommRing R] {M : Type}
    [AddCommGroup M] [Module R M] (g : M)
    (hg : Function.Bijective (fun c : R ↦ c • g)) : R ≃ₗ[R] M :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M g) hg

@[simp] theorem equivOfBijectiveSMul_apply (R : Type) [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] (g : M) (hg : Function.Bijective (fun c : R ↦ c • g)) (c : R) :
    equivOfBijectiveSMul R g hg c = c • g := rfl

/-- Hyperplane class generator `α ∈ H²(ℂP²; ℤ)`. -/
noncomputable def cp2Alpha : CohGroup (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ 2 :=
  AlgebraicTopology.complexProjectiveHyperplaneClass 2 ℤ

/-- Degree-`4` generator `β = α ⌣ α ∈ H⁴(ℂP²; ℤ)`. -/
@[expose] noncomputable def cp2Beta :
    CohGroup (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ 4 :=
  singularCupAt (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ rfl cp2Alpha cp2Alpha

/-- Cup-square identity `α ⌣ α = β` in `H⁴(ℂP²; ℤ)`. -/
theorem cp2_alpha_cup_alpha :
    singularCupAt (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ (rfl : 2 + 2 = 4)
      cp2Alpha cp2Alpha = cp2Beta := rfl

/-- Non-vanishing of the degree-`4` cup-square class `β ∈ H⁴(ℂP²; ℤ)`. -/
theorem cp2_beta_ne_zero : cp2Beta ≠ 0 :=
  AlgebraicTopology.complexProjectivePlane_hyperplaneClass_cup_self_ne_zero ℤ

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H⁰(ℂP²; ℤ)`. -/
noncomputable def cp2Phi0 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ 0 :=
  equivOfBijectiveSMul ℤ ((TopCat.of (TauCeti.ComplexProjectiveSpace 2)).singularCohomologyOne ℤ)
    (by simpa only [TopCat.singularCupPow_zero] using
      AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow 2 ℤ (k := 0) (by omega))

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H²(ℂP²; ℤ)`. -/
noncomputable def cp2Phi2 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ 2 :=
  equivOfBijectiveSMul ℤ cp2Alpha (by
    have h1 : (TopCat.of (TauCeti.ComplexProjectiveSpace 2)).singularCupPow ℤ
        (AlgebraicTopology.complexProjectiveHyperplaneClass 2 ℤ) 1 = cp2Alpha := by
      rw [TopCat.singularCupPow_one, eqToHom_refl, ModuleCat.id_apply]; rfl
    simpa only [h1] using
      AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow 2 ℤ (k := 1) (by omega))

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H⁴(ℂP²; ℤ)`. -/
noncomputable def cp2Phi4 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ 4 :=
  equivOfBijectiveSMul ℤ cp2Beta (by
    have h2 : (TopCat.of (TauCeti.ComplexProjectiveSpace 2)).singularCupPow ℤ
        (AlgebraicTopology.complexProjectiveHyperplaneClass 2 ℤ) 2 = cp2Beta := by
      rw [TopCat.singularCupPow_succ, TopCat.singularCupPow_succ, TopCat.singularCupPow_zero,
        TopCat.singularCup_singularCohomologyOne_right]; rfl
    simpa only [h2] using
      AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow 2 ℤ (k := 2) (by omega))

/-- Vanishing of `Hᵐ(ℂP²; ℤ)` outside degrees `0, 2, 4`. -/
theorem isZero_cp2Cohomology_of_ne {m : ℕ} (hm0 : m ≠ 0) (hm2 : m ≠ 2) (hm4 : m ≠ 4) :
    IsZero ((TopCat.of (TauCeti.ComplexProjectiveSpace 2)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hmOdd
  · exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := 2) _ _ (by omega)
  · exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := 2) _ _ hmOdd

/-- Integral singular cohomology ring of `ℂP²`: `H^*(ℂP²; ℤ) ≃+* ℤ[X]/(X³)`. -/
noncomputable def cp2CohomologyRingEquiv :
    (TopCat.of (TauCeti.ComplexProjectiveSpace 2)).SingularCohomologyRing ℤ ≃+*
      (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) :=
  (AlgebraicTopology.complexProjectiveCohomologyAlgEquiv 2 ℤ).toRingEquiv

/-- Integral cohomology ring of `ℂP²` via `CohomologyRingHIT` and `PolyHIT`. -/
noncomputable def cp2CohomologyRingHITEquiv :
    CohomologyRingHIT (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ ≃+*
      (PolyHIT ℤ ⧸ Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3}) :=
  (cohomologyRingHITEquivSingularCohomologyRing _ ℤ).trans
    (cp2CohomologyRingEquiv.trans (polyHITQuotEquivPolynomialQuot ℤ 3).symm)

/-- Under `cp2CohomologyRingHITEquiv.symm`, the generator `X` maps to `base 2 cp2Alpha`. -/
theorem cp2CohomologyRingHITEquiv_symm_X :
    cp2CohomologyRingHITEquiv.symm
        (Ideal.Quotient.mk (Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3}) PolyHIT.X) =
      OplusHIT.base 2 cp2Alpha := by
  have h1 : polyHITQuotEquivPolynomialQuot ℤ 3
      (Ideal.Quotient.mk (Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3}) PolyHIT.X) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) Polynomial.X := by
    change Ideal.Quotient.mk _ (polyHITAlgEquivPolynomial ℤ PolyHIT.X) = _
    rw [polyHITAlgEquivPolynomial_X]
  have h2 : ∀ (k : ℕ) (_ : k = 2 + 1)
      (e : (TopCat.of (TauCeti.ComplexProjectiveSpace 2)).SingularCohomologyRing ℤ ≃+*
        (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ k})),
      HEq e (AlgebraicTopology.complexProjectiveCohomologyAlgEquiv 2 ℤ).toRingEquiv →
      e.symm (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ k}) Polynomial.X) =
        DirectSum.of _ 2 cp2Alpha := by
    rintro k rfl e he; cases eq_of_heq he
    exact AlgebraicTopology.complexProjectiveCohomologyAlgEquiv_symm_mk_X 2 ℤ
  change (cohomologyRingHITEquivSingularCohomologyRing _ ℤ).symm
    (cp2CohomologyRingEquiv.symm (polyHITQuotEquivPolynomialQuot ℤ 3 _)) = _
  rw [h1, h2 3 rfl cp2CohomologyRingEquiv HEq.rfl,
    cohomologyRingHITEquivSingularCohomologyRing_symm_of]

/-- Image of `c X⁰` under `cp2CohomologyRingHITEquiv.symm`. -/
theorem cp2CohomologyRingHITEquiv_symm_C_mul_X_pow_zero (c : ℤ) :
    cp2CohomologyRingHITEquiv.symm (Ideal.Quotient.mk (Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3})
      (PolyHIT.C c * PolyHIT.X ^ 0)) = OplusHIT.base 0 (cp2Phi0 c) := by
  rw [pow_zero, mul_one, eq_intCast (PolyHIT.C (R := ℤ)) c, ← zsmul_one c, map_zsmul, map_zsmul,
    map_one, map_one, OplusHIT.one_def, OplusHIT.zsmul_base]
  exact congrArg (OplusHIT.base 0) (by rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]; rfl)

/-- Image of `c X¹` under `cp2CohomologyRingHITEquiv.symm`. -/
theorem cp2CohomologyRingHITEquiv_symm_C_mul_X_pow_one (c : ℤ) :
    cp2CohomologyRingHITEquiv.symm (Ideal.Quotient.mk (Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3})
      (PolyHIT.C c * PolyHIT.X ^ 1)) = OplusHIT.base 2 (cp2Phi2 c) := by
  rw [pow_one, eq_intCast (PolyHIT.C (R := ℤ)) c, ← zsmul_eq_mul (α := PolyHIT ℤ), map_zsmul,
    map_zsmul, cp2CohomologyRingHITEquiv_symm_X, OplusHIT.zsmul_base]
  exact congrArg (OplusHIT.base 2) (by rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]; rfl)

/-- Image of `c X²` under `cp2CohomologyRingHITEquiv.symm`. -/
theorem cp2CohomologyRingHITEquiv_symm_C_mul_X_pow_two (c : ℤ) :
    cp2CohomologyRingHITEquiv.symm (Ideal.Quotient.mk (Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3})
      (PolyHIT.C c * PolyHIT.X ^ 2)) = OplusHIT.base 4 (cp2Phi4 c) := by
  rw [eq_intCast (PolyHIT.C (R := ℤ)) c, ← zsmul_eq_mul (α := PolyHIT ℤ), map_zsmul, map_zsmul,
    map_pow, map_pow, cp2CohomologyRingHITEquiv_symm_X, sq, OplusHIT.base_mul_base,
    OplusHIT.zsmul_base]
  exact congrArg (OplusHIT.base 4) (by rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]; rfl)

/-- Vanishing of `c X^{n+3}` under `cp2CohomologyRingHITEquiv.symm`. -/
theorem cp2CohomologyRingHITEquiv_symm_C_mul_X_pow_add_three (c : ℤ) (n : ℕ) :
    cp2CohomologyRingHITEquiv.symm (Ideal.Quotient.mk (Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3})
      (PolyHIT.C c * PolyHIT.X ^ (n + 3))) = 0 := by
  let I := Ideal.span {(PolyHIT.X : PolyHIT ℤ) ^ 3}
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (show PolyHIT.C c * PolyHIT.X ^ (n + 3) ∈ I by
    rw [show (PolyHIT.X : PolyHIT ℤ) ^ (n + 3) = PolyHIT.X ^ n * PolyHIT.X ^ 3 by ring,
      ← mul_assoc]; exact I.mul_mem_left _ (Ideal.subset_span rfl)), map_zero]

end ComplexProjectivePlane

/-! ### Binary wedge sum, `S² ∨ S⁴`, and cohomology ring non-isomorphism -/

section WedgeSumSec

attribute [local instance high] ModuleCat.instLinear

/-- Typeclass-local topological space family indexing binary wedge summands over `Bool`. -/
@[expose, instance_reducible]
def binaryWedgeTopFam (X Y : Type) [tX : TopologicalSpace X] [tY : TopologicalSpace Y] :
    ∀ b : Bool, TopologicalSpace (cond b X Y)
  | true => tX | false => tY

attribute [local instance] binaryWedgeTopFam

/-- Basepoint family `Bool → cond b X Y` for a binary wedge sum. -/
@[expose] def binaryWedgeBaseFam (X Y : Type) (x₀ : X) (y₀ : Y) : ∀ b : Bool, cond b X Y
  | true => x₀ | false => y₀

/-- Binary wedge sum of two pointed spaces `(X, x₀)` and `(Y, y₀)` on `TauCeti.WedgeSum`. -/
@[expose] def BinaryWedge (X Y : Type) (x₀ : X) (y₀ : Y) : Type :=
  TauCeti.WedgeSum (binaryWedgeBaseFam X Y x₀ y₀)

noncomputable instance instTopologicalSpaceBinaryWedge (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] (x₀ : X) (y₀ : Y) : TopologicalSpace (BinaryWedge X Y x₀ y₀) :=
  @TauCeti.WedgeSum.instTopologicalSpace Bool (fun b ↦ cond b X Y) (binaryWedgeTopFam X Y)
    (binaryWedgeBaseFam X Y x₀ y₀)

instance instPathConnectedSpaceBinaryWedge (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x₀ : X) (y₀ : Y) :
    PathConnectedSpace (BinaryWedge X Y x₀ y₀) :=
  @TauCeti.WedgeSum.instPathConnectedSpace Bool (fun b ↦ cond b X Y) (binaryWedgeTopFam X Y)
    (binaryWedgeBaseFam X Y x₀ y₀) (fun b ↦ match b with | true => ‹_› | false => ‹_›)

section BinaryWedgeOps
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y)

/-- Basepoint of `BinaryWedge X Y x₀ y₀`. -/
noncomputable def BinaryWedge.base : BinaryWedge X Y x₀ y₀ :=
  TauCeti.WedgeSum.base (binaryWedgeBaseFam X Y x₀ y₀)
/-- Left inclusion `inl : X → BinaryWedge X Y x₀ y₀`. -/
noncomputable def BinaryWedge.inl : C(X, BinaryWedge X Y x₀ y₀) :=
  TauCeti.WedgeSum.incl (binaryWedgeBaseFam X Y x₀ y₀) true
/-- Right inclusion `inr : Y → BinaryWedge X Y x₀ y₀`. -/
noncomputable def BinaryWedge.inr : C(Y, BinaryWedge X Y x₀ y₀) :=
  TauCeti.WedgeSum.incl (binaryWedgeBaseFam X Y x₀ y₀) false
/-- Basepoint gluing `inl x₀ = inr y₀`. -/
theorem BinaryWedge.push : BinaryWedge.inl x₀ y₀ x₀ = BinaryWedge.inr x₀ y₀ y₀ :=
  (TauCeti.WedgeSum.incl_apply_self (x := binaryWedgeBaseFam X Y x₀ y₀) true).trans
    (TauCeti.WedgeSum.incl_apply_self (x := binaryWedgeBaseFam X Y x₀ y₀) false).symm
/-- Collapse retraction `BinaryWedge X Y x₀ y₀ → X` onto the left summand. -/
noncomputable def BinaryWedge.projLeft : C(BinaryWedge X Y x₀ y₀, X) :=
  TauCeti.WedgeSum.proj (binaryWedgeBaseFam X Y x₀ y₀) true
/-- Collapse retraction `BinaryWedge X Y x₀ y₀ → Y` onto the right summand. -/
noncomputable def BinaryWedge.projRight : C(BinaryWedge X Y x₀ y₀, Y) :=
  TauCeti.WedgeSum.proj (binaryWedgeBaseFam X Y x₀ y₀) false
/-- `projLeft` is a left inverse to `inl`. -/
theorem BinaryWedge.projLeft_comp_inl :
    (BinaryWedge.projLeft x₀ y₀).comp (BinaryWedge.inl x₀ y₀) = ContinuousMap.id X :=
  TauCeti.WedgeSum.proj_comp_incl (x := binaryWedgeBaseFam X Y x₀ y₀) true
/-- `projRight` is a left inverse to `inr`. -/
theorem BinaryWedge.projRight_comp_inr :
    (BinaryWedge.projRight x₀ y₀).comp (BinaryWedge.inr x₀ y₀) = ContinuousMap.id Y :=
  TauCeti.WedgeSum.proj_comp_incl (x := binaryWedgeBaseFam X Y x₀ y₀) false

end BinaryWedgeOps

/-- The wedge sum `S² ∨ S⁴`. -/
abbrev S2WedgeS4 : Type :=
  BinaryWedge (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 4)
    (TopCat.sphereBasepoint.{0} 2) (TopCat.sphereBasepoint.{0} 4)

/-- `S² ∨ S⁴` is path-connected. -/
theorem pathConnectedSpace_s2WedgeS4 : PathConnectedSpace S2WedgeS4 :=
  have := pathConnectedSpace_topCatSphere (n := 2) (by omega)
  have := pathConnectedSpace_topCatSphere (n := 4) (by omega); inferInstance

local instance instPathConnectedSpaceS2WedgeS4 : PathConnectedSpace S2WedgeS4 :=
  pathConnectedSpace_s2WedgeS4

private noncomputable abbrev s2s4Fam :=
  binaryWedgeBaseFam (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 4)
    (TopCat.sphereBasepoint.{0} 2) (TopCat.sphereBasepoint.{0} 4)

private theorem isClosed_s2s4Basepoint (b : Bool) :
    IsClosed ({s2s4Fam b} : Set (cond b (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 4))) := by
  cases b <;> exact TopCat.isClosed_singleton_sphereBasepoint _

private def s2s4Nbhd (b : Bool) : Set (cond b (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 4)) :=
  match b with | true => TopCat.sphereBasepointNbhd 2 | false => TopCat.sphereBasepointNbhd 4

private theorem isOpen_s2s4Nbhd (b : Bool) : IsOpen (s2s4Nbhd b) := by
  cases b <;> exact TopCat.isOpen_sphereBasepointNbhd _

private theorem mem_s2s4Nbhd (b : Bool) : s2s4Fam b ∈ s2s4Nbhd b := by
  cases b <;> exact TopCat.sphereBasepoint_mem_sphereBasepointNbhd _

private theorem homotopyRel_s2s4Nbhd (b : Bool) :
    Nonempty ((ContinuousMap.id (s2s4Nbhd b)).HomotopyRel
      (.const (s2s4Nbhd b) ⟨s2s4Fam b, mem_s2s4Nbhd b⟩) {⟨s2s4Fam b, mem_s2s4Nbhd b⟩}) := by
  cases b <;> exact TopCat.nonempty_homotopyRel_sphereBasepointNbhd _

/-- Positive-degree cohomology splitting
`H^{m+1}(S² ∨ S⁴; ℤ) ≃ₗ[ℤ] H^{m+1}(S²; ℤ) × H^{m+1}(S⁴; ℤ)`. -/
noncomputable def s2WedgeS4SuccEquivProd (m : ℕ) :
    CohGroup (TopCat.of S2WedgeS4) ℤ (m + 1) ≃ₗ[ℤ]
      CohGroup (TopCat.sphere.{0} 2) ℤ (m + 1) × CohGroup (TopCat.sphere.{0} 4) ℤ (m + 1) :=
  let e := TauCeti.WedgeSum.singularCohomologySuccPiEquiv (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    s2s4Fam isClosed_s2s4Basepoint isOpen_s2s4Nbhd mem_s2s4Nbhd homotopyRel_s2s4Nbhd m
  intLinearEquivOfAddEquiv
    { toFun := fun x ↦ (e x true, e x false)
      invFun := fun p ↦ e.symm (fun b ↦ match b with | true => p.1 | false => p.2)
      left_inv := fun x ↦ by
        dsimp only
        exact (congrArg e.symm (funext fun b ↦ by cases b <;> rfl)).trans (e.symm_apply_apply x)
      right_inv := fun _ ↦ Prod.ext
        (congrFun (e.apply_symm_apply _) true) (congrFun (e.apply_symm_apply _) false)
      map_add' := fun x y ↦ Prod.ext
        (congrFun (e.map_add x y) true) (congrFun (e.map_add x y) false) }

private theorem s2WedgeS4SuccEquivProd_fst (m : ℕ)
    (x : CohGroup (TopCat.of S2WedgeS4) ℤ (m + 1)) :
    (s2WedgeS4SuccEquivProd m x).1 =
      TopCat.singularCohomologyMap (TopCat.ofHom (BinaryWedge.inl _ _)) (m + 1) x :=
  TauCeti.WedgeSum.singularCohomologySuccPiEquiv_apply _ _ _ _ _ _ _ _ _ _ true

private theorem s2WedgeS4SuccEquivProd_snd (m : ℕ)
    (x : CohGroup (TopCat.of S2WedgeS4) ℤ (m + 1)) :
    (s2WedgeS4SuccEquivProd m x).2 =
      TopCat.singularCohomologyMap (TopCat.ofHom (BinaryWedge.inr _ _)) (m + 1) x :=
  TauCeti.WedgeSum.singularCohomologySuccPiEquiv_apply _ _ _ _ _ _ _ _ _ _ false

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H⁰(S² ∨ S⁴; ℤ)`. -/
noncomputable def s2WedgeS4Phi0 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of S2WedgeS4) ℤ 0 :=
  (pathConnectedCohomologyZeroEquiv (TopCat.of S2WedgeS4) ℤ).symm

/-- `s2WedgeS4Phi0 1` equals the unit cohomology class in `H⁰(S² ∨ S⁴; ℤ)`. -/
theorem s2WedgeS4Phi0_one : s2WedgeS4Phi0 1 = (TopCat.of S2WedgeS4).singularCohomologyOne ℤ :=
  pathConnectedCohomologyZeroEquiv_symm_one (TopCat.of S2WedgeS4) ℤ

private noncomputable def linearEquivProdFst {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℤ A] [Module ℤ B]
    (e : A ≃ₗ[ℤ] B × C) [Subsingleton C] : A ≃ₗ[ℤ] B :=
  intLinearEquivOfAddEquiv
    { toFun := fun a ↦ (e a).1
      invFun := fun b ↦ e.symm (b, 0)
      left_inv := fun a ↦ e.injective <|
        (e.apply_symm_apply ((e a).1, 0)).trans (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun b ↦ congrArg Prod.fst (e.apply_symm_apply (b, 0))
      map_add' := fun x y ↦ congrArg Prod.fst (e.map_add x y) }

private noncomputable def linearEquivProdSnd {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℤ A] [Module ℤ C]
    (e : A ≃ₗ[ℤ] B × C) [Subsingleton B] : A ≃ₗ[ℤ] C :=
  intLinearEquivOfAddEquiv
    { toFun := fun a ↦ (e a).2
      invFun := fun c ↦ e.symm (0, c)
      left_inv := fun a ↦ e.injective <|
        (e.apply_symm_apply (0, (e a).2)).trans (Prod.ext (Subsingleton.elim _ _) rfl)
      right_inv := fun c ↦ congrArg Prod.snd (e.apply_symm_apply (0, c))
      map_add' := fun x y ↦ congrArg Prod.snd (e.map_add x y) }

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H²(S² ∨ S⁴; ℤ)`. -/
noncomputable def s2WedgeS4Phi2 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of S2WedgeS4) ℤ 2 :=
  have : Subsingleton (CohGroup (TopCat.sphere.{0} 4) ℤ 2) := ModuleCat.subsingleton_of_isZero
    (isZero_sphereCohomology_of_ne 4 ℤ (m := 2) (by omega) (by omega))
  (sphereTopCohomologyLinearEquiv 2 ℤ).symm.trans
    (linearEquivProdFst (s2WedgeS4SuccEquivProd 1)).symm

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] H⁴(S² ∨ S⁴; ℤ)`. -/
noncomputable def s2WedgeS4Phi4 : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of S2WedgeS4) ℤ 4 :=
  have : Subsingleton (CohGroup (TopCat.sphere.{0} 2) ℤ 4) := ModuleCat.subsingleton_of_isZero
    (isZero_sphereCohomology_of_ne 2 ℤ (m := 4) (by omega) (by omega))
  (sphereTopCohomologyLinearEquiv 4 ℤ).symm.trans
    (linearEquivProdSnd (s2WedgeS4SuccEquivProd 3)).symm

/-- Vanishing of `Hᵐ(S² ∨ S⁴; ℤ)` outside degrees `0, 2, 4`. -/
theorem isZero_s2WedgeS4Cohomology_of_ne {m : ℕ} (hm0 : m ≠ 0) (hm2 : m ≠ 2) (hm4 : m ≠ 4) :
    IsZero ((TopCat.of S2WedgeS4).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m) := by
  rcases m with _ | k
  · exact absurd rfl hm0
  · have : Subsingleton (CohGroup (TopCat.sphere.{0} 2) ℤ (k + 1)) :=
      ModuleCat.subsingleton_of_isZero (isZero_sphereCohomology_of_ne 2 ℤ (by omega) (by omega))
    have : Subsingleton (CohGroup (TopCat.sphere.{0} 4) ℤ (k + 1)) :=
      ModuleCat.subsingleton_of_isZero (isZero_sphereCohomology_of_ne 4 ℤ (by omega) (by omega))
    have : Subsingleton (CohGroup (TopCat.of S2WedgeS4) ℤ (k + 1)) :=
      ⟨fun _ _ ↦ (s2WedgeS4SuccEquivProd k).injective (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _

private theorem s2WedgeS4_subsingleton_of_ne {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2) (hn4 : n ≠ 4) :
    Subsingleton (CohGroup (TopCat.of S2WedgeS4) ℤ n) :=
  ModuleCat.subsingleton_of_isZero (isZero_s2WedgeS4Cohomology_of_ne hn0 hn2 hn4)

/-- Additive cohomology groups of `ℂP²` and `S² ∨ S⁴` agree in every degree `n`. -/
theorem cp2CohomologyAddEquivS2WedgeS4 (n : ℕ) :
    Nonempty (CohGroup (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ n ≃+
      CohGroup (TopCat.of S2WedgeS4) ℤ n) := by
  rcases eq_or_ne n 0 with rfl | hn0; · exact ⟨(cp2Phi0.symm.trans s2WedgeS4Phi0).toAddEquiv⟩
  rcases eq_or_ne n 2 with rfl | hn2; · exact ⟨(cp2Phi2.symm.trans s2WedgeS4Phi2).toAddEquiv⟩
  rcases eq_or_ne n 4 with rfl | hn4; · exact ⟨(cp2Phi4.symm.trans s2WedgeS4Phi4).toAddEquiv⟩
  have hs1 := ModuleCat.subsingleton_of_isZero (isZero_cp2Cohomology_of_ne hn0 hn2 hn4)
  have hs2 := s2WedgeS4_subsingleton_of_ne hn0 hn2 hn4
  exact ⟨AddEquiv.ofBijective (0 : _ →+ _) ⟨fun _ _ _ ↦ hs1.elim _ _, fun _ ↦ ⟨0, hs2.elim _ _⟩⟩⟩

/-- Predicate expressing triviality of the cup product `Hⁿ(X; ℤ) × Hᵐ(X; ℤ) → H^{n+m}(X; ℤ)`. -/
@[expose] def CupProductTrivial (n m : ℕ) (X : TopCat.{0}) : Prop :=
  ∀ (x : CohGroup X ℤ n) (y : CohGroup X ℤ m), singularCupAt X ℤ rfl x y = 0

/-- Homotopy invariance of `CupProductTrivial`. -/
theorem cupProductTrivial_iff_of_homotopyEquiv (n m : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    CupProductTrivial n m (TopCat.of X) ↔ CupProductTrivial n m (TopCat.of Y) :=
  let fwd {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      (he : ContinuousMap.HomotopyEquiv A B) (hA : CupProductTrivial n m (TopCat.of A))
      (x : CohGroup (TopCat.of B) ℤ n) (y : CohGroup (TopCat.of B) ℤ m) :
      singularCupAt (TopCat.of B) ℤ rfl x y = 0 :=
    (he.singularCohomologyLinearEquiv (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + m)).injective
      <| by
      rw [ContinuousMap.HomotopyEquiv.singularCohomologyLinearEquiv_apply, map_zero]
      exact (TopCat.singularCup_naturality (TopCat.ofHom he.toFun) ℤ
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
        n m (n + m) rfl x y).symm.trans (hA _ _)
  ⟨fwd e, fwd e.symm⟩

/-- The cup product `H²(S² ∨ S⁴; ℤ) × H²(S² ∨ S⁴; ℤ) → H⁴(S² ∨ S⁴; ℤ)` is trivial. -/
theorem cupProductTrivial_two_two_s2WedgeS4 : CupProductTrivial 2 2 (TopCat.of S2WedgeS4) := by
  intro x y; apply (s2WedgeS4SuccEquivProd 3).injective; rw [map_zero]
  refine Prod.ext ?_ ?_
  · rw [s2WedgeS4SuccEquivProd_fst, Prod.fst_zero]
    exact (ModuleCat.subsingleton_of_isZero
      (isZero_sphereCohomology_of_ne 2 ℤ (m := 4) (by omega) (by omega))).elim _ _
  · rw [s2WedgeS4SuccEquivProd_snd, Prod.snd_zero]
    have hnat := (TopCat.singularCup_naturality (TopCat.ofHom (BinaryWedge.inr
        (TopCat.sphereBasepoint.{0} 2) (TopCat.sphereBasepoint.{0} 4))) ℤ
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 2 2 4 rfl x y).symm
    have hx0 : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) (TopCat.ofHom (BinaryWedge.inr
          (TopCat.sphereBasepoint.{0} 2) (TopCat.sphereBasepoint.{0} 4))) 2 x = 0 :=
      (ModuleCat.subsingleton_of_isZero
        (isZero_sphereCohomology_of_ne 4 ℤ (m := 2) (by omega) (by omega))).elim _ _
    rw [hx0, map_zero, LinearMap.zero_apply] at hnat; exact hnat

/-- The cup product `H²(ℂP²; ℤ) × H²(ℂP²; ℤ) → H⁴(ℂP²; ℤ)` is nontrivial. -/
theorem not_cupProductTrivial_two_two_cp2 :
    ¬ CupProductTrivial 2 2 (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) := fun h ↦
  cp2_beta_ne_zero (h cp2Alpha cp2Alpha)

private theorem nat_add_lt_two_cases {a b : ℕ} (h : a + b < 2) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega

private noncomputable def s2WedgeS4DegHom : ℕ → ℕ → ℤ →+ CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ
  | 0, 0 => (OplusHIT.baseAddHom 0).comp s2WedgeS4Phi0.toAddMonoidHom
  | 1, 0 => (OplusHIT.baseAddHom 2).comp s2WedgeS4Phi2.toAddMonoidHom
  | 0, 1 => (OplusHIT.baseAddHom 4).comp s2WedgeS4Phi4.toAddMonoidHom
  | _, _ => 0

private theorem s2WedgeS4DegHom_eq_zero_of_two_le {p q : ℕ} (h : 2 ≤ p + q) (a : ℤ) :
    s2WedgeS4DegHom p q a = 0 := by
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> first | omega | rfl

private theorem s2WedgeS4_mul_vanish {i j : ℕ} (hi0 : i + j ≠ 0) (hi2 : i + j ≠ 2)
    (hi4 : i + j ≠ 4) (a : CohGroup (TopCat.of S2WedgeS4) ℤ i) (b : CohGroup _ ℤ j) :
    (OplusHIT.base i a : CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ) * OplusHIT.base j b = 0 := by
  rw [OplusHIT.base_mul_base,
    (s2WedgeS4_subsingleton_of_ne hi0 hi2 hi4).elim (GradedMonoid.GMul.mul a b) 0,
    OplusHIT.base_zero]

private theorem s2WedgeS4DegHom_mul (p₁ q₁ p₂ q₂ : ℕ) (a b : ℤ) :
    s2WedgeS4DegHom (p₁ + p₂) (q₁ + q₂) (a * b) =
      s2WedgeS4DegHom p₁ q₁ a * s2WedgeS4DegHom p₂ q₂ b := by
  let hz := @s2WedgeS4DegHom_eq_zero_of_two_le
  by_cases h1 : 2 ≤ p₁ + q₁; · rw [hz (by omega), hz h1, zero_mul]
  · by_cases h2 : 2 ≤ p₂ + q₂; · rw [hz (by omega), hz h2, mul_zero]
    · rcases nat_add_lt_two_cases (by omega : p₁ + q₁ < 2) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases nat_add_lt_two_cases (by omega : p₂ + q₂ < 2) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((base_mul_base_coh ℤ (s2WedgeS4Phi0 a) (s2WedgeS4Phi0 b)).trans (congrArg
          (OplusHIT.base 0) (cup_pathConnectedZero_zero (TopCat.of S2WedgeS4) ℤ a b))).symm
      · exact ((base_mul_base_coh ℤ (s2WedgeS4Phi0 a) (s2WedgeS4Phi2 b)).trans (congrArg
          (OplusHIT.base 2) (cup_pathConnectedZero_left (TopCat.of S2WedgeS4) ℤ rfl a b _))).symm
      · exact ((base_mul_base_coh ℤ (s2WedgeS4Phi0 a) (s2WedgeS4Phi4 b)).trans (congrArg
          (OplusHIT.base 4) (cup_pathConnectedZero_left (TopCat.of S2WedgeS4) ℤ rfl a b _))).symm
      · exact ((base_mul_base_coh ℤ (s2WedgeS4Phi2 a) (s2WedgeS4Phi0 b)).trans (congrArg
          (OplusHIT.base 2) (cup_pathConnectedZero_right (TopCat.of S2WedgeS4) ℤ rfl a b _))).symm
      · change 0 = OplusHIT.base 2 (s2WedgeS4Phi2 a) * OplusHIT.base 2 (s2WedgeS4Phi2 b)
        rw [base_mul_base_coh, cupProductTrivial_two_two_s2WedgeS4, OplusHIT.base_zero]
      · exact (s2WedgeS4_mul_vanish (by omega) (by omega) (by omega) _ _).symm
      · exact ((base_mul_base_coh ℤ (s2WedgeS4Phi4 a) (s2WedgeS4Phi0 b)).trans (congrArg
          (OplusHIT.base 4) (cup_pathConnectedZero_right (TopCat.of S2WedgeS4) ℤ rfl a b _))).symm
      all_goals exact (s2WedgeS4_mul_vanish (by omega) (by omega) (by omega) _ _).symm

private theorem base_mem_s2WedgeS4Ideal_of_two_le {e : Fin 2 → ℕ} (he : 2 ≤ e 0 + e 1) (c : ℤ) :
    (OplusHIT.base e c : MvPolyHIT 2 ℤ) ∈
      Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
        MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2} := by
  let I : Ideal (MvPolyHIT 2 ℤ) :=
    Ideal.span {MvPolyHIT.X 0 ^ 2, MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}
  have split (d : Fin 2 → ℕ) (hd : ∀ i, d i ≤ e i)
      (hg : (OplusHIT.base d (1 : ℤ) : MvPolyHIT 2 ℤ) ∈ I) :
      (OplusHIT.base e c : MvPolyHIT 2 ℤ) ∈ I := by
    rw [show (OplusHIT.base e c : MvPolyHIT 2 ℤ) = OplusHIT.base (e - d) c * OplusHIT.base d 1 by
      rw [OplusHIT.base_mul_base, show (e - d) + d = e from funext fun i ↦ Nat.sub_add_cancel
        (hd i)]; exact congrArg (OplusHIT.base e) (mul_one c).symm]
    exact I.mul_mem_left _ hg
  rcases (by omega : 2 ≤ e 0 ∨ 2 ≤ e 1 ∨ (1 ≤ e 0 ∧ 1 ≤ e 1)) with h0 | h1 | ⟨h0, h1⟩
  · refine split (Pi.single 0 2) (fun i ↦ by fin_cases i <;> [exact h0; exact Nat.zero_le _]) ?_
    rw [← MvPolyHIT.X_pow]; exact Ideal.subset_span (by simp)
  · refine split (Pi.single 1 2) (fun i ↦ by fin_cases i <;> [exact Nat.zero_le _; exact h1]) ?_
    rw [← MvPolyHIT.X_pow]; exact Ideal.subset_span (by simp)
  · refine split (Pi.single 0 1 + Pi.single 1 1)
      (fun i ↦ by fin_cases i <;> [simpa using h0; simpa using h1]) ?_
    rw [show (OplusHIT.base (Pi.single 0 1 + Pi.single 1 1) (1 : ℤ) : MvPolyHIT 2 ℤ) =
        MvPolyHIT.X 0 * MvPolyHIT.X 1 by
      rw [← pow_one (MvPolyHIT.X 0 : MvPolyHIT 2 ℤ), ← pow_one (MvPolyHIT.X 1 : MvPolyHIT 2 ℤ),
        MvPolyHIT.X_pow, MvPolyHIT.X_pow, OplusHIT.base_mul_base]; rfl]
    exact Ideal.subset_span (by simp)

/-- Explicit forward map `MvPolyHIT 2 ℤ →+* CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ`. -/
noncomputable def s2WedgeS4PolyHITForward :
    MvPolyHIT 2 ℤ →+* CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ :=
  OplusHIT.liftRingHom (fun e : Fin 2 → ℕ ↦ s2WedgeS4DegHom (e 0) (e 1))
    (by change OplusHIT.base 0 (s2WedgeS4Phi0 1) = 1; rw [s2WedgeS4Phi0_one]; rfl)
    (fun {e₁ e₂} a b ↦ s2WedgeS4DegHom_mul (e₁ 0) (e₁ 1) (e₂ 0) (e₂ 1) a b)

private theorem s2WedgeS4PolyHITForward_base (e : Fin 2 → ℕ) (c : ℤ) :
    s2WedgeS4PolyHITForward (OplusHIT.base e c) = s2WedgeS4DegHom (e 0) (e 1) c :=
  OplusHIT.liftAddHom_base (G := fun _ : Fin 2 → ℕ ↦ ℤ)
    (fun d : Fin 2 → ℕ ↦ s2WedgeS4DegHom (d 0) (d 1)) e c

private noncomputable def s2WedgeS4BackHom (n : ℕ) :
    CohGroup (TopCat.of S2WedgeS4) ℤ n →+
      (MvPolyHIT 2 ℤ ⧸ Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
        MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}) :=
  let mk := (Ideal.Quotient.mk (Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
    MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2})).toAddMonoidHom
  match n with
  | 0 => mk.comp ((OplusHIT.baseAddHom (0 : Fin 2 → ℕ)).comp s2WedgeS4Phi0.symm.toAddMonoidHom)
  | 2 => mk.comp ((OplusHIT.baseAddHom (Pi.single 0 1)).comp s2WedgeS4Phi2.symm.toAddMonoidHom)
  | 4 => mk.comp ((OplusHIT.baseAddHom (Pi.single 1 1)).comp s2WedgeS4Phi4.symm.toAddMonoidHom)
  | _ => 0

private theorem s2WedgeS4BackHom_of_ne {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2) (hn4 : n ≠ 4) :
    s2WedgeS4BackHom n = 0 := by
  rcases n with _ | _ | _ | _ | _ | n <;>
    first | exact absurd rfl hn0 | exact absurd rfl hn2 | exact absurd rfl hn4 | rfl

private theorem s2WedgeS4_quot_mul_vanish (e₁ e₂ : Fin 2 → ℕ) (he : 2 ≤ (e₁ + e₂) 0 + (e₁ + e₂) 1)
    (c₁ c₂ : ℤ) :
    Ideal.Quotient.mk (Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
        MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}) (OplusHIT.base e₁ c₁) *
      Ideal.Quotient.mk _ (OplusHIT.base e₂ c₂) = 0 := by
  rw [← map_mul, OplusHIT.base_mul_base, Ideal.Quotient.eq_zero_iff_mem]
  exact base_mem_s2WedgeS4Ideal_of_two_le he _

/-- Explicit backward map `CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ →+*
MvPolyHIT 2 ℤ ⧸ (X₀², X₀ X₁, X₁²)`. -/
noncomputable def s2WedgeS4CohomologyBackward :
    CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ →+*
      (MvPolyHIT 2 ℤ ⧸ Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
        MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}) :=
  let I : Ideal (MvPolyHIT 2 ℤ) :=
    Ideal.span {MvPolyHIT.X 0 ^ 2, MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}
  let mk : MvPolyHIT 2 ℤ →+* MvPolyHIT 2 ℤ ⧸ I := Ideal.Quotient.mk I
  let φL {q : ℕ} (hq : 0 + q = q) (φ : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of S2WedgeS4) ℤ q) x y :=
    cup_pathConnectedZero_left (TopCat.of S2WedgeS4) ℤ hq x y φ
  let φR {p : ℕ} (hp : p + 0 = p) (φ : ℤ ≃ₗ[ℤ] CohGroup (TopCat.of S2WedgeS4) ℤ p) x y :=
    cup_pathConnectedZero_right (TopCat.of S2WedgeS4) ℤ hp x y φ
  OplusHIT.liftRingHom s2WedgeS4BackHom
    (by change mk (OplusHIT.base 0
          (s2WedgeS4Phi0.symm ((TopCat.of S2WedgeS4).singularCohomologyOne ℤ))) = 1
        rw [← s2WedgeS4Phi0_one, s2WedgeS4Phi0.symm_apply_apply]; exact map_one mk)
    (fun {i j} a b ↦ by
      by_cases hi : i = 0 ∨ i = 2 ∨ i = 4
      · by_cases hj : j = 0 ∨ j = 2 ∨ j = 4
        · rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
          · exact quot_symm_cup I (ep := 0) (eq := 0) rfl s2WedgeS4Phi0 s2WedgeS4Phi0
              s2WedgeS4Phi0 (cup_pathConnectedZero_zero (TopCat.of S2WedgeS4) ℤ) a b
          · exact quot_symm_cup I (ep := 0) (eq := Pi.single 0 1) (zero_add _)
              s2WedgeS4Phi0 s2WedgeS4Phi2 s2WedgeS4Phi2 (φL rfl s2WedgeS4Phi2) a b
          · exact quot_symm_cup I (ep := 0) (eq := Pi.single 1 1) (zero_add _)
              s2WedgeS4Phi0 s2WedgeS4Phi4 s2WedgeS4Phi4 (φL rfl s2WedgeS4Phi4) a b
          · exact quot_symm_cup I (ep := Pi.single 0 1) (eq := 0) (add_zero _)
              s2WedgeS4Phi2 s2WedgeS4Phi0 s2WedgeS4Phi2 (φR rfl s2WedgeS4Phi2) a b
          · change mk (OplusHIT.base (Pi.single 1 1) (s2WedgeS4Phi4.symm
              (singularCupAt (TopCat.of S2WedgeS4) ℤ rfl a b))) =
              mk (OplusHIT.base (Pi.single 0 1) _) * mk (OplusHIT.base (Pi.single 0 1) _)
            rw [cupProductTrivial_two_two_s2WedgeS4 a b, map_zero, OplusHIT.base_zero, map_zero]
            exact (s2WedgeS4_quot_mul_vanish (Pi.single 0 1) (Pi.single 0 1) (by simp) _ _).symm
          · exact (s2WedgeS4_quot_mul_vanish (Pi.single 0 1) (Pi.single 1 1) (by simp) _ _).symm
          · exact quot_symm_cup I (ep := Pi.single 1 1) (eq := 0) (add_zero _)
              s2WedgeS4Phi4 s2WedgeS4Phi0 s2WedgeS4Phi4 (φR rfl s2WedgeS4Phi4) a b
          all_goals exact (s2WedgeS4_quot_mul_vanish _ _ (by simp) _ _).symm
        · rw [(s2WedgeS4_subsingleton_of_ne (fun h ↦ hj (.inl h)) (fun h ↦ hj (.inr (.inl h)))
              (fun h ↦ hj (.inr (.inr h)))).elim b 0, DirectSum.GNonUnitalNonAssocSemiring.mul_zero,
            map_zero, map_zero, mul_zero]
      · rw [(s2WedgeS4_subsingleton_of_ne (fun h ↦ hi (.inl h)) (fun h ↦ hi (.inr (.inl h)))
            (fun h ↦ hi (.inr (.inr h)))).elim a 0, DirectSum.GNonUnitalNonAssocSemiring.zero_mul,
          map_zero, map_zero, zero_mul])

private theorem s2WedgeS4CohomologyBackward_base (n : ℕ) (c : CohGroup (TopCat.of S2WedgeS4) ℤ n) :
    s2WedgeS4CohomologyBackward (OplusHIT.base n c) = s2WedgeS4BackHom n c :=
  OplusHIT.liftAddHom_base (G := CohGroup (TopCat.of S2WedgeS4) ℤ) s2WedgeS4BackHom n c

/-- Integral cohomology ring of `S² ∨ S⁴` via `CohomologyRingHIT` and `MvPolyHIT`:
`CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ ≃+* MvPolyHIT 2 ℤ ⧸ (X₀², X₀ X₁, X₁²)`. -/
noncomputable def s2WedgeS4CohomologyRingHITEquiv :
    CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ ≃+*
      (MvPolyHIT 2 ℤ ⧸ Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
        MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}) :=
  let I : Ideal (MvPolyHIT 2 ℤ) :=
    Ideal.span {MvPolyHIT.X 0 ^ 2, MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}
  let ψ : MvPolyHIT 2 ℤ ⧸ I →+* CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ :=
    Ideal.Quotient.lift I s2WedgeS4PolyHITForward fun _ ha ↦ RingHom.mem_ker.1 <|
      (Ideal.span_le (I := RingHom.ker s2WedgeS4PolyHITForward)).2 (by
        rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;>
          [ rw [MvPolyHIT.X_pow, s2WedgeS4PolyHITForward_base];
            rw [← pow_one (MvPolyHIT.X 0 : MvPolyHIT 2 ℤ),
              ← pow_one (MvPolyHIT.X 1 : MvPolyHIT 2 ℤ), MvPolyHIT.X_pow, MvPolyHIT.X_pow,
              OplusHIT.base_mul_base, s2WedgeS4PolyHITForward_base];
            rw [MvPolyHIT.X_pow, s2WedgeS4PolyHITForward_base] ] <;>
          exact s2WedgeS4DegHom_eq_zero_of_two_le (by simp) _) ha
  RingEquiv.ofRingHom s2WedgeS4CohomologyBackward ψ
    (RingHom.ext fun q ↦ Quotient.inductionOn q fun p ↦ by
      change s2WedgeS4CohomologyBackward (s2WedgeS4PolyHITForward p) = Ideal.Quotient.mk I p
      induction p using OplusHIT.indProp with
      | h0 => simp only [map_zero]
      | hbase e c =>
        rw [s2WedgeS4PolyHITForward_base]
        by_cases he : e 0 + e 1 < 2
        · rcases nat_add_lt_two_cases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · obtain rfl : e = 0 := funext fun i ↦ by fin_cases i <;> assumption
            change s2WedgeS4CohomologyBackward (OplusHIT.base 0 (s2WedgeS4Phi0 c)) = _
            rw [s2WedgeS4CohomologyBackward_base]; simp [s2WedgeS4BackHom]; rfl
          · obtain rfl : e = Pi.single 0 1 := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
            change s2WedgeS4CohomologyBackward (OplusHIT.base 2 (s2WedgeS4Phi2 c)) = _
            rw [s2WedgeS4CohomologyBackward_base]; simp [s2WedgeS4BackHom]; rfl
          · obtain rfl : e = Pi.single 1 1 := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
            change s2WedgeS4CohomologyBackward (OplusHIT.base 4 (s2WedgeS4Phi4 c)) = _
            rw [s2WedgeS4CohomologyBackward_base]; simp [s2WedgeS4BackHom]; rfl
        · rw [s2WedgeS4DegHom_eq_zero_of_two_le (by omega), map_zero, eq_comm,
            Ideal.Quotient.eq_zero_iff_mem]
          exact base_mem_s2WedgeS4Ideal_of_two_le (by omega) c
      | hadd x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy])
    (OplusHIT.ringHom_ext fun n c ↦ by
      change ψ (s2WedgeS4CohomologyBackward (OplusHIT.base n c)) = OplusHIT.base n c
      rw [s2WedgeS4CohomologyBackward_base]
      rcases eq_or_ne n 0 with rfl | hn0
      · change s2WedgeS4PolyHITForward (OplusHIT.base 0 (s2WedgeS4Phi0.symm c)) = _
        rw [s2WedgeS4PolyHITForward_base]; simp [s2WedgeS4DegHom]
      · rcases eq_or_ne n 2 with rfl | hn2
        · change s2WedgeS4PolyHITForward (OplusHIT.base (Pi.single 0 1) (s2WedgeS4Phi2.symm c)) = _
          rw [s2WedgeS4PolyHITForward_base]; simp [s2WedgeS4DegHom]
        · rcases eq_or_ne n 4 with rfl | hn4
          · change s2WedgeS4PolyHITForward
              (OplusHIT.base (Pi.single 1 1) (s2WedgeS4Phi4.symm c)) = _
            rw [s2WedgeS4PolyHITForward_base]; simp [s2WedgeS4DegHom]
          · rw [s2WedgeS4BackHom_of_ne hn0 hn2 hn4, AddMonoidHom.zero_apply, map_zero,
              (s2WedgeS4_subsingleton_of_ne hn0 hn2 hn4).elim c 0, OplusHIT.base_zero])

/-- Ring isomorphism between `MvPolyHIT 2 ℤ ⧸ (X₀², X₀ X₁, X₁²)` and
`MvPolynomial (Fin 2) ℤ ⧸ (X₀², X₀ X₁, X₁²)`. -/
noncomputable def mvPolyHITRelQuotEquivMvPolynomialRelQuot :
    (MvPolyHIT 2 ℤ ⧸ Ideal.span {(MvPolyHIT.X 0 : MvPolyHIT 2 ℤ) ^ 2,
      MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}) ≃+*
    (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}) :=
  let e := mvPolyHITAlgEquivMvPolynomial 2 ℤ
  quotRingEquivOfSpan e.toRingEquiv
    (by rintro _ (rfl | rfl | rfl) <;>
        [ (change e (MvPolyHIT.X 0 ^ 2) ∈ _; rw [map_pow, mvPolyHITAlgEquivMvPolynomial_X]);
          (change e (MvPolyHIT.X 0 * MvPolyHIT.X 1) ∈ _; rw [map_mul,
            mvPolyHITAlgEquivMvPolynomial_X, mvPolyHITAlgEquivMvPolynomial_X]);
          (change e (MvPolyHIT.X 1 ^ 2) ∈ _; rw [map_pow, mvPolyHITAlgEquivMvPolynomial_X]) ] <;>
        exact Ideal.subset_span (by simp))
    (by rintro _ (rfl | rfl | rfl) <;>
        [ (change e.symm (MvPolynomial.X 0 ^ 2) ∈ _; rw [map_pow,
            mvPolyHITAlgEquivMvPolynomial_symm_X]);
          (change e.symm (MvPolynomial.X 0 * MvPolynomial.X 1) ∈ _; rw [map_mul,
            mvPolyHITAlgEquivMvPolynomial_symm_X, mvPolyHITAlgEquivMvPolynomial_symm_X]);
          (change e.symm (MvPolynomial.X 1 ^ 2) ∈ _; rw [map_pow,
            mvPolyHITAlgEquivMvPolynomial_symm_X]) ] <;>
        exact Ideal.subset_span (by simp))

/-- Integral singular cohomology ring of `S² ∨ S⁴`:
`H^*(S² ∨ S⁴; ℤ) ≃+* ℤ[X, Y]/(X², XY, Y²)`. -/
noncomputable def s2WedgeS4CohomologyRingEquiv :
    (TopCat.of S2WedgeS4).SingularCohomologyRing ℤ ≃+*
      (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}) :=
  (cohomologyRingHITEquivSingularCohomologyRing (TopCat.of S2WedgeS4) ℤ).symm.trans
    (s2WedgeS4CohomologyRingHITEquiv.trans mvPolyHITRelQuotEquivMvPolynomialRelQuot)

/-- The quotient rings `ℤ[X]/(X³)` and `ℤ[X, Y]/(X², XY, Y²)` are not isomorphic as rings. -/
theorem polyCubeQuot_not_ringEquiv_mvPolyRelQuot :
    IsEmpty ((Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) ≃+*
      (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2})) := by
  refine ⟨fun e ↦ ?_⟩
  let I_P : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
  let I_M : Ideal (MvPolynomial (Fin 2) ℤ) :=
    Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
  let I_aug : Ideal (MvPolynomial (Fin 2) ℤ) := Ideal.span (Set.range MvPolynomial.X)
  have hAugSq : ∀ u ∈ I_aug, u ^ 2 ∈ I_M := fun u hu ↦ by
    rw [sq]
    refine Submodule.span_induction (p := fun a _ ↦ ∀ v ∈ I_aug, a * v ∈ I_M) ?_
      (fun _ _ ↦ by rw [zero_mul]; exact I_M.zero_mem)
      (fun _ _ _ _ hx hy v hv ↦ by rw [add_mul]; exact I_M.add_mem (hx v hv) (hy v hv))
      (fun c _ _ hx v hv ↦ by rw [smul_eq_mul, mul_assoc]; exact I_M.mul_mem_left c (hx v hv))
      hu u hu
    rintro _ ⟨i, rfl⟩ v hv
    refine Submodule.span_induction (p := fun b _ ↦ MvPolynomial.X i * b ∈ I_M) ?_
      (by rw [mul_zero]; exact I_M.zero_mem)
      (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact I_M.add_mem hx hy)
      (fun c _ _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact I_M.mul_mem_left c hx) hv
    rintro _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · change MvPolynomial.X 0 * MvPolynomial.X 0 ∈ I_M; rw [← sq]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.X 0 * MvPolynomial.X 1 ∈ I_M; exact Ideal.subset_span (by simp)
    · change MvPolynomial.X 1 * MvPolynomial.X 0 ∈ I_M
      rw [mul_comm]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.X 1 * MvPolynomial.X 1 ∈ I_M; rw [← sq]; exact Ideal.subset_span (by simp)
  have hShiftSq : ∀ q : MvPolynomial (Fin 2) ℤ ⧸ I_M,
      ∃ c : ℤ, (q - (c : MvPolynomial (Fin 2) ℤ ⧸ I_M)) ^ 2 = 0 := fun q ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let c : ℤ := mvPolynomialAugmentationQuotientRingEquiv 2 ℤ (Ideal.Quotient.mk I_aug p)
    refine ⟨c, ?_⟩
    have hcMem : p - (c : MvPolynomial (Fin 2) ℤ) ∈ I_aug := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast]
      exact (mvPolynomialAugmentationQuotientRingEquiv 2 ℤ).injective
        (by rw [map_sub, map_intCast, map_zero, Int.cast_id]; exact sub_self _)
    simpa [map_sub, map_pow, map_intCast] using Ideal.Quotient.eq_zero_iff_mem.2 (hAugSq _ hcMem)
  obtain ⟨c, hc⟩ := hShiftSq (e (Ideal.Quotient.mk I_P Polynomial.X))
  have hXP : (Ideal.Quotient.mk I_P Polynomial.X - (c : Polynomial ℤ ⧸ I_P)) ^ 2 = 0 :=
    e.injective (by rw [map_pow, map_sub, map_intCast, map_zero]; exact hc)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (by simpa [map_sub, map_pow, map_intCast] using hXP :
      Ideal.Quotient.mk I_P ((Polynomial.X - (c : Polynomial ℤ)) ^ 2) = 0))
  have hexp : (Polynomial.X - (c : Polynomial ℤ)) ^ 2 =
      Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C (c ^ 2) := by
    rw [← Polynomial.C_eq_intCast, Int.cast_id, map_mul, map_ofNat, map_pow]; ring
  have hL : ((Polynomial.X - (c : Polynomial ℤ)) ^ 2).coeff 2 = 1 := by
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  exact one_ne_zero (hL.symm.trans ((congrArg (fun f : Polynomial ℤ ↦ f.coeff 2) hr).trans
    (by rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp)))

/-- `H^*(ℂP²; ℤ)` and `H^*(S² ∨ S⁴; ℤ)` are not isomorphic as rings. -/
theorem cp2_cohomologyRing_not_ringEquiv_s2WedgeS4 :
    IsEmpty ((TopCat.of (TauCeti.ComplexProjectiveSpace 2)).SingularCohomologyRing ℤ ≃+*
      (TopCat.of S2WedgeS4).SingularCohomologyRing ℤ) :=
  ⟨fun e ↦ polyCubeQuot_not_ringEquiv_mvPolyRelQuot.false
    (cp2CohomologyRingEquiv.symm.trans (e.trans s2WedgeS4CohomologyRingEquiv))⟩

/-- `CohomologyRingHIT ℂP² ℤ` and `CohomologyRingHIT (S² ∨ S⁴) ℤ` are not ring-isomorphic. -/
theorem cp2_cohomologyRingHIT_not_ringEquiv_s2WedgeS4 :
    IsEmpty (CohomologyRingHIT (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) ℤ ≃+*
      CohomologyRingHIT (TopCat.of S2WedgeS4) ℤ) :=
  ⟨fun e ↦ cp2_cohomologyRing_not_ringEquiv_s2WedgeS4.false
    ((cohomologyRingHITEquivSingularCohomologyRing _ ℤ).symm.trans
      (e.trans (cohomologyRingHITEquivSingularCohomologyRing (TopCat.of S2WedgeS4) ℤ)))⟩

/-- `ℂP²` and `S² ∨ S⁴` are not homotopy equivalent. -/
theorem cp2_not_homotopyEquiv_s2WedgeS4 :
    IsEmpty (ContinuousMap.HomotopyEquiv (TauCeti.ComplexProjectiveSpace 2) S2WedgeS4) :=
  ⟨fun e ↦ cp2_cohomologyRing_not_ringEquiv_s2WedgeS4.false
    (TopCat.singularCohomologyRingEquivOfHomotopyEquiv ℤ e).symm.toRingEquiv⟩

/-- `ℂP²` and `S² ∨ S⁴` are not homeomorphic. -/
theorem cp2_not_homeomorph_s2WedgeS4 : IsEmpty (TauCeti.ComplexProjectiveSpace 2 ≃ₜ S2WedgeS4) :=
  ⟨fun h ↦ cp2_not_homotopyEquiv_s2WedgeS4.false h.toHomotopyEquiv⟩

end WedgeSumSec

end Papers.arxiv_2212_04182
