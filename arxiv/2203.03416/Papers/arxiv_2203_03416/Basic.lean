module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Xu, "The classification of
   $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional
   annihilator", arXiv:2203.03416, https://arxiv.org/abs/2203.03416. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Tortkara
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Annihilators, Second Cohomology, and Central Extensions of Anticommutative Algebras

Foundational definitions and basic invariance properties for the Skjelbred--Sund method applied to
anticommutative algebras over a commutative ring or field, following Section 2 of Shun Xu
(`arXiv:2203.03416`):

1. **Two-sided annihilator `annihilator R A`**: the `R`-submodule of elements `x : A` satisfying
   `x * y = 0` and `y * x = 0` for all `y : A`, together with its characterization for
   anticommutative algebras and invariance under `NonUnitalAlgEquiv`.
2. **Skew-symmetric `2`-cocycles, `2`-coboundaries, and second cohomology**: `twoCocycle K A V`,
   `coboundaryMap K A V`, `twoCoboundary K A V`, `secondCohomology K A V`, and
   `secondCohomologyMk K A V`.
3. **Cocycle radical and central extensions**: `cocycleRadical K A V θ`, `centralExtMul θ`, and
   `CentralExt θ := LinearMap.BilinAlg (centralExtMul θ)`, establishing anticommutativity,
   nilpotency invariance (`IsNilpotentAlg K (CentralExt θ) ↔ IsNilpotentAlg K A`), the annihilator
   formula `Ann(A_θ) = (θ^⊥ ∩ Ann(A)) ⊕ V`, and cohomology-class invariance.

## Main declarations

- `Papers.arxiv_2203_03416.annihilator`, `Papers.arxiv_2203_03416.mem_annihilator_iff`,
  `Papers.arxiv_2203_03416.finrank_annihilator_eq_of_equiv`
- `Papers.arxiv_2203_03416.twoCocycle`, `Papers.arxiv_2203_03416.coboundaryMap`,
  `Papers.arxiv_2203_03416.twoCoboundary`, `Papers.arxiv_2203_03416.secondCohomology`,
  `Papers.arxiv_2203_03416.secondCohomologyMk`
- `Papers.arxiv_2203_03416.cocycleRadical`, `Papers.arxiv_2203_03416.centralExtMul`,
  `Papers.arxiv_2203_03416.CentralExt`,
  `Papers.arxiv_2203_03416.isAnticommutativeMul_centralExt`,
  `Papers.arxiv_2203_03416.isNilpotentAlg_centralExt`,
  `Papers.arxiv_2203_03416.finrank_annihilator_centralExt`,
  `Papers.arxiv_2203_03416.centralExtEquivOfSub`

## Source correspondence

- `document.tex` (Section 1 & Section 2, lines 47–50, 127–140):
  - Annihilator `Ann(A) = {x ∈ A : xA = 0}`: `annihilator`.
  - Spaces `Z²(A, V)`, `B²(A, V)`, `H²(A, V)`: `twoCocycle`, `twoCoboundary`,
    `secondCohomology`.
  - Central extension `A_θ = A ⊕ V`, nilpotency equivalence, radical `θ^⊥`, and
    `Ann(A_θ) = (θ^⊥ ∩ Ann(A)) ⊕ V`: `CentralExt`, `isNilpotentAlg_centralExt`,
    `cocycleRadical`, `finrank_annihilator_centralExt`.
  - Invariance of `θ^⊥ ∩ Ann(A)` and isomorphism class of `A_θ` on `[θ] = [ϑ]`:
    `cocycleRadical_inf_annihilator_eq_of_sub`, `centralExtEquivOfSub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03416

/-! ### 1. Two-Sided Annihilator of a Non-Unital Non-Associative Algebra -/

section Annihilator

variable (R : Type*) [CommSemiring R] (A : Type*) [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The two-sided annihilator `Ann(A) = {x ∈ A | ∀ y, x * y = 0 ∧ y * x = 0}` as an
`R`-submodule of `A`. -/
def annihilator : Submodule R A where
  carrier := {x : A | ∀ y : A, x * y = 0 ∧ y * x = 0}
  zero_mem' y := ⟨zero_mul y, mul_zero y⟩
  add_mem' {x₁ x₂} hx₁ hx₂ y :=
    ⟨by rw [add_mul, (hx₁ y).1, (hx₂ y).1, add_zero],
     by rw [mul_add, (hx₁ y).2, (hx₂ y).2, add_zero]⟩
  smul_mem' r {x} hx y :=
    ⟨by rw [smul_mul_assoc, (hx y).1, smul_zero],
     by rw [mul_smul_comm, (hx y).2, smul_zero]⟩

/-- Definitional unfolding of `annihilator R A`. -/
theorem annihilator_def :
    (annihilator R A : Set A) = {x : A | ∀ y : A, x * y = 0 ∧ y * x = 0} := rfl

variable {R A}

/-- Membership characterization for `annihilator R A`. -/
@[simp, grind =]
theorem mem_annihilator_iff {x : A} :
    x ∈ annihilator R A ↔ ∀ y : A, x * y = 0 ∧ y * x = 0 := Iff.rfl

/-- Left-multiplication vanishing for elements of `annihilator R A`. -/
theorem mul_eq_zero_of_mem_annihilator {x : A} (hx : x ∈ annihilator R A) (y : A) :
    x * y = 0 := ((mem_annihilator_iff.mp hx) y).1

/-- Right-multiplication vanishing for elements of `annihilator R A`. -/
theorem zero_mul_of_mem_annihilator {x : A} (hx : x ∈ annihilator R A) (y : A) :
    y * x = 0 := ((mem_annihilator_iff.mp hx) y).2

/-- The annihilator of `A` equals `⊤` if and only if all products in `A` vanish. -/
theorem annihilator_eq_top_iff :
    annihilator R A = ⊤ ↔ ∀ x y : A, x * y = 0 := by
  rw [Submodule.eq_top_iff']
  exact ⟨fun h x y ↦ (mem_annihilator_iff.mp (h x) y).1,
    fun h x ↦ mem_annihilator_iff.mpr fun y ↦ ⟨h x y, h y x⟩⟩

end Annihilator

section AnticommutativeAnnihilator

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- In an anticommutative algebra, `x ∈ annihilator R A` iff `∀ y, x * y = 0`. -/
theorem mem_annihilator_iff_of_anticommutative
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {x : A} :
    x ∈ annihilator R A ↔ ∀ y : A, x * y = 0 := by
  rw [mem_annihilator_iff]
  refine ⟨fun hx y ↦ (hx y).1, fun hx y ↦ ⟨hx y, ?_⟩⟩
  rw [hanti.mul_swap y x, hx y, neg_zero]

/-- Multiplicative `R`-linear equivalences map `annihilator R A` onto `annihilator R B`. -/
theorem annihilator_map {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) :
    (annihilator R A).map e.toLinearMap = annihilator R B := by
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_annihilator_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩ w
    obtain ⟨y, rfl⟩ := e.surjective w
    rw [← he x y, ← he y x, (hx y).1, (hx y).2, map_zero]
    exact ⟨rfl, rfl⟩
  · refine ⟨e.symm z, fun y ↦ ?_, e.apply_symm_apply z⟩
    have h1 := (hz (e y)).1
    have h2 := (hz (e y)).2
    exact ⟨e.injective (by rw [he, e.apply_symm_apply, h1, map_zero]),
      e.injective (by rw [he, e.apply_symm_apply, h2, map_zero])⟩

/-- Any `NonUnitalAlgEquiv` preserves `Module.finrank` of the annihilator. -/
theorem finrank_annihilator_eq_of_equiv {B F : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    [EquivLike F A B] [NonUnitalAlgEquivClass F R A B] (e : F) :
    Module.finrank R (annihilator R A) = Module.finrank R (annihilator R B) := by
  let elin : A ≃ₗ[R] B := NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := R) e
  have hmap := annihilator_map elin (map_mul e)
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq elin (annihilator R A)).symm

end AnticommutativeAnnihilator

/-! ### 2. Skew-Symmetric 2-Cocycles, 2-Coboundaries, and Second Cohomology -/

section Cohomology

variable (K : Type*) [Field K] (A : Type*) [NonUnitalNonAssocRing A] [Module K A]
  (V : Type*) [AddCommGroup V] [Module K V]

/-- The `K`-vector space `Z²(A, V)` of alternating (skew-symmetric) bilinear maps
`θ : A →ₗ[K] A →ₗ[K] V` satisfying `θ x x = 0` for all `x : A`. -/
def twoCocycle : Submodule K (A →ₗ[K] A →ₗ[K] V) where
  carrier := {θ | ∀ x : A, θ x x = 0}
  zero_mem' _ := rfl
  add_mem' {θ₁ θ₂} h₁ h₂ x := by
    simp only [LinearMap.add_apply, h₁ x, h₂ x, add_zero]
  smul_mem' c {θ} h x := by
    simp only [LinearMap.smul_apply, h x, smul_zero]

/-- Definitional unfolding of `twoCocycle K A V`. -/
theorem twoCocycle_def :
    (twoCocycle K A V : Set (A →ₗ[K] A →ₗ[K] V)) = {θ | ∀ x : A, θ x x = 0} := rfl

variable {K A V}

/-- Membership characterization for `twoCocycle K A V`. -/
@[simp, grind =]
theorem mem_twoCocycle_iff {θ : A →ₗ[K] A →ₗ[K] V} :
    θ ∈ twoCocycle K A V ↔ ∀ x : A, θ x x = 0 := Iff.rfl

/-- Diagonal vanishing for an element of `twoCocycle K A V`. -/
theorem twoCocycle_self (θ : twoCocycle K A V) (x : A) : (θ : A →ₗ[K] A →ₗ[K] V) x x = 0 :=
  mem_twoCocycle_iff.mp θ.2 x

/-- Skew-symmetry `θ y x = -θ x y` for any `θ : twoCocycle K A V`. -/
theorem twoCocycle_swap (θ : twoCocycle K A V) (x y : A) :
    (θ : A →ₗ[K] A →ₗ[K] V) y x = -(θ : A →ₗ[K] A →ₗ[K] V) x y := by
  have h := twoCocycle_self θ (x + y)
  simp only [map_add, LinearMap.add_apply, twoCocycle_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Over a field of characteristic `≠ 2`, `θ` lies in `twoCocycle K A V` iff
`θ x y + θ y x = 0` for all `x, y : A`. -/
theorem mem_twoCocycle_iff_skew [NeZero (2 : K)] {θ : A →ₗ[K] A →ₗ[K] V} :
    θ ∈ twoCocycle K A V ↔ ∀ x y : A, θ x y + θ y x = 0 := by
  rw [mem_twoCocycle_iff]
  refine ⟨fun h x y ↦ ?_, fun h x ↦ ?_⟩
  · have h0 := h (x + y)
    simp only [map_add, LinearMap.add_apply, h x, h y, zero_add, add_zero] at h0
    rw [add_comm]
    exact h0
  · have hxx : (2 : K) • θ x x = 0 := by
      rw [two_smul]
      exact h x x
    exact (smul_eq_zero.mp hxx).resolve_left (NeZero.ne (2 : K))

variable (K A V) [IsScalarTower K A A] [SMulCommClass K A A]

/-- The coboundary operator `δ : Hom_K(A, V) →ₗ[K] Z²(A, V)` sending `f` to `(x, y) ↦ f (x * y)`,
defined for any anticommutative algebra `A`. -/
def coboundaryMap (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    (A →ₗ[K] V) →ₗ[K] twoCocycle K A V where
  toFun f :=
    ⟨{ toFun := fun x ↦
         { toFun := fun y ↦ f (x * y)
           map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add]
           map_smul' := fun r y ↦ by
             rw [mul_smul_comm, map_smul, RingHom.id_apply] }
       map_add' := fun x₁ x₂ ↦ by
         ext y
         simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, map_add]
       map_smul' := fun r x ↦ by
         ext y
         simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc,
           map_smul, RingHom.id_apply] },
     mem_twoCocycle_iff.mpr fun x ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk, hanti x, map_zero]⟩
  map_add' f₁ f₂ := by
    ext x y
    simp only [Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' r f := by
    ext x y
    simp only [Submodule.coe_smul_of_tower, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      RingHom.id_apply]

/-- Evaluation formula for `coboundaryMap`. -/
@[simp, grind =]
theorem coboundaryMap_apply (hanti : NonAssocAlg.IsAnticommutativeMul A)
    (f : A →ₗ[K] V) (x y : A) :
    ((coboundaryMap K A V hanti f : twoCocycle K A V) : A →ₗ[K] A →ₗ[K] V) x y = f (x * y) := rfl

/-- The `K`-subspace `B²(A, V)` of `2`-coboundaries inside `Z²(A, V)`. -/
def twoCoboundary (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    Submodule K (twoCocycle K A V) :=
  LinearMap.range (coboundaryMap K A V hanti)

/-- Definitional unfolding of `twoCoboundary K A V hanti`. -/
theorem twoCoboundary_def (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    twoCoboundary K A V hanti = LinearMap.range (coboundaryMap K A V hanti) := rfl

/-- Membership characterization for `twoCoboundary`. -/
@[simp, grind =]
theorem mem_twoCoboundary_iff
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {θ : twoCocycle K A V} :
    θ ∈ twoCoboundary K A V hanti ↔ ∃ f : A →ₗ[K] V, coboundaryMap K A V hanti f = θ :=
  LinearMap.mem_range

/-- The second cohomology space `H²(A, V) = Z²(A, V) / B²(A, V)`. -/
abbrev secondCohomology (hanti : NonAssocAlg.IsAnticommutativeMul A) : Type _ :=
  twoCocycle K A V ⧸ twoCoboundary K A V hanti

/-- Canonical `K`-linear quotient projection `Z²(A, V) →ₗ[K] H²(A, V)`. -/
def secondCohomologyMk (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    twoCocycle K A V →ₗ[K] secondCohomology K A V hanti :=
  (twoCoboundary K A V hanti).mkQ

/-- Definitional unfolding of `secondCohomologyMk`. -/
theorem secondCohomologyMk_def (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    secondCohomologyMk K A V hanti = (twoCoboundary K A V hanti).mkQ := rfl

/-- Equality of cohomology classes in `H²(A, V)` iff their difference is a `2`-coboundary. -/
theorem secondCohomologyMk_eq_iff
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (θ ϑ : twoCocycle K A V) :
    secondCohomologyMk K A V hanti θ = secondCohomologyMk K A V hanti ϑ ↔
      ∃ f : A →ₗ[K] V, θ - ϑ = coboundaryMap K A V hanti f := by
  rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, mem_twoCoboundary_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩⟩

end Cohomology

/-! ### 3. Cocycle Radical and Central Extensions `A_θ = A ⊕ V` -/

section Radical

variable (K : Type*) [Field K] (A : Type*) [NonUnitalNonAssocRing A] [Module K A]
  (V : Type*) [AddCommGroup V] [Module K V]

/-- The radical `θ^⊥ = {x ∈ A | ∀ y, θ(x, y) = 0}` of a `2`-cocycle `θ : twoCocycle K A V`. -/
def cocycleRadical (θ : twoCocycle K A V) : Submodule K A where
  carrier := {x : A | ∀ y : A, (θ : A →ₗ[K] A →ₗ[K] V) x y = 0}
  zero_mem' y := by simp
  add_mem' {x₁ x₂} hx₁ hx₂ y := by simp [hx₁ y, hx₂ y]
  smul_mem' r {x} hx y := by simp [hx y]

variable {K A V}

/-- Membership characterization for `cocycleRadical K A V θ`. -/
@[simp, grind =]
theorem mem_cocycleRadical_iff {θ : twoCocycle K A V} {x : A} :
    x ∈ cocycleRadical K A V θ ↔ ∀ y : A, (θ : A →ₗ[K] A →ₗ[K] V) x y = 0 := Iff.rfl

end Radical

section CentralExtensions

variable (K : Type*) [Field K] (A : Type*) [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]
  (V : Type*) [AddCommGroup V] [Module K V]

/-- The `K`-bilinear central-extension multiplication `(x, v) * (y, w) = (x * y, θ(x, y))` on
`A × V` associated to `θ : twoCocycle K A V`. -/
def centralExtMul (θ : twoCocycle K A V) : (A × V) →ₗ[K] (A × V) →ₗ[K] (A × V) where
  toFun p :=
    { toFun := fun q ↦ (p.1 * q.1, (θ : A →ₗ[K] A →ₗ[K] V) p.1 q.1)
      map_add' := fun q₁ q₂ ↦ by
        ext <;> simp [mul_add]
      map_smul' := fun r q ↦ by
        ext <;> simp [mul_smul_comm] }
  map_add' p₁ p₂ := by
    ext q <;> simp [add_mul]
  map_smul' r p := by
    ext q <;> simp [smul_mul_assoc]

variable {K A V}

/-- The central extension algebra `A_θ = A ⊕ V` equipped with `centralExtMul K A V θ`. -/
abbrev CentralExt (θ : twoCocycle K A V) : Type _ :=
  LinearMap.BilinAlg (centralExtMul K A V θ)

@[simp, grind =]
theorem centralExtMul_apply (θ : twoCocycle K A V) (p q : A × V) :
    centralExtMul K A V θ p q = (p.1 * q.1, (θ : A →ₗ[K] A →ₗ[K] V) p.1 q.1) := rfl

/-- `CentralExt θ` is anticommutative if and only if `A` is anticommutative. -/
theorem isAnticommutativeMul_centralExt (θ : twoCocycle K A V) :
    NonAssocAlg.IsAnticommutativeMul (CentralExt θ) ↔ NonAssocAlg.IsAnticommutativeMul A := by
  refine ⟨fun h x ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h ⟨(x, 0)⟩
    exact congrArg (fun u : CentralExt θ ↦ u.val.1) hp
  · ext
    · exact h p.val.1
    · exact twoCocycle_self θ p.val.1

/-- `CentralExt θ` is nilpotent if and only if `A` is nilpotent. -/
theorem isNilpotentAlg_centralExt (θ : twoCocycle K A V) :
    NonAssocAlg.IsNilpotentAlg K (CentralExt θ) ↔ NonAssocAlg.IsNilpotentAlg K A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr ?_⟩
    let proj : CentralExt θ →ₗ[K] A :=
      (LinearMap.fst K A V).comp (LinearMap.ofBilinAlg (centralExtMul K A V θ)).toLinearMap
    have hproj : ∀ k : ℕ,
        NonAssocAlg.lowerCentralSubmodule K A k ≤
          (NonAssocAlg.lowerCentralSubmodule K (CentralExt θ) k).map proj := by
      intro k
      induction k with
      | zero =>
          intro a _
          exact ⟨⟨(a, 0)⟩, Submodule.mem_top, rfl⟩
      | succ k ih =>
          rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_succ]
          refine sup_le ?_ ?_
          · rw [NonAssocAlg.mulSubmodule_le_iff]
            intro a ha b _
            rcases ih ha with ⟨p, hp, rfl⟩
            refine ⟨p * ⟨(b, 0)⟩,
              Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hp Submodule.mem_top), rfl⟩
          · rw [NonAssocAlg.mulSubmodule_le_iff]
            intro a _ b hb
            rcases ih hb with ⟨q, hq, rfl⟩
            refine ⟨⟨(a, 0)⟩ * q,
              Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hq), rfl⟩
    rcases hproj m hx with ⟨p, hp, rfl⟩
    rw [hm] at hp
    have hp0 : p = 0 := (Submodule.mem_bot K).mp hp
    simp [proj, hp0]
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, le_bot_iff.mp fun p hp ↦ (Submodule.mem_bot K).mpr ?_⟩
    have hstep : ∀ k : ℕ, ∀ q ∈ NonAssocAlg.lowerCentralSubmodule K (CentralExt θ) k,
        q.val.1 ∈ NonAssocAlg.lowerCentralSubmodule K A k := by
      intro k
      induction k with
      | zero => intro _ _; exact Submodule.mem_top
      | succ k ih =>
          rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_succ]
          intro q hq
          rcases Submodule.mem_sup.mp hq with ⟨u, hu, w, hw, rfl⟩
          refine Submodule.add_mem _ ?_ ?_
          · refine Submodule.span_induction (p := fun z _ ↦ z.val.1 ∈ _) ?_
              (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
              (fun _ _ _ ↦ Submodule.smul_mem _ _) hu
            rintro _ ⟨a, ha, b, _, rfl⟩
            exact Submodule.mem_sup_left
              (NonAssocAlg.mul_mem_mulSubmodule (ih a ha) Submodule.mem_top)
          · refine Submodule.span_induction (p := fun z _ ↦ z.val.1 ∈ _) ?_
              (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
              (fun _ _ _ ↦ Submodule.smul_mem _ _) hw
            rintro _ ⟨a, _, b, hb, rfl⟩
            exact Submodule.mem_sup_right
              (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top (ih b hb))
    rw [NonAssocAlg.lowerCentralSubmodule_succ] at hp
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, w, hw, rfl⟩
    have hu0 : u = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hu
      rintro _ ⟨a, ha, b, _, rfl⟩
      have ha1 := hstep m a ha
      rw [hm, Submodule.mem_bot] at ha1
      ext <;> simp [ha1]
    have hw0 : w = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hw
      rintro _ ⟨a, _, b, hb, rfl⟩
      have hb1 := hstep m b hb
      rw [hm, Submodule.mem_bot] at hb1
      ext <;> simp [hb1]
    simp [hu0, hw0]

/-- Characterization of `annihilator K (CentralExt θ)`: `(x, v) ∈ Ann(A_θ)` if and only if
`x ∈ θ^⊥ ∩ Ann(A)`. -/
theorem mem_annihilator_centralExt_iff (θ : twoCocycle K A V) (p : CentralExt θ) :
    p ∈ annihilator K (CentralExt θ) ↔
      p.val.1 ∈ cocycleRadical K A V θ ⊓ annihilator K A := by
  simp only [mem_annihilator_iff, Submodule.mem_inf, mem_cocycleRadical_iff]
  refine ⟨fun hp ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨hrad, hann⟩ q ↦ ⟨?_, ?_⟩⟩
  · exact congrArg (fun u : CentralExt θ ↦ u.val.2) (hp ⟨(y, 0)⟩).1
  · exact ⟨congrArg (fun u : CentralExt θ ↦ u.val.1) (hp ⟨(y, 0)⟩).1,
      congrArg (fun u : CentralExt θ ↦ u.val.1) (hp ⟨(y, 0)⟩).2⟩
  · ext
    · exact (hann q.val.1).1
    · exact hrad q.val.1
  · ext
    · exact (hann q.val.1).2
    · simp only [LinearMap.BilinAlg.mul_val, centralExtMul_apply, LinearMap.BilinAlg.zero_val,
        Prod.snd_zero]
      rw [twoCocycle_swap, hrad, neg_zero]

/-- Dimension formula `dim Ann(A_θ) = dim (θ^⊥ ∩ Ann(A)) + dim V` in finite dimensions. -/
theorem finrank_annihilator_centralExt [Module.Finite K A] [Module.Finite K V]
    (θ : twoCocycle K A V) :
    Module.finrank K (annihilator K (CentralExt θ)) =
      Module.finrank K ↥(cocycleRadical K A V θ ⊓ annihilator K A) + Module.finrank K V := by
  let R₀ : Submodule K A := cocycleRadical K A V θ ⊓ annihilator K A
  let e : (↥R₀ × V) ≃ₗ[K] annihilator K (CentralExt θ) :=
    { toFun := fun pv ↦ ⟨⟨(pv.1.1, pv.2)⟩, (mem_annihilator_centralExt_iff θ _).mpr pv.1.2⟩
      invFun := fun p ↦ (⟨p.1.val.1, (mem_annihilator_centralExt_iff θ p.1).mp p.2⟩, p.1.val.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_prod]

/-- Cohomologous cocycles have identical `θ^⊥ ∩ Ann(A)`. -/
theorem cocycleRadical_inf_annihilator_eq_of_sub
    (hanti : NonAssocAlg.IsAnticommutativeMul A)
    {θ ϑ : twoCocycle K A V} (hsub : θ - ϑ ∈ twoCoboundary K A V hanti) :
    cocycleRadical K A V θ ⊓ annihilator K A = cocycleRadical K A V ϑ ⊓ annihilator K A := by
  rcases (mem_twoCoboundary_iff K A V hanti).mp hsub with ⟨f, hf⟩
  ext x
  simp only [Submodule.mem_inf, mem_cocycleRadical_iff, mem_annihilator_iff]
  refine ⟨fun ⟨hrad, hann⟩ ↦ ⟨fun y ↦ ?_, hann⟩, fun ⟨hrad, hann⟩ ↦ ⟨fun y ↦ ?_, hann⟩⟩
  · have hxy := congrArg (fun c : twoCocycle K A V ↦ (c : A →ₗ[K] A →ₗ[K] V) x y) hf
    simp only [Submodule.coe_sub, LinearMap.sub_apply, coboundaryMap_apply,
      (hann y).1, map_zero] at hxy
    have heq : (θ : A →ₗ[K] A →ₗ[K] V) x y = (ϑ : A →ₗ[K] A →ₗ[K] V) x y :=
      sub_eq_zero.mp hxy.symm
    rw [← heq]
    exact hrad y
  · have hxy := congrArg (fun c : twoCocycle K A V ↦ (c : A →ₗ[K] A →ₗ[K] V) x y) hf
    simp only [Submodule.coe_sub, LinearMap.sub_apply, coboundaryMap_apply,
      (hann y).1, map_zero] at hxy
    have heq : (θ : A →ₗ[K] A →ₗ[K] V) x y = (ϑ : A →ₗ[K] A →ₗ[K] V) x y :=
      sub_eq_zero.mp hxy.symm
    rw [heq]
    exact hrad y

/-- Cohomologous cocycles yield isomorphic central extensions `A_θ ≃ₙₐ[K] A_ϑ`. -/
noncomputable def centralExtEquivOfSub (hanti : NonAssocAlg.IsAnticommutativeMul A)
    {θ ϑ : twoCocycle K A V} (hsub : θ - ϑ ∈ twoCoboundary K A V hanti) :
    CentralExt θ ≃ₙₐ[K] CentralExt ϑ := by
  let f : A →ₗ[K] V := Classical.choose ((mem_twoCoboundary_iff K A V hanti).mp hsub)
  have hf : coboundaryMap K A V hanti f = θ - ϑ :=
    Classical.choose_spec ((mem_twoCoboundary_iff K A V hanti).mp hsub)
  refine
    { toFun := fun p ↦ ⟨(p.val.1, p.val.2 - f p.val.1)⟩
      invFun := fun q ↦ ⟨(q.val.1, q.val.2 + f q.val.1)⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_mul' := fun p q ↦ by
        ext
        · rfl
        · have hxy :=
            congrArg (fun c : twoCocycle K A V ↦ (c : A →ₗ[K] A →ₗ[K] V) p.val.1 q.val.1) hf
          simp only [coboundaryMap_apply, Submodule.coe_sub, LinearMap.sub_apply] at hxy
          simp only [LinearMap.BilinAlg.mul_val, centralExtMul_apply]
          rw [hxy]
          abel
      map_add' := fun p q ↦ by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun r p ↦ by ext <;> simp [smul_sub] }

end CentralExtensions

end Papers.arxiv_2203_03416
