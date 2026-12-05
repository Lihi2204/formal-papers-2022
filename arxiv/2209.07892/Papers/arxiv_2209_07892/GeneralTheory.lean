module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v1, DOI:
   https://doi.org/10.1007/978-3-031-32707-0_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07892.BiderMatrixEquiv
public import PaperLib.Algebra.NonAssociative.Leibniz.Liezation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coordinate-Free Leibniz Algebra Theory and Basis-to-Table Bridges (`arXiv:2209.07892`)

This module formalizes the general coordinate-free results of Sections 1 and 2 of Manuel Mancini,
*"Biderivations of low-dimensional Leibniz algebras"* (`arXiv:2209.07892`), together with the
coordinate-free basis-to-structure-constant bridge to `TableLeibniz` and `biderMatrixSubmodule`.

## Main declarations

- `isSymmetric_iff_rightAndLeft`, `leibnizKernel_isAbelian`,
  `leibnizKernelIdeal_le_of_quotient_skew`: Section 1 symmetric Leibniz algebra and Leibniz
  kernel properties.
- `leftAnnihilator_eq_rightAnnihilator_of_lieAlgebra`, `rightAnnihilatorIdeal`,
  `leftAnnihilatorSubalgebra`, `leftAnnihilatorIdealOfIsSymmetric`: left and right centers.
- `rightLeibnizRingOfRightMulDeriv`, `derivationEquivAntiDerivation`: Section 2 right-adjoint
  characterization and Lie algebra derivation/anti-derivation equivalence.
- `structureConstants`, `isRightLeibnizTable_structureConstants`, `tableEquivOfBasis`,
  `biderEquivOfRightLeibnizEquiv`, `biderMatrixRightLeibnizEquivOfBasis`,
  `bider_finrank_eq_of_linearEquiv`: basis-to-table bridge and dimension helper.
-/

public section

namespace Papers.arxiv_2209_07892

open Finset

section Section1And2CoordinateFree

/-- Section 1 (`lines 113–118`): A right Leibniz algebra `A` is symmetric if and only if it
satisfies the left Leibniz identity `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`. -/
theorem isSymmetric_iff_rightAndLeft {R A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    RightLeibnizAlgebra.IsSymmetric R A ↔
      ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
  RightLeibnizAlgebra.isSymmetric_iff R A

/-- Section 1 (`line 120`): The Leibniz kernel `Leib(A)` is an abelian subalgebra: any two
elements `u, v ∈ Leib(A)` satisfy `⁅u, v⁆ = 0`. -/
theorem leibnizKernel_isAbelian {R A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    ∀ u v : A, u ∈ RightLeibnizAlgebra.leibnizKernel R A →
      v ∈ RightLeibnizAlgebra.leibnizKernel R A → ⁅u, v⁆ = 0 :=
  fun _ _ hu hv ↦ RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel_both hu hv

/-- Section 1 (`line 120`): `Leib(A)` is the smallest two-sided ideal of `A` whose quotient
`A ⧸ I` has skew-vanishing diagonal brackets (i.e., is a Lie algebra). -/
theorem leibnizKernelIdeal_le_of_quotient_skew {R A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (I : RightLeibnizIdeal R A)
    (hskew : ∀ x : A, ⁅I.mkQ x, I.mkQ x⁆ = 0) :
    RightLeibnizAlgebra.leibnizKernelIdeal R A ≤ I := by
  rw [← RightLeibnizIdeal.toSubmodule_le_toSubmodule,
    RightLeibnizAlgebra.leibnizKernelIdeal_toSubmodule,
    RightLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, RightLeibnizIdeal.mem_toSubmodule, ← I.mkQ_eq_zero_iff]
  simpa only [RightLeibnizIdeal.mkQ_apply, ← RightLeibnizIdeal.Quotient.mk_bracket] using hskew x

/-- Section 1 (`lines 122–125`): In any Lie algebra `L`, the left and right annihilators
coincide: `Z_l(L) = Z_r(L)`. -/
theorem leftAnnihilator_eq_rightAnnihilator_of_lieAlgebra (R L : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] :
    RightLeibnizAlgebra.leftAnnihilator R L = RightLeibnizAlgebra.rightAnnihilator R L := by
  ext z
  simp only [RightLeibnizAlgebra.mem_leftAnnihilator_iff,
    RightLeibnizAlgebra.mem_rightAnnihilator_iff]
  refine ⟨fun hz x ↦ ?_, fun hz x ↦ ?_⟩
  · rw [← lie_skew x z, hz x, neg_zero]
  · rw [← lie_skew z x, hz x, neg_zero]

/-- Section 1 (`line 126`): In any right Leibniz algebra `A`, the right annihilator `Z_r(A)` is
a two-sided ideal of `A`. -/
def rightAnnihilatorIdeal (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : RightLeibnizIdeal R A where
  toSubmodule := RightLeibnizAlgebra.rightAnnihilator R A
  lie_mem_left' {x y} hx := RightLeibnizAlgebra.lie_mem_rightAnnihilator_of_mem hx y
  lie_mem_right' {x _} hy z := by
    rw [RightLeibnizRing.lie_leibniz, hy ⁅z, x⁆, hy z, RightLeibnizRing.zero_lie, sub_zero]

@[simp] theorem mem_rightAnnihilatorIdeal_iff {R A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] {z : A} :
    z ∈ rightAnnihilatorIdeal R A ↔ ∀ x : A, ⁅x, z⁆ = 0 := Iff.rfl

/-- Section 1 (`line 126`): In any right Leibniz algebra `A`, the left annihilator `Z_l(A)` is
closed under brackets and hence forms a right Leibniz subalgebra of `A`. -/
def leftAnnihilatorSubalgebra (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : RightLeibnizSubalgebra R A where
  toSubmodule := RightLeibnizAlgebra.leftAnnihilator R A
  lie_mem' {x y} hx _ z := by
    rw [RightLeibnizRing.lie_right_leibniz, hx z, hx ⁅y, z⁆, RightLeibnizRing.zero_lie, add_zero]

@[simp] theorem mem_leftAnnihilatorSubalgebra_iff {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] {z : A} :
    z ∈ leftAnnihilatorSubalgebra R A ↔ ∀ x : A, ⁅z, x⁆ = 0 := Iff.rfl

/-- An element of `RightLeibnizAlgebra.leftAnnihilator R A` annihilates every element of `A` on
the right. -/
theorem lie_eq_zero_of_mem_leftAnnihilator {R A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] {z : A} (hz : z ∈ RightLeibnizAlgebra.leftAnnihilator R A) (x : A) :
    ⁅z, x⁆ = 0 :=
  hz x

/-- Section 1 (`line 126`): When `A` is a symmetric right Leibniz algebra, the left annihilator
`Z_l(A)` is a two-sided ideal of `A`. -/
def leftAnnihilatorIdealOfIsSymmetric (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (hsym : RightLeibnizAlgebra.IsSymmetric R A) :
    RightLeibnizIdeal R A where
  toSubmodule := RightLeibnizAlgebra.leftAnnihilator R A
  lie_mem_left' {_ y} hx :=
    RightLeibnizAlgebra.lie_mem_leftAnnihilator_right_of_isSymmetric hsym hx y
  lie_mem_right' {x _} hy :=
    RightLeibnizAlgebra.lie_mem_leftAnnihilator_left_of_isSymmetric hsym x hy

@[simp] theorem mem_leftAnnihilatorIdealOfIsSymmetric_iff {R A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] {hsym : RightLeibnizAlgebra.IsSymmetric R A}
    {z : A} :
    z ∈ leftAnnihilatorIdealOfIsSymmetric R A hsym ↔ ∀ x : A, ⁅z, x⁆ = 0 := Iff.rfl

/-- Section 2 (`lines 163–164`): A bi-additive bracket in which every right multiplication
`ad_z = [-, z]` is a derivation defines a `RightLeibnizRing`. -/
@[expose, instance_reducible]
def rightLeibnizRingOfRightMulDeriv {A : Type*} [AddCommGroup A] [Bracket A A]
    (hadd_left : ∀ x y z : A, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (hadd_right : ∀ x y z : A, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hderiv : ∀ x y z : A, ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆) :
    RightLeibnizRing A where
  add_lie := hadd_left
  lie_add := hadd_right
  lie_leibniz x y z := eq_sub_of_add_eq' (hderiv x y z).symm

/-- Section 2 (`line 178`): For any Lie algebra `L` over `R`, right Leibniz derivations and
right Leibniz anti-derivations coincide canonically via an `R`-linear equivalence. -/
def derivationEquivAntiDerivation (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    RightLeibnizDerivation R L ≃ₗ[R] RightLeibnizAntiDerivation R L where
  toFun d :=
    { toLinearMap := d.toLinearMap
      antiLeibniz' := fun a b ↦ by
        simp only [RightLeibnizDerivation.coe_toLinearMap, RightLeibnizDerivation.map_lie]
        rw [← lie_skew (d b) a, sub_neg_eq_add] }
  invFun D :=
    { toLinearMap := D.toLinearMap
      leibniz' := fun a b ↦ by
        simp only [RightLeibnizAntiDerivation.coe_toLinearMap,
          RightLeibnizAntiDerivation.map_lie]
        rw [← lie_skew (D b) a, sub_neg_eq_add] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem derivationEquivAntiDerivation_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (d : RightLeibnizDerivation R L) (x : L) :
    derivationEquivAntiDerivation R L d x = d x := by
  rfl

@[simp] theorem derivationEquivAntiDerivation_symm_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (D : RightLeibnizAntiDerivation R L) (x : L) :
    (derivationEquivAntiDerivation R L).symm D x = D x := by
  rfl

end Section1And2CoordinateFree

section BasisToTableBridge

/-- Structure constants of a bracket algebra relative to a finite basis `b : Basis (Fin n) F A`,
defined by `⁅b i, b j⁆ = ∑ l, structureConstants b i j l • b l`. -/
@[expose] noncomputable def structureConstants {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [Bracket A A] {n : ℕ} (b : Module.Basis (Fin n) F A) (i j l : Fin n) : F :=
  b.repr ⁅b i, b j⁆ l

@[simp] theorem structureConstants_apply {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [Bracket A A] {n : ℕ} (b : Module.Basis (Fin n) F A) (i j l : Fin n) :
    structureConstants b i j l = b.repr ⁅b i, b j⁆ l := rfl

private theorem repr_bracket_basis_left {F A : Type*} [Field F] [RightLeibnizRing A]
    [RightLeibnizAlgebra F A] {n : ℕ} (b : Module.Basis (Fin n) F A) (i j k l : Fin n) :
    b.repr ⁅⁅b i, b j⁆, b k⁆ l =
      ∑ m : Fin n, structureConstants b i j m * structureConstants b m k l := by
  have h : ⁅b i, b j⁆ = ∑ m : Fin n, structureConstants b i j m • b m := by
    simp [structureConstants]
  rw [h, ← RightLeibnizAlgebra.rightMul_apply (R := F) (A := A) (b k), map_sum]
  simp only [RightLeibnizAlgebra.rightMul_apply, map_sum, map_smul, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul, structureConstants_apply]

/-- The structure constants of any right Leibniz `F`-algebra `A` relative to a finite basis `b`
satisfy `IsRightLeibnizTable`. -/
theorem isRightLeibnizTable_structureConstants {F A : Type*} [Field F] [RightLeibnizRing A]
    [RightLeibnizAlgebra F A] {n : ℕ} (b : Module.Basis (Fin n) F A) :
    IsRightLeibnizTable (structureConstants b) := by
  intro i j k l
  have hjk : ⁅b j, b k⁆ = ∑ m : Fin n, structureConstants b j k m • b m := by
    simp [structureConstants]
  have h3 : b.repr ⁅b i, ⁅b j, b k⁆⁆ l =
      ∑ m : Fin n, structureConstants b j k m * structureConstants b i m l := by
    rw [hjk, ← RightLeibnizAlgebra.leftMul_apply (R := F) (A := A) (b i), map_sum]
    simp only [RightLeibnizAlgebra.leftMul_apply, map_sum, map_smul, Finset.sum_apply',
      Finsupp.smul_apply, smul_eq_mul, structureConstants_apply]
  have hcoord := congrArg (fun z : A ↦ b.repr z l)
    (RightLeibnizRing.lie_right_leibniz (b i) (b j) (b k))
  rw [map_add, Finsupp.add_apply, repr_bracket_basis_left, repr_bracket_basis_left, h3] at hcoord
  exact hcoord

/-- Canonical right Leibniz algebra isomorphism `A ≃ TableLeibniz F n (structureConstants b)`
induced by a basis `b : Basis (Fin n) F A`. -/
noncomputable def tableEquivOfBasis {F A : Type*} [Field F] [RightLeibnizRing A]
    [RightLeibnizAlgebra F A] {n : ℕ} (b : Module.Basis (Fin n) F A) :
    let : Fact (IsRightLeibnizTable (structureConstants b)) :=
      ⟨isRightLeibnizTable_structureConstants b⟩
    RightLeibnizEquiv F A (TableLeibniz F n (structureConstants b)) :=
  let : Fact (IsRightLeibnizTable (structureConstants b)) :=
    ⟨isRightLeibnizTable_structureConstants b⟩
  { toLinearEquiv := b.equivFun.trans TableLeibniz.equivFun.symm
    map_lie' := fun x y ↦ by
      ext l
      have hxy : ⁅x, y⁆ =
          ∑ i : Fin n, ∑ j : Fin n, (b.repr x i * b.repr y j) • ⁅b i, b j⁆ := by
        conv_lhs =>
          rw [← b.sum_repr x, ← b.sum_repr y,
            ← RightLeibnizAlgebra.rightMul_apply (R := F) (A := A), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RightLeibnizAlgebra.rightMul_apply,
          ← RightLeibnizAlgebra.leftMul_apply (R := F) (A := A), map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RightLeibnizAlgebra.leftMul_apply, RightLeibnizAlgebra.smul_lie,
          RightLeibnizAlgebra.lie_smul, smul_smul]
      change b.repr ⁅x, y⁆ l =
        ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * structureConstants b i j l
      rw [hxy]
      simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
        structureConstants_apply] }

@[simp] theorem tableEquivOfBasis_apply {F A : Type*} [Field F] [RightLeibnizRing A]
    [RightLeibnizAlgebra F A] {n : ℕ} (b : Module.Basis (Fin n) F A) (x : A) :
    let : Fact (IsRightLeibnizTable (structureConstants b)) :=
      ⟨isRightLeibnizTable_structureConstants b⟩
    tableEquivOfBasis b x = ⟨fun i ↦ b.repr x i⟩ := by
  rfl

private noncomputable def biderConjMap {R A₁ A₂ : Type*} [CommRing R] [RightLeibnizRing A₁]
    [RightLeibnizAlgebra R A₁] [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizBiderivation R A₁ →ₗ[R] RightLeibnizBiderivation R A₂ where
  toFun b :=
    { der :=
        { toLinearMap := (e : A₁ ≃ₗ[R] A₂).toLinearMap.comp
            (b.der.toLinearMap.comp (e.symm : A₂ ≃ₗ[R] A₁).toLinearMap)
          leibniz' := fun x y ↦ by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              RightLeibnizEquiv.coe_toLinearEquiv, RightLeibnizDerivation.coe_toLinearMap]
            simpa only [map_add, RightLeibnizEquiv.map_lie, RightLeibnizEquiv.apply_symm_apply]
              using congrArg e (b.der.map_lie (e.symm x) (e.symm y)) }
      antiDer :=
        { toLinearMap := (e : A₁ ≃ₗ[R] A₂).toLinearMap.comp
            (b.antiDer.toLinearMap.comp (e.symm : A₂ ≃ₗ[R] A₁).toLinearMap)
          antiLeibniz' := fun x y ↦ by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              RightLeibnizEquiv.coe_toLinearEquiv, RightLeibnizAntiDerivation.coe_toLinearMap]
            simpa only [map_sub, RightLeibnizEquiv.map_lie, RightLeibnizEquiv.apply_symm_apply]
              using congrArg e (b.antiDer.map_lie (e.symm x) (e.symm y)) }
      compat' := fun x y ↦ by
        simp only [RightLeibnizDerivation.mk_apply, RightLeibnizAntiDerivation.mk_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, RightLeibnizEquiv.coe_toLinearEquiv,
          RightLeibnizDerivation.coe_toLinearMap, RightLeibnizAntiDerivation.coe_toLinearMap]
        simpa only [RightLeibnizEquiv.map_lie, RightLeibnizEquiv.apply_symm_apply]
          using congrArg e (b.compat (e.symm x) (e.symm y)) }
  map_add' b₁ b₂ := by ext x <;> simp [map_add]
  map_smul' r b := by ext x <;> simp [map_smul]

/-- Transport of biderivations along a right Leibniz algebra isomorphism `e : A₁ ≃ A₂` by
conjugation `(d, D) ↦ (e ∘ d ∘ e⁻¹, e ∘ D ∘ e⁻¹)`. -/
noncomputable def biderEquivOfRightLeibnizEquiv {R A₁ A₂ : Type*} [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizEquiv R (RightLeibnizBiderivation R A₁) (RightLeibnizBiderivation R A₂) where
  toLinearMap := biderConjMap e
  invFun := biderConjMap e.symm
  left_inv b := by ext x <;> simp [biderConjMap]
  right_inv b := by ext x <;> simp [biderConjMap]
  map_lie' b₁ b₂ := by
    ext x
    · simp [biderConjMap, map_sub]
    · simp [biderConjMap, map_sub]

@[simp] theorem biderEquivOfRightLeibnizEquiv_apply_der {R A₁ A₂ : Type*} [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (e : RightLeibnizEquiv R A₁ A₂) (b : RightLeibnizBiderivation R A₁) (x : A₂) :
    (biderEquivOfRightLeibnizEquiv e b).der x = e (b.der (e.symm x)) := by
  rfl

@[simp] theorem biderEquivOfRightLeibnizEquiv_apply_antiDer {R A₁ A₂ : Type*} [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (e : RightLeibnizEquiv R A₁ A₂) (b : RightLeibnizBiderivation R A₁) (x : A₂) :
    (biderEquivOfRightLeibnizEquiv e b).antiDer x = e (b.antiDer (e.symm x)) := by
  rfl

/-- Coordinate-free right Leibniz algebra isomorphism between `RightLeibnizBiderivation F A`
and the matrix biderivation algebra `biderMatrixSubmodule (structureConstants b)` for any finite
basis `b` of `A`. -/
noncomputable def biderMatrixRightLeibnizEquivOfBasis {F A : Type*} [Field F]
    [RightLeibnizRing A] [RightLeibnizAlgebra F A] {n : ℕ} (b : Module.Basis (Fin n) F A) :
    let : Fact (IsRightLeibnizTable (structureConstants b)) :=
      ⟨isRightLeibnizTable_structureConstants b⟩
    RightLeibnizEquiv F (RightLeibnizBiderivation F A)
      (biderMatrixSubmodule (structureConstants b)) :=
  let : Fact (IsRightLeibnizTable (structureConstants b)) :=
    ⟨isRightLeibnizTable_structureConstants b⟩
  (biderEquivOfRightLeibnizEquiv (tableEquivOfBasis b)).trans
    (biderMatrixRightLeibnizEquiv (structureConstants b))

/-- Dimension formula for the biderivation algebra of `TableLeibniz F n c` from a coordinate
parametrization `(Fin k → F) ≃ₗ[F] biderMatrixSubmodule c`. -/
theorem bider_finrank_eq_of_linearEquiv {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → Fin n → Fin n → F) [Fact (IsRightLeibnizTable c)]
    (e : (Fin k → F) ≃ₗ[F] biderMatrixSubmodule c) :
    Module.Finite F (RightLeibnizBiderivation F (TableLeibniz F n c)) ∧
      Module.finrank F (RightLeibnizBiderivation F (TableLeibniz F n c)) = k := by
  let eqv : (Fin k → F) ≃ₗ[F] RightLeibnizBiderivation F (TableLeibniz F n c) :=
    e.trans (biderMatrixEquiv c).symm
  refine ⟨Module.Finite.equiv eqv, ?_⟩
  rw [← eqv.finrank_eq, Module.finrank_fin_fun]

end BasisToTableBridge

end Papers.arxiv_2209_07892
