module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.HermitianMetric

/-!
# Fermionic Fock Space, CAR Operators, and Charge Operators

Operator-algebraic and Hilbert-space foundations for interacting spin-$1/2$ electrons on discrete
site sets for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *J. Math.
Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`):

1. **General and spin-$1/2$ fermionic Fock spaces** (`FermionFock`, `SpinFermionFock`): realized
   canonically on the complex exterior algebra `⋀[ℂ] (ι → ℂ)` with creation (`fockCreate`,
   `fermionCreate`) by left exterior multiplication and annihilation (`fockAnnih`, `fermionAnnih`)
   by interior contraction, obeying the full canonical anticommutation relations.
2. **Basis-independent Hilbert space structure, occupation basis, and unitary second quantization**
   (`fockBasis`, `fockUnitaryLift`): for `[Fintype ι]`, `FermionFock ι` carries a canonical
   `InnerProductSpace ℂ` structure independent of any auxiliary ordering of modes, under which
   `fockCreate i` and `fockAnnih i` are mutually adjoint, `fockBasis ι` is orthonormal, and
   single-particle unitary equivalences lift canonically to `FermionFock ι ≃ₗᵢ[ℂ] FermionFock ι`.
3. **Number, charge, and flavor/spin hopping operators** (`fockNumber`, `flavorHopping`,
   `spinHopping`, `siteElectronNumber`, `siteChargeDensity`, `totalCharge`): idempotence,
   self-adjointness, the exact $\mathfrak{gl}(X)$ commutator of hoppings, and $\mathrm{U}(1)$
   charge conservation.

## Main declarations

* `FermionFock`, `SpinFermionFock`: general and spin-$1/2$ fermionic Fock spaces.
* `fockVacuum`, `fermionVacuum`: vacuum states.
* `fockCreate`, `fockAnnih`, `fermionCreate`, `fermionAnnih`: mode and spin-$1/2$ site creation
  and annihilation operators.
* `fockBasis`: orthonormal occupation-number basis of `FermionFock ι`.
* `fockUnitaryLift`: unitary second quantization of single-particle equivalences.
* `fockNumber`, `fermionNumber`: occupation number operators.
* `flavorHopping`, `spinHopping`: flavor-summed and spin-summed hopping operators.
* `siteElectronNumber`, `siteChargeDensity`, `totalCharge`: site particle number, shifted charge
  density $\rho(X)$, and total charge $Q$.

## Source correspondence

*  (line 86): `siteChargeDensity`.
*  (lines 150–152): `fockAnnih_fockCreate_add`, `fockCreate_fockCreate_add`,
  `fockAnnih_fockAnnih_add`, `fermionAnnih_fermionCreate_add`, `fermionCreate_fermionCreate_add`,
  `fermionAnnih_fermionAnnih_add`.
* $\mathrm{U}(1)$ charge $Q$ (lines 173–175): `totalCharge`, `lie_totalCharge_spinHopping`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix


section FockAlgebra

/-- The fermionic Fock space on a mode index type `ι`, realized as the complex exterior algebra
`_root_.ExteriorAlgebra ℂ (ι → ℂ)` of the single-particle coordinate space `ι → ℂ`. -/
@[expose] def FermionFock (ι : Type*) : Type _ := _root_.ExteriorAlgebra ℂ (ι → ℂ)

/-- Additive group structure on `FermionFock ι`. -/
instance instAddCommGroupFermionFock {ι : Type*} : AddCommGroup (FermionFock ι) :=
  inferInstanceAs (AddCommGroup (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- Associative ring structure on `FermionFock ι` given by the exterior wedge product. -/
instance instRingFermionFock {ι : Type*} : Ring (FermionFock ι) :=
  inferInstanceAs (Ring (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- Complex vector space structure on `FermionFock ι`. -/
instance instModuleFermionFock {ι : Type*} : Module ℂ (FermionFock ι) :=
  inferInstanceAs (Module ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- Complex algebra structure on `FermionFock ι`. -/
instance instAlgebraFermionFock {ι : Type*} : Algebra ℂ (FermionFock ι) :=
  inferInstanceAs (Algebra ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- Scalar tower compatibility for `ℂ` acting on `FermionFock ι`. -/
instance instIsScalarTowerFermionFock {ι : Type*} :
    IsScalarTower ℂ (FermionFock ι) (FermionFock ι) :=
  inferInstanceAs
    (IsScalarTower ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)) (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- Scalar multiplication commutativity for `ℂ` acting on `FermionFock ι`. -/
instance instSMulCommClassFermionFock {ι : Type*} :
    SMulCommClass ℂ (FermionFock ι) (FermionFock ι) :=
  inferInstanceAs
    (SMulCommClass ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)) (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- Every fermionic Fock space is nontrivial since the vacuum `1` is distinct from `0`. -/
instance instNontrivialFermionFock {ι : Type*} : Nontrivial (FermionFock ι) := by
  refine ⟨⟨(1 : _root_.ExteriorAlgebra ℂ (ι → ℂ)), (0 : _root_.ExteriorAlgebra ℂ (ι → ℂ)),
    fun h ↦ one_ne_zero (α := ℂ) ?_⟩⟩
  have hlift := congrArg
    (ExteriorAlgebra.lift ℂ (M := ι → ℂ) (A := ℂ) ⟨0, fun _ ↦ mul_zero 0⟩) h
  simp at hlift

/-- The spin-$1/2$ fermionic Fock space on a discrete site type `X`, with modes indexed by
spin-site pairs `Fin 2 × X`. -/
@[expose] def SpinFermionFock (X : Type*) : Type _ := FermionFock (Fin 2 × X)

/-- Additive group structure on `SpinFermionFock X`. -/
instance instAddCommGroupSpinFermionFock {X : Type*} : AddCommGroup (SpinFermionFock X) :=
  inferInstanceAs (AddCommGroup (FermionFock (Fin 2 × X)))

/-- Associative ring structure on `SpinFermionFock X`. -/
instance instRingSpinFermionFock {X : Type*} : Ring (SpinFermionFock X) :=
  inferInstanceAs (Ring (FermionFock (Fin 2 × X)))

/-- Complex vector space structure on `SpinFermionFock X`. -/
instance instModuleSpinFermionFock {X : Type*} : Module ℂ (SpinFermionFock X) :=
  inferInstanceAs (Module ℂ (FermionFock (Fin 2 × X)))

/-- Complex algebra structure on `SpinFermionFock X`. -/
instance instAlgebraSpinFermionFock {X : Type*} : Algebra ℂ (SpinFermionFock X) :=
  inferInstanceAs (Algebra ℂ (FermionFock (Fin 2 × X)))

/-- Scalar tower compatibility for `ℂ` acting on `SpinFermionFock X`. -/
instance instIsScalarTowerSpinFermionFock {X : Type*} :
    IsScalarTower ℂ (SpinFermionFock X) (SpinFermionFock X) :=
  inferInstanceAs (IsScalarTower ℂ (FermionFock (Fin 2 × X)) (FermionFock (Fin 2 × X)))

/-- Scalar multiplication commutativity for `ℂ` acting on `SpinFermionFock X`. -/
instance instSMulCommClassSpinFermionFock {X : Type*} :
    SMulCommClass ℂ (SpinFermionFock X) (SpinFermionFock X) :=
  inferInstanceAs (SMulCommClass ℂ (FermionFock (Fin 2 × X)) (FermionFock (Fin 2 × X)))

/-- Every spin-$1/2$ fermionic Fock space is nontrivial. -/
instance instNontrivialSpinFermionFock {X : Type*} : Nontrivial (SpinFermionFock X) :=
  inferInstanceAs (Nontrivial (FermionFock (Fin 2 × X)))

/-- The Fock vacuum vector `|0⟩ = 1` in `FermionFock ι`. -/
def fockVacuum {ι : Type*} : FermionFock ι := 1

theorem fockVacuum_def {ι : Type*} : (fockVacuum : FermionFock ι) = 1 := (rfl)

@[simp] theorem fockVacuum_ne_zero {ι : Type*} : (fockVacuum : FermionFock ι) ≠ 0 := one_ne_zero

/-- The Fock vacuum vector `|0⟩ = 1` in `SpinFermionFock X`. -/
def fermionVacuum {X : Type*} : SpinFermionFock X := fockVacuum

theorem fermionVacuum_def {X : Type*} :
    (fermionVacuum : SpinFermionFock X) = fockVacuum := (rfl)

/-- The vacuum `fermionVacuum` coincides with the multiplicative identity `1`. -/
theorem fermionVacuum_eq_one {X : Type*} : (fermionVacuum : SpinFermionFock X) = 1 := (rfl)

@[simp]
theorem fermionVacuum_ne_zero {X : Type*} : (fermionVacuum : SpinFermionFock X) ≠ 0 :=
  fockVacuum_ne_zero

/-- Mode creation operator `cᵢ†` on `FermionFock ι`, given by left exterior multiplication by the
`i`-th standard basis vector of `ι → ℂ`. -/
noncomputable def fockCreate {ι : Type*} (i : ι) : Module.End ℂ (FermionFock ι) :=
  show Module.End ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)) from
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (by classical exact Pi.single i (1 : ℂ)))

/-- Mode annihilation operator `cᵢ` on `FermionFock ι`, given by left interior contraction against
evaluation at `i`. -/
noncomputable def fockAnnih {ι : Type*} (i : ι) : Module.End ℂ (FermionFock ι) :=
  show Module.End ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)) from
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i)

/-- Spin-$1/2$ electron creation operator `ψ_σ†(x)` on `SpinFermionFock X`. -/
noncomputable def fermionCreate {X : Type*} (σ : Fin 2) (x : X) :
    Module.End ℂ (SpinFermionFock X) := fockCreate (σ, x)

/-- Spin-$1/2$ electron annihilation operator `ψ_σ(x)` on `SpinFermionFock X`. -/
noncomputable def fermionAnnih {X : Type*} (σ : Fin 2) (x : X) :
    Module.End ℂ (SpinFermionFock X) := fockAnnih (σ, x)

theorem fermionCreate_def {X : Type*} (σ : Fin 2) (x : X) :
    fermionCreate σ x = fockCreate (σ, x) := (rfl)

theorem fermionAnnih_def {X : Type*} (σ : Fin 2) (x : X) :
    fermionAnnih σ x = fockAnnih (σ, x) := (rfl)

/-! ### Canonical Anticommutation Relations -/

/-- Applied canonical anticommutation relation `{cᵢ, cⱼ†} v = δᵢⱼ v` on `FermionFock ι`. -/
theorem fockAnnih_fockCreate_add {ι : Type*} (i j : ι) (v : FermionFock ι) :
    fockAnnih i (fockCreate j v) + fockCreate j (fockAnnih i v) =
      by classical exact if i = j then v else 0 := by
  classical
  let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
  let ej : ι → ℂ := Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ)
  have h := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
    (LinearMap.proj i) ej w
  have hsum : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
      (LinearMap.proj i) (ExteriorAlgebra.ι ℂ ej * w) +
      ExteriorAlgebra.ι ℂ ej * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
        (LinearMap.proj i) w = (ej i) • w := by
    rw [h]; simp [sub_add_cancel]
  have hlhs : fockAnnih i (fockCreate j v) + fockCreate j (fockAnnih i v) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
        (LinearMap.proj i) (ExteriorAlgebra.ι ℂ ej * w) +
      ExteriorAlgebra.ι ℂ ej * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
        (LinearMap.proj i) w := rfl
  rw [hlhs, hsum]
  dsimp only [ej]
  rw [Pi.single_apply]
  split_ifs with hij
  · exact one_smul ℂ v
  · exact zero_smul ℂ v

/-- Operator-level canonical anticommutation relation `cᵢ cⱼ† + cⱼ† cᵢ = δᵢⱼ id` on
`FermionFock ι`. -/
theorem fockAnnih_comp_fockCreate_add {ι : Type*} (i j : ι) :
    fockAnnih i ∘ₗ fockCreate j + fockCreate j ∘ₗ fockAnnih i =
      by classical exact if i = j then LinearMap.id else 0 := by
  classical
  ext v
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, fockAnnih_fockCreate_add]
  split_ifs <;> rfl

@[simp]
theorem fockAnnih_fockCreate_same {ι : Type*} (i : ι) (v : FermionFock ι) :
    fockAnnih i (fockCreate i v) = v - fockCreate i (fockAnnih i v) := by
  have h := fockAnnih_fockCreate_add i i v
  rw [ite_eq_left rfl] at h
  exact eq_sub_of_add_eq h

/-- Same-mode anticommutator `{cᵢ, cᵢ†} v = v` on `FermionFock ι`. -/
theorem fockAnnih_fockCreate_add_same {ι : Type*} (i : ι) (v : FermionFock ι) :
    fockAnnih i (fockCreate i v) + fockCreate i (fockAnnih i v) = v := by simp

/-- Operator-level same-mode anticommutator `cᵢ cᵢ† + cᵢ† cᵢ = id` on `FermionFock ι`. -/
theorem fockAnnih_comp_fockCreate_same {ι : Type*} (i : ι) :
    fockAnnih i ∘ₗ fockCreate i + fockCreate i ∘ₗ fockAnnih i = LinearMap.id := by ext v; simp

/-- Distinct annihilation and creation modes anticommute: `cᵢ (cⱼ† v) = -cⱼ† (cᵢ v)` for `i ≠ j`. -/
theorem fockAnnih_fockCreate_of_ne {ι : Type*} {i j : ι} (h : i ≠ j) (v : FermionFock ι) :
    fockAnnih i (fockCreate j v) = -fockCreate j (fockAnnih i v) := by
  have hadd := fockAnnih_fockCreate_add i j v
  rw [ite_eq_right h] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

/-- Anticommutator of distinct annihilation and creation modes vanishes for `i ≠ j`. -/
theorem fockAnnih_fockCreate_add_of_ne {ι : Type*} {i j : ι} (h : i ≠ j) (v : FermionFock ι) :
    fockAnnih i (fockCreate j v) + fockCreate j (fockAnnih i v) = 0 := by
  rw [fockAnnih_fockCreate_of_ne h, neg_add_cancel]

/-- Operator-level anticommutation `cᵢ cⱼ† = -cⱼ† cᵢ` for `i ≠ j`. -/
theorem fockAnnih_comp_fockCreate_of_ne {ι : Type*} {i j : ι} (h : i ≠ j) :
    fockAnnih i ∘ₗ fockCreate j = -(fockCreate j ∘ₗ fockAnnih i) :=
  LinearMap.ext (fockAnnih_fockCreate_of_ne h)

@[simp] theorem fockCreate_self_apply {ι : Type*} (i : ι) (v : FermionFock ι) :
    fockCreate i (fockCreate i v) = 0 := by
  classical
  let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
  let ei : ι → ℂ := Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)
  change ExteriorAlgebra.ι ℂ ei * (ExteriorAlgebra.ι ℂ ei * w) = 0
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

@[simp] theorem fockCreate_comp_self {ι : Type*} (i : ι) : fockCreate i ∘ₗ fockCreate i = 0 := by
  ext v; simp

/-- Creation operators anticommute: `cᵢ† (cⱼ† v) + cⱼ† (cᵢ† v) = 0`. -/
theorem fockCreate_fockCreate_add {ι : Type*} (i j : ι) (v : FermionFock ι) :
    fockCreate i (fockCreate j v) + fockCreate j (fockCreate i v) = 0 := by
  classical
  let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
  let ei : ι → ℂ := Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)
  let ej : ι → ℂ := Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ)
  change ExteriorAlgebra.ι ℂ ei * (ExteriorAlgebra.ι ℂ ej * w) +
    ExteriorAlgebra.ι ℂ ej * (ExteriorAlgebra.ι ℂ ei * w) = 0
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Operator-level anticommutation of creation operators: `cᵢ† cⱼ† + cⱼ† cᵢ† = 0`. -/
theorem fockCreate_comp_fockCreate_add {ι : Type*} (i j : ι) :
    fockCreate i ∘ₗ fockCreate j + fockCreate j ∘ₗ fockCreate i = 0 :=
  LinearMap.ext (fockCreate_fockCreate_add i j)

/-- Swapping two mode creation operators introduces a minus sign. -/
theorem fockCreate_swap {ι : Type*} (i j : ι) (v : FermionFock ι) :
    fockCreate i (fockCreate j v) = -fockCreate j (fockCreate i v) :=
  eq_neg_of_add_eq_zero_left (fockCreate_fockCreate_add i j v)

@[simp] theorem fockAnnih_self_apply {ι : Type*} (i : ι) (v : FermionFock ι) :
    fockAnnih i (fockAnnih i v) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
    (LinearMap.proj i) (v : _root_.ExteriorAlgebra ℂ (ι → ℂ))

@[simp] theorem fockAnnih_comp_self {ι : Type*} (i : ι) : fockAnnih i ∘ₗ fockAnnih i = 0 := by
  ext v; simp

/-- Annihilation operators anticommute: `cᵢ (cⱼ v) + cⱼ (cᵢ v) = 0`. -/
theorem fockAnnih_fockAnnih_add {ι : Type*} (i j : ι) (v : FermionFock ι) :
    fockAnnih i (fockAnnih j v) + fockAnnih j (fockAnnih i v) = 0 := by
  let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
  have hcomm := CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
    (LinearMap.proj i) (LinearMap.proj j) w
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj j) w) +
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj j)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i) w) = 0
  rw [hcomm, neg_add_cancel]

/-- Operator-level anticommutation of annihilation operators: `cᵢ cⱼ + cⱼ cᵢ = 0`. -/
theorem fockAnnih_comp_fockAnnih_add {ι : Type*} (i j : ι) :
    fockAnnih i ∘ₗ fockAnnih j + fockAnnih j ∘ₗ fockAnnih i = 0 :=
  LinearMap.ext (fockAnnih_fockAnnih_add i j)

/-- Swapping two mode annihilation operators introduces a minus sign. -/
theorem fockAnnih_swap {ι : Type*} (i j : ι) (v : FermionFock ι) :
    fockAnnih i (fockAnnih j v) = -fockAnnih j (fockAnnih i v) :=
  eq_neg_of_add_eq_zero_left (fockAnnih_fockAnnih_add i j v)

@[simp]
theorem fockAnnih_vacuum {ι : Type*} (i : ι) :
    fockAnnih i (fockVacuum : FermionFock ι) = 0 :=
  CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i)

/-- Spin-$1/2$ canonical anticommutation relation `{ψ_σ(x), ψ_τ†(y)} v = δ_{στ} δ_{xy} v`. -/
theorem fermionAnnih_fermionCreate_add {X : Type*} (σ τ : Fin 2) (x y : X)
    (v : SpinFermionFock X) :
    fermionAnnih σ x (fermionCreate τ y v) + fermionCreate τ y (fermionAnnih σ x v) =
      by classical exact if σ = τ ∧ x = y then v else 0 := by
  classical
  have h := fockAnnih_fockCreate_add (σ, x) (τ, y) v
  rw [Prod.mk.injEq] at h
  change fockAnnih (σ, x) (fockCreate (τ, y) v) + fockCreate (τ, y) (fockAnnih (σ, x) v) = _
  rw [h]
  split_ifs with hcond
  · exact ite_eq_left hcond
  · exact ite_eq_right hcond

@[simp]
theorem fermionAnnih_fermionCreate_same {X : Type*} (σ : Fin 2) (x : X)
    (v : SpinFermionFock X) :
    fermionAnnih σ x (fermionCreate σ x v) = v - fermionCreate σ x (fermionAnnih σ x v) :=
  fockAnnih_fockCreate_same (σ, x) v

/-- Distinct spin-site annihilation and creation operators anticommute. -/
theorem fermionAnnih_fermionCreate_of_ne {X : Type*} {σ τ : Fin 2} {x y : X}
    (h : (σ, x) ≠ (τ, y)) (v : SpinFermionFock X) :
    fermionAnnih σ x (fermionCreate τ y v) = -fermionCreate τ y (fermionAnnih σ x v) :=
  fockAnnih_fockCreate_of_ne h v

/-- Spin-$1/2$ creation operators anticommute: `{ψ_σ†(x), ψ_τ†(y)} = 0`. -/
theorem fermionCreate_fermionCreate_add {X : Type*} (σ τ : Fin 2) (x y : X)
    (v : SpinFermionFock X) :
    fermionCreate σ x (fermionCreate τ y v) + fermionCreate τ y (fermionCreate σ x v) = 0 :=
  fockCreate_fockCreate_add (σ, x) (τ, y) v

/-- Spin-$1/2$ annihilation operators anticommute: `{ψ_σ(x), ψ_τ(y)} = 0`. -/
theorem fermionAnnih_fermionAnnih_add {X : Type*} (σ τ : Fin 2) (x y : X)
    (v : SpinFermionFock X) :
    fermionAnnih σ x (fermionAnnih τ y v) + fermionAnnih τ y (fermionAnnih σ x v) = 0 :=
  fockAnnih_fockAnnih_add (σ, x) (τ, y) v

@[simp] theorem fermionCreate_self_apply {X : Type*} (σ : Fin 2) (x : X) (v : SpinFermionFock X) :
    fermionCreate σ x (fermionCreate σ x v) = 0 := fockCreate_self_apply (σ, x) v

@[simp] theorem fermionAnnih_self_apply {X : Type*} (σ : Fin 2) (x : X) (v : SpinFermionFock X) :
    fermionAnnih σ x (fermionAnnih σ x v) = 0 := fockAnnih_self_apply (σ, x) v

@[simp] theorem fermionAnnih_vacuum {X : Type*} (σ : Fin 2) (x : X) :
    fermionAnnih σ x (fermionVacuum : SpinFermionFock X) = 0 := fockAnnih_vacuum (σ, x)

end FockAlgebra

/-! ### Canonical Basis-Independent Hilbert Space Structure and Occupation Basis -/

section FockHilbert

@[instance_reducible]
private noncomputable def auxLinearOrder (ι : Type*) [Fintype ι] : LinearOrder ι :=
  LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective

private noncomputable def singleParticleSesqForm (ι : Type*) [Fintype ι] :
    (ι → ℂ) →ₛₗ[starRingEnd ℂ] (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y ↦ ∑ i : ι, starRingEnd ℂ (x i) * y i
      map_add' := fun y z ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by simp [mul_left_comm, Finset.mul_sum] }
  map_add' x y := by ext z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext z; simp [mul_assoc, Finset.mul_sum]

private theorem toLinearMapₛₗ₂_piBasisFun_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)
      (1 : Matrix ι ι ℂ) = singleParticleSesqForm ι := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [Matrix.toLinearMapₛₗ₂_one_apply]
  rfl

private noncomputable def fockSesqForm (ι : Type*) [Fintype ι] [LinearOrder ι] :
    _root_.ExteriorAlgebra ℂ (ι → ℂ) →ₛₗ[starRingEnd ℂ]
      _root_.ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (Pi.basisFun ℂ ι).ExteriorAlgebra
    (Pi.basisFun ℂ ι).ExteriorAlgebra (1 : Matrix (Finset ι) (Finset ι) ℂ)

private theorem fockSesqForm_eq (ι : Type*) [Fintype ι] (lo₁ lo₂ : LinearOrder ι) :
    @fockSesqForm ι _ lo₁ = @fockSesqForm ι _ lo₂ := by
  have h1 := @toLinearMapₛₗ₂_piBasisFun_eq ι _ (@LinearOrder.toDecidableEq ι lo₁)
  have h2 := @toLinearMapₛₗ₂_piBasisFun_eq ι _ (@LinearOrder.toDecidableEq ι lo₂)
  exact @ExteriorAlgebra.toLinearMapₛₗ₂_eq_of_toLinearMapₛₗ₂_eq ℂ (ι → ℂ) ι _ _ _ _ _ lo₁
    (Pi.basisFun ℂ ι) ι _ lo₂ (Pi.basisFun ℂ ι) (h1.trans h2.symm)

private theorem fockSesqForm_re_self_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : _root_.ExteriorAlgebra ℂ (ι → ℂ)) :
    0 ≤ Complex.re (fockSesqForm ι u u) := by
  let b := (Pi.basisFun ℂ ι).ExteriorAlgebra
  change 0 ≤ Complex.re (Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b b 1 u u)
  rw [Matrix.toLinearMapₛₗ₂_one_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [starRingEnd_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem fockSesqForm_self_eq_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : _root_.ExteriorAlgebra ℂ (ι → ℂ)) (hu : fockSesqForm ι u u = 0) : u = 0 := by
  let b := (Pi.basisFun ℂ ι).ExteriorAlgebra
  change Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b b 1 u u = 0 at hu
  rw [Matrix.toLinearMapₛₗ₂_one_apply] at hu
  have hre := congrArg Complex.re hu
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm : ∀ s : Finset ι, 0 ≤ Complex.re (starRingEnd ℂ (b.repr u s) * b.repr u s) :=
    fun s ↦ by
      rw [starRingEnd_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hterm s)] at hre
  refine b.ext_elem fun s ↦ ?_
  have hs := hre s (Finset.mem_univ s)
  rw [starRingEnd_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add] at hs
  rw [map_zero, Finsupp.zero_apply]
  have hre_z : (b.repr u s).re = 0 := by
    nlinarith [sq_nonneg (b.repr u s).re, sq_nonneg (b.repr u s).im]
  have him_z : (b.repr u s).im = 0 := by
    nlinarith [sq_nonneg (b.repr u s).re, sq_nonneg (b.repr u s).im]
  exact Complex.ext hre_z him_z

private theorem fockSesqForm_conj_symm {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u v : _root_.ExteriorAlgebra ℂ (ι → ℂ)) :
    starRingEnd ℂ (fockSesqForm ι v u) = fockSesqForm ι u v :=
  Matrix.star_toLinearMapₛₗ₂_one_apply (Pi.basisFun ℂ ι).ExteriorAlgebra v u

/-- Basis-independent `InnerProductSpace.Core` data on `FermionFock ι` for a finite mode set `ι`. -/
@[instance_reducible]
noncomputable def fockInnerCore (ι : Type*) [Fintype ι] :
    InnerProductSpace.Core ℂ (FermionFock ι) :=
  let _ : LinearOrder ι := auxLinearOrder ι
  { inner := fun u v ↦ fockSesqForm ι u v
    conj_inner_symm := fockSesqForm_conj_symm
    re_inner_nonneg := fockSesqForm_re_self_nonneg
    add_left := fun u v w ↦
      (fockSesqForm ι).map_add (u : _root_.ExteriorAlgebra ℂ (ι → ℂ)) v ▸ rfl
    smul_left := fun u v r ↦ by
      let u' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
      let v' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
      change fockSesqForm ι (r • u') v' = starRingEnd ℂ r * fockSesqForm ι u' v'
      rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    definite := fockSesqForm_self_eq_zero }

/-- Canonical Hilbert-space norm on `FermionFock ι` for a finite mode set `ι`, independent of any
ordering of `ι`. -/
noncomputable instance instNormedAddCommGroupFermionFock {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (FermionFock ι) := (fockInnerCore ι).toNormedAddCommGroup

/-- Canonical complex inner product structure on `FermionFock ι` for a finite mode set `ι`. -/
noncomputable instance instInnerProductSpaceFermionFock {ι : Type*} [Fintype ι] :
    InnerProductSpace ℂ (FermionFock ι) := InnerProductSpace.ofCore (fockInnerCore ι).toCore

/-- `FermionFock ι` is finite-dimensional over `ℂ` whenever `ι` is finite. -/
instance instFiniteDimensionalFermionFock {ι : Type*} [Finite ι] :
    FiniteDimensional ℂ (FermionFock ι) :=
  have := TauCeti.ExteriorAlgebra.instFinite (R := ℂ) (M := ι → ℂ)
  inferInstanceAs (FiniteDimensional ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)))

/-- `FermionFock ι` is complete as a finite-dimensional complex Hilbert space. -/
instance instCompleteSpaceFermionFock {ι : Type*} [Fintype ι] :
    CompleteSpace (FermionFock ι) := FiniteDimensional.completeSpace ℂ (FermionFock ι)

/-- Canonical Hilbert-space norm on `SpinFermionFock X` for a finite site set `X`. -/
noncomputable instance instNormedAddCommGroupSpinFermionFock {X : Type*} [Fintype X] :
    NormedAddCommGroup (SpinFermionFock X) :=
  inferInstanceAs (NormedAddCommGroup (FermionFock (Fin 2 × X)))

/-- Canonical complex inner product structure on `SpinFermionFock X` for a finite site set `X`. -/
noncomputable instance instInnerProductSpaceSpinFermionFock {X : Type*} [Fintype X] :
    InnerProductSpace ℂ (SpinFermionFock X) :=
  inferInstanceAs (InnerProductSpace ℂ (FermionFock (Fin 2 × X)))

/-- `SpinFermionFock X` is finite-dimensional over `ℂ` whenever `X` is finite. -/
instance instFiniteDimensionalSpinFermionFock {X : Type*} [Finite X] :
    FiniteDimensional ℂ (SpinFermionFock X) :=
  inferInstanceAs (FiniteDimensional ℂ (FermionFock (Fin 2 × X)))

/-- `SpinFermionFock X` is complete as a finite-dimensional complex Hilbert space. -/
instance instCompleteSpaceSpinFermionFock {X : Type*} [Fintype X] :
    CompleteSpace (SpinFermionFock X) :=
  inferInstanceAs (CompleteSpace (FermionFock (Fin 2 × X)))

private theorem inner_eq_fockSesqForm {ι : Type*} [Fintype ι] [lo : LinearOrder ι]
    (u v : FermionFock ι) : ⟪u, v⟫_ℂ = @fockSesqForm ι _ lo u v := by
  have h1 : ⟪u, v⟫_ℂ = @fockSesqForm ι _ (auxLinearOrder ι) u v := (rfl)
  rw [h1, fockSesqForm_eq ι (auxLinearOrder ι) lo]

/-- The vacuum vector in `FermionFock ι` has unit inner product with itself. -/
theorem inner_fockVacuum_self {ι : Type*} [Fintype ι] :
    ⟪(fockVacuum : FermionFock ι), fockVacuum⟫_ℂ = 1 := by
  let _ : LinearOrder ι := auxLinearOrder ι
  rw [inner_eq_fockSesqForm]
  exact ExteriorAlgebra.toLinearMapₛₗ₂_apply_one_one (Pi.basisFun ℂ ι)

@[simp]
theorem norm_fockVacuum {ι : Type*} [Fintype ι] : ‖(fockVacuum : FermionFock ι)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fockVacuum_self]; norm_num

/-- The vacuum vector in `SpinFermionFock X` has unit inner product with itself. -/
theorem inner_fermionVacuum_self {X : Type*} [Fintype X] :
    ⟪(fermionVacuum : SpinFermionFock X), fermionVacuum⟫_ℂ = 1 := inner_fockVacuum_self

@[simp]
theorem norm_fermionVacuum {X : Type*} [Fintype X] :
    ‖(fermionVacuum : SpinFermionFock X)‖ = 1 := norm_fockVacuum

private theorem fockCreate_apply_eq {ι : Type*} (i : ι) (u : FermionFock ι) :
    (fockCreate i u : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
      ExteriorAlgebra.ι ℂ (by classical exact Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)) * w := rfl

/-- Creation and annihilation at mode `i` are mutually adjoint with respect to the Fock inner
product: `⟪cᵢ† u, v⟫ = ⟪u, cᵢ v⟫`. -/
theorem inner_fockCreate_left {ι : Type*} [Fintype ι] (i : ι) (u v : FermionFock ι) :
    ⟪fockCreate i u, v⟫_ℂ = ⟪u, fockAnnih i v⟫_ℂ := by
  let _ : LinearOrder ι := auxLinearOrder ι
  rw [inner_eq_fockSesqForm, inner_eq_fockSesqForm]
  let b := (Pi.basisFun ℂ ι)
  let ei : ι → ℂ := Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)
  have hsingle : ei = b i := by ext j; simp [ei, b, Pi.single_apply]
  have hcoord : Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b b 1 (b i) = LinearMap.proj i := by
    rw [Matrix.toLinearMapₛₗ₂_one_basis_eq_coord]; ext x; simp [b]
  let u' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
  let v' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
  have hL : (fockCreate i u : _root_.ExteriorAlgebra ℂ (ι → ℂ)) = ExteriorAlgebra.ι ℂ ei * u' := by
    rw [fockCreate_apply_eq]
    refine congrArg (· * u') (congrArg (ExteriorAlgebra.ι ℂ) ?_)
    ext j; simp [ei, Pi.single_apply]
  have hR : (fockAnnih i v : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i) v' :=
    rfl
  change fockSesqForm ι (fockCreate i u) v = fockSesqForm ι u (fockAnnih i v)
  rw [hL, hR, hsingle]
  have heq := ExteriorAlgebra.toLinearMapₛₗ₂_ι_mul_left b (b i) u' v'
  rwa [hcoord] at heq

/-- Right-hand adjointness `⟪u, cᵢ† v⟫ = ⟪cᵢ u, v⟫` on `FermionFock ι`. -/
theorem inner_fockCreate_right {ι : Type*} [Fintype ι] (i : ι) (u v : FermionFock ι) :
    ⟪u, fockCreate i v⟫_ℂ = ⟪fockAnnih i u, v⟫_ℂ := by
  rw [← inner_conj_symm, inner_fockCreate_left, inner_conj_symm]

/-- Left-hand adjointness `⟪cᵢ u, v⟫ = ⟪u, cᵢ† v⟫` on `FermionFock ι`. -/
theorem inner_fockAnnih_left {ι : Type*} [Fintype ι] (i : ι) (u v : FermionFock ι) :
    ⟪fockAnnih i u, v⟫_ℂ = ⟪u, fockCreate i v⟫_ℂ := (inner_fockCreate_right i u v).symm

/-- Right-hand adjointness `⟪u, cᵢ v⟫ = ⟪cᵢ† u, v⟫` on `FermionFock ι`. -/
theorem inner_fockAnnih_right {ι : Type*} [Fintype ι] (i : ι) (u v : FermionFock ι) :
    ⟪u, fockAnnih i v⟫_ℂ = ⟪fockCreate i u, v⟫_ℂ := (inner_fockCreate_left i u v).symm

@[simp]
theorem adjoint_fockCreate {ι : Type*} [Fintype ι] (i : ι) :
    LinearMap.adjoint (fockCreate i) = fockAnnih i := by
  ext u
  exact ext_inner_right ℂ fun v ↦ by rw [LinearMap.adjoint_inner_left, inner_fockAnnih_left]

@[simp]
theorem adjoint_fockAnnih {ι : Type*} [Fintype ι] (i : ι) :
    LinearMap.adjoint (fockAnnih i) = fockCreate i := by
  ext u
  exact ext_inner_right ℂ fun v ↦ by rw [LinearMap.adjoint_inner_left, inner_fockCreate_left]

/-- Left-hand adjointness `⟪ψ_σ†(x) u, v⟫ = ⟪u, ψ_σ(x) v⟫` on `SpinFermionFock X`. -/
theorem inner_fermionCreate_left {X : Type*} [Fintype X] (σ : Fin 2) (x : X)
    (u v : SpinFermionFock X) :
    ⟪fermionCreate σ x u, v⟫_ℂ = ⟪u, fermionAnnih σ x v⟫_ℂ := inner_fockCreate_left (σ, x) u v

/-- Right-hand adjointness `⟪u, ψ_σ†(x) v⟫ = ⟪ψ_σ(x) u, v⟫` on `SpinFermionFock X`. -/
theorem inner_fermionCreate_right {X : Type*} [Fintype X] (σ : Fin 2) (x : X)
    (u v : SpinFermionFock X) :
    ⟪u, fermionCreate σ x v⟫_ℂ = ⟪fermionAnnih σ x u, v⟫_ℂ := inner_fockCreate_right (σ, x) u v

/-- Left-hand adjointness `⟪ψ_σ(x) u, v⟫ = ⟪u, ψ_σ†(x) v⟫` on `SpinFermionFock X`. -/
theorem inner_fermionAnnih_left {X : Type*} [Fintype X] (σ : Fin 2) (x : X)
    (u v : SpinFermionFock X) :
    ⟪fermionAnnih σ x u, v⟫_ℂ = ⟪u, fermionCreate σ x v⟫_ℂ := inner_fockAnnih_left (σ, x) u v

/-- Right-hand adjointness `⟪u, ψ_σ(x) v⟫ = ⟪ψ_σ†(x) u, v⟫` on `SpinFermionFock X`. -/
theorem inner_fermionAnnih_right {X : Type*} [Fintype X] (σ : Fin 2) (x : X)
    (u v : SpinFermionFock X) :
    ⟪u, fermionAnnih σ x v⟫_ℂ = ⟪fermionCreate σ x u, v⟫_ℂ := inner_fockAnnih_right (σ, x) u v

@[simp] theorem adjoint_fermionCreate {X : Type*} [Fintype X] (σ : Fin 2) (x : X) :
    LinearMap.adjoint (fermionCreate σ x) = fermionAnnih σ x := adjoint_fockCreate (σ, x)

@[simp] theorem adjoint_fermionAnnih {X : Type*} [Fintype X] (σ : Fin 2) (x : X) :
    LinearMap.adjoint (fermionAnnih σ x) = fermionCreate σ x := adjoint_fockAnnih (σ, x)

/-- The complex dimension of `FermionFock ι` is `2 ^ |ι|`. -/
@[simp] theorem finrank_fermionFock (ι : Type*) [Fintype ι] :
    Module.finrank ℂ (FermionFock ι) = 2 ^ Fintype.card ι := by
  change Module.finrank ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)) = 2 ^ Fintype.card ι
  rw [TauCeti.ExteriorAlgebra.finrank_eq_two_pow, Module.finrank_pi]

/-- The complex dimension of `SpinFermionFock X` is `2 ^ (2 * |X|)`. -/
@[simp] theorem finrank_spinFermionFock (X : Type*) [Fintype X] :
    Module.finrank ℂ (SpinFermionFock X) = 2 ^ (2 * Fintype.card X) := by
  change Module.finrank ℂ (FermionFock (Fin 2 × X)) = 2 ^ (2 * Fintype.card X)
  rw [finrank_fermionFock, Fintype.card_prod, Fintype.card_fin]

private noncomputable def fockLinearBasis (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Module.Basis (Finset ι) ℂ (FermionFock ι) := (Pi.basisFun ℂ ι).ExteriorAlgebra

private theorem orthonormal_fockLinearBasis (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Orthonormal ℂ (fockLinearBasis ι) := by
  rw [orthonormal_iff_ite]; intro s t; rw [inner_eq_fockSesqForm]
  change Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (Pi.basisFun ℂ ι).ExteriorAlgebra
    (Pi.basisFun ℂ ι).ExteriorAlgebra 1 ((Pi.basisFun ℂ ι).ExteriorAlgebra s)
    ((Pi.basisFun ℂ ι).ExteriorAlgebra t) = if s = t then 1 else 0
  rw [Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.one_apply]

/-- The orthonormal occupation-number basis of `FermionFock ι` associated to a finite linearly
ordered mode set `ι`, indexed by `s : Finset ι`. -/
noncomputable def fockBasis (ι : Type*) [Fintype ι] [LinearOrder ι] :
    OrthonormalBasis (Finset ι) ℂ (FermionFock ι) :=
  (fockLinearBasis ι).toOrthonormalBasis (orthonormal_fockLinearBasis ι)

private theorem fockBasis_eq_exteriorAlgebra {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s : Finset ι) :
    (fockBasis ι s : _root_.ExteriorAlgebra ℂ (ι → ℂ)) = (Pi.basisFun ℂ ι).ExteriorAlgebra s := by
  change (fockBasis ι s : FermionFock ι) = fockLinearBasis ι s
  rw [fockBasis, Module.Basis.coe_toOrthonormalBasis]

@[simp] theorem fockBasis_empty {ι : Type*} [Fintype ι] [LinearOrder ι] :
    fockBasis ι ∅ = fockVacuum := by
  change (fockBasis ι ∅ : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
    (1 : _root_.ExteriorAlgebra ℂ (ι → ℂ))
  rw [fockBasis_eq_exteriorAlgebra, (Pi.basisFun ℂ ι).exteriorAlgebra_eq_prod_map_sort,
    Finset.sort_empty, List.map_nil, List.map_nil, List.prod_nil]

@[simp]
theorem fockCreate_fockBasis {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) (s : Finset ι) :
    fockCreate i (fockBasis ι s) =
      if i ∈ s then 0
      else TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) • fockBasis ι (insert i s) := by
  let ei : ι → ℂ := Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)
  have hsingle : ei = Pi.basisFun ℂ ι i := by ext j; simp [ei, Pi.single_apply]
  let b : Module.Basis (Finset ι) ℂ (_root_.ExteriorAlgebra ℂ (ι → ℂ)) :=
    (Pi.basisFun ℂ ι).ExteriorAlgebra
  have hL : (fockCreate i (fockBasis ι s) : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      ExteriorAlgebra.ι ℂ ei * b s := by
    rw [fockCreate_apply_eq, fockBasis_eq_exteriorAlgebra]
    refine congrArg (· * b s) (congrArg (ExteriorAlgebra.ι ℂ) ?_)
    ext j; simp [ei, Pi.single_apply]
  have hmul : (fockCreate i (fockBasis ι s) : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      if i ∈ s then (0 : _root_.ExteriorAlgebra ℂ (ι → ℂ))
      else TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) • b (insert i s) := by
    rw [hL, hsingle, TauCeti.ExteriorAlgebra.ι_mul_basis]
  rw [hmul]
  split_ifs with hi
  · rfl
  · exact congrArg (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) • ·)
      (fockBasis_eq_exteriorAlgebra (insert i s)).symm

@[simp]
theorem fockAnnih_fockBasis {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) (s : Finset ι) :
    fockAnnih i (fockBasis ι s) =
      if i ∈ s then TauCeti.ExteriorAlgebra.basisEraseSign i s • fockBasis ι (s.erase i)
      else 0 := by
  have hcoord : LinearMap.proj i = (Pi.basisFun ℂ ι).coord i := by ext x; simp
  have hL : (fockAnnih i (fockBasis ι s) : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i)
        (fockBasis ι s : _root_.ExteriorAlgebra ℂ (ι → ℂ)) := rfl
  have hann : (fockAnnih i (fockBasis ι s) : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      if i ∈ s then TauCeti.ExteriorAlgebra.basisEraseSign i s •
        (Pi.basisFun ℂ ι).ExteriorAlgebra (s.erase i)
      else 0 := by
    rw [hL, fockBasis_eq_exteriorAlgebra, hcoord, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  rw [hann]
  split_ifs with hi
  · exact congrArg (TauCeti.ExteriorAlgebra.basisEraseSign i s • ·)
      (fockBasis_eq_exteriorAlgebra (s.erase i)).symm
  · rfl

/-- Inserting a mode strictly smaller than every occupied mode in `s` introduces no shuffle sign. -/
theorem fockCreate_fockBasis_of_forall_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    {i : ι} {s : Finset ι} (h : ∀ j ∈ s, i < j) :
    fockCreate i (fockBasis ι s) = fockBasis ι (insert i s) := by
  have hi : i ∉ s := fun his ↦ lt_irrefl i (h i his)
  rw [fockCreate_fockBasis, ite_eq_right hi,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hflt : (insert i s).filter (fun j ↦ j < i) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hjs)
    · exact lt_irrefl _
    · exact not_lt.mpr (h j hjs).le
  rw [hflt, Finset.card_empty, pow_zero, one_smul]

@[simp]
theorem fockBasis_singleton {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    fockBasis ι {i} = fockCreate i fockVacuum := by
  have h := fockCreate_fockBasis_of_forall_lt (ι := ι) (i := i) (s := ∅) (by simp)
  simpa using h.symm

private noncomputable def fockLinearEquiv {ι : Type*} (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    FermionFock ι ≃ₗ[ℂ] FermionFock ι :=
  show _root_.ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] _root_.ExteriorAlgebra ℂ (ι → ℂ) from
    LinearEquiv.ofLinearMap
      (ExteriorAlgebra.map e.toLinearMap).toLinearMap
      (ExteriorAlgebra.map e.symm.toLinearMap).toLinearMap
      (LinearMap.ext fun v ↦ by
        change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map e.symm.toLinearMap v) = v
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id,
          AlgHom.id_apply])
      (LinearMap.ext fun v ↦ by
        change ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap v) = v
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id,
          AlgHom.id_apply])

private theorem inner_fockLinearEquiv {ι : Type*} [Fintype ι] (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e x i) * e y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i)
    (u v : FermionFock ι) :
    ⟪fockLinearEquiv e u, fockLinearEquiv e v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let _ : LinearOrder ι := auxLinearOrder ι
  let b := Pi.basisFun ℂ ι
  let be := b.map e
  have hform : Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b b (1 : Matrix ι ι ℂ) =
      Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) be be (1 : Matrix ι ι ℂ) := by
    rw [toLinearMapₛₗ₂_piBasisFun_eq]
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [Matrix.toLinearMapₛₗ₂_one_apply]
    have hrepr (z : ι → ℂ) (i : ι) : be.repr z i = b.repr (e.symm z) i := by
      simp [be, Module.Basis.map_repr]
    simp only [hrepr, singleParticleSesqForm, LinearMap.coe_mk, AddHom.coe_mk]
    have hsp := he (e.symm x) (e.symm y)
    simp only [LinearEquiv.apply_symm_apply] at hsp
    rw [hsp]; simp [b]
  have hF : fockSesqForm ι =
      Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) be.ExteriorAlgebra be.ExteriorAlgebra
        (1 : Matrix (Finset ι) (Finset ι) ℂ) :=
    ExteriorAlgebra.toLinearMapₛₗ₂_eq_of_toLinearMapₛₗ₂_eq b be hform
  rw [inner_eq_fockSesqForm (u := fockLinearEquiv e u) (v := fockLinearEquiv e v), hF]
  have hmap (s : Finset ι) :
      (ExteriorAlgebra.map e.toLinearMap) (b.ExteriorAlgebra s) = be.ExteriorAlgebra s := by
    rw [b.exteriorAlgebra_eq_prod_map_sort, be.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
    simp [be, List.map_map, Function.comp_def]
  let E : _root_.ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] _root_.ExteriorAlgebra ℂ (ι → ℂ) :=
    fockLinearEquiv e
  have hlin : (Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) be.ExteriorAlgebra be.ExteriorAlgebra
        (1 : Matrix (Finset ι) (Finset ι) ℂ)).comp E.toLinearMap =
      (Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b.ExteriorAlgebra b.ExteriorAlgebra
        (1 : Matrix (Finset ι) (Finset ι) ℂ)).compl₂ E.symm.toLinearMap := by
    refine LinearMap.ext_basis b.ExteriorAlgebra be.ExteriorAlgebra fun s t ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap]
    have hs : E (b.ExteriorAlgebra s) = be.ExteriorAlgebra s := hmap s
    have ht : E.symm (be.ExteriorAlgebra t) = b.ExteriorAlgebra t := by
      rw [← hmap t]; exact E.symm_apply_apply (b.ExteriorAlgebra t)
    rw [hs, ht, Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.toLinearMapₛₗ₂_apply_basis]
  let u' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
  let v' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := v
  have h2 := LinearMap.congr_fun₂ hlin u' (E v')
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h2
  rw [inner_eq_fockSesqForm (u := u) (v := v)]
  exact h2

/-- Second-quantized unitary equivalence on `FermionFock ι` lifting a single-particle linear
equivalence `e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)` that preserves the standard complex `ℓ²` inner product. -/
noncomputable def fockUnitaryLift {ι : Type*} [Fintype ι] (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e x i) * e y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i) :
    FermionFock ι ≃ₗᵢ[ℂ] FermionFock ι :=
  (fockLinearEquiv e).isometryOfInner (inner_fockLinearEquiv e he)

@[simp]
theorem fockUnitaryLift_refl {ι : Type*} [Fintype ι]
    (he : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (LinearEquiv.refl ℂ (ι → ℂ) x i) *
      LinearEquiv.refl ℂ (ι → ℂ) y i = ∑ i : ι, starRingEnd ℂ (x i) * y i) :
    fockUnitaryLift (LinearEquiv.refl ℂ (ι → ℂ)) he =
      LinearIsometryEquiv.refl ℂ (FermionFock ι) := by
  ext u
  let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
  change ExteriorAlgebra.map (LinearEquiv.refl ℂ (ι → ℂ)).toLinearMap w = w
  rw [LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- Composition of second-quantized unitary equivalences matches composition of single-particle
equivalences. -/
theorem fockUnitaryLift_trans {ι : Type*} [Fintype ι] (e₁ e₂ : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (he₁ : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e₁ x i) * e₁ y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i)
    (he₂ : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e₂ x i) * e₂ y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i)
    (he₁₂ : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ ((e₁.trans e₂) x i) * (e₁.trans e₂) y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i) :
    fockUnitaryLift (e₁.trans e₂) he₁₂ =
      (fockUnitaryLift e₁ he₁).trans (fockUnitaryLift e₂ he₂) := by
  ext u
  let w : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
  change ExteriorAlgebra.map (e₁.trans e₂).toLinearMap w =
    ExteriorAlgebra.map e₂.toLinearMap (ExteriorAlgebra.map e₁.toLinearMap w)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl

@[simp]
theorem fockUnitaryLift_vacuum {ι : Type*} [Fintype ι] (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e x i) * e y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i) :
    fockUnitaryLift e he fockVacuum = fockVacuum :=
  map_one (ExteriorAlgebra.map e.toLinearMap)

/-- Action of a second-quantized unitary equivalence on a mode creation operator. -/
theorem fockUnitaryLift_fockCreate {ι : Type*} [Fintype ι] (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e x i) * e y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i)
    (i : ι) (u : FermionFock ι) :
    fockUnitaryLift e he (fockCreate i u) =
      ∑ j : ι, e (by classical exact Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)) j •
        fockCreate j (fockUnitaryLift e he u) := by
  let u' : _root_.ExteriorAlgebra ℂ (ι → ℂ) := u
  let ei : ι → ℂ := by classical exact Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)
  have h1 : (fockUnitaryLift e he (fockCreate i u) : _root_.ExteriorAlgebra ℂ (ι → ℂ)) =
      ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.ι ℂ ei * u') := rfl
  have hexp (w : ι → ℂ) :
      w = ∑ j : ι, w j • (by classical exact Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ)) := by
    classical ext k; simp [Finset.sum_apply, Pi.single_apply]
  change (fockUnitaryLift e he (fockCreate i u) : _root_.ExteriorAlgebra ℂ (ι → ℂ)) = _
  conv_lhs => rw [h1, map_mul, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe, hexp (e ei)]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Action of a second-quantized unitary equivalence on a mode annihilation operator. -/
theorem fockUnitaryLift_fockAnnih {ι : Type*} [Fintype ι] (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ i : ι, starRingEnd ℂ (e x i) * e y i =
      ∑ i : ι, starRingEnd ℂ (x i) * y i)
    (i : ι) (u : FermionFock ι) :
    fockUnitaryLift e he (fockAnnih i u) =
      ∑ j : ι, starRingEnd ℂ (e (by classical exact Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)) j) •
        fockAnnih j (fockUnitaryLift e he u) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [inner_sum]
  have h1 : ⟪w, fockUnitaryLift e he (fockAnnih i u)⟫_ℂ =
      ⟪(fockUnitaryLift e he).symm w, fockAnnih i u⟫_ℂ :=
    ((fockUnitaryLift e he).symm.inner_map_eq_flip w (fockAnnih i u)).symm
  rw [h1, ← inner_fockCreate_left]
  have h2 : ⟪fockCreate i ((fockUnitaryLift e he).symm w), u⟫_ℂ =
      ⟪fockUnitaryLift e he (fockCreate i ((fockUnitaryLift e he).symm w)),
        fockUnitaryLift e he u⟫_ℂ :=
    ((fockUnitaryLift e he).inner_map_map _ _).symm
  rw [h2, fockUnitaryLift_fockCreate, LinearIsometryEquiv.apply_symm_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_fockCreate_left]

end FockHilbert

/-! ### Master Bilinear Commutator, Number, Charge, and Hopping Operators -/

section BilinearAndCharge

/-- Exact commutator of arbitrary elementary fermionic bilinears `cᵢ† cⱼ` and `cₖ† cₗ`, realizing
the matrix-unit Lie bracket `[Eᵢⱼ, Eₖₗ] = δⱼₖ Eᵢₗ - δᵢₗ Eₖⱼ` on `FermionFock ι`. -/
theorem lie_fockCreate_comp_fockAnnih {ι : Type*} (i j k l : ι) :
    ⁅fockCreate i ∘ₗ fockAnnih j, fockCreate k ∘ₗ fockAnnih l⁆ =
      (by classical exact if j = k then fockCreate i ∘ₗ fockAnnih l else 0) -
      (by classical exact if i = l then fockCreate k ∘ₗ fockAnnih j else 0) := by
  classical
  ext v
  simp only [Ring.lie_def, Module.End.mul_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply]
  have h1 : fockAnnih j (fockCreate k (fockAnnih l v)) =
      (if j = k then fockAnnih l v else 0) - fockCreate k (fockAnnih j (fockAnnih l v)) :=
    eq_sub_of_add_eq (fockAnnih_fockCreate_add j k (fockAnnih l v))
  have h2 : fockAnnih l (fockCreate i (fockAnnih j v)) =
      (if l = i then fockAnnih j v else 0) - fockCreate i (fockAnnih l (fockAnnih j v)) :=
    eq_sub_of_add_eq (fockAnnih_fockCreate_add l i (fockAnnih j v))
  rw [h1, h2, map_sub, map_sub]
  have hquart : fockCreate i (fockCreate k (fockAnnih j (fockAnnih l v))) =
      fockCreate k (fockCreate i (fockAnnih l (fockAnnih j v))) := by
    rw [fockAnnih_swap j l v, map_neg, map_neg, fockCreate_swap i k, neg_neg]
  rw [hquart]
  by_cases hjk : j = k <;> by_cases hil : i = l
  · subst hjk; subst hil; simp
  · subst hjk; simp [hil, Ne.symm hil]
  · subst hil
    rw [ite_eq_right hjk, ite_eq_left rfl, map_zero, zero_sub, ite_eq_right hjk,
      ite_eq_left rfl, LinearMap.zero_apply, LinearMap.comp_apply, zero_sub]
    abel
  · simp [hjk, hil, Ne.symm hil]

/-- Exact commutator of elementary spin-$1/2$ fermionic bilinears `ψ_σ†(x) ψ_τ(y)` and
`ψ_ρ†(u) ψ_μ(v)` on `SpinFermionFock X`. -/
theorem lie_fermionCreate_comp_fermionAnnih {X : Type*} (σ τ ρ μ : Fin 2) (x y u v : X) :
    ⁅fermionCreate σ x ∘ₗ fermionAnnih τ y, fermionCreate ρ u ∘ₗ fermionAnnih μ v⁆ =
      (by classical exact if τ = ρ ∧ y = u then fermionCreate σ x ∘ₗ fermionAnnih μ v else 0) -
      (by classical exact if σ = μ ∧ x = v then fermionCreate ρ u ∘ₗ fermionAnnih τ y else 0) := by
  classical
  have h := lie_fockCreate_comp_fockAnnih (σ, x) (τ, y) (ρ, u) (μ, v)
  simp only [Prod.mk.injEq] at h
  change ⁅fockCreate (σ, x) ∘ₗ fockAnnih (τ, y), fockCreate (ρ, u) ∘ₗ fockAnnih (μ, v)⁆ = _
  exact h

/-- Occupation number operator `nᵢ = cᵢ† cᵢ` for mode `i` on `FermionFock ι`. -/
noncomputable def fockNumber {ι : Type*} (i : ι) : Module.End ℂ (FermionFock ι) :=
  fockCreate i ∘ₗ fockAnnih i

theorem fockNumber_def {ι : Type*} (i : ι) : fockNumber i = fockCreate i ∘ₗ fockAnnih i := (rfl)

@[simp]
theorem fockNumber_apply {ι : Type*} (i : ι) (v : FermionFock ι) :
    fockNumber i v = fockCreate i (fockAnnih i v) := (rfl)

/-- Every mode occupation operator annihilates the Fock vacuum. -/
theorem fockNumber_vacuum {ι : Type*} (i : ι) : fockNumber i (fockVacuum : FermionFock ι) = 0 := by
  simp

/-- Every mode occupation operator is idempotent: `nᵢ² = nᵢ`. -/
@[simp]
theorem fockNumber_comp_self {ι : Type*} (i : ι) : fockNumber i ∘ₗ fockNumber i = fockNumber i := by
  ext v; simp

@[simp]
theorem adjoint_fockNumber {ι : Type*} [Fintype ι] (i : ι) :
    LinearMap.adjoint (fockNumber i) = fockNumber i := by
  rw [fockNumber_def, LinearMap.adjoint_comp, adjoint_fockAnnih, adjoint_fockCreate]

/-- Mode occupation operators commute pairwise: `[nᵢ, nⱼ] = 0`. -/
@[simp]
theorem lie_fockNumber {ι : Type*} (i j : ι) : ⁅fockNumber i, fockNumber j⁆ = 0 := by
  classical
  rw [fockNumber_def, fockNumber_def, lie_fockCreate_comp_fockAnnih]
  by_cases hij : i = j <;> simp [hij]

/-- Occupation projection of `fockNumber i` on the orthonormal wedge basis `fockBasis ι s`. -/
theorem fockNumber_fockBasis {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) (s : Finset ι) :
    fockNumber i (fockBasis ι s) = if i ∈ s then fockBasis ι s else 0 := by
  rw [fockNumber_apply, fockAnnih_fockBasis]
  split_ifs with hi
  · rw [Units.smul_def, map_zsmul, fockCreate_fockBasis, ite_eq_right (Finset.notMem_erase i s),
      Finset.insert_erase hi, Units.smul_def, smul_smul, ← Units.val_mul,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, ← pow_add, ← two_mul,
      pow_mul]
    norm_num
  · rw [map_zero]

/-- Flavor-summed hopping operator `E_{xy} = ∑_{s : S} c_{(s,x)}† c_{(s,y)}` on
`FermionFock (S × X)`. -/
noncomputable def flavorHopping (S : Type*) [Fintype S] {X : Type*} (x y : X) :
    Module.End ℂ (FermionFock (S × X)) := ∑ s : S, fockCreate (s, x) ∘ₗ fockAnnih (s, y)

theorem flavorHopping_def (S : Type*) [Fintype S] {X : Type*} (x y : X) :
    flavorHopping S x y = ∑ s : S, fockCreate (s, x) ∘ₗ fockAnnih (s, y) := (rfl)

/-- Flavor-summed hopping operators satisfy the exact `𝔤𝔩(X)` commutation relations
`[E_{xy}, E_{uv}] = δ_{yu} E_{xv} - δ_{xv} E_{uy}`. -/
theorem lie_flavorHopping (S : Type*) [Fintype S] {X : Type*} (x y u v : X) :
    ⁅flavorHopping S x y, flavorHopping S u v⁆ =
      (by classical exact if y = u then flavorHopping S x v else 0) -
      (by classical exact if x = v then flavorHopping S u y else 0) := by
  classical
  rw [flavorHopping_def, flavorHopping_def, Ring.lie_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t s ↦ (fockCreate (t, u) ∘ₗ fockAnnih (t, v)) *
      (fockCreate (s, x) ∘ₗ fockAnnih (s, y))), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hterm (s t : S) :
      (fockCreate (s, x) ∘ₗ fockAnnih (s, y)) * (fockCreate (t, u) ∘ₗ fockAnnih (t, v)) -
        (fockCreate (t, u) ∘ₗ fockAnnih (t, v)) * (fockCreate (s, x) ∘ₗ fockAnnih (s, y)) =
      (if s = t ∧ y = u then fockCreate (s, x) ∘ₗ fockAnnih (t, v) else 0) -
      (if s = t ∧ x = v then fockCreate (t, u) ∘ₗ fockAnnih (s, y) else 0) := by
    change ⁅fockCreate (s, x) ∘ₗ fockAnnih (s, y), fockCreate (t, u) ∘ₗ fockAnnih (t, v)⁆ = _
    rw [lie_fockCreate_comp_fockAnnih]
    split_ifs with h1 h2 h3 <;> simp_all
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · by_cases hyu : y = u
    · subst hyu
      rw [ite_eq_left rfl, flavorHopping_def]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_eq_single s
        (fun t _ hts ↦ ite_eq_right (by intro ⟨h, _⟩; exact hts h.symm))
        (fun hs ↦ absurd (Finset.mem_univ s) hs) |>.trans (ite_eq_left ⟨rfl, rfl⟩)
    · rw [ite_eq_right hyu]
      exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦
        ite_eq_right (by intro ⟨_, h⟩; exact hyu h)
  · by_cases hxv : x = v
    · subst hxv
      rw [ite_eq_left rfl, Finset.sum_comm, flavorHopping_def]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_eq_single t
        (fun s _ hst ↦ ite_eq_right (by intro ⟨h, _⟩; exact hst h))
        (fun ht ↦ absurd (Finset.mem_univ t) ht) |>.trans (ite_eq_left ⟨rfl, rfl⟩)
    · rw [ite_eq_right hxv]
      exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦
        ite_eq_right (by intro ⟨_, h⟩; exact hxv h)

@[simp]
theorem adjoint_flavorHopping (S : Type*) [Fintype S] {X : Type*} [Fintype X] (x y : X) :
    LinearMap.adjoint (flavorHopping S x y) = flavorHopping S y x := by
  rw [flavorHopping_def, flavorHopping_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [LinearMap.adjoint_comp, adjoint_fockAnnih, adjoint_fockCreate]

/-- Spin-summed hopping operator `E_{xy} = ∑_{σ : Fin 2} ψ_σ†(x) ψ_σ(y)` on `SpinFermionFock X`. -/
noncomputable def spinHopping {X : Type*} (x y : X) : Module.End ℂ (SpinFermionFock X) :=
  ∑ σ : Fin 2, fermionCreate σ x ∘ₗ fermionAnnih σ y

theorem spinHopping_def {X : Type*} (x y : X) :
    spinHopping x y = ∑ σ : Fin 2, fermionCreate σ x ∘ₗ fermionAnnih σ y := (rfl)

theorem spinHopping_apply {X : Type*} (x y : X) (v : SpinFermionFock X) :
    spinHopping x y v = ∑ σ : Fin 2, fermionCreate σ x (fermionAnnih σ y v) := by
  rw [spinHopping_def, LinearMap.sum_apply]; rfl

/-- `spinHopping` is `flavorHopping (Fin 2)` viewed directly as an endomorphism of
`SpinFermionFock X`. -/
theorem spinHopping_eq_flavorHopping {X : Type*} (x y : X) :
    spinHopping x y = flavorHopping (Fin 2) x y := (rfl)

/-- Spin-summed hopping operators satisfy the exact `𝔤𝔩(X)` commutation relations
`[E_{xy}, E_{uv}] = δ_{yu} E_{xv} - δ_{xv} E_{uy}` on `SpinFermionFock X`. -/
theorem lie_spinHopping {X : Type*} (x y u v : X) :
    ⁅spinHopping x y, spinHopping u v⁆ =
      (by classical exact if y = u then spinHopping x v else 0) -
      (by classical exact if x = v then spinHopping u y else 0) :=
  lie_flavorHopping (Fin 2) x y u v

@[simp]
theorem adjoint_spinHopping {X : Type*} [Fintype X] (x y : X) :
    LinearMap.adjoint (spinHopping x y) = spinHopping y x :=
  adjoint_flavorHopping (Fin 2) x y

/-- Spin-resolved electron number operator `n_σ(x) = ψ_σ†(x) ψ_σ(x)` on `SpinFermionFock X`. -/
noncomputable def fermionNumber {X : Type*} (σ : Fin 2) (x : X) :
    Module.End ℂ (SpinFermionFock X) := fermionCreate σ x ∘ₗ fermionAnnih σ x

theorem fermionNumber_def {X : Type*} (σ : Fin 2) (x : X) :
    fermionNumber σ x = fermionCreate σ x ∘ₗ fermionAnnih σ x := (rfl)

/-- `fermionNumber σ x` agrees with `fockNumber (σ, x)`. -/
theorem fermionNumber_eq_fockNumber {X : Type*} (σ : Fin 2) (x : X) :
    fermionNumber σ x = fockNumber (σ, x) := (rfl)

@[simp]
theorem fermionNumber_comp_self {X : Type*} (σ : Fin 2) (x : X) :
    fermionNumber σ x ∘ₗ fermionNumber σ x = fermionNumber σ x := fockNumber_comp_self (σ, x)

@[simp]
theorem adjoint_fermionNumber {X : Type*} [Fintype X] (σ : Fin 2) (x : X) :
    LinearMap.adjoint (fermionNumber σ x) = fermionNumber σ x := adjoint_fockNumber (σ, x)

@[simp]
theorem lie_fermionNumber {X : Type*} (σ τ : Fin 2) (x y : X) :
    ⁅fermionNumber σ x, fermionNumber τ y⁆ = 0 := lie_fockNumber (σ, x) (τ, y)

/-- Total electron number `n(x) = ∑_{σ : Fin 2} ψ_σ†(x) ψ_σ(x)` at site `x`. -/
noncomputable def siteElectronNumber {X : Type*} (x : X) :
    Module.End ℂ (SpinFermionFock X) := ∑ σ : Fin 2, fermionNumber σ x

theorem siteElectronNumber_def {X : Type*} (x : X) :
    siteElectronNumber x = ∑ σ : Fin 2, fermionNumber σ x := (rfl)

/-- `siteElectronNumber x` equals the diagonal spin-summed hopping `spinHopping x x`. -/
theorem siteElectronNumber_eq_spinHopping {X : Type*} (x : X) :
    siteElectronNumber x = spinHopping x x := (rfl)

/-- `siteElectronNumber x` equals the diagonal flavor-summed hopping `flavorHopping (Fin 2) x x`. -/
theorem siteElectronNumber_eq_flavorHopping {X : Type*} (x : X) :
    siteElectronNumber x = flavorHopping (Fin 2) x x := (rfl)

/-- Shifted electric charge density operator `ρ(x) = ∑_{σ=1}^2 ψ_σ†(x) ψ_σ(x) - 1` at site `x`,
with `-1` accounting for the background lattice ion charge at half-filling. -/
noncomputable def siteChargeDensity {X : Type*} (x : X) :
    Module.End ℂ (SpinFermionFock X) := siteElectronNumber x - 1

theorem siteChargeDensity_def {X : Type*} (x : X) :
    siteChargeDensity x = siteElectronNumber x - 1 := (rfl)

@[simp]
theorem siteChargeDensity_apply {X : Type*} (x : X) (v : SpinFermionFock X) :
    siteChargeDensity x v = siteElectronNumber x v - v := (rfl)

/-- Total $\mathrm{U}(1)$ electron charge operator `Q = ∑_x ∑_σ ψ_σ†(x) ψ_σ(x)` on a finite site
set `X`. -/
noncomputable def totalCharge {X : Type*} [Fintype X] :
    Module.End ℂ (SpinFermionFock X) := ∑ x : X, siteElectronNumber x

theorem totalCharge_def {X : Type*} [Fintype X] :
    (totalCharge : Module.End ℂ (SpinFermionFock X)) = ∑ x : X, siteElectronNumber x := (rfl)

@[simp]
theorem adjoint_siteElectronNumber {X : Type*} [Fintype X] (x : X) :
    LinearMap.adjoint (siteElectronNumber x) = siteElectronNumber x := adjoint_spinHopping x x

@[simp]
theorem adjoint_siteChargeDensity {X : Type*} [Fintype X] (x : X) :
    LinearMap.adjoint (siteChargeDensity x) = siteChargeDensity x := by
  rw [siteChargeDensity_def, map_sub, adjoint_siteElectronNumber, Module.End.one_eq_id,
    LinearMap.adjoint_id]

@[simp]
theorem adjoint_totalCharge {X : Type*} [Fintype X] :
    LinearMap.adjoint (totalCharge : Module.End ℂ (SpinFermionFock X)) = totalCharge := by
  rw [totalCharge_def, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ adjoint_siteElectronNumber x

/-- Site electron numbers commute pairwise: `[n(x), n(y)] = 0`. -/
@[simp]
theorem lie_siteElectronNumber {X : Type*} (x y : X) :
    ⁅siteElectronNumber x, siteElectronNumber y⁆ = 0 := by
  rw [siteElectronNumber_def, siteElectronNumber_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Ring.lie_def, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
  rw [sub_eq_zero.mp (lie_fermionNumber 0 0 x y), sub_eq_zero.mp (lie_fermionNumber 0 1 x y),
    sub_eq_zero.mp (lie_fermionNumber 1 0 x y), sub_eq_zero.mp (lie_fermionNumber 1 1 x y)]
  abel

/-- Site charge density operators commute pairwise: `[ρ(x), ρ(y)] = 0`. -/
@[simp]
theorem lie_siteChargeDensity {X : Type*} (x y : X) :
    ⁅siteChargeDensity x, siteChargeDensity y⁆ = 0 := by
  rw [siteChargeDensity_def, siteChargeDensity_def, Ring.lie_def]
  simp only [sub_mul, mul_sub, one_mul, mul_one, sub_eq_zero.mp (lie_siteElectronNumber x y)]
  abel

/-- Total charge `Q` commutes with every elementary particle-conserving bilinear
`ψ_σ†(x) ψ_τ(y)`. -/
@[simp]
theorem lie_totalCharge_fermionCreate_comp_fermionAnnih {X : Type*} [Fintype X]
    (σ τ : Fin 2) (x y : X) :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock X)),
      fermionCreate σ x ∘ₗ fermionAnnih τ y⁆ = 0 := by
  classical
  rw [totalCharge_def]
  simp only [siteElectronNumber_def, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm (z : X) (ρ : Fin 2) :
      fermionNumber ρ z * (fermionCreate σ x ∘ₗ fermionAnnih τ y) -
        (fermionCreate σ x ∘ₗ fermionAnnih τ y) * fermionNumber ρ z =
      (if ρ = σ ∧ z = x then fermionCreate ρ z ∘ₗ fermionAnnih τ y else 0) -
      (if ρ = τ ∧ z = y then fermionCreate σ x ∘ₗ fermionAnnih ρ z else 0) := by
    change ⁅fermionCreate ρ z ∘ₗ fermionAnnih ρ z, fermionCreate σ x ∘ₗ fermionAnnih τ y⁆ = _
    rw [lie_fermionCreate_comp_fermionAnnih]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hL : ∑ z : X, ∑ ρ : Fin 2,
      (if ρ = σ ∧ z = x then fermionCreate ρ z ∘ₗ fermionAnnih τ y else 0) =
      fermionCreate σ x ∘ₗ fermionAnnih τ y := by
    rw [Finset.sum_eq_single x]
    · exact Finset.sum_eq_single σ
        (fun ρ _ hρ ↦ ite_eq_right (by intro ⟨h, _⟩; exact hρ h))
        (fun hσ ↦ absurd (Finset.mem_univ σ) hσ) |>.trans (ite_eq_left ⟨rfl, rfl⟩)
    · exact fun z _ hzx ↦ Finset.sum_eq_zero fun ρ _ ↦
        ite_eq_right (by intro ⟨_, h⟩; exact hzx h)
    · exact fun hx ↦ absurd (Finset.mem_univ x) hx
  have hR : ∑ z : X, ∑ ρ : Fin 2,
      (if ρ = τ ∧ z = y then fermionCreate σ x ∘ₗ fermionAnnih ρ z else 0) =
      fermionCreate σ x ∘ₗ fermionAnnih τ y := by
    rw [Finset.sum_eq_single y]
    · exact Finset.sum_eq_single τ
        (fun ρ _ hρ ↦ ite_eq_right (by intro ⟨h, _⟩; exact hρ h))
        (fun hτ ↦ absurd (Finset.mem_univ τ) hτ) |>.trans (ite_eq_left ⟨rfl, rfl⟩)
    · exact fun z _ hzy ↦ Finset.sum_eq_zero fun ρ _ ↦
        ite_eq_right (by intro ⟨_, h⟩; exact hzy h)
    · exact fun hy ↦ absurd (Finset.mem_univ y) hy
  rw [hL, hR, sub_self]

/-- Total charge `Q` commutes with every spin-summed hopping operator `spinHopping x y`. -/
@[simp]
theorem lie_totalCharge_spinHopping {X : Type*} [Fintype X] (x y : X) :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock X)), spinHopping x y⁆ = 0 := by
  rw [spinHopping_def, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  change ⁅(totalCharge : Module.End ℂ (SpinFermionFock X)),
    fermionCreate σ x ∘ₗ fermionAnnih σ y⁆ = 0
  exact lie_totalCharge_fermionCreate_comp_fermionAnnih σ σ x y

end BilinearAndCharge

end Papers.arxiv_2211_09282
