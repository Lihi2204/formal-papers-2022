module

public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.Coding.Hull

import Mathlib.LinearAlgebra.Dimension.Constructions
import all PaperLib.InformationTheory.Coding.Hull

/-!
# Galois and Hermitian Hulls and Hermitian EAQEC Stabilizer Codes

This module establishes the foundational definitions and basic algebraic properties for
Hao Chen, "New MDS Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal
Codes" (`arXiv:2206.13995v1`):

1. **Galois and Hermitian hulls** (`galoisHull`, `galoisHullDim`, `hermitianHull`,
   `hermitianHullDim`): the intersection `C ⊓ σ.galoisDual C` (respectively
   `C ⊓ C.hermitianDual q hq`) of a linear code with its Galois or Hermitian dual, its
   `F`-dimension, lattice/duality properties, and exact unit-diagonal scaling laws
   `(C.unitDiagScale u).hermitianDual q hq = (C.hermitianDual q hq).unitDiagScale ...`.
2. **Hermitian EAQEC stabilizer realization** (`fixedSubfield`, `hermitianPhaseSpaceEquiv`,
   `hermitianEAQECC`): over a finite field `F` of cardinality `q ^ 2`, decomposing `F` in an
   explicit `K`-basis `{1, α}` over its `q`-element fixed subfield `K = {x ∈ F | x ^ q = x}`
   identifies the Hermitian alternating form `⟨x, y⟩_H - ⟨y, x⟩_H` with `(α - α ^ q)` times
   `TauCeti.symplecticForm` on `(ι → K) × (ι → K)`, yielding the `[[n, k - h, d, n - k - h]]_q`
   and `[[n, n - k - h, d⊥, k - h]]_q` EAQEC parameter formulas and quantum MDS characterization
   on the canonical `TauCeti.eaqeccLogicalDim`, `TauCeti.eaqeccEbits`, `TauCeti.eaqeccMinDist`,
   and `TauCeti.IsEAQECCMDS` definitions from `PaperLib.InformationTheory.Coding.Hull`.

## Main declarations

* `galoisHull`, `galoisHullDim`, `hermitianHull`, `hermitianHullDim`: Galois and Hermitian hull
  subcodes and dimensions.
* `galoisDual_unitDiagScale`, `hermitianDual_unitDiagScale`: behavior of Galois and Hermitian
  duals under coordinatewise unit diagonal scaling.
* `fixedSubfield`, `hermitianPhaseSpaceEquiv`, `hermitianEAQECC`: `K`-linear symplectic embedding
  of `ι → F` into `(ι → K) × (ι → K)` and the resulting Hermitian EAQEC stabilizer code.
* `eaqeccLogicalDim_hermitianEAQECC`, `eaqeccEbits_hermitianEAQECC`,
  `eaqeccMinDist_hermitianEAQECC`, `isEAQECCMDS_hermitianEAQECC_iff`: exact EAQEC parameters
  and quantum MDS equivalence on canonical `TauCeti.*` definitions.

## Source correspondence

* `main.tex`:
  * Section 1 (lines 34–49): coordinate scaling `v · C`, Hermitian and `l`-Galois duals and
    hulls, and EAQEC parameters `[[n, k - h, d, n - k - h]]_q` and `[[n, n - k - h, d⊥, k - h]]_q`.
  * Section 2 (lines 65–66): entrywise $q$-Frobenius conjugate matrix `A.map (qFrobeniusEquiv ...)`.

## Formalization notes

* Line 43 of `main.tex` states `(v · C)^⊥_l = v^{-p^e} · C^⊥_l`.
  Under `TauCeti`'s `σ.galoisDual` (`∑ x_i σ(y_i) = 0`) the exact scaling factor is
  `σ.symm (v)⁻¹` (`v^{-p^{e - l}}` for `σ(x) = x^{p^l}`), as formalized in
  `galoisDual_unitDiagScale`; under `main.tex` line 43's inner product `∑ c_i x_i^{p^l} = 0`
  (corresponding to `σ.symm.galoisDual`), the exact factor is `v^{-p^l}`. See
  `Papers/arxiv-2206.13995/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

/-! ### 1. Galois and Hermitian hulls -/

section GaloisHull

variable {R K ι : Type*} [CommSemiring R] [Field K] [Fintype ι]

/-- The *Galois hull* of a linear code `C ≤ (ι → R)` with respect to a ring automorphism
`σ : R ≃+* R` is the intersection `C ⊓ σ.galoisDual C`. -/
def galoisHull (σ : R ≃+* R) (C : Submodule R (ι → R)) : Submodule R (ι → R) :=
  C ⊓ σ.galoisDual C

/-- Definitional unfolding of `galoisHull`. -/
theorem galoisHull_def (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    galoisHull σ C = C ⊓ σ.galoisDual C := by
  rfl

/-- Membership in `galoisHull σ C`. -/
@[simp, grind =]
theorem mem_galoisHull {σ : R ≃+* R} {C : Submodule R (ι → R)} {x : ι → R} :
    x ∈ galoisHull σ C ↔ x ∈ C ∧ x ∈ σ.galoisDual C :=
  Iff.rfl

/-- The Galois hull is contained in `C`. -/
theorem galoisHull_le_self (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    galoisHull σ C ≤ C :=
  inf_le_left

/-- The Galois hull is contained in `σ.galoisDual C`. -/
theorem galoisHull_le_galoisDual (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    galoisHull σ C ≤ σ.galoisDual C :=
  inf_le_right

/-- The *Galois hull dimension* of a linear code `C ≤ (ι → K)` over a field `K`. -/
def galoisHullDim (σ : K ≃+* K) (C : Submodule K (ι → K)) : ℕ :=
  Module.finrank K (galoisHull σ C)

/-- Definitional unfolding of `galoisHullDim`. -/
theorem galoisHullDim_def (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    galoisHullDim σ C = Module.finrank K (galoisHull σ C) := by
  rfl

/-- The Galois hull dimension never exceeds the code dimension. -/
theorem galoisHullDim_le_finrank (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    galoisHullDim σ C ≤ Module.finrank K C :=
  Submodule.finrank_mono (galoisHull_le_self σ C)

/-- For an involutive automorphism `σ`, `σ.galoisDual C` has the same Galois hull as `C`. -/
@[simp]
theorem galoisHull_galoisDual_of_involutive {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (C : Submodule K (ι → K)) :
    galoisHull σ (σ.galoisDual C) = galoisHull σ C := by
  rw [galoisHull_def, galoisHull_def, RingEquiv.galoisDual_galoisDual σ hσ C, inf_comm]

/-- For an involutive automorphism `σ`, `σ.galoisDual C` has the same Galois hull dimension as `C`.
-/
@[simp]
theorem galoisHullDim_galoisDual_of_involutive {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (C : Submodule K (ι → K)) :
    galoisHullDim σ (σ.galoisDual C) = galoisHullDim σ C := by
  rw [galoisHullDim_def, galoisHullDim_def, galoisHull_galoisDual_of_involutive hσ C]

/-- The Galois dual of a unit-diagonally scaled code `C.unitDiagScale u` is the Galois dual of
`C` scaled by `fun i ↦ (Units.map σ.symm.toMonoidHom (u i))⁻¹`. -/
theorem galoisDual_unitDiagScale (σ : R ≃+* R) (C : Submodule R (ι → R)) (u : ι → Rˣ) :
    σ.galoisDual (C.unitDiagScale u) =
      (σ.galoisDual C).unitDiagScale fun i ↦ (Units.map σ.symm.toMonoidHom (u i))⁻¹ := by
  ext y
  simp only [RingEquiv.mem_galoisDual, Submodule.mem_unitDiagScale, forall_exists_index,
    and_imp]
  constructor
  · intro hy
    refine ⟨fun i ↦ σ.symm (u i : R) * y i, fun x hx ↦ ?_, funext fun i ↦ ?_⟩
    · have h := hy ((TauCeti.monomialEquiv u (Equiv.refl ι)) x) x hx
        (funext fun i ↦ by simp [TauCeti.monomialEquiv_apply])
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [TauCeti.monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, map_mul,
        RingEquiv.apply_symm_apply]
      ring
    · let w : Rˣ := Units.map σ.symm.toMonoidHom (u i)
      have hw : (w : R) = σ.symm (u i : R) := rfl
      calc ((w⁻¹ : Rˣ) : R) * (σ.symm (u i : R) * y i)
          = (((w⁻¹ : Rˣ) : R) * (w : R)) * y i := by rw [hw, mul_assoc]
        _ = y i := by rw [Units.inv_mul, one_mul]
  · rintro ⟨z, hz, rfl⟩ w x hx rfl
    have h := hz x hx
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let wᵢ : Rˣ := Units.map σ.symm.toMonoidHom (u i)
    have hσw : σ ((wᵢ⁻¹ : Rˣ) : R) * (u i : R) = 1 := by
      have h1 : σ (((wᵢ⁻¹ : Rˣ) : R) * (wᵢ : R)) = 1 := by
        rw [Units.inv_mul]
        exact map_one σ
      have hw : (wᵢ : R) = σ.symm (u i : R) := rfl
      rw [map_mul, hw, RingEquiv.apply_symm_apply] at h1
      exact h1
    dsimp only
    rw [map_mul]
    calc ((u i : R) * x i) * (σ ((wᵢ⁻¹ : Rˣ) : R) * σ (z i))
        = (σ ((wᵢ⁻¹ : Rˣ) : R) * (u i : R)) * (x i * σ (z i)) := by ring
      _ = x i * σ (z i) := by rw [hσw, one_mul]

end GaloisHull

section HermitianHull

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- The *Hermitian hull* of a linear code `C ≤ (ι → F)` over a finite field of order `q ^ 2`
is the intersection `C ⊓ C.hermitianDual q hq`. -/
def hermitianHull (q : ℕ) (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    Submodule F (ι → F) :=
  C ⊓ C.hermitianDual q hq

/-- Definitional unfolding of `hermitianHull`. -/
theorem hermitianHull_def (q : ℕ) (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    hermitianHull q hq C = C ⊓ C.hermitianDual q hq := by
  rfl

/-- `hermitianHull q hq C` agrees with `galoisHull (FiniteField.qFrobeniusEquiv F q hq) C`. -/
theorem hermitianHull_eq_galoisHull (q : ℕ) (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianHull q hq C = galoisHull (FiniteField.qFrobeniusEquiv F q hq) C := by
  rw [hermitianHull_def, galoisHull_def, Submodule.hermitianDual_def]

/-- Membership in `hermitianHull q hq C`. -/
@[simp, grind =]
theorem mem_hermitianHull {q : ℕ} (hq : Nat.card F = q ^ 2) {C : Submodule F (ι → F)}
    {x : ι → F} :
    x ∈ hermitianHull q hq C ↔ x ∈ C ∧ x ∈ C.hermitianDual q hq :=
  Iff.rfl

/-- The Hermitian hull is contained in `C`. -/
theorem hermitianHull_le_self {q : ℕ} (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    hermitianHull q hq C ≤ C :=
  inf_le_left

/-- The Hermitian hull is contained in `C.hermitianDual q hq`. -/
theorem hermitianHull_le_hermitianDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianHull q hq C ≤ C.hermitianDual q hq :=
  inf_le_right

/-- The *Hermitian hull dimension* of a linear code `C ≤ (ι → F)` over a finite field of order
`q ^ 2`. -/
def hermitianHullDim (q : ℕ) (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) : ℕ :=
  Module.finrank F (hermitianHull q hq C)

/-- Definitional unfolding of `hermitianHullDim`. -/
theorem hermitianHullDim_def (q : ℕ) (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    hermitianHullDim q hq C = Module.finrank F (hermitianHull q hq C) := by
  rfl

/-- `hermitianHullDim q hq C` agrees with `galoisHullDim (FiniteField.qFrobeniusEquiv F q hq) C`.
-/
theorem hermitianHullDim_eq_galoisHullDim (q : ℕ) (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianHullDim q hq C = galoisHullDim (FiniteField.qFrobeniusEquiv F q hq) C := by
  rw [hermitianHullDim_def, galoisHullDim_def, hermitianHull_eq_galoisHull]

/-- The Hermitian hull dimension never exceeds the code dimension. -/
theorem hermitianHullDim_le_finrank {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianHullDim q hq C ≤ Module.finrank F C :=
  Submodule.finrank_mono (hermitianHull_le_self hq C)

/-- A linear code is Hermitian self-orthogonal if and only if its Hermitian hull dimension equals
its dimension. -/
theorem isHermitianSelfOrthogonal_iff_hermitianHullDim_eq_finrank {q : ℕ}
    (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    C.IsHermitianSelfOrthogonal q hq ↔ hermitianHullDim q hq C = Module.finrank F C := by
  rw [Submodule.isHermitianSelfOrthogonal_def, hermitianHullDim_def, hermitianHull_def]
  constructor
  · intro h
    rw [inf_eq_left.mpr h]
  · intro h
    have heq : C ⊓ C.hermitianDual q hq = C := Submodule.eq_of_le_of_finrank_eq inf_le_left h
    exact inf_eq_left.mp heq

/-- The Hermitian dual of `C` has the same Hermitian hull as `C`. -/
@[simp]
theorem hermitianHull_hermitianDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianHull q hq (C.hermitianDual q hq) = hermitianHull q hq C := by
  rw [hermitianHull_eq_galoisHull, hermitianHull_eq_galoisHull, Submodule.hermitianDual_def,
    galoisHull_galoisDual_of_involutive (FiniteField.qFrobeniusEquiv_involutive hq) C]

/-- The Hermitian dual of `C` has the same Hermitian hull dimension as `C`. -/
@[simp]
theorem hermitianHullDim_hermitianDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianHullDim q hq (C.hermitianDual q hq) = hermitianHullDim q hq C := by
  rw [hermitianHullDim_def, hermitianHullDim_def, hermitianHull_hermitianDual]

/-- The Hermitian dual of `C.unitDiagScale u` is `(C.hermitianDual q hq).unitDiagScale v` where
`v i = (Units.map (FiniteField.qFrobeniusEquiv F q hq).toMonoidHom (u i))⁻¹` (`u i ^ (-q)`). -/
theorem hermitianDual_unitDiagScale {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) (u : ι → Fˣ) :
    (C.unitDiagScale u).hermitianDual q hq =
      (C.hermitianDual q hq).unitDiagScale
        fun i ↦ (Units.map (FiniteField.qFrobeniusEquiv F q hq).toMonoidHom (u i))⁻¹ := by
  rw [Submodule.hermitianDual_def, Submodule.hermitianDual_def, galoisDual_unitDiagScale,
    FiniteField.qFrobeniusEquiv_symm_eq]

end HermitianHull

/-! ### 2. Fixed subfield `𝔽_q ⊂ 𝔽_{q^2}` and Hermitian EAQEC stabilizer codes -/

section HermitianEAQECC

variable {F ι : Type*} [Field F] [Finite F]

include F in
/-- The fixed subfield `{x ∈ F | x ^ q = x}` of the involutive `q`-Frobenius automorphism on a
finite field `F` of cardinality `q ^ 2`. -/
def fixedSubfield (q : ℕ)
    (hq : Nat.card F = q ^ 2) : Subfield F where
  toSubring := RingHom.eqLocus (FiniteField.qFrobeniusEquiv F q hq : F →+* F) (RingHom.id F)
  inv_mem' {x} hx := by
    rw [Subring.mem_carrier, RingHom.mem_eqLocus, RingHom.coe_coe, RingHom.id_apply,
      FiniteField.qFrobeniusEquiv_apply] at hx ⊢
    rw [inv_pow, hx]

/-- Membership in `fixedSubfield q hq` characterizes elements fixed by `x ↦ x ^ q`. -/
@[simp]
theorem mem_fixedSubfield {q : ℕ} (hq : Nat.card F = q ^ 2) {x : F} :
    x ∈ fixedSubfield q hq ↔ x ^ q = x := by
  change FiniteField.qFrobeniusEquiv F q hq x = x ↔ x ^ q = x
  rw [FiniteField.qFrobeniusEquiv_apply]

/-- An element of `F` outside `fixedSubfield q hq` exists because `q < q ^ 2 = Nat.card F`. -/
private lemma exists_notMem_fixedSubfield {q : ℕ} (hq : Nat.card F = q ^ 2) :
    ∃ α : F, α ∉ fixedSubfield q hq := by
  classical
  let := Fintype.ofFinite F
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  let P : Polynomial F := Polynomial.X ^ q - Polynomial.X
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun f : Polynomial F ↦ f.coeff q) h0
    simp [P, Polynomial.coeff_X, show 1 ≠ q by omega] at h
  have hdeg : P.natDegree ≤ q :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X, hq1.le])
  have hsub : (Finset.univ.filter fun x : F ↦ x ^ q - x = 0) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simpa [P] using hx.2
  have hroots : (Finset.univ.filter fun x : F ↦ x ^ q - x = 0).card ≤ q :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans hdeg))
  have hlt :
      (Finset.univ.filter fun x : F ↦ x ^ q - x = 0).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hq]
    nlinarith
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨α, by simpa [mem_fixedSubfield, sub_eq_zero] using hα⟩

include F in
/-- Chosen basis element `α ∈ F \ fixedSubfield q hq` so that `{1, α}` is a `fixedSubfield`-basis
of `F`. -/
private noncomputable def nonFixedElem (q : ℕ)
    (hq : Nat.card F = q ^ 2) : F :=
  (exists_notMem_fixedSubfield hq).choose

private lemma nonFixedElem_pow_ne {q : ℕ} (hq : Nat.card F = q ^ 2) :
    (nonFixedElem q hq) ^ q ≠ nonFixedElem q hq := by
  have h := (exists_notMem_fixedSubfield hq).choose_spec
  rwa [mem_fixedSubfield] at h

/-- The second coordinate of `x : F` in the `fixedSubfield`-basis `{1, α}`. -/
private noncomputable def sndCoord {q : ℕ} (hq : Nat.card F = q ^ 2) (x : F) :
    fixedSubfield q hq :=
  ⟨(x - x ^ q) * (nonFixedElem q hq - (nonFixedElem q hq) ^ q)⁻¹, by
    rw [mem_fixedSubfield]
    let σ := FiniteField.qFrobeniusEquiv F q hq
    rw [← FiniteField.qFrobeniusEquiv_apply hq]
    change σ ((x - x ^ q) * (nonFixedElem q hq - (nonFixedElem q hq) ^ q)⁻¹) =
      (x - x ^ q) * (nonFixedElem q hq - (nonFixedElem q hq) ^ q)⁻¹
    rw [map_mul, map_inv₀, map_sub, map_sub, FiniteField.qFrobeniusEquiv_apply,
      FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply,
      FiniteField.qFrobeniusEquiv_apply]
    have hxq : (x ^ q) ^ q = x := by
      simpa only [FiniteField.qFrobeniusEquiv_apply] using
        FiniteField.qFrobeniusEquiv_involutive hq x
    have hαq : ((nonFixedElem q hq) ^ q) ^ q = nonFixedElem q hq := by
      simpa only [FiniteField.qFrobeniusEquiv_apply] using
        FiniteField.qFrobeniusEquiv_involutive hq (nonFixedElem q hq)
    rw [hxq, hαq, ← neg_sub x (x ^ q), ← neg_sub (nonFixedElem q hq) ((nonFixedElem q hq) ^ q),
      inv_neg, neg_mul_neg]⟩

/-- The first coordinate of `x : F` in the `fixedSubfield`-basis `{1, α}`. -/
private noncomputable def fstCoord {q : ℕ} (hq : Nat.card F = q ^ 2) (x : F) :
    fixedSubfield q hq :=
  ⟨x - (sndCoord hq x : F) * nonFixedElem q hq, by
    rw [mem_fixedSubfield]
    let σ := FiniteField.qFrobeniusEquiv F q hq
    rw [← FiniteField.qFrobeniusEquiv_apply hq]
    change σ (x - (sndCoord hq x : F) * nonFixedElem q hq) =
      x - (sndCoord hq x : F) * nonFixedElem q hq
    rw [map_sub, map_mul, FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply,
      FiniteField.qFrobeniusEquiv_apply]
    have hv : ((sndCoord hq x : F)) ^ q = (sndCoord hq x : F) :=
      (mem_fixedSubfield hq).mp (sndCoord hq x).2
    rw [hv]
    have hne : nonFixedElem q hq - (nonFixedElem q hq) ^ q ≠ 0 :=
      sub_ne_zero.mpr (nonFixedElem_pow_ne hq).symm
    have hmul : (sndCoord hq x : F) * (nonFixedElem q hq - (nonFixedElem q hq) ^ q) =
        x - x ^ q :=
      inv_mul_cancel_right₀ hne (x - x ^ q)
    linear_combination hmul⟩

private lemma fstCoord_add_sndCoord_mul {q : ℕ} (hq : Nat.card F = q ^ 2) (x : F) :
    (fstCoord hq x : F) + (sndCoord hq x : F) * nonFixedElem q hq = x :=
  sub_add_cancel x _

private lemma fstCoord_eq_zero_and_sndCoord_eq_zero {q : ℕ} (hq : Nat.card F = q ^ 2)
    (u v : fixedSubfield q hq) (h : (u : F) + (v : F) * nonFixedElem q hq = 0) :
    u = 0 ∧ v = 0 := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  have h1 : σ ((u : F) + (v : F) * nonFixedElem q hq) = 0 := by rw [h, map_zero]
  rw [map_add, map_mul, FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply,
    FiniteField.qFrobeniusEquiv_apply] at h1
  have hu : ((u : F)) ^ q = (u : F) := (mem_fixedSubfield hq).mp u.2
  have hv : ((v : F)) ^ q = (v : F) := (mem_fixedSubfield hq).mp v.2
  rw [hu, hv] at h1
  have hdiff : (v : F) * (nonFixedElem q hq - (nonFixedElem q hq) ^ q) = 0 := by
    linear_combination h - h1
  have hne : nonFixedElem q hq - (nonFixedElem q hq) ^ q ≠ 0 :=
    sub_ne_zero.mpr (nonFixedElem_pow_ne hq).symm
  have hv0 : (v : F) = 0 := (mul_eq_zero.mp hdiff).resolve_right hne
  have hu0 : (u : F) = 0 := by linear_combination h - nonFixedElem q hq * hv0
  exact ⟨Subtype.ext hu0, Subtype.ext hv0⟩

private lemma coord_unique_of_eq {q : ℕ} (hq : Nat.card F = q ^ 2)
    {x : F} {u v : fixedSubfield q hq}
    (h : x = (u : F) + (v : F) * nonFixedElem q hq) :
    fstCoord hq x = u ∧ sndCoord hq x = v := by
  have hx := fstCoord_add_sndCoord_mul hq x
  have hsub : ((fstCoord hq x - u : fixedSubfield q hq) : F) +
      ((sndCoord hq x - v : fixedSubfield q hq) : F) * nonFixedElem q hq = 0 := by
    push_cast
    linear_combination hx + h
  obtain ⟨h1, h2⟩ := fstCoord_eq_zero_and_sndCoord_eq_zero hq _ _ hsub
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- `fixedSubfield`-linear equivalence `(ι → F) ≃ₗ[fixedSubfield q hq]
(ι → fixedSubfield q hq) × (ι → fixedSubfield q hq)` induced by the basis `{1, α}` of `F`. -/
def hermitianPhaseSpaceEquiv (q : ℕ) (hq : Nat.card F = q ^ 2) (ι : Type*) :
    (ι → F) ≃ₗ[fixedSubfield q hq]
      (ι → fixedSubfield q hq) × (ι → fixedSubfield q hq) where
  toFun x := (fun i ↦ fstCoord hq (x i), fun i ↦ sndCoord hq (x i))
  invFun p i := (p.1 i : F) + (p.2 i : F) * nonFixedElem q hq
  left_inv x := funext fun i ↦ fstCoord_add_sndCoord_mul hq (x i)
  right_inv p := by
    ext i
    · exact congrArg Subtype.val (coord_unique_of_eq hq rfl).1
    · exact congrArg Subtype.val (coord_unique_of_eq hq rfl).2
  map_add' x y := by
    ext i
    · have h : x i + y i = ((fstCoord hq (x i) + fstCoord hq (y i) : fixedSubfield q hq) : F) +
          ((sndCoord hq (x i) + sndCoord hq (y i) : fixedSubfield q hq) : F) *
            nonFixedElem q hq := by
        push_cast
        linear_combination (fstCoord_add_sndCoord_mul hq (x i)).symm +
          (fstCoord_add_sndCoord_mul hq (y i)).symm
      exact congrArg Subtype.val (coord_unique_of_eq hq h).1
    · have h : x i + y i = ((fstCoord hq (x i) + fstCoord hq (y i) : fixedSubfield q hq) : F) +
          ((sndCoord hq (x i) + sndCoord hq (y i) : fixedSubfield q hq) : F) *
            nonFixedElem q hq := by
        push_cast
        linear_combination (fstCoord_add_sndCoord_mul hq (x i)).symm +
          (fstCoord_add_sndCoord_mul hq (y i)).symm
      exact congrArg Subtype.val (coord_unique_of_eq hq h).2
  map_smul' c x := by
    ext i
    · have h : (c : F) * x i = ((c * fstCoord hq (x i) : fixedSubfield q hq) : F) +
          ((c * sndCoord hq (x i) : fixedSubfield q hq) : F) * nonFixedElem q hq := by
        push_cast
        linear_combination (c : F) * (fstCoord_add_sndCoord_mul hq (x i)).symm
      exact congrArg Subtype.val (coord_unique_of_eq hq h).1
    · have h : (c : F) * x i = ((c * fstCoord hq (x i) : fixedSubfield q hq) : F) +
          ((c * sndCoord hq (x i) : fixedSubfield q hq) : F) * nonFixedElem q hq := by
        push_cast
        linear_combination (c : F) * (fstCoord_add_sndCoord_mul hq (x i)).symm
      exact congrArg Subtype.val (coord_unique_of_eq hq h).2

/-- The degree of `F` over `fixedSubfield q hq` is `2`. -/
theorem finrank_fixedSubfield (q : ℕ) (hq : Nat.card F = q ^ 2) :
    Module.finrank (fixedSubfield q hq) F = 2 := by
  have h := (hermitianPhaseSpaceEquiv q hq Unit).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Fintype.univ_punit,
    Finset.sum_singleton, Module.finrank_self] at h
  exact h

/-- `Nat.card (fixedSubfield q hq) = q`. -/
theorem natCard_fixedSubfield (q : ℕ) (hq : Nat.card F = q ^ 2) :
    Nat.card (fixedSubfield q hq) = q := by
  have hcard : Nat.card F =
      Nat.card (fixedSubfield q hq) ^ Module.finrank (fixedSubfield q hq) F :=
    Module.natCard_eq_pow_finrank (K := fixedSubfield q hq) (V := F)
  rw [hq, finrank_fixedSubfield q hq] at hcard
  exact Nat.pow_left_injective (by omega) hcard.symm

section PhaseSpaceDuality

variable [Fintype ι]

/-- Relating the alternating part of `CodingTheory.hermitianInner q` to `TauCeti.symplecticForm`
under `hermitianPhaseSpaceEquiv`. -/
private lemma hermitianInner_sub_symm_eq_symplecticForm {q : ℕ} (hq : Nat.card F = q ^ 2)
    (x y : ι → F) :
    CodingTheory.hermitianInner q x y - CodingTheory.hermitianInner q y x =
      (nonFixedElem q hq - (nonFixedElem q hq) ^ q) *
        (TauCeti.symplecticForm (hermitianPhaseSpaceEquiv q hq ι x)
          (hermitianPhaseSpaceEquiv q hq ι y) : fixedSubfield q hq) := by
  let α := nonFixedElem q hq
  let σ := FiniteField.qFrobeniusEquiv F q hq
  have hterm : ∀ i : ι, (x i) ^ q * y i - (y i) ^ q * x i =
      (α - α ^ q) * (((fstCoord hq (x i) : F) * (sndCoord hq (y i) : F)) -
        ((sndCoord hq (x i) : F) * (fstCoord hq (y i) : F))) := by
    intro i
    let u₁ : F := (fstCoord hq (x i) : F)
    let v₁ : F := (sndCoord hq (x i) : F)
    let u₂ : F := (fstCoord hq (y i) : F)
    let v₂ : F := (sndCoord hq (y i) : F)
    have hx : x i = u₁ + v₁ * α := (fstCoord_add_sndCoord_mul hq (x i)).symm
    have hy : y i = u₂ + v₂ * α := (fstCoord_add_sndCoord_mul hq (y i)).symm
    have hxq : (x i) ^ q = u₁ + v₁ * α ^ q := by
      rw [← FiniteField.qFrobeniusEquiv_apply hq]
      change σ (x i) = _
      rw [hx, map_add, map_mul, FiniteField.qFrobeniusEquiv_apply,
        FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply]
      have hu : u₁ ^ q = u₁ := (mem_fixedSubfield hq).mp (fstCoord hq (x i)).2
      have hv : v₁ ^ q = v₁ := (mem_fixedSubfield hq).mp (sndCoord hq (x i)).2
      rw [hu, hv]
    have hyq : (y i) ^ q = u₂ + v₂ * α ^ q := by
      rw [← FiniteField.qFrobeniusEquiv_apply hq]
      change σ (y i) = _
      rw [hy, map_add, map_mul, FiniteField.qFrobeniusEquiv_apply,
        FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply]
      have hu : u₂ ^ q = u₂ := (mem_fixedSubfield hq).mp (fstCoord hq (y i)).2
      have hv : v₂ ^ q = v₂ := (mem_fixedSubfield hq).mp (sndCoord hq (y i)).2
      rw [hu, hv]
    calc (x i) ^ q * y i - (y i) ^ q * x i
        = (u₁ + v₁ * α ^ q) * (u₂ + v₂ * α) - (u₂ + v₂ * α ^ q) * (u₁ + v₁ * α) := by
          rw [hxq, hyq, hx, hy]
      _ = (α - α ^ q) * (u₁ * v₂ - v₁ * u₂) := by ring
  rw [CodingTheory.hermitianInner_def, CodingTheory.hermitianInner_def, ← Finset.sum_sub_distrib,
    TauCeti.symplecticForm_apply, dotProduct, dotProduct]
  dsimp only [hermitianPhaseSpaceEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hterm i, mul_sub]

/-- Under `hermitianPhaseSpaceEquiv`, the symplectic dual of `C` (viewed over `fixedSubfield`) is
the image of `C.hermitianDual q hq`. -/
theorem symplecticDual_map_hermitianPhaseSpaceEquiv {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.symplecticDual
      ((C.restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap) =
      ((C.hermitianDual q hq).restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap := by
  let e := hermitianPhaseSpaceEquiv q hq ι
  let α := nonFixedElem q hq
  have hα : α - α ^ q ≠ 0 := sub_ne_zero.mpr (nonFixedElem_pow_ne hq).symm
  ext p
  obtain ⟨y, rfl⟩ := e.surjective p
  rw [TauCeti.mem_symplecticDual, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  change (∀ u ∈ (C.restrictScalars (fixedSubfield q hq)).map e.toLinearMap,
    TauCeti.symplecticForm u (e y) = 0) ↔ y ∈ C.hermitianDual q hq
  rw [Submodule.mem_hermitianDual']
  constructor
  · intro h x hx
    have h1 : TauCeti.symplecticForm (e x) (e y) = 0 :=
      h (e x) (Submodule.mem_map_of_mem hx)
    have h2 : TauCeti.symplecticForm (e (α • x)) (e y) = 0 :=
      h (e (α • x)) (Submodule.mem_map_of_mem (C.smul_mem α hx))
    have heq1 : CodingTheory.hermitianInner q x y - CodingTheory.hermitianInner q y x = 0 := by
      rw [hermitianInner_sub_symm_eq_symplecticForm hq x y, h1, ZeroMemClass.coe_zero, mul_zero]
    have heq2 : CodingTheory.hermitianInner q (α • x) y -
        CodingTheory.hermitianInner q y (α • x) = 0 := by
      rw [hermitianInner_sub_symm_eq_symplecticForm hq (α • x) y, h2, ZeroMemClass.coe_zero,
        mul_zero]
    rw [CodingTheory.hermitianInner_smul_left, CodingTheory.hermitianInner_smul_right] at heq2
    have hxy : CodingTheory.hermitianInner q x y = CodingTheory.hermitianInner q y x :=
      sub_eq_zero.mp heq1
    have hprod : (α - α ^ q) * CodingTheory.hermitianInner q x y = 0 := by
      linear_combination α * heq1 - heq2
    exact (mul_eq_zero.mp hprod).resolve_left hα
  · intro hy q_vec hq_mem
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hq_mem
    have hxy : CodingTheory.hermitianInner q x y = 0 := hy x hx
    have hyx : CodingTheory.hermitianInner q y x = 0 :=
      (CodingTheory.hermitianInner_eq_zero_comm hq x y).mp hxy
    have hform := hermitianInner_sub_symm_eq_symplecticForm hq x y
    rw [hxy, hyx, sub_self, eq_comm, mul_eq_zero] at hform
    exact Subtype.ext (hform.resolve_left hα)

/-- Under `hermitianPhaseSpaceEquiv`, the symplectic hull of `C` is the image of
`hermitianHull q hq C`. -/
theorem symplecticHull_map_hermitianPhaseSpaceEquiv {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.symplecticHull
      ((C.restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap) =
      ((hermitianHull q hq C).restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap := by
  rw [TauCeti.symplecticHull_def, symplecticDual_map_hermitianPhaseSpaceEquiv,
    ← Submodule.map_inf _ (hermitianPhaseSpaceEquiv q hq ι).injective]
  rfl

/-- The **Hermitian EAQEC stabilizer code** attached to a linear code `C ≤ (ι → F)` over `F`
(`Nat.card F = q ^ 2`), defined over `fixedSubfield q hq` as the symplectic image of
`C.hermitianDual q hq`. -/
def hermitianEAQECC {q : ℕ} (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    Submodule (fixedSubfield q hq) ((ι → fixedSubfield q hq) × (ι → fixedSubfield q hq)) :=
  ((C.hermitianDual q hq).restrictScalars (fixedSubfield q hq)).map
    (hermitianPhaseSpaceEquiv q hq ι).toLinearMap

/-- The symplectic dual of `hermitianEAQECC hq C` is the symplectic image of `C`. -/
@[simp]
theorem symplecticDual_hermitianEAQECC {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.symplecticDual (hermitianEAQECC hq C) =
      (C.restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap := by
  rw [hermitianEAQECC, symplecticDual_map_hermitianPhaseSpaceEquiv,
    Submodule.hermitianDual_hermitianDual]

/-- The symplectic hull of `hermitianEAQECC hq C` is the symplectic image of `hermitianHull q hq C`.
-/
@[simp]
theorem symplecticHull_hermitianEAQECC {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.symplecticHull (hermitianEAQECC hq C) =
      ((hermitianHull q hq C).restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap := by
  rw [hermitianEAQECC, symplecticHull_map_hermitianPhaseSpaceEquiv, hermitianHull_hermitianDual]

omit [Fintype ι] in
private lemma finrank_map_hermitianPhaseSpaceEquiv {q : ℕ} (hq : Nat.card F = q ^ 2)
    (W : Submodule F (ι → F)) :
    Module.finrank (fixedSubfield q hq)
      ((W.restrictScalars (fixedSubfield q hq)).map
        (hermitianPhaseSpaceEquiv q hq ι).toLinearMap) =
      2 * Module.finrank F W := by
  rw [LinearEquiv.finrank_map_eq]
  change Module.finrank (fixedSubfield q hq) W = 2 * Module.finrank F W
  rw [← Module.finrank_mul_finrank (fixedSubfield q hq) F W, finrank_fixedSubfield q hq]

/-- The logical qudit dimension of `hermitianEAQECC hq C` is
`Module.finrank F C - hermitianHullDim q hq C`. -/
@[simp]
theorem eaqeccLogicalDim_hermitianEAQECC {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.eaqeccLogicalDim (hermitianEAQECC hq C) =
      Module.finrank F C - hermitianHullDim q hq C := by
  change (Module.finrank (fixedSubfield q hq)
      (TauCeti.symplecticDual (hermitianEAQECC hq C)) -
    Module.finrank (fixedSubfield q hq)
      (TauCeti.symplecticHull (hermitianEAQECC hq C))) / 2 = _
  rw [symplecticDual_hermitianEAQECC, symplecticHull_hermitianEAQECC,
    finrank_map_hermitianPhaseSpaceEquiv, finrank_map_hermitianPhaseSpaceEquiv,
    ← hermitianHullDim_def, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- The entanglement consumption parameter (ebits) of `hermitianEAQECC hq C` is
`Fintype.card ι - Module.finrank F C - hermitianHullDim q hq C`. -/
@[simp]
theorem eaqeccEbits_hermitianEAQECC {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.eaqeccEbits (hermitianEAQECC hq C) =
      Fintype.card ι - Module.finrank F C - hermitianHullDim q hq C := by
  have hdual : Module.finrank F (C.hermitianDual q hq) = Fintype.card ι - Module.finrank F C := by
    have := Submodule.finrank_add_finrank_hermitianDual hq C
    omega
  change (Module.finrank (fixedSubfield q hq) (hermitianEAQECC hq C) -
    Module.finrank (fixedSubfield q hq)
      (TauCeti.symplecticHull (hermitianEAQECC hq C))) / 2 = _
  rw [hermitianEAQECC, symplecticHull_map_hermitianPhaseSpaceEquiv,
    hermitianHull_hermitianDual, finrank_map_hermitianPhaseSpaceEquiv,
    finrank_map_hermitianPhaseSpaceEquiv, hdual, ← hermitianHullDim_def, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- The symplectic minimum distance of `hermitianEAQECC hq C` equals the classical minimum Hamming
distance of `C`. -/
@[simp]
theorem eaqeccMinDist_hermitianEAQECC [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.eaqeccMinDist (hermitianEAQECC hq C) = (C : Set (ι → F)).hammingMinDist := by
  classical
  let K := fixedSubfield q hq
  let pack : ((ι → K) × (ι → K)) →ₗ[K] (ι → K × K) :=
    { toFun := fun u i ↦ (u.1 i, u.2 i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ψ : (ι → F) →ₗ[K] (ι → K × K) := pack.comp (hermitianPhaseSpaceEquiv q hq ι).toLinearMap
  have hψ_coord : ∀ (x : ι → F) (i : ι), ψ x i = 0 ↔ x i = 0 := by
    intro x i
    rw [Prod.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hxi ↦ fstCoord_eq_zero_and_sndCoord_eq_zero hq _ _
      ((fstCoord_add_sndCoord_mul hq (x i)).trans hxi)⟩
    change fstCoord hq (x i) = 0 at h1
    change sndCoord hq (x i) = 0 at h2
    have h := fstCoord_add_sndCoord_mul hq (x i)
    rw [h1, h2] at h
    simpa using h.symm
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    exact (hψ_coord x i).mp (congrFun hx i)
  have hψ_wt : ∀ x : ι → F, hammingNorm (ψ x) = hammingNorm x := fun x ↦ by
    simp only [hammingNorm]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ not_congr (hψ_coord x i))
  change ((fun u : (ι → K) × (ι → K) ↦ fun i ↦ (u.1 i, u.2 i)) ''
      (TauCeti.symplecticDual (hermitianEAQECC hq C) :
        Set ((ι → K) × (ι → K)))).hammingMinDist = _
  rw [symplecticDual_hermitianEAQECC]
  have himg : ((fun u : (ι → K) × (ι → K) ↦ fun i ↦ (u.1 i, u.2 i)) ''
      (((C.restrictScalars K).map (hermitianPhaseSpaceEquiv q hq ι).toLinearMap :
        Submodule K ((ι → K) × (ι → K))) : Set ((ι → K) × (ι → K)))) =
      (((C.restrictScalars K).map ψ : Submodule K (ι → K × K)) : Set (ι → K × K)) := by
    ext z
    simp [ψ, pack, Submodule.map_comp]
  rw [himg]
  by_cases hC : C = ⊥
  · subst hC
    simp [Set.hammingMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton]
  · let D : Submodule K (ι → K × K) := (C.restrictScalars K).map ψ
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    have hD_add : D.toAddSubgroup ≠ ⊥ := fun hbot ↦ hC <| eq_bot_iff.mpr fun x hx ↦
      hψ_inj ((AddSubgroup.mem_bot.mp (hbot ▸ Submodule.mem_map_of_mem hx)).trans
        (map_zero ψ).symm)
    change (D.toAddSubgroup : Set (ι → K × K)).hammingMinDist =
      (C.toAddSubgroup : Set (ι → F)).hammingMinDist
    apply le_antisymm
    · obtain ⟨x, hxC, hx0, hxd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
      have hne : ψ x ≠ 0 := fun h ↦ hx0 (hψ_inj (h.trans (map_zero ψ).symm))
      exact (Set.hammingMinDist_le_hammingNorm D.zero_mem (Submodule.mem_map_of_mem hxC)
        hne).trans_eq ((hψ_wt x).trans hxd)
    · rw [Set.le_hammingMinDist_iff_hammingNorm hD_add]
      rintro _ ⟨x, hxC, rfl⟩ hne
      have hx0 : x ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
      exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0).trans_eq (hψ_wt x).symm

/-- The Hermitian EAQEC stabilizer code `hermitianEAQECC hq C` is entanglement-assisted quantum
MDS if and only if the underlying classical linear code `C` is MDS. -/
@[simp]
theorem isEAQECCMDS_hermitianEAQECC_iff [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    TauCeti.IsEAQECCMDS (hermitianEAQECC hq C) ↔ TauCeti.IsMDS C := by
  classical
  rw [TauCeti.isEAQECCMDS_def, TauCeti.isMDS_def, symplecticDual_hermitianEAQECC,
    eaqeccLogicalDim_hermitianEAQECC, eaqeccEbits_hermitianEAQECC,
    eaqeccMinDist_hermitianEAQECC]
  have hbot : ((C.restrictScalars (fixedSubfield q hq)).map
      (hermitianPhaseSpaceEquiv q hq ι).toLinearMap) ≠ ⊥ ↔ C ≠ ⊥ :=
    not_congr ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ (hermitianPhaseSpaceEquiv q hq ι).injective (by
        have hmem : hermitianPhaseSpaceEquiv q hq ι x ∈ (⊥ : Submodule (fixedSubfield q hq)
            ((ι → fixedSubfield q hq) × (ι → fixedSubfield q hq))) :=
          h ▸ Submodule.mem_map_of_mem hx
        exact ((Submodule.mem_bot _).mp hmem).trans
          (hermitianPhaseSpaceEquiv q hq ι).map_zero.symm),
      fun h ↦ by subst h; rw [Submodule.restrictScalars_bot, Submodule.map_bot]⟩
  have hle1 : hermitianHullDim q hq C ≤ Module.finrank F C := hermitianHullDim_le_finrank hq C
  have hle2 : hermitianHullDim q hq C ≤ Fintype.card ι - Module.finrank F C := by
    have h1 : hermitianHullDim q hq C ≤ Module.finrank F (C.hermitianDual q hq) :=
      Submodule.finrank_mono (hermitianHull_le_hermitianDual hq C)
    have h2 := Submodule.finrank_add_finrank_hermitianDual hq C; omega
  have hdim : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [hbot]; exact and_congr_right fun _ ↦ by omega

/-- Every classical MDS code `C ≤ (ι → F)` yields an entanglement-assisted quantum MDS code
`hermitianEAQECC hq C`. -/
theorem isEAQECCMDS_hermitianEAQECC_of_isMDS [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} (hC : TauCeti.IsMDS C) :
    TauCeti.IsEAQECCMDS (hermitianEAQECC hq C) :=
  (isEAQECCMDS_hermitianEAQECC_iff hq C).mpr hC

end PhaseSpaceDuality

end HermitianEAQECC

end

end

end Papers.arxiv_2206_13995
