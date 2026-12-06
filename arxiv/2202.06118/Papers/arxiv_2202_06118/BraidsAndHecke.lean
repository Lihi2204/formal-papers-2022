module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.KnotTheory.Braid.MarkovTheorem
public import Papers.arxiv_2202_06118.BraidGroups
public import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace
public import TauCeti.KnotTheory.Hecke.Trace
public import TauCeti.KnotTheory.Homfly.Existence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.TypeAHeckeAlgebra.MarkovTrace
import TauCeti.KnotTheory.Markov.Skein

/-!
# Type-A Hecke Algebras, the Jones–Ocneanu Trace, and the HOMFLY Polynomial
Section 2.4 of Matthew Stevens, *Knots, Braids, and Knot Invariants* (`arXiv:2202.06118v1`,
`confusion.tex`, lines 793–860).
## Main declarations
- `HeckeAlg`, `heckeGen`, `heckeUnit`, `heckeOfBraid`, `joLoopFactor`, `joMarkovParam`,
  `jonesOcneanuTrace`, `RationalFuncQA`, `ratQ`, `ratA`, `jonesOcneanuTrace_two_one`,
  `paperHomflyRaw`, `paperHomfly`, `paperHomflyRaw_not_markov_invariant`,
  `MarkovEquiv.paperHomfly_eq`, `paperHomfly_skein`, `paperHomfly_eq_eval₂_homfly`, `linkHomfly`.
## Source correspondence
- `confusion.tex` §2.4 (793–860): Defs. 2.15–2.18, Ex. 2.17 (`BraidGroups`, `PolygonalHomfly`).
## Formalization notes
- Def. 2.18 writes `(-a)^{-w(B)}` instead of `(-a)^{w(B)}` (`paperHomflyRaw_not_markov_invariant`).
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

open TauCeti

/-! ### Section 2.4: Type-A Hecke Algebras & Jones–Ocneanu Trace -/

/-- The type-A Hecke algebra on `n` strands over `R` with parameter `q : Rˣ`. -/
abbrev HeckeAlg (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) : Type _ :=
  TauCeti.TypeAHeckeAlgebra R q n

/-- The `i`-th generator `T_i` of `HeckeAlg R q n`. -/
def heckeGen {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) : HeckeAlg R q n :=
  TauCeti.TypeAHeckeAlgebra.T q i

/-- Defining equation for `heckeGen`. -/
theorem heckeGen_def {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    heckeGen q i = TauCeti.TypeAHeckeAlgebra.T q i := (rfl)

/-- The `i`-th generator `T_i` of `HeckeAlg R q n` as a unit. -/
def heckeUnit {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (HeckeAlg R q n)ˣ :=
  TauCeti.TypeAHeckeAlgebra.unitT q i

/-- Defining equation for `heckeUnit`. -/
theorem heckeUnit_def {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    heckeUnit q i = TauCeti.TypeAHeckeAlgebra.unitT q i := (rfl)

/-- The underlying algebra element of `heckeUnit q i` is `heckeGen q i`. -/
@[simp]
theorem val_heckeUnit {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (heckeUnit q i : HeckeAlg R q n) = heckeGen q i :=
  TauCeti.TypeAHeckeAlgebra.val_unitT i

/-- First defining Hecke relation: `T_i - T_i⁻¹ = (q - q⁻¹) • 1`. -/
theorem heckeGen_sub_inv {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    heckeGen q i - ↑(heckeUnit q i)⁻¹ = ((q : R) - ↑q⁻¹) • (1 : HeckeAlg R q n) := by
  rw [heckeGen_def, heckeUnit_def, TauCeti.TypeAHeckeAlgebra.val_inv_unitT,
    Algebra.algebraMap_eq_smul_one, sub_sub_cancel]

/-- Quadratic Hecke relation: `T_i * T_i = (q - q⁻¹) • T_i + 1`. -/
theorem heckeGen_mul_self {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    heckeGen q i * heckeGen q i = ((q : R) - ↑q⁻¹) • heckeGen q i + 1 :=
  TauCeti.TypeAHeckeAlgebra.T_mul_self i

/-- Second defining Hecke relation: generators on disjoint pairs of strands commute. -/
theorem heckeGen_comm {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    heckeGen q i * heckeGen q j = heckeGen q j * heckeGen q i :=
  (TauCeti.TypeAHeckeAlgebra.commute_T h).eq

/-- Third defining Hecke relation: adjacent generators satisfy the braid relation. -/
theorem heckeGen_braid {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    heckeGen q i * heckeGen q j * heckeGen q i =
      heckeGen q j * heckeGen q i * heckeGen q j :=
  TauCeti.TypeAHeckeAlgebra.T_braid h

/-- The canonical group homomorphism from `BraidGrp n` to `(HeckeAlg R q n)ˣ` sending each
elementary braid `braidGen i` to `heckeUnit q i`. -/
def heckeOfBraid {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    BraidGrp n →* (HeckeAlg R q n)ˣ :=
  TauCeti.TypeAHeckeAlgebra.braidHom R q n

/-- `heckeOfBraid` sends each elementary braid generator to `heckeUnit q i`. -/
@[simp]
theorem heckeOfBraid_braidGen {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    heckeOfBraid q n (braidGen i) = heckeUnit q i := by
  rw [braidGen_def]
  exact TauCeti.TypeAHeckeAlgebra.braidHom_sigma i

/-- Bilinear expansion of a product of finite linear combinations of braids in `HeckeAlg R q n`. -/
theorem hecke_mul_sum_sum {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → R) (g : κ → R)
    (b : ι → BraidGrp n) (y : κ → BraidGrp n) :
    (∑ i ∈ s, f i • (heckeOfBraid q n (b i) : HeckeAlg R q n)) *
        (∑ j ∈ t, g j • (heckeOfBraid q n (y j) : HeckeAlg R q n)) =
      ∑ i ∈ s, ∑ j ∈ t, (f i * g j) • (heckeOfBraid q n (b i * y j) : HeckeAlg R q n) := by
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul, map_mul, Units.val_mul, mul_comm (g _)]
  exact Finset.sum_comm

/-! #### Jones–Ocneanu Trace -/

/-- The unknot loop factor `(1 - a²) / (1 - q²)` of the Jones–Ocneanu trace. -/
def joLoopFactor {K : Type*} [Field K] (q a : Kˣ) : K :=
  (1 - (a : K) ^ 2) / (1 - (q : K) ^ 2)

/-- Defining equation for `joLoopFactor`. -/
theorem joLoopFactor_def {K : Type*} [Field K] (q a : Kˣ) :
    joLoopFactor q a = (1 - (a : K) ^ 2) / (1 - (q : K) ^ 2) := (rfl)

/-- The normalized Ocneanu Markov parameter `(q - q⁻¹) / (1 - a²)`. -/
def joMarkovParam {K : Type*} [Field K] (q a : Kˣ) : K :=
  ((q : K) - ↑q⁻¹) / (1 - (a : K) ^ 2)

/-- Defining equation for `joMarkovParam`. -/
theorem joMarkovParam_def {K : Type*} [Field K] (q a : Kˣ) :
    joMarkovParam q a = ((q : K) - ↑q⁻¹) / (1 - (a : K) ^ 2) := (rfl)

private theorem joLoopFactor_mul_joMarkovParam {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    joLoopFactor q a * joMarkovParam q a = -(↑q⁻¹ : K) := by
  rw [joLoopFactor_def, joMarkovParam_def]
  simp only [Units.val_inv_eq_inv_val]
  field_simp [hq, ha, q.ne_zero]
  ring

private theorem joLoopFactor_mul_joMarkovParam_sub {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    joLoopFactor q a * (joMarkovParam q a - ((q : K) - ↑q⁻¹)) =
      -(↑q⁻¹ : K) * (a : K) ^ 2 := by
  rw [mul_sub, joLoopFactor_mul_joMarkovParam q a hq ha, joLoopFactor_def]
  simp only [Units.val_inv_eq_inv_val]
  field_simp [hq, q.ne_zero]
  ring

/-- The Jones–Ocneanu trace `Tr : HeckeAlg K q n →ₗ[K] K` scaled so that the `n`-strand identity
carries `n` closed-loop factors `(joLoopFactor q a) ^ n`. -/
def jonesOcneanuTrace {K : Type*} [Field K] (q a : Kˣ) (n : ℕ) : HeckeAlg K q n →ₗ[K] K :=
  ((joLoopFactor q a) ^ n) •
    ((TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace K q (joMarkovParam q a)).comp
      (TauCeti.TypeAHeckeAlgebra.toInfinite K q n).toLinearMap)

/-- Defining equation for `jonesOcneanuTrace`. -/
theorem jonesOcneanuTrace_def {K : Type*} [Field K] (q a : Kˣ) (n : ℕ) (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a n x =
      (joLoopFactor q a) ^ n *
        TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace K q (joMarkovParam q a)
          (TauCeti.TypeAHeckeAlgebra.toInfinite K q n x) := (rfl)

/-- On `n` strands, the Jones–Ocneanu trace of `1` is `(joLoopFactor q a) ^ n`. -/
@[simp]
theorem jonesOcneanuTrace_one {K : Type*} [Field K] (q a : Kˣ) (n : ℕ) :
    jonesOcneanuTrace q a n 1 = (joLoopFactor q a) ^ n := by
  simp [jonesOcneanuTrace_def]

/-- On `0` strands, the Jones–Ocneanu trace of `1` is `1`. -/
theorem jonesOcneanuTrace_one_zero {K : Type*} [Field K] (q a : Kˣ) :
    jonesOcneanuTrace q a 0 1 = 1 := by
  simp

/-- On `1` strand, the Jones–Ocneanu trace of `1` is `joLoopFactor q a`. -/
theorem jonesOcneanuTrace_one_one {K : Type*} [Field K] (q a : Kˣ) :
    jonesOcneanuTrace q a 1 1 = joLoopFactor q a := by
  simp

/-- The Jones–Ocneanu trace is tracial: `Tr(x * y) = Tr(y * x)`. -/
theorem jonesOcneanuTrace_mul_comm {K : Type*} [Field K] (q a : Kˣ) (n : ℕ)
    (x y : HeckeAlg K q n) :
    jonesOcneanuTrace q a n (x * y) = jonesOcneanuTrace q a n (y * x) := by
  simp only [jonesOcneanuTrace_def, map_mul]
  rw [(TauCeti.InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace
    (joMarkovParam q a)).map_mul_comm]

/-- Adding an uncrossed last strand multiplies the Jones–Ocneanu trace by `joLoopFactor q a`. -/
theorem jonesOcneanuTrace_strandIncl {K : Type*} [Field K] (q a : Kˣ) (n : ℕ)
    (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a (n + 1) (TauCeti.TypeAHeckeAlgebra.strandIncl K q n x) =
      joLoopFactor q a * jonesOcneanuTrace q a n x := by
  simp only [jonesOcneanuTrace_def, TauCeti.TypeAHeckeAlgebra.toInfinite_strandIncl, pow_succ']
  ring

/-- Positive stabilization rule: multiplying `strandIncl x` by the last Hecke generator multiplies
the Jones–Ocneanu trace by `-q⁻¹`. -/
theorem jonesOcneanuTrace_stabilize {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    (n : ℕ) (x : HeckeAlg K q (n + 1)) :
    jonesOcneanuTrace q a (n + 2)
        (TauCeti.TypeAHeckeAlgebra.strandIncl K q (n + 1) x * heckeGen q (Fin.last n)) =
      (-(↑q⁻¹ : K)) * jonesOcneanuTrace q a (n + 1) x := by
  have hx : TauCeti.TypeAHeckeAlgebra.toInfinite K q (n + 1) x ∈
      TauCeti.InfiniteTypeAHeckeAlgebra.stage K q (n + 1) := by
    rw [← TauCeti.TypeAHeckeAlgebra.range_toInfinite]
    exact ⟨x, rfl⟩
  have hT := (TauCeti.InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace
    (q := q) (joMarkovParam q a)).map_mul_T hx
  simp only [jonesOcneanuTrace_def, heckeGen_def, map_mul,
    TauCeti.TypeAHeckeAlgebra.toInfinite_strandIncl, TauCeti.TypeAHeckeAlgebra.toInfinite_T,
    Fin.val_last, hT, pow_succ']
  rw [← joLoopFactor_mul_joMarkovParam q a hq ha]
  ring

/-- Negative stabilization rule: multiplying `strandIncl x` by the inverse of the last Hecke
generator multiplies the Jones–Ocneanu trace by `-q⁻¹ a²`. -/
theorem jonesOcneanuTrace_stabilizeInv {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    (n : ℕ) (x : HeckeAlg K q (n + 1)) :
    jonesOcneanuTrace q a (n + 2)
        (TauCeti.TypeAHeckeAlgebra.strandIncl K q (n + 1) x *
          ↑(heckeUnit q (n := n + 2) (Fin.last n))⁻¹) =
      (-(↑q⁻¹ : K) * (a : K) ^ 2) * jonesOcneanuTrace q a (n + 1) x := by
  have hx : TauCeti.TypeAHeckeAlgebra.toInfinite K q (n + 1) x ∈
      TauCeti.InfiniteTypeAHeckeAlgebra.stage K q (n + 1) := by
    rw [← TauCeti.TypeAHeckeAlgebra.range_toInfinite]
    exact ⟨x, rfl⟩
  have hT := (TauCeti.InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace
    (q := q) (joMarkovParam q a)).map_mul_val_inv_unitT hx
  rw [jonesOcneanuTrace_def, jonesOcneanuTrace_def, heckeUnit_def,
    TauCeti.TypeAHeckeAlgebra.val_inv_unitT, map_mul, map_sub, AlgHom.commutes,
    TauCeti.TypeAHeckeAlgebra.toInfinite_strandIncl,
    TauCeti.TypeAHeckeAlgebra.toInfinite_T (n := n + 2), Fin.val_last]
  have hinv : TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace K q (joMarkovParam q a)
      (TauCeti.TypeAHeckeAlgebra.toInfinite K q (n + 1) x *
        (TauCeti.InfiniteTypeAHeckeAlgebra.T q n -
          algebraMap K _ ((q : K) - ↑q⁻¹))) =
      (joMarkovParam q a - ((q : K) - ↑q⁻¹)) *
        TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace K q (joMarkovParam q a)
          (TauCeti.TypeAHeckeAlgebra.toInfinite K q (n + 1) x) := by
    simpa [TauCeti.InfiniteTypeAHeckeAlgebra.val_inv_unitT] using hT
  rw [hinv, pow_succ', ← joLoopFactor_mul_joMarkovParam_sub q a hq ha]
  ring

/-- Uniqueness of the Jones–Ocneanu trace family on finite type-A Hecke algebras. -/
theorem jonesOcneanuTrace_unique {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    (φ : ∀ n, HeckeAlg K q n →ₗ[K] K)
    (h_zero : φ 0 1 = 1)
    (h_incl : ∀ n x, φ (n + 1) (TauCeti.TypeAHeckeAlgebra.strandIncl K q n x) =
      joLoopFactor q a * φ n x)
    (h_comm : ∀ n x y, φ n (x * y) = φ n (y * x))
    (h_markov : ∀ n x,
      φ (n + 2) (TauCeti.TypeAHeckeAlgebra.strandIncl K q (n + 1) x * heckeGen q (Fin.last n)) =
        (-(↑q⁻¹ : K)) * φ (n + 1) x)
    (n : ℕ) (x : HeckeAlg K q n) :
    φ n x = jonesOcneanuTrace q a n x := by
  have hδ : joLoopFactor q a ≠ 0 := div_ne_zero ha hq
  let ψ : ∀ m, HeckeAlg K q m →ₗ[K] K := fun m ↦ ((joLoopFactor q a)⁻¹ ^ m) • φ m
  have heq := TauCeti.TypeAHeckeAlgebra.eq_ocneanuTrace_toInfinite (R := K) (q := q)
    (z := joMarkovParam q a) ψ
    (by simp [ψ, h_zero])
    (fun m y ↦ by
      simp only [ψ, LinearMap.smul_apply, smul_eq_mul, h_incl, pow_succ']
      have hinvδ : (joLoopFactor q a)⁻¹ * joLoopFactor q a = 1 := inv_mul_cancel₀ hδ
      linear_combination ((joLoopFactor q a)⁻¹ ^ m * φ m y) * hinvδ)
    (fun m y z' ↦ by simp only [ψ, LinearMap.smul_apply, smul_eq_mul, h_comm])
    (fun m y ↦ by
      have hm := h_markov m y
      rw [heckeGen_def] at hm
      simp only [ψ, LinearMap.smul_apply, smul_eq_mul, hm, pow_succ']
      have hratio : (joLoopFactor q a)⁻¹ * (-(↑q⁻¹ : K)) = joMarkovParam q a := by
        rw [← joLoopFactor_mul_joMarkovParam q a hq ha, inv_mul_cancel_left₀ hδ]
      rw [← hratio]
      ring)
    n x
  simp only [ψ, LinearMap.smul_apply, smul_eq_mul, inv_pow] at heq
  rw [jonesOcneanuTrace_def, ← heq, mul_inv_cancel_left₀ (pow_ne_zero n hδ)]

/-! #### Rational Function Field `ℚ(q, a)` and Two-Strand Identity Trace -/

/-- The field of two-variable rational functions `ℚ(q, a)`. -/
abbrev RationalFuncQA : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private theorem algebraMap_mvPoly_X_ne_zero (i : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) ℚ) RationalFuncQA (MvPolynomial.X i) ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) RationalFuncQA
  exact MvPolynomial.X_ne_zero i (hinj (h.trans (map_zero _).symm))

/-- The indeterminate `q` as a unit in `RationalFuncQA`. -/
def ratQ : RationalFuncQAˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℚ) RationalFuncQA (MvPolynomial.X 0))
    (algebraMap_mvPoly_X_ne_zero 0)

/-- The indeterminate `a` as a unit in `RationalFuncQA`. -/
def ratA : RationalFuncQAˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℚ) RationalFuncQA (MvPolynomial.X 1))
    (algebraMap_mvPoly_X_ne_zero 1)

private theorem one_sub_ratVar_sq_ne_zero (i : Fin 2) :
    1 - (algebraMap (MvPolynomial (Fin 2) ℚ) RationalFuncQA (MvPolynomial.X i)) ^ 2 ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) RationalFuncQA
  have hp : (1 - MvPolynomial.X i ^ 2 : MvPolynomial (Fin 2) ℚ) = 0 := hinj <| by
    simpa only [map_sub, map_one, map_pow, map_zero] using h
  have hev := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (0 : ℚ)) hp
  simp at hev

/-- In `RationalFuncQA`, `1 - q² ≠ 0`. -/
theorem one_sub_ratQ_sq_ne_zero : 1 - (ratQ : RationalFuncQA) ^ 2 ≠ 0 :=
  one_sub_ratVar_sq_ne_zero 0

/-- In `RationalFuncQA`, `1 - a² ≠ 0`. -/
theorem one_sub_ratA_sq_ne_zero : 1 - (ratA : RationalFuncQA) ^ 2 ≠ 0 :=
  one_sub_ratVar_sq_ne_zero 1

/-- Evaluation of `jonesOcneanuTrace q a 2 1` via the Hecke expansion
`1 = (q - q⁻¹)⁻¹ • (T_0 - T_0⁻¹)` and stabilization rules. -/
theorem jonesOcneanuTrace_two_one {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    jonesOcneanuTrace q a 2 1 = ((1 - (a : K) ^ 2) / (1 - (q : K) ^ 2)) ^ 2 := by
  have hqdiff : (q : K) - ↑q⁻¹ ≠ 0 := by
    intro h0
    apply hq
    simp only [Units.val_inv_eq_inv_val] at h0
    field_simp [q.ne_zero] at h0
    linear_combination -h0
  have h1 : (1 : HeckeAlg K q 2) =
      ((q : K) - ↑q⁻¹)⁻¹ •
        (heckeGen q (n := 2) (0 : Fin 1) - ↑(heckeUnit q (n := 2) (0 : Fin 1))⁻¹) := by
    rw [heckeGen_sub_inv, smul_smul, inv_mul_cancel₀ hqdiff, one_smul]
  have hT0 : heckeGen q (n := 2) (0 : Fin 1) =
      TauCeti.TypeAHeckeAlgebra.strandIncl K q 1 1 * heckeGen q (Fin.last 0) := by
    rw [map_one, one_mul]; rfl
  have hT0inv : (↑(heckeUnit q (n := 2) (0 : Fin 1))⁻¹ : HeckeAlg K q 2) =
      TauCeti.TypeAHeckeAlgebra.strandIncl K q 1 1 *
        ↑(heckeUnit q (n := 2) (Fin.last 0))⁻¹ := by
    rw [map_one, one_mul]; rfl
  calc
    jonesOcneanuTrace q a 2 1
      = ((q : K) - ↑q⁻¹)⁻¹ *
          (jonesOcneanuTrace q a 2 (heckeGen q (n := 2) (0 : Fin 1)) -
            jonesOcneanuTrace q a 2 ↑(heckeUnit q (n := 2) (0 : Fin 1))⁻¹) := by
          conv_lhs => rw [h1]
          simp only [map_smul, map_sub, smul_eq_mul]
    _ = ((q : K) - ↑q⁻¹)⁻¹ *
          ((-(↑q⁻¹ : K)) * jonesOcneanuTrace q a 1 1 -
            (-(↑q⁻¹ : K) * (a : K) ^ 2) * jonesOcneanuTrace q a 1 1) := by
          rw [hT0, jonesOcneanuTrace_stabilize q a hq ha 0 1,
            hT0inv, jonesOcneanuTrace_stabilizeInv q a hq ha 0 1]
    _ = ((1 - (a : K) ^ 2) / (1 - (q : K) ^ 2)) ^ 2 := by
          rw [jonesOcneanuTrace_one_one, joLoopFactor_def]
          simp only [Units.val_inv_eq_inv_val]
          have hq' : -1 + (q : K) ^ 2 ≠ 0 := fun h0 ↦ hq (by linear_combination -h0)
          field_simp [hqdiff, q.ne_zero]
          linear_combination (1 - (a : K) ^ 2) * mul_inv_cancel₀ hq'

/-! #### HOMFLY Polynomial via Jones–Ocneanu Trace -/

/-- Literal writhe-inverted trace formula `(q a⁻¹)^{n(β)} (-a)^{-w(β)} Tr(β)` on Markov braids. -/
def paperHomflyRaw {K : Type*} [Field K] (q a : Kˣ) (β : TauCeti.MarkovBraid) : K :=
  ((q : K) * ↑a⁻¹) ^ (β.predStrands + 1) * (-(a : K)) ^ (-closedBraidWrithe β) *
    jonesOcneanuTrace q a (β.predStrands + 1)
      ↑(heckeOfBraid q (β.predStrands + 1) β.braid)

/-- Defining equation for `paperHomflyRaw`. -/
theorem paperHomflyRaw_def {K : Type*} [Field K] (q a : Kˣ) (β : TauCeti.MarkovBraid) :
    paperHomflyRaw q a β =
      ((q : K) * ↑a⁻¹) ^ (β.predStrands + 1) * (-(a : K)) ^ (-closedBraidWrithe β) *
        jonesOcneanuTrace q a (β.predStrands + 1)
          ↑(heckeOfBraid q (β.predStrands + 1) β.braid) :=
  (rfl)

/-- Writhe-normalized HOMFLY invariant `(q a⁻¹)^{n(β)} (-a)^{w(β)} Tr(β)` on Markov braids. -/
def paperHomfly {K : Type*} [Field K] (q a : Kˣ) (β : TauCeti.MarkovBraid) : K :=
  ((q : K) * ↑a⁻¹) ^ (β.predStrands + 1) * (-(a : K)) ^ (closedBraidWrithe β) *
    jonesOcneanuTrace q a (β.predStrands + 1)
      ↑(heckeOfBraid q (β.predStrands + 1) β.braid)

/-- Defining equation for `paperHomfly`. -/
theorem paperHomfly_def {K : Type*} [Field K] (q a : Kˣ) (β : TauCeti.MarkovBraid) :
    paperHomfly q a β =
      ((q : K) * ↑a⁻¹) ^ (β.predStrands + 1) * (-(a : K)) ^ (closedBraidWrithe β) *
        jonesOcneanuTrace q a (β.predStrands + 1)
          ↑(heckeOfBraid q (β.predStrands + 1) β.braid) :=
  (rfl)

/-- The unadjusted expression `paperHomflyRaw` fails invariance under positive Markov
stabilization on `RationalFuncQA`. -/
theorem paperHomflyRaw_not_markov_invariant :
    TauCeti.MarkovEquiv ⟨0, (1 : BraidGrp 1)⟩ ⟨1, braidGen (n := 2) 0⟩ ∧
      paperHomflyRaw ratQ ratA ⟨0, (1 : BraidGrp 1)⟩ ≠
        paperHomflyRaw ratQ ratA ⟨1, braidGen (n := 2) 0⟩ := by
  refine ⟨by rw [braidGen_def]; exact TauCeti.markovEquiv_sigma_last_one_one.symm, fun heq ↦ ?_⟩
  have h0 : paperHomflyRaw ratQ ratA ⟨0, (1 : BraidGrp 1)⟩ =
      ((ratQ : RationalFuncQA) * ↑ratA⁻¹) * joLoopFactor ratQ ratA := by
    simp [paperHomflyRaw_def]
  have hT : jonesOcneanuTrace ratQ ratA 2 ↑(heckeUnit ratQ (n := 2) (0 : Fin 1)) =
      (-(↑ratQ⁻¹ : RationalFuncQA)) * joLoopFactor ratQ ratA := by
    rw [val_heckeUnit, Subsingleton.elim (0 : Fin 1) (Fin.last 0)]
    have h := jonesOcneanuTrace_stabilize ratQ ratA
      one_sub_ratQ_sq_ne_zero one_sub_ratA_sq_ne_zero 0 (1 : HeckeAlg RationalFuncQA ratQ 1)
    rw [map_one, one_mul, jonesOcneanuTrace_one_one] at h
    exact h
  have h1 : paperHomflyRaw ratQ ratA ⟨1, braidGen (n := 2) 0⟩ =
      ((ratQ : RationalFuncQA) * ↑ratA⁻¹) ^ 2 * (-(↑ratA⁻¹ : RationalFuncQA)) *
        ((-(↑ratQ⁻¹ : RationalFuncQA)) * joLoopFactor ratQ ratA) := by
    rw [paperHomflyRaw_def, closedBraidWrithe_def, heckeOfBraid_braidGen, braidGen_def,
      TauCeti.BraidGroup.exponentSum_sigma, toAdd_ofAdd]
    change ((ratQ : RationalFuncQA) * ↑ratA⁻¹) ^ 2 * (-(ratA : RationalFuncQA)) ^ (-1 : ℤ) *
        jonesOcneanuTrace ratQ ratA 2 ↑(heckeUnit ratQ (n := 2) (0 : Fin 1)) = _
    rw [hT, zpow_neg_one, inv_neg, Units.val_inv_eq_inv_val]
  rw [h0, h1] at heq
  have hδ : joLoopFactor ratQ ratA ≠ 0 :=
    div_ne_zero one_sub_ratA_sq_ne_zero one_sub_ratQ_sq_ne_zero
  simp only [Units.val_inv_eq_inv_val] at heq
  field_simp [hδ, ratQ.ne_zero, ratA.ne_zero] at heq
  exact one_sub_ratA_sq_ne_zero (by linear_combination -heq)

/-- `paperHomfly` is invariant under Markov equivalence of braids. -/
theorem MarkovEquiv.paperHomfly_eq {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    {β γ : TauCeti.MarkovBraid} (h : TauCeti.MarkovEquiv β γ) :
    paperHomfly q a β = paperHomfly q a γ := by
  refine h.induction (motive := fun β γ ↦ paperHomfly q a β = paperHomfly q a γ)
    (fun hmove ↦ ?_) (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih ih' ↦ ih.trans ih')
  cases hmove with
  | @conj n b c =>
    have hw : closedBraidWrithe ⟨n, c * b * c⁻¹⟩ = closedBraidWrithe ⟨n, b⟩ := by
      simp only [closedBraidWrithe_def, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
    have htr : jonesOcneanuTrace q a (n + 1) ↑(heckeOfBraid q (n + 1) (c * b * c⁻¹)) =
        jonesOcneanuTrace q a (n + 1) ↑(heckeOfBraid q (n + 1) b) := by
      simp only [map_mul, map_inv, Units.val_mul]
      rw [jonesOcneanuTrace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    simp only [paperHomfly_def, hw, htr]
  | @stabilize n b =>
    have hstab := jonesOcneanuTrace_stabilize q a hq ha n ↑(heckeOfBraid q (n + 1) b)
    have hbr : (heckeOfBraid q (n + 2)
        (TauCeti.BraidGroup.strandIncl b * braidGen (Fin.last n)) : HeckeAlg K q (n + 2)) =
        TauCeti.TypeAHeckeAlgebra.strandIncl K q (n + 1) ↑(heckeOfBraid q (n + 1) b) *
          heckeGen q (Fin.last n) := by
      simp only [heckeOfBraid, braidGen_def, map_mul, TauCeti.TypeAHeckeAlgebra.braidHom_strandIncl,
        TauCeti.TypeAHeckeAlgebra.braidHom_sigma, Units.val_mul,
        TauCeti.TypeAHeckeAlgebra.val_unitT, heckeGen_def]
    rw [← braidGen_def]
    simp only [paperHomfly_def, closedBraidWrithe_stabilize, hbr, hstab,
      zpow_add_one₀ (neg_ne_zero.mpr a.ne_zero), pow_succ']
    have hcancel : ((q : K) * ↑a⁻¹) * (-(a : K)) * (-(↑q⁻¹ : K)) = 1 := by
      calc
        ((q : K) * ↑a⁻¹) * (-(a : K)) * (-(↑q⁻¹ : K))
          = ((q : K) * ↑q⁻¹) * ((a : K) * ↑a⁻¹) := by ring
        _ = 1 := by rw [q.mul_inv, a.mul_inv, mul_one]
    linear_combination
      (((q : K) * ↑a⁻¹) ^ (n + 1) * (-(a : K)) ^ closedBraidWrithe ⟨n, b⟩ *
        jonesOcneanuTrace q a (n + 1) ↑(heckeOfBraid q (n + 1) b)) * hcancel
  | @stabilizeInv n b =>
    have hstab := jonesOcneanuTrace_stabilizeInv q a hq ha n ↑(heckeOfBraid q (n + 1) b)
    have hbr : (heckeOfBraid q (n + 2)
        (TauCeti.BraidGroup.strandIncl b * (braidGen (Fin.last n))⁻¹) : HeckeAlg K q (n + 2)) =
        TauCeti.TypeAHeckeAlgebra.strandIncl K q (n + 1) ↑(heckeOfBraid q (n + 1) b) *
          ↑(heckeUnit q (n := n + 2) (Fin.last n))⁻¹ := by
      simp only [heckeOfBraid, braidGen_def, heckeUnit_def, map_mul, map_inv,
        TauCeti.TypeAHeckeAlgebra.braidHom_strandIncl,
        TauCeti.TypeAHeckeAlgebra.braidHom_sigma, Units.val_mul]
    rw [← braidGen_def]
    simp only [paperHomfly_def, closedBraidWrithe_stabilizeInv, hbr, hstab,
      zpow_sub_one₀ (neg_ne_zero.mpr a.ne_zero), pow_succ']
    have hcancel : ((q : K) * ↑a⁻¹) * (-(a : K))⁻¹ * (-(↑q⁻¹ : K) * (a : K) ^ 2) = 1 := by
      rw [inv_neg]
      calc
        ((q : K) * ↑a⁻¹) * (-(a : K)⁻¹) * (-(↑q⁻¹ : K) * (a : K) ^ 2)
          = ((q : K) * ↑q⁻¹) * ((a : K) * ↑a⁻¹) * ((a : K) * (a : K)⁻¹) := by
              simp only [Units.val_inv_eq_inv_val]; ring
        _ = 1 := by rw [q.mul_inv, a.mul_inv, mul_inv_cancel₀ a.ne_zero, mul_one, mul_one]
    linear_combination
      (((q : K) * ↑a⁻¹) ^ (n + 1) * (-(a : K)) ^ closedBraidWrithe ⟨n, b⟩ *
        jonesOcneanuTrace q a (n + 1) ↑(heckeOfBraid q (n + 1) b)) * hcancel

/-- On any `1`-strand braid (presenting the unknot), `paperHomfly` evaluates to
`((q : K) * ↑a⁻¹) * joLoopFactor q a`. -/
theorem paperHomfly_one_strand {K : Type*} [Field K] (q a : Kˣ) (b : BraidGrp 1) :
    paperHomfly q a ⟨0, b⟩ = ((q : K) * ↑a⁻¹) * joLoopFactor q a := by
  rw [TauCeti.BraidGroup.eq_one_of_le_one le_rfl b]
  simp [paperHomfly_def]

/-- Oriented HOMFLY skein relation satisfied by `paperHomfly`. -/
theorem paperHomfly_skein {K : Type*} [Field K] (q a : Kˣ) {n : ℕ}
    (b c : BraidGrp (n + 1)) (i : Fin n) :
    (-(↑a⁻¹ : K)) * paperHomfly q a ⟨n, b * braidGen (n := n + 1) i * c⟩ -
        (-(a : K)) * paperHomfly q a ⟨n, b * (braidGen (n := n + 1) i)⁻¹ * c⟩ =
      ((q : K) - ↑q⁻¹) * paperHomfly q a ⟨n, b * c⟩ := by
  have hrel :
      (heckeOfBraid q (n + 1) b : HeckeAlg K q (n + 1)) * heckeGen q (n := n + 1) i *
          (heckeOfBraid q (n + 1) c : HeckeAlg K q (n + 1)) -
        (heckeOfBraid q (n + 1) b : HeckeAlg K q (n + 1)) *
          ↑(heckeUnit q (n := n + 1) i)⁻¹ *
          (heckeOfBraid q (n + 1) c : HeckeAlg K q (n + 1)) =
      ((q : K) - ↑q⁻¹) •
        ((heckeOfBraid q (n + 1) b : HeckeAlg K q (n + 1)) *
          (heckeOfBraid q (n + 1) c : HeckeAlg K q (n + 1))) := by
    rw [← sub_mul, ← mul_sub, heckeGen_sub_inv, mul_smul_comm, smul_mul_assoc, mul_one]
  have htr := congrArg (jonesOcneanuTrace q a (n + 1)) hrel
  simp only [map_sub, map_smul, smul_eq_mul] at htr
  have hwpos : closedBraidWrithe ⟨n, b * braidGen (n := n + 1) i * c⟩ =
      closedBraidWrithe ⟨n, b * c⟩ + 1 := by
    simp only [closedBraidWrithe_def, braidGen_def, map_mul,
      TauCeti.BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_ofAdd]
    ring
  have hwneg : closedBraidWrithe ⟨n, b * (braidGen (n := n + 1) i)⁻¹ * c⟩ =
      closedBraidWrithe ⟨n, b * c⟩ - 1 := by
    simp only [closedBraidWrithe_def, braidGen_def, map_mul, map_inv,
      TauCeti.BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    ring
  have hneg_a : (-(a : K)) ≠ 0 := neg_ne_zero.mpr a.ne_zero
  simp only [paperHomfly_def, hwpos, hwneg, zpow_add_one₀ hneg_a, zpow_sub_one₀ hneg_a,
    map_mul, map_inv, heckeOfBraid_braidGen, val_heckeUnit, Units.val_mul]
  have hpa : (-(↑a⁻¹ : K)) * (-(a : K)) = 1 := by rw [neg_mul_neg, a.inv_mul]
  have hna : (-(a : K)) * (-(a : K))⁻¹ = 1 := mul_inv_cancel₀ hneg_a
  set S : K := ((q : K) * ↑a⁻¹) ^ (n + 1) * (-(a : K)) ^ closedBraidWrithe ⟨n, b * c⟩
  linear_combination S * htr +
    S * jonesOcneanuTrace q a (n + 1)
      (↑(heckeOfBraid q (n + 1) b) * heckeGen q (n := n + 1) i *
        ↑(heckeOfBraid q (n + 1) c)) * hpa -
    S * jonesOcneanuTrace q a (n + 1)
      (↑(heckeOfBraid q (n + 1) b) * ↑(heckeUnit q (n := n + 1) i)⁻¹ *
        ↑(heckeOfBraid q (n + 1) c)) * hna

/-- Agreement of `paperHomfly` with the specialization `z ↦ q - q⁻¹`, `a ↦ -a⁻¹` of the
canonical two-variable HOMFLY polynomial `TauCeti.MarkovBraid.homfly`. -/
theorem paperHomfly_eq_eval₂_homfly {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    (u v : Kˣ) (hu : (u : K) = (q : K) - ↑q⁻¹) (hv : (v : K) = (a : K) - ↑a⁻¹)
    (β : TauCeti.MarkovBraid) :
    paperHomfly q a β =
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id K) u) (-a⁻¹) (β.homfly K) := by
  let G : TauCeti.MarkovBraid → K := fun γ ↦
    LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id K) u) (-a⁻¹) (γ.homfly K)
  let d : K := ((q : K) * ↑a⁻¹) * joLoopFactor q a
  have hUnknot :
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id K) u) (-a⁻¹)
          (TauCeti.KnotTheory.homflyUnknot K) = d := by
    rw [TauCeti.KnotTheory.homflyUnknot_def, map_mul, map_sub, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    simp only [zpow_one, zpow_neg_one, inv_neg, inv_inv, Units.val_neg, Units.val_inv_eq_inv_val]
    have hsub : (-(a : K)⁻¹ - -(a : K)) = (v : K) := by
      rw [hv, Units.val_inv_eq_inv_val]
      ring
    rw [hsub]
    dsimp [d]
    rw [joLoopFactor_def]
    simp only [Units.val_inv_eq_inv_val]
    rw [hv]
    have hq' : -1 + (q : K) ^ 2 ≠ 0 := fun h0 ↦ hq (by linear_combination -h0)
    have hune : (q : K) - (↑q : K)⁻¹ ≠ 0 := by
      simpa only [Units.val_inv_eq_inv_val, hu] using u.ne_zero
    rw [hu]
    simp only [Units.val_inv_eq_inv_val]
    field_simp [hune, q.ne_zero, a.ne_zero]
    linear_combination (1 - (a : K) ^ 2) * mul_inv_cancel₀ hq'
  have hFι : ∀ n (b : BraidGrp (n + 1)),
      paperHomfly q a ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ = d • paperHomfly q a ⟨n, b⟩ := by
    intro n b
    change paperHomfly q a ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ =
      d * paperHomfly q a ⟨n, b⟩
    rw [paperHomfly_def, paperHomfly_def, closedBraidWrithe_strandIncl]
    dsimp [d, heckeOfBraid]
    rw [TauCeti.TypeAHeckeAlgebra.braidHom_strandIncl, jonesOcneanuTrace_strandIncl, pow_succ']
    ring
  have hGι : ∀ n (b : BraidGrp (n + 1)),
      G ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ = d • G ⟨n, b⟩ := by
    intro n b
    dsimp [G]
    rw [TauCeti.MarkovBraid.homfly_strandIncl, map_mul, hUnknot]
  have hFs : ∀ n (c : BraidGrp (n + 1)) (i : Fin n),
      ((-a⁻¹ : Kˣ) : K) • paperHomfly q a ⟨n, TauCeti.BraidGroup.sigma (n := n + 1) i * c⟩ -
          (↑(-a⁻¹ : Kˣ)⁻¹ : K) •
            paperHomfly q a ⟨n, (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
        ((q : K) - ↑q⁻¹) • paperHomfly q a ⟨n, c⟩ := by
    intro n c i
    have hs := paperHomfly_skein q a (n := n) 1 c i
    simp only [braidGen_def, one_mul] at hs
    simpa only [smul_eq_mul, inv_neg, inv_inv, Units.val_neg, Units.val_inv_eq_inv_val] using hs
  have hGs : ∀ n (c : BraidGrp (n + 1)) (i : Fin n),
      ((-a⁻¹ : Kˣ) : K) • G ⟨n, TauCeti.BraidGroup.sigma (n := n + 1) i * c⟩ -
          (↑(-a⁻¹ : Kˣ)⁻¹ : K) •
            G ⟨n, (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
        ((q : K) - ↑q⁻¹) • G ⟨n, c⟩ := by
    intro n c i
    have hs := congrArg (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id K) u) (-a⁻¹))
      (TauCeti.MarkovBraid.homfly_skein (K := K) 1 c i)
    simp only [one_mul, map_sub, map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C,
      zpow_one, zpow_neg_one, hu] at hs
    simpa only [G, smul_eq_mul, Units.val_inv_eq_inv_val] using hs
  have h₁ : paperHomfly q a ⟨0, 1⟩ = G ⟨0, 1⟩ := by
    rw [paperHomfly_one_strand]
    dsimp [G]
    rw [TauCeti.MarkovBraid.homfly_one, pow_one, hUnknot]
  have heq := TauCeti.MarkovBraid.eq_of_skein (-a⁻¹) ((q : K) - ↑q⁻¹) d
    (fun _ _ h ↦ MarkovEquiv.paperHomfly_eq q a hq ha h)
    (fun _ _ h ↦ by dsimp [G]; rw [h.homfly_eq K])
    hFs hGs hFι hGι h₁
  exact congrFun heq β

/-- Link-diagram HOMFLY polynomial (Definition 2.18), defined on any nonempty planar oriented
PD-code by applying Alexander's theorem (`exists_reidemeisterEquiv_markovBraid_closure`) and
evaluating `paperHomfly`. -/
def linkHomfly {K : Type*} [Field K] (q a : Kˣ) {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) (hPos : 0 < D.toPDCode.componentCount) : K :=
  KnotTheory.markovInvariantDescent (paperHomfly q a) D hPlan hPos

/-- By Markov's theorem (`KnotTheory.markovInvariantDescent_eq_of_reidemeisterEquiv`) and
Markov invariance of `paperHomfly`, `linkHomfly` is invariant under Reidemeister equivalence of
nonempty planar oriented PD-codes whenever `1 - q² ≠ 0` and `1 - a² ≠ 0`. -/
theorem linkHomfly_eq_of_reidemeisterEquiv {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    {m₁ m₂ : ℕ} {D₁ : TauCeti.OrientedPDCode m₁} {D₂ : TauCeti.OrientedPDCode m₂}
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPos₁ : 0 < D₁.toPDCode.componentCount)
    (hPlan₂ : D₂.toPDCode.IsPlanar) (hPos₂ : 0 < D₂.toPDCode.componentCount)
    (h : TauCeti.OrientedPDCode.ReidemeisterEquiv D₁ D₂) :
    linkHomfly q a D₁ hPlan₁ hPos₁ = linkHomfly q a D₂ hPlan₂ hPos₂ :=
  KnotTheory.markovInvariantDescent_eq_of_reidemeisterEquiv (paperHomfly q a)
    (fun hm ↦ MarkovEquiv.paperHomfly_eq q a hq ha hm) hPlan₁ hPos₁ hPlan₂ hPos₂ h

/-- Evaluating `linkHomfly` on the oriented closure of a nonempty braid word `w : BraidWord (n + 1)`
recovers `paperHomfly q a ⟨n, w.toBraid⟩`. -/
theorem linkHomfly_closure_eq {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0)
    {n : ℕ} (w : TauCeti.BraidWord (n + 1)) :
    linkHomfly q a (braidWordClosure w) (KnotTheory.isPlanar_braidWord_closure w)
        (TauCeti.BraidWord.componentCount_closure_pos w) =
      paperHomfly q a ⟨n, w.toBraid⟩ :=
  KnotTheory.markovInvariantDescent_closure_eq (paperHomfly q a)
    (fun hm ↦ MarkovEquiv.paperHomfly_eq q a hq ha hm) w

end Papers.arxiv_2202_06118
