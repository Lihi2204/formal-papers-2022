module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import Papers.arxiv_2210_00086.Defs

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import PaperLib.NumberTheory.Cyclotomic.Evaluation

import all Papers.arxiv_2210_00086.Defs

/-!
# Polynomial-Time Certificate Verification for Algebraic Equations with Exponents (§3, Lemma 3.1)

This module formalizes Lemma 3.1 (`le:check-sol`, `main.tex`,
lines 515–548) and its denominator-clearing, sparse-polynomial, and `NP`-membership interfaces:

1. **Denominator clearing (`clearDenomSystem`, `clearDenomEq`)**: multiplying the `i`-th equation
   of `E : ExpSystem s k` by `eqDenomProd E i` yields an equivalent integer-coefficient system with
   `eqDenomProd E i < 2 ^ uniformSize E`,
   `uniformSize (clearDenomSystem E) ≤ 2 * uniformSize E ^ 2`,
   and preservation of solutions, blocks, gaps, clusters, and maximum spans.
2. **Exponent shifting and sparse integer polynomials (`shiftedEvalPoly`)**: shifting exponents by
   `minExp z` converts the `i`-th equation at `z : Fin k → ℤ` into an integer polynomial
   `shiftedEvalPoly E i z : ℤ[X]` whose vanishing at `E.base i` (equivalently divisibility by
   `TauCeti.primitiveMinpoly (E.base i)`) characterizes `E.IsSolution z`, with explicit bounds on
   sparsity, degree, and coefficient bit-length.
3. **Polynomial-time certificate verification (`expSystemVerifyCert`) and `InNP` criteria**:
   combining an unconditional polynomial Weil-height lower bound under standard Lean axioms for
   nontorsion algebraic numbers, lacunary cluster splitting, cyclotomic exponent reduction for roots
   of unity, and exact integer-polynomial division yields a polynomial-time verifier
   `expSystemVerifyCert` and ready-to-use `Computability.InNP` membership theorems.
-/

public section

namespace Papers.arxiv_2210_00086

open Computability NumberField Polynomial PaperLib.NumberField PaperLib.Polynomial
open scoped IntermediateField

/-! ### Section 1: Denominator Clearing (`clearDenomSystem` / `clearDenomEq`) -/

/-- Product of all coordinate denominators appearing in the `i`-th equation of `E`. -/
@[expose] noncomputable def eqDenomProd {s k : ℕ} (E : ExpSystem s k) (i : Fin s) : ℕ :=
  (∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base i)).natDegree, (E.lhsCoord i j h).den) *
    (∏ h : Fin (minpoly ℚ (E.base i)).natDegree, (E.rhsCoord i h).den)

theorem eqDenomProd_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    eqDenomProd E i =
      (∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base i)).natDegree, (E.lhsCoord i j h).den) *
        (∏ h : Fin (minpoly ℚ (E.base i)).natDegree, (E.rhsCoord i h).den) := rfl

theorem eqDenomProd_pos {s k : ℕ} (E : ExpSystem s k) (i : Fin s) : 0 < eqDenomProd E i :=
  Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.pos _)
    (Finset.prod_pos fun _ _ ↦ Rat.pos _)

theorem one_le_eqDenomProd {s k : ℕ} (E : ExpSystem s k) (i : Fin s) : 1 ≤ eqDenomProd E i :=
  eqDenomProd_pos E i

theorem eqDenomProd_eq_one_of_hasIntCoeffs {s k : ℕ} {E : ExpSystem s k} (hE : E.HasIntCoeffs)
    (i : Fin s) : eqDenomProd E i = 1 := by
  rcases hE with ⟨hl, hr⟩; simp [eqDenomProd_def, hl, hr]

private lemma den_le_two_rpow_ratBitSize (r : ℚ) : (r.den : ℝ) ≤ (2 : ℝ) ^ ratBitSize r := by
  have hd_pos : (0 : ℝ) < (r.den : ℝ) + 1 := by positivity
  have hn_ge : (1 : ℝ) ≤ (r.num.natAbs : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 _
  have hl1 : 0 ≤ Real.logb 2 ((r.num.natAbs : ℝ) + 1) := Real.logb_nonneg (by norm_num) hn_ge
  calc (r.den : ℝ) ≤ (r.den : ℝ) + 1 := by linarith
    _ = (2 : ℝ) ^ Real.logb 2 ((r.den : ℝ) + 1) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
    _ ≤ (2 : ℝ) ^ ratBitSize r :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [ratBitSize_def]; linarith)

private lemma eq_bitSize_le_fixedBaseSize {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
      (∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) ≤
      fixedBaseSize E := by
  rw [fixedBaseSize_def]
  refine Finset.single_le_sum
    (f := fun i' : Fin s ↦
      (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i')).natDegree, ratBitSize (E.lhsCoord i' j h)) +
        ∑ h : Fin (minpoly ℚ (E.base i')).natDegree, ratBitSize (E.rhsCoord i' h))
    (fun i' _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        zero_le_one.trans (one_le_ratBitSize _))
      (Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)))
    (Finset.mem_univ i)

private lemma lhsCoord_ratBitSize_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k)
    (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    ratBitSize (E.lhsCoord i j h) ≤ fixedBaseSize E := by
  have h1 : ratBitSize (E.lhsCoord i j h) ≤
      ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h') :=
    Finset.single_le_sum (f := fun h' ↦ ratBitSize (E.lhsCoord i j h'))
      (fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)) (Finset.mem_univ h)
  have h2 : (∑ h' : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h')) ≤
      ∑ j' : Fin k, ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j' h') :=
    Finset.single_le_sum
      (f := fun j' : Fin k ↦
        ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j' h'))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _))
      (Finset.mem_univ j)
  have h3 : 0 ≤ ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h') :=
    Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)
  linarith [eq_bitSize_le_fixedBaseSize E i]

private lemma rhsCoord_ratBitSize_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    ratBitSize (E.rhsCoord i h) ≤ fixedBaseSize E := by
  have h1 : ratBitSize (E.rhsCoord i h) ≤
      ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h') :=
    Finset.single_le_sum (f := fun h' ↦ ratBitSize (E.rhsCoord i h'))
      (fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)) (Finset.mem_univ h)
  have h2 : 0 ≤ ∑ j' : Fin k, ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree,
      ratBitSize (E.lhsCoord i j' h') :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)
  linarith [eq_bitSize_le_fixedBaseSize E i]

theorem eqDenomProd_le_two_rpow_fixedBaseSize {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    (eqDenomProd E i : ℝ) ≤ (2 : ℝ) ^ fixedBaseSize E := by
  have hlhs : (∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base i)).natDegree,
      ((E.lhsCoord i j h).den : ℝ)) ≤
      (2 : ℝ) ^ (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        ratBitSize (E.lhsCoord i j h)) := by
    calc _ ≤ ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base i)).natDegree,
            (2 : ℝ) ^ ratBitSize (E.lhsCoord i j h) := by
          gcongr with j _ h _; exact den_le_two_rpow_ratBitSize _
      _ = ∏ j : Fin k, (2 : ℝ) ^ (∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
            ratBitSize (E.lhsCoord i j h)) :=
          Finset.prod_congr rfl fun _ _ ↦ (Real.rpow_sum_of_pos two_pos _ _).symm
      _ = _ := (Real.rpow_sum_of_pos two_pos _ _).symm
  have hrhs : (∏ h : Fin (minpoly ℚ (E.base i)).natDegree, ((E.rhsCoord i h).den : ℝ)) ≤
      (2 : ℝ) ^ (∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) := by
    calc _ ≤ ∏ h : Fin (minpoly ℚ (E.base i)).natDegree, (2 : ℝ) ^ ratBitSize (E.rhsCoord i h) := by
          gcongr with h _; exact den_le_two_rpow_ratBitSize _
      _ = _ := (Real.rpow_sum_of_pos two_pos _ _).symm
  rw [eqDenomProd_def, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  rw [show (∏ j : Fin k, ((∏ h : Fin (minpoly ℚ (E.base i)).natDegree,
      (E.lhsCoord i j h).den : ℕ) : ℝ)) =
      ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base i)).natDegree, ((E.lhsCoord i j h).den : ℝ) from
    Finset.prod_congr rfl fun _ _ ↦ Nat.cast_prod _ _]
  have hhl_nn : 0 ≤ ∏ j : Fin k, ∏ h : Fin (minpoly ℚ (E.base i)).natDegree,
      ((E.lhsCoord i j h).den : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hhr_nn : 0 ≤ ∏ h : Fin (minpoly ℚ (E.base i)).natDegree, ((E.rhsCoord i h).den : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc _ ≤ (2 : ℝ) ^ (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
            ratBitSize (E.lhsCoord i j h)) *
          (2 : ℝ) ^ (∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) :=
        mul_le_mul hlhs hrhs hhr_nn (by positivity)
    _ = _ := (Real.rpow_add two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ fixedBaseSize E :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (eq_bitSize_le_fixedBaseSize E i)

private lemma two_le_basePolyBitSize (α : AlgebraicClosure ℚ) : 2 ≤ basePolyBitSize α := by
  have hd : 1 ≤ (TauCeti.primitiveMinpoly α).natDegree := by
    rw [TauCeti.natDegree_primitiveMinpoly]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hsum : (((TauCeti.primitiveMinpoly α).natDegree + 1 : ℕ) : ℝ) ≤ basePolyBitSize α := by
    rw [basePolyBitSize_def]
    calc (((TauCeti.primitiveMinpoly α).natDegree + 1 : ℕ) : ℝ)
        = ∑ _ ∈ Finset.range ((TauCeti.primitiveMinpoly α).natDegree + 1), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
          have hnn : (0 : ℝ) ≤ ((TauCeti.primitiveMinpoly α).coeff j).natAbs := Nat.cast_nonneg _
          calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
            _ ≤ _ := (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr (by linarith)
  have h2 : (2 : ℝ) ≤ (((TauCeti.primitiveMinpoly α).natDegree + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ (TauCeti.primitiveMinpoly α).natDegree + 1)
  linarith

theorem fixedBaseSize_add_two_le_uniformSize {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    fixedBaseSize E + 2 ≤ uniformSize E := by
  have hi : basePolyBitSize (E.base i) ≤ ∑ i' : Fin s, basePolyBitSize (E.base i') :=
    Finset.single_le_sum (f := fun i' : Fin s ↦ basePolyBitSize (E.base i'))
      (fun i' _ ↦ le_trans (by norm_num : (0 : ℝ) ≤ 2) (two_le_basePolyBitSize (E.base i')))
      (Finset.mem_univ i)
  linarith [uniformSize_def E, two_le_basePolyBitSize (E.base i)]

/-- The denominator product `eqDenomProd E i` is strictly bounded by `2 ^ uniformSize E`
(`main.tex:528–529`). -/
theorem eqDenomProd_lt_two_rpow_uniformSize {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    (eqDenomProd E i : ℝ) < (2 : ℝ) ^ uniformSize E :=
  (eqDenomProd_le_two_rpow_fixedBaseSize E i).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by linarith [fixedBaseSize_add_two_le_uniformSize E i]))

/-- Denominator-cleared system obtained by multiplying each equation `i` of `E` by
`eqDenomProd E i` (`main.tex:528–531`). -/
@[expose] noncomputable def clearDenomSystem {s k : ℕ} (E : ExpSystem s k) : ExpSystem s k where
  base := E.base
  base_ne_zero := E.base_ne_zero
  base_ne_one := E.base_ne_one
  lhsCoord i j h := (eqDenomProd E i : ℚ) * E.lhsCoord i j h
  rhsCoord i h := (eqDenomProd E i : ℚ) * E.rhsCoord i h

/-- Denominator-cleared single algebraic equation with exponents (`s = 1`). -/
noncomputable abbrev clearDenomEq {k : ℕ} (E : ExpEquation k) : ExpEquation k :=
  clearDenomSystem E

@[simp]
theorem clearDenomSystem_base {s k : ℕ} (E : ExpSystem s k) :
    (clearDenomSystem E).base = E.base := rfl

@[simp]
theorem clearDenomSystem_baseDeg {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    (clearDenomSystem E).baseDeg i = E.baseDeg i := rfl

private lemma rat_mul_eq_intCast_of_den_dvd {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    ∃ m : ℕ, (D : ℚ) * q = ((m * q.num : ℤ) : ℚ) ∧ D = q.den * m := by
  rcases h with ⟨m, rfl⟩
  refine ⟨m, ?_, rfl⟩
  have hmul : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  calc ((q.den * m : ℕ) : ℚ) * q = (m : ℚ) * ((q.den : ℚ) * q) := by push_cast; ring
    _ = ((m * q.num : ℤ) : ℚ) := by rw [hmul]; push_cast; ring

private lemma lhs_den_dvd_eqDenomProd {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k)
    (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    (E.lhsCoord i j h).den ∣ eqDenomProd E i := by
  rw [eqDenomProd_def]
  exact dvd_mul_of_dvd_left
    (dvd_trans (Finset.dvd_prod_of_mem (fun h' ↦ (E.lhsCoord i j h').den) (Finset.mem_univ h))
      (Finset.dvd_prod_of_mem
        (fun j' ↦ ∏ h' : Fin (minpoly ℚ (E.base i)).natDegree, (E.lhsCoord i j' h').den)
        (Finset.mem_univ j))) _

private lemma rhs_den_dvd_eqDenomProd {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    (E.rhsCoord i h).den ∣ eqDenomProd E i := by
  rw [eqDenomProd_def]
  exact dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun h' ↦ (E.rhsCoord i h').den) (Finset.mem_univ h)) _

/-- Clearing denominators produces an integer-coefficient system (`HasIntCoeffs`). -/
theorem clearDenomSystem_hasIntCoeffs {s k : ℕ} (E : ExpSystem s k) :
    (clearDenomSystem E).HasIntCoeffs := by
  rw [ExpSystem.hasIntCoeffs_iff]
  refine ⟨fun i j h ↦ ?_, fun i h ↦ ?_⟩
  · obtain ⟨m, hm, _⟩ := rat_mul_eq_intCast_of_den_dvd (lhs_den_dvd_eqDenomProd E i j h)
    change ((eqDenomProd E i : ℚ) * E.lhsCoord i j h).den = 1; rw [hm, Rat.den_intCast]
  · obtain ⟨m, hm, _⟩ := rat_mul_eq_intCast_of_den_dvd (rhs_den_dvd_eqDenomProd E i h)
    change ((eqDenomProd E i : ℚ) * E.rhsCoord i h).den = 1; rw [hm, Rat.den_intCast]

@[simp]
theorem clearDenomSystem_lhsCoeff {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k) :
    (clearDenomSystem E).lhsCoeff i j =
      (eqDenomProd E i : AlgebraicClosure ℚ) * E.lhsCoeff i j := by
  simp only [ExpSystem.lhsCoeff_def, clearDenomSystem, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

@[simp]
theorem clearDenomSystem_rhsCoeff {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    (clearDenomSystem E).rhsCoeff i =
      (eqDenomProd E i : AlgebraicClosure ℚ) * E.rhsCoeff i := by
  simp only [ExpSystem.rhsCoeff_def, clearDenomSystem, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- `clearDenomSystem E` has the exact same integer solutions as `E`. -/
theorem clearDenomSystem_isSolution_iff {s k : ℕ} (E : ExpSystem s k) (z : Fin k → ℤ) :
    (clearDenomSystem E).IsSolution z ↔ E.IsSolution z := by
  rw [ExpSystem.isSolution_iff, ExpSystem.isSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hD : (eqDenomProd E i : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eqDenomProd_pos E i).ne'
  simp only [clearDenomSystem_lhsCoeff, clearDenomSystem_rhsCoeff, clearDenomSystem_base]
  rw [show (∑ j : Fin k, ((eqDenomProd E i : AlgebraicClosure ℚ) * E.lhsCoeff i j) *
      (E.base i) ^ z j) =
      (eqDenomProd E i : AlgebraicClosure ℚ) * ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ z j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_right_inj' hD]

@[simp]
theorem clearDenomSystem_hasSolution_iff {s k : ℕ} (E : ExpSystem s k) :
    (clearDenomSystem E).HasSolution ↔ E.HasSolution := by
  rw [ExpSystem.hasSolution_iff, ExpSystem.hasSolution_iff]
  exact exists_congr (clearDenomSystem_isSolution_iff E)

@[simp]
theorem clearDenomSystem_isHomogeneous_iff {s k : ℕ} (E : ExpSystem s k) :
    (clearDenomSystem E).IsHomogeneous ↔ E.IsHomogeneous := by
  rw [ExpSystem.isHomogeneous_iff, ExpSystem.isHomogeneous_iff]
  refine forall_congr' fun i ↦ ?_
  have hD : (eqDenomProd E i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenomProd_pos E i).ne'
  simp only [funext_iff, Pi.zero_apply]
  refine forall_congr' fun h ↦ ?_
  change (eqDenomProd E i : ℚ) * E.rhsCoord i h = 0 ↔ E.rhsCoord i h = 0
  rw [mul_eq_zero, or_iff_right hD]

@[simp]
theorem clearDenomSystem_isNontrivialVar_iff {s k : ℕ} (E : ExpSystem s k) :
    (clearDenomSystem E).IsNontrivialVar ↔ E.IsNontrivialVar := by
  rw [ExpSystem.isNontrivialVar_iff, ExpSystem.isNontrivialVar_iff]
  refine forall_congr' fun j ↦ exists_congr fun i ↦ ?_
  have hD : (eqDenomProd E i : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eqDenomProd_pos E i).ne'
  simp [hD]

@[simp]
theorem clearDenomSystem_isPureNonROU_iff {s k : ℕ} (E : ExpSystem s k) :
    (clearDenomSystem E).IsPureNonROU ↔ E.IsPureNonROU := Iff.rfl

@[simp]
theorem clearDenomSystem_isSplitROU_iff {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    (clearDenomSystem E).IsSplitROU t ↔ E.IsSplitROU t := Iff.rfl

@[simp]
theorem clearDenomEq_isZeroSubsum_iff {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (I : Finset (Fin k)) :
    (clearDenomEq E).IsZeroSubsum x I ↔ E.IsZeroSubsum x I := by
  rw [ExpEquation.isZeroSubsum_iff, ExpEquation.isZeroSubsum_iff]
  have hD : (eqDenomProd E 0 : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eqDenomProd_pos E 0).ne'
  simp only [clearDenomSystem_lhsCoeff, clearDenomSystem_base]
  rw [show (∑ i ∈ I, ((eqDenomProd E 0 : AlgebraicClosure ℚ) * E.lhsCoeff 0 i) *
      (E.base 0) ^ x i) =
      (eqDenomProd E 0 : AlgebraicClosure ℚ) * ∑ i ∈ I, E.lhsCoeff 0 i * (E.base 0) ^ x i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_eq_zero, or_iff_right hD]

@[simp]
theorem clearDenomEq_isBlock_iff {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (I : Finset (Fin k)) :
    (clearDenomEq E).IsBlock x I ↔ E.IsBlock x I := by
  simp only [ExpEquation.isBlock_iff, clearDenomEq_isZeroSubsum_iff]

@[simp]
theorem clearDenomEq_isBlockStructure_iff {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (ℬ : Finset (Finset (Fin k))) :
    (clearDenomEq E).IsBlockStructure x ℬ ↔ E.IsBlockStructure x ℬ := by
  simp only [ExpEquation.isBlockStructure_iff, clearDenomEq_isBlock_iff]

@[simp]
theorem maxSpanEq_clearDenomEq {k : ℕ} (E : ExpEquation k) :
    maxSpanEq (clearDenomEq E) = maxSpanEq E := by
  rw [maxSpanEq_def, maxSpanEq_def]; congr 1; ext n
  simp only [Set.mem_ofPred_eq, clearDenomSystem_isSolution_iff, clearDenomEq_isBlock_iff]

@[simp]
theorem clearDenomEq_isGapBound_iff {k : ℕ} (E : ExpEquation k) (n : ℕ) :
    (clearDenomEq E).IsGapBound n ↔ E.IsGapBound n := by
  simp only [ExpEquation.isGapBound_iff, clearDenomSystem_isSolution_iff,
    clearDenomEq_isBlockStructure_iff]

@[simp]
theorem gapEq_clearDenomEq {k : ℕ} (E : ExpEquation k) :
    gapEq (clearDenomEq E) = gapEq E := by simp [gapEq_def]

@[simp]
theorem clearDenomSystem_isZeroSubsum_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) :
    (clearDenomSystem E).IsZeroSubsum x J ↔ E.IsZeroSubsum x J := by
  rw [ExpSystem.isZeroSubsum_iff, ExpSystem.isZeroSubsum_iff]
  refine forall_congr' fun i ↦ ?_
  have hD : (eqDenomProd E i : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eqDenomProd_pos E i).ne'
  simp only [clearDenomSystem_lhsCoeff, clearDenomSystem_base]
  rw [show (∑ j ∈ J, ((eqDenomProd E i : AlgebraicClosure ℚ) * E.lhsCoeff i j) *
      (E.base i) ^ x j) =
      (eqDenomProd E i : AlgebraicClosure ℚ) * ∑ j ∈ J, E.lhsCoeff i j * (E.base i) ^ x j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_eq_zero, or_iff_right hD]

@[simp]
theorem clearDenomSystem_isCluster_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) :
    (clearDenomSystem E).IsCluster x J ↔ E.IsCluster x J := by
  simp only [ExpSystem.isCluster_iff, clearDenomSystem_isZeroSubsum_iff]

@[simp]
theorem clearDenomSystem_isClusterStructure_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (𝒥 : Finset (Finset (Fin k))) :
    (clearDenomSystem E).IsClusterStructure x 𝒥 ↔ E.IsClusterStructure x 𝒥 := by
  simp only [ExpSystem.isClusterStructure_iff, clearDenomSystem_isCluster_iff]

@[simp]
theorem maxSpanSys_clearDenomSystem {s k : ℕ} (E : ExpSystem s k) :
    maxSpanSys (clearDenomSystem E) = maxSpanSys E := by
  rw [maxSpanSys_def, maxSpanSys_def]; congr 1; ext n
  simp only [Set.mem_ofPred_eq, clearDenomSystem_isSolution_iff, clearDenomSystem_isCluster_iff]

private lemma ratBitSize_mul_of_den_dvd {D : ℕ} (hD : 1 ≤ D) {q : ℚ} (hdvd : q.den ∣ D) :
    ratBitSize ((D : ℚ) * q) ≤ Real.logb 2 (D : ℝ) + ratBitSize q := by
  obtain ⟨m, hm, hDm⟩ := rat_mul_eq_intCast_of_den_dvd hdvd
  rw [hm, ratBitSize_def, Rat.num_intCast, Rat.den_intCast, Int.natAbs_mul, Int.natAbs_natCast]
  have hm_le : m ≤ D := by have := q.pos; nlinarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hmR : (m : ℝ) ≤ D := by exact_mod_cast hm_le
  have hprod : ((m * q.num.natAbs : ℕ) : ℝ) + 1 ≤ (D : ℝ) * ((q.num.natAbs : ℝ) + 1) := by
    push_cast
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hnn : (0 : ℝ) ≤ q.num.natAbs := Nat.cast_nonneg _
    nlinarith
  have hlog_num : Real.logb 2 (((m * q.num.natAbs : ℕ) : ℝ) + 1) ≤
      Real.logb 2 (D : ℝ) + Real.logb 2 ((q.num.natAbs : ℝ) + 1) := by
    rw [← Real.logb_mul hD_pos.ne' (by positivity)]
    exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hprod
  have hlog_two : Real.logb 2 ((1 : ℕ) + 1 : ℝ) = 1 := by norm_num [Real.logb_self_eq_one]
  have hlog_den : 1 ≤ Real.logb 2 ((q.den : ℝ) + 1) := by
    have hd2 : (2 : ℝ) ≤ (q.den : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ q.pos
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr hd2
  rw [hlog_two, ratBitSize_def]; linarith

private lemma coord_count_le_fixedBaseSize {s k : ℕ} (E : ExpSystem s k) :
    (∑ i : Fin s, ((E.baseDeg i * (k + 1) : ℕ) : ℝ)) ≤ fixedBaseSize E := by
  rw [fixedBaseSize_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hl : ((k * E.baseDeg i : ℕ) : ℝ) ≤
      ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h) := by
    calc ((k * E.baseDeg i : ℕ) : ℝ)
        = ∑ _j : Fin k, ∑ _h : Fin (minpoly ℚ (E.base i)).natDegree, (1 : ℝ) := by
          simp [ExpSystem.baseDeg_def, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ one_le_ratBitSize _
  have hr : (E.baseDeg i : ℝ) ≤
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h) := by
    calc (E.baseDeg i : ℝ)
        = ∑ _h : Fin (minpoly ℚ (E.base i)).natDegree, (1 : ℝ) := by simp [ExpSystem.baseDeg_def]
      _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ one_le_ratBitSize _
  push_cast at hl ⊢; linarith

/-- Fixed-base bit-size of `clearDenomSystem E` is bounded by
`fixedBaseSize E ^ 2 + fixedBaseSize E`. -/
theorem fixedBaseSize_clearDenomSystem_le {s k : ℕ} (E : ExpSystem s k) :
    fixedBaseSize (clearDenomSystem E) ≤ fixedBaseSize E ^ 2 + fixedBaseSize E := by
  set F := fixedBaseSize E
  have hlogD : ∀ i : Fin s, Real.logb 2 (eqDenomProd E i : ℝ) ≤ F := fun i ↦ by
    have hD_pos : (0 : ℝ) < eqDenomProd E i := by exact_mod_cast eqDenomProd_pos E i
    calc Real.logb 2 (eqDenomProd E i : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ F) :=
          (Real.logb_le_logb (by norm_num) hD_pos (by positivity)).mpr
            (eqDenomProd_le_two_rpow_fixedBaseSize E i)
      _ = F := Real.logb_rpow (by norm_num) (by norm_num)
  have hstep : fixedBaseSize (clearDenomSystem E) ≤
      (∑ i : Fin s, ((E.baseDeg i * (k + 1) : ℕ) : ℝ) * F) + F := by
    rw [fixedBaseSize_def, show F = fixedBaseSize E from rfl]
    conv_rhs => rw [fixedBaseSize_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hl : ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        ratBitSize ((clearDenomSystem E).lhsCoord i j h) ≤
        (k : ℝ) * ((E.baseDeg i : ℝ) * F) +
          ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
            ratBitSize (E.lhsCoord i j h) := by
      calc _ ≤ ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
              (F + ratBitSize (E.lhsCoord i j h)) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun h _ ↦
              (ratBitSize_mul_of_den_dvd (one_le_eqDenomProd E i)
                (lhs_den_dvd_eqDenomProd E i j h)).trans (by linarith [hlogD i])
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ExpSystem.baseDeg_def]
    have hr : ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        ratBitSize ((clearDenomSystem E).rhsCoord i h) ≤
        (E.baseDeg i : ℝ) * F +
          ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h) := by
      calc _ ≤ ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
              (F + ratBitSize (E.rhsCoord i h)) :=
            Finset.sum_le_sum fun h _ ↦
              (ratBitSize_mul_of_den_dvd (one_le_eqDenomProd E i)
                (rhs_den_dvd_eqDenomProd E i h)).trans (by linarith [hlogD i])
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ExpSystem.baseDeg_def]
    have hmul : ((E.baseDeg i * (k + 1) : ℕ) : ℝ) * F =
        (k : ℝ) * ((E.baseDeg i : ℝ) * F) + (E.baseDeg i : ℝ) * F := by push_cast; ring
    have h1 : ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        ratBitSize ((clearDenomSystem E).lhsCoord i j h) +
        ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
          ratBitSize ((clearDenomSystem E).rhsCoord i h) ≤
        ((E.baseDeg i * (k + 1) : ℕ) : ℝ) * F +
        (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
          ratBitSize (E.lhsCoord i j h) +
        ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) := by
      linarith
    exact h1
  rw [← Finset.sum_mul] at hstep
  have hcnt : (∑ i : Fin s, ((E.baseDeg i * (k + 1) : ℕ) : ℝ)) ≤ F := coord_count_le_fixedBaseSize E
  have hF0 : 0 ≤ F := zero_le_fixedBaseSize E
  nlinarith

/-- Quadratic size bound (`main.tex:530–531`): clearing denominators increases `uniformSize` at
most quadratically (`uniformSize (clearDenomSystem E) ≤ 2 * uniformSize E ^ 2`). -/
theorem uniformSize_clearDenomSystem_le {s k : ℕ} (E : ExpSystem s k) :
    uniformSize (clearDenomSystem E) ≤ 2 * uniformSize E ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [uniformSize_def, fixedBaseSize_def]
  · let i₀ : Fin s := ⟨0, hs⟩
    have hu_ge : 2 ≤ uniformSize E := by
      linarith [fixedBaseSize_add_two_le_uniformSize E i₀, zero_le_fixedBaseSize E]
    have hfb_le : fixedBaseSize E ≤ uniformSize E := by
      have hbp : 0 ≤ ∑ i : Fin s, basePolyBitSize (E.base i) :=
        Finset.sum_nonneg fun i _ ↦ by linarith [two_le_basePolyBitSize (E.base i)]
      linarith [uniformSize_def E]
    rw [uniformSize_def, clearDenomSystem_base]
    nlinarith [fixedBaseSize_clearDenomSystem_le E, uniformSize_def E, zero_le_fixedBaseSize E]

/-! ### Section 2: Exponent Shifting and `shiftedEvalPoly` (`main.tex:532–545`) -/

/-- Norm bound `M = max(1, max_j |z_j|)` on a candidate exponent tuple `z : Fin k → ℤ`
(`main.tex:518`). -/
@[expose] def solNormBound {k : ℕ} (z : Fin k → ℤ) : ℕ :=
  max 1 (Finset.univ.sup fun j ↦ (z j).natAbs)

theorem one_le_solNormBound {k : ℕ} (z : Fin k → ℤ) : 1 ≤ solNormBound z := le_max_left 1 _

theorem natAbs_le_solNormBound {k : ℕ} (z : Fin k → ℤ) (j : Fin k) :
    (z j).natAbs ≤ solNormBound z :=
  (Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ j)).trans (le_max_right 1 _)

/-- Minimum exponent `min({0} ∪ {z_j | j})` used to shift all terms (including the inhomogeneous
constant term `q_{i0} = q_{i0} α_i^0`) to nonnegative powers. -/
@[expose] def minExp {k : ℕ} (z : Fin k → ℤ) : ℤ :=
  (insert (0 : ℤ) (Finset.univ.image z)).min' (Finset.insert_nonempty 0 _)

/-- Maximum exponent `max({0} ∪ {z_j | j})`. -/
@[expose] def maxExp {k : ℕ} (z : Fin k → ℤ) : ℤ :=
  (insert (0 : ℤ) (Finset.univ.image z)).max' (Finset.insert_nonempty 0 _)

theorem minExp_le_zero {k : ℕ} (z : Fin k → ℤ) : minExp z ≤ 0 :=
  Finset.min'_le _ 0 (Finset.mem_insert_self 0 _)

theorem minExp_le_apply {k : ℕ} (z : Fin k → ℤ) (j : Fin k) : minExp z ≤ z j :=
  Finset.min'_le _ (z j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ j)))

theorem zero_le_maxExp {k : ℕ} (z : Fin k → ℤ) : 0 ≤ maxExp z :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

theorem apply_le_maxExp {k : ℕ} (z : Fin k → ℤ) (j : Fin k) : z j ≤ maxExp z :=
  Finset.le_max' _ (z j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ j)))

theorem minExp_eq_zero_of_nonneg {k : ℕ} {z : Fin k → ℤ} (hz : ∀ j, 0 ≤ z j) :
    minExp z = 0 := by
  refine le_antisymm (minExp_le_zero z) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact le_rfl
  · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩; exact hz j

theorem maxExp_sub_minExp_toNat_le {k : ℕ} (z : Fin k → ℤ) :
    (maxExp z - minExp z).toNat ≤ 2 * solNormBound z := by
  have hmax : maxExp z ≤ (solNormBound z : ℤ) := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Int.natCast_nonneg _
    · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
      exact (le_abs_self (z j)).trans
        (by rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_le_solNormBound z j)
  have hmin : -(solNormBound z : ℤ) ≤ minExp z := by
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact neg_nonpos.mpr (Int.natCast_nonneg _)
    · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
      have habs : -(z j) ≤ |z j| := neg_le_abs (z j)
      rw [Int.abs_eq_natAbs] at habs
      have h' : -(z j) ≤ (solNormBound z : ℤ) :=
        habs.trans (by exact_mod_cast natAbs_le_solNormBound z j)
      linarith
  omega

/-- Integer coordinate polynomial `f_{ij}(X) = ∑_{h=0}^{d_i - 1} r'_{ij}^h X^h ∈ ℤ[X]` for the
cleared `(i, j)` left-hand side coefficient (`main.tex:532`). -/
noncomputable def clearLhsPoly {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k) : ℤ[X] :=
  ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
    Polynomial.monomial (h : ℕ) ((eqDenomProd E i : ℚ) * E.lhsCoord i j h).num

theorem clearLhsPoly_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k) :
    clearLhsPoly E i j =
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        Polynomial.monomial (h : ℕ) ((eqDenomProd E i : ℚ) * E.lhsCoord i j h).num := by rfl

/-- Integer coordinate polynomial `f_{i0}(X) = ∑_{h=0}^{d_i - 1} r'_{i0}^h X^h ∈ ℤ[X]` for the
cleared `i`-th right-hand side coefficient (`main.tex:532`). -/
noncomputable def clearRhsPoly {s k : ℕ} (E : ExpSystem s k) (i : Fin s) : ℤ[X] :=
  ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
    Polynomial.monomial (h : ℕ) ((eqDenomProd E i : ℚ) * E.rhsCoord i h).num

theorem clearRhsPoly_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    clearRhsPoly E i =
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        Polynomial.monomial (h : ℕ) ((eqDenomProd E i : ℚ) * E.rhsCoord i h).num := by rfl

/-- Shifted sparse integer evaluation polynomial
`F_i(X) = ∑_{j=1}^k f_{ij}(X) X^{z_j - minExp z} - f_{i0}(X) X^{-minExp z} ∈ ℤ[X]`
(`main.tex:534`). Including `0` in `minExp z` shifts the inhomogeneous right-hand side
`q_{i0} = q_{i0} α_i^0` consistently so `aeval (E.base i) (shiftedEvalPoly E i z) = 0`
characterizes `E.IsSolution z` unconditionally for all signed integer tuples. -/
noncomputable def shiftedEvalPoly {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (z : Fin k → ℤ) : ℤ[X] :=
  (∑ j : Fin k, clearLhsPoly E i j * X ^ (z j - minExp z).toNat) -
    clearRhsPoly E i * X ^ (-minExp z).toNat

theorem shiftedEvalPoly_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (z : Fin k → ℤ) :
    shiftedEvalPoly E i z =
      (∑ j : Fin k, clearLhsPoly E i j * X ^ (z j - minExp z).toNat) -
        clearRhsPoly E i * X ^ (-minExp z).toNat := by rfl

@[simp]
theorem clearRhsPoly_eq_zero_of_isHomogeneous {s k : ℕ} {E : ExpSystem s k}
    (hE : E.IsHomogeneous) (i : Fin s) : clearRhsPoly E i = 0 := by
  simp [clearRhsPoly, (ExpSystem.isHomogeneous_iff E).mp hE i]

private lemma intCast_num_eq_of_den_eq_one {q : ℚ} (hq : q.den = 1) :
    (q.num : AlgebraicClosure ℚ) = (q : AlgebraicClosure ℚ) := by
  have h1 : (q.num : ℚ) = q := by have := q.num_div_den; rwa [hq, Nat.cast_one, div_one] at this
  exact_mod_cast h1

private lemma aeval_clearLhsPoly {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k) :
    aeval (E.base i) (clearLhsPoly E i j) = (clearDenomSystem E).lhsCoeff i j := by
  rw [clearLhsPoly, map_sum, ExpSystem.lhsCoeff_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [aeval_monomial, eq_intCast]
  change (((eqDenomProd E i : ℚ) * E.lhsCoord i j h).num : AlgebraicClosure ℚ) *
      (E.base i) ^ (h : ℕ) =
    (((clearDenomSystem E).lhsCoord i j h : ℚ) : AlgebraicClosure ℚ) *
      (E.base i) ^ (h : ℕ)
  rw [show (eqDenomProd E i : ℚ) * E.lhsCoord i j h = (clearDenomSystem E).lhsCoord i j h from rfl,
    intCast_num_eq_of_den_eq_one ((clearDenomSystem_hasIntCoeffs E).1 i j h)]

private lemma aeval_clearRhsPoly {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    aeval (E.base i) (clearRhsPoly E i) = (clearDenomSystem E).rhsCoeff i := by
  rw [clearRhsPoly, map_sum, ExpSystem.rhsCoeff_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [aeval_monomial, eq_intCast]
  change (((eqDenomProd E i : ℚ) * E.rhsCoord i h).num : AlgebraicClosure ℚ) *
      (E.base i) ^ (h : ℕ) =
    (((clearDenomSystem E).rhsCoord i h : ℚ) : AlgebraicClosure ℚ) *
      (E.base i) ^ (h : ℕ)
  rw [show (eqDenomProd E i : ℚ) * E.rhsCoord i h = (clearDenomSystem E).rhsCoord i h from rfl,
    intCast_num_eq_of_den_eq_one ((clearDenomSystem_hasIntCoeffs E).2 i h)]

/-- Exact evaluation formula relating `aeval (E.base i) (shiftedEvalPoly E i z)` to equation `i`
of `E`. -/
theorem aeval_shiftedEvalPoly_eq {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (z : Fin k → ℤ) :
    aeval (E.base i) (shiftedEvalPoly E i z) =
      (eqDenomProd E i : AlgebraicClosure ℚ) *
        ((∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ z j) - E.rhsCoeff i) *
        ((E.base i) ^ minExp z)⁻¹ := by
  have hbase0 : E.base i ≠ 0 := E.base_ne_zero i
  rw [shiftedEvalPoly, map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_clearRhsPoly,
    clearDenomSystem_rhsCoeff]
  have h0 : ((E.base i) ^ (-minExp z).toNat : AlgebraicClosure ℚ) = ((E.base i) ^ minExp z)⁻¹ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [minExp_le_zero z]), zpow_neg]
  have hlhs : (∑ j : Fin k, aeval (E.base i) (clearLhsPoly E i j * X ^ (z j - minExp z).toNat)) =
      (eqDenomProd E i : AlgebraicClosure ℚ) *
        (∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ z j) * ((E.base i) ^ minExp z)⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, aeval_X, aeval_clearLhsPoly, clearDenomSystem_lhsCoeff]
    have hzpow : ((E.base i) ^ (z j - minExp z).toNat : AlgebraicClosure ℚ) =
        (E.base i) ^ z j * ((E.base i) ^ minExp z)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (minExp_le_apply z j)),
        zpow_sub₀ hbase0, div_eq_mul_inv]
    rw [hzpow]; ring
  rw [hlhs, h0]; ring

/-- `z` is a solution of `E` if and only if `E.base i` is a root of `shiftedEvalPoly E i z` for
every equation `i` (`main.tex:544–545`). -/
theorem isSolution_iff_forall_aeval_shiftedEvalPoly_eq_zero {s k : ℕ} (E : ExpSystem s k)
    (z : Fin k → ℤ) :
    E.IsSolution z ↔ ∀ i : Fin s, aeval (E.base i) (shiftedEvalPoly E i z) = 0 := by
  rw [ExpSystem.isSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hD : (eqDenomProd E i : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eqDenomProd_pos E i).ne'
  have hp : ((E.base i) ^ minExp z)⁻¹ ≠ 0 :=
    inv_ne_zero (zpow_ne_zero (minExp z) (E.base_ne_zero i))
  rw [aeval_shiftedEvalPoly_eq, mul_eq_zero, or_iff_left hp, mul_eq_zero, or_iff_right hD,
    sub_eq_zero]

/-- `z` is a solution of `E` if and only if `TauCeti.primitiveMinpoly (E.base i)` divides
`shiftedEvalPoly E i z` in `ℤ[X]` for every `i`. -/
theorem isSolution_iff_forall_primitiveMinpoly_dvd {s k : ℕ} (E : ExpSystem s k)
    (z : Fin k → ℤ) :
    E.IsSolution z ↔
      ∀ i : Fin s, TauCeti.primitiveMinpoly (E.base i) ∣ shiftedEvalPoly E i z := by
  rw [isSolution_iff_forall_aeval_shiftedEvalPoly_eq_zero]
  exact forall_congr' fun i ↦
    (TauCeti.primitiveMinpoly_dvd_iff (Algebra.IsAlgebraic.isAlgebraic (E.base i))).symm

private lemma support_card_sum_monomial_le {d : ℕ} (f : Fin d → ℤ) (m : ℕ) :
    ((∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)) * X ^ m).support.card ≤ d := by
  have hsub : ((∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)) * X ^ m).support ⊆
      Finset.univ.image (fun h : Fin d ↦ (h : ℕ) + m) := fun n hn ↦ by
    rw [mem_support_iff, coeff_mul_X_pow'] at hn
    split_ifs at hn with hmn
    · rw [finsetSum_coeff] at hn
      obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [coeff_monomial_apply] at hh
      split_ifs at hh with heq
      · exact Finset.mem_image.mpr ⟨h, Finset.mem_univ h, by omega⟩
      · exact absurd rfl hh
    · exact absurd rfl hn
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma support_card_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((Finset.card_le_card (support_add (p := f a) (q := ∑ i ∈ s, f i))).trans
      (Finset.card_union_le _ _)).trans (Nat.add_le_add_left ih _)

/-- Sparsity bound (`main.tex:536–542`): `shiftedEvalPoly E i z` has at most `d_i * (k + 1)`
nonzero monomials. -/
theorem support_card_shiftedEvalPoly_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (z : Fin k → ℤ) :
    (shiftedEvalPoly E i z).support.card ≤ E.baseDeg i * (k + 1) := by
  rw [shiftedEvalPoly, sub_eq_add_neg]
  have h1 : (∑ j : Fin k, clearLhsPoly E i j * X ^ (z j - minExp z).toNat).support.card ≤
      k * E.baseDeg i := by
    refine (support_card_finset_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun _ _ ↦ support_card_sum_monomial_le _ _).trans ?_
    simp [ExpSystem.baseDeg_def, smul_eq_mul]
  have h2 : (-(clearRhsPoly E i * X ^ (-minExp z).toNat)).support.card ≤ E.baseDeg i := by
    rw [support_neg]; exact support_card_sum_monomial_le _ _
  have hadd := (Finset.card_le_card (support_add
    (p := ∑ j : Fin k, clearLhsPoly E i j * X ^ (z j - minExp z).toNat)
    (q := -(clearRhsPoly E i * X ^ (-minExp z).toNat)))).trans (Finset.card_union_le _ _)
  linarith [hadd.trans (Nat.add_le_add h1 h2), mul_comm k (E.baseDeg i)]

/-- Homogeneous sparsity refinement: when `E.IsHomogeneous`, `shiftedEvalPoly E i z` has at most
`d_i * k` nonzero monomials. -/
theorem support_card_shiftedEvalPoly_le_of_isHomogeneous {s k : ℕ} {E : ExpSystem s k}
    (hE : E.IsHomogeneous) (i : Fin s) (z : Fin k → ℤ) :
    (shiftedEvalPoly E i z).support.card ≤ E.baseDeg i * k := by
  rw [shiftedEvalPoly, clearRhsPoly_eq_zero_of_isHomogeneous hE i, zero_mul, sub_zero]
  refine (support_card_finset_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun _ _ ↦ support_card_sum_monomial_le _ _).trans ?_
  simp [ExpSystem.baseDeg_def, smul_eq_mul, mul_comm]

/-- Uniform sparsity bound (`main.tex:540–542`):
`#supp(shiftedEvalPoly E i z) ≤ uniformSize E ^ 2`. -/
theorem support_card_shiftedEvalPoly_le_uniformSize_sq {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (z : Fin k → ℤ) :
    ((shiftedEvalPoly E i z).support.card : ℝ) ≤ uniformSize E ^ 2 := by
  have h1 : ((shiftedEvalPoly E i z).support.card : ℝ) ≤ ((E.baseDeg i * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast support_card_shiftedEvalPoly_le E i z
  have h2 : ((E.baseDeg i * (k + 1) : ℕ) : ℝ) ≤ fixedBaseSize E :=
    (Finset.single_le_sum (f := fun i' : Fin s ↦ ((E.baseDeg i' * (k + 1) : ℕ) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)).trans (coord_count_le_fixedBaseSize E)
  nlinarith [fixedBaseSize_add_two_le_uniformSize E i, zero_le_fixedBaseSize E]

private lemma natDegree_sum_monomial_mul_X_pow_le {d : ℕ} (f : Fin d → ℤ) {m M : ℕ}
    (hm : m ≤ M) :
    ((∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)) * X ^ m).natDegree ≤ d + M := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_mul_X_pow']
  split_ifs with hmn
  · rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [coeff_monomial_apply, ite_eq_right_iff]; intro heq; have := h.isLt; omega
  · rfl

/-- Degree bound (`main.tex:538–539`):
`deg(shiftedEvalPoly E i z) ≤ d_i + (maxExp z - minExp z).toNat`. -/
theorem natDegree_shiftedEvalPoly_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (z : Fin k → ℤ) :
    (shiftedEvalPoly E i z).natDegree ≤ E.baseDeg i + (maxExp z - minExp z).toNat := by
  rw [shiftedEvalPoly]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact natDegree_sum_monomial_mul_X_pow_le _
      (by have := apply_le_maxExp z j; have := minExp_le_apply z j; omega)
  · exact natDegree_sum_monomial_mul_X_pow_le _
      (by have := zero_le_maxExp z; have := minExp_le_zero z; omega)

private lemma cleared_num_natAbs_le {s k : ℕ} (E : ExpSystem s k) {i : Fin s} {q : ℚ}
    (hdvd : q.den ∣ eqDenomProd E i) (hq_bit : ratBitSize q ≤ fixedBaseSize E) :
    (((eqDenomProd E i : ℚ) * q).num.natAbs : ℝ) ≤ (2 : ℝ) ^ (2 * fixedBaseSize E) := by
  obtain ⟨m, hm, hDm⟩ := rat_mul_eq_intCast_of_den_dvd hdvd
  rw [hm, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
  have hm_le : (m : ℝ) ≤ (eqDenomProd E i : ℝ) := by
    exact_mod_cast (show m ≤ eqDenomProd E i by have := q.pos; nlinarith)
  have hnum_le : (q.num.natAbs : ℝ) ≤ (2 : ℝ) ^ fixedBaseSize E := by
    have hpos : (0 : ℝ) < (q.num.natAbs : ℝ) + 1 := by positivity
    have hd_ge : (2 : ℝ) ≤ (q.den : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ q.pos
    have hl2 : 1 ≤ Real.logb 2 ((q.den : ℝ) + 1) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ _ := (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr hd_ge
    calc (q.num.natAbs : ℝ) ≤ (q.num.natAbs : ℝ) + 1 := by linarith
      _ = (2 : ℝ) ^ Real.logb 2 ((q.num.natAbs : ℝ) + 1) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ fixedBaseSize E :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ratBitSize_def q])
  calc (m : ℝ) * (q.num.natAbs : ℝ)
      ≤ (2 : ℝ) ^ fixedBaseSize E * (2 : ℝ) ^ fixedBaseSize E :=
        mul_le_mul (hm_le.trans (eqDenomProd_le_two_rpow_fixedBaseSize E i)) hnum_le
          (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (2 * fixedBaseSize E) := by rw [← Real.rpow_add two_pos]; ring_nf

private lemma sum_monomial_coeff_eq {d : ℕ} (f : Fin d → ℤ) (m : ℕ) :
    (∑ h : Fin d, Polynomial.monomial (h : ℕ) (f h)).coeff m =
      if hm : m < d then f ⟨m, hm⟩ else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro h _ hne
      rw [coeff_monomial_apply, ite_eq_right_iff]; exact fun heq ↦ absurd (Fin.ext heq) hne
    · exact fun habs ↦ absurd (Finset.mem_univ (⟨m, hm⟩ : Fin d)) habs
  · refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [coeff_monomial_apply, ite_eq_right_iff]; exact fun heq ↦ absurd (heq ▸ h.isLt) hm

private lemma list_finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Coefficient bit-size bound (`main.tex:537–538`): every coefficient of `shiftedEvalPoly E i z`
has bit-length bounded by `3 * uniformSize E`. -/
theorem logb_coeff_shiftedEvalPoly_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (z : Fin k → ℤ) (n : ℕ) :
    Real.logb 2 ((((shiftedEvalPoly E i z).coeff n).natAbs : ℝ) + 1) ≤ 3 * uniformSize E := by
  set F := fixedBaseSize E
  have hF0 : 0 ≤ F := zero_le_fixedBaseSize E
  have hterm_lhs : ∀ j : Fin k,
      (((clearLhsPoly E i j * X ^ (z j - minExp z).toNat).coeff n).natAbs : ℝ) ≤
        (2 : ℝ) ^ (2 * F) := fun j ↦ by
    rw [coeff_mul_X_pow']
    split_ifs with hmn
    · rw [clearLhsPoly, sum_monomial_coeff_eq]
      split_ifs with hlt
      · exact cleared_num_natAbs_le E (lhs_den_dvd_eqDenomProd E i j ⟨_, hlt⟩)
          (lhsCoord_ratBitSize_le E i j ⟨_, hlt⟩)
      · rw [Int.natAbs_zero, Nat.cast_zero]; positivity
    · rw [Int.natAbs_zero, Nat.cast_zero]; positivity
  have hterm_rhs : (((clearRhsPoly E i * X ^ (-minExp z).toNat).coeff n).natAbs : ℝ) ≤
      (2 : ℝ) ^ (2 * F) := by
    rw [coeff_mul_X_pow']
    split_ifs with hmn
    · rw [clearRhsPoly, sum_monomial_coeff_eq]
      split_ifs with hlt
      · exact cleared_num_natAbs_le E (rhs_den_dvd_eqDenomProd E i ⟨_, hlt⟩)
          (rhsCoord_ratBitSize_le E i ⟨_, hlt⟩)
      · rw [Int.natAbs_zero, Nat.cast_zero]; positivity
    · rw [Int.natAbs_zero, Nat.cast_zero]; positivity
  have hcoeff_le : (((shiftedEvalPoly E i z).coeff n).natAbs : ℝ) ≤
      (k + 1 : ℝ) * (2 : ℝ) ^ (2 * F) := by
    have htri : ((shiftedEvalPoly E i z).coeff n).natAbs ≤
        (∑ j : Fin k, ((clearLhsPoly E i j * X ^ (z j - minExp z).toNat).coeff n).natAbs) +
          ((clearRhsPoly E i * X ^ (-minExp z).toNat).coeff n).natAbs := by
      rw [shiftedEvalPoly, coeff_sub, finsetSum_coeff]
      exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (list_finset_natAbs_sum_le _ _) _)
    have hsum_lhs :
        (∑ j : Fin k, (((clearLhsPoly E i j * X ^ (z j - minExp z).toNat).coeff n).natAbs : ℝ)) ≤
          ∑ _j : Fin k, (2 : ℝ) ^ (2 * F) :=
      Finset.sum_le_sum fun j _ ↦ hterm_lhs j
    calc (((shiftedEvalPoly E i z).coeff n).natAbs : ℝ)
        ≤ (∑ j : Fin k, (((clearLhsPoly E i j * X ^ (z j - minExp z).toNat).coeff n).natAbs : ℝ)) +
            (((clearRhsPoly E i * X ^ (-minExp z).toNat).coeff n).natAbs : ℝ) := by
          exact_mod_cast htri
      _ ≤ (∑ _j : Fin k, (2 : ℝ) ^ (2 * F)) + (2 : ℝ) ^ (2 * F) :=
          add_le_add hsum_lhs hterm_rhs
      _ = (k + 1 : ℝ) * (2 : ℝ) ^ (2 * F) := by simp; ring
  have hk1_le : (k + 1 : ℝ) ≤ (2 : ℝ) ^ F := by
    have hk_fb : (k + 1 : ℝ) ≤ F := by
      have hmul : k + 1 ≤ E.baseDeg i * (k + 1) :=
        Nat.le_mul_of_pos_left (k + 1) (E.one_le_baseDeg i)
      have hcnt : ((E.baseDeg i * (k + 1) : ℕ) : ℝ) ≤ F :=
        (Finset.single_le_sum (f := fun i' : Fin s ↦ ((E.baseDeg i' * (k + 1) : ℕ) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)).trans (coord_count_le_fixedBaseSize E)
      exact (by exact_mod_cast hmul : (k + 1 : ℝ) ≤ ((E.baseDeg i * (k + 1) : ℕ) : ℝ)).trans hcnt
    have hk_pow : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℝ) := by
      rw [show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
    exact hk_pow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_fb)
  have htot : (((shiftedEvalPoly E i z).coeff n).natAbs : ℝ) + 1 ≤
      (2 : ℝ) ^ (3 * uniformSize E) := by
    have hpow3 : (2 : ℝ) ^ F * (2 : ℝ) ^ (2 * F) = (2 : ℝ) ^ (3 * F) := by
      rw [← Real.rpow_add two_pos]; ring_nf
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * F) := Real.one_le_rpow (by norm_num) (by linarith)
    have htwo : 2 * (2 : ℝ) ^ (3 * F) = (2 : ℝ) ^ (3 * F + 1) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hexp : 3 * F + 1 ≤ 3 * uniformSize E := by
      linarith [fixedBaseSize_add_two_le_uniformSize E i]
    calc (((shiftedEvalPoly E i z).coeff n).natAbs : ℝ) + 1
        ≤ (2 : ℝ) ^ F * (2 : ℝ) ^ (2 * F) + 1 := by
          nlinarith [Real.rpow_pos_of_pos two_pos (2 * F)]
      _ ≤ 2 * (2 : ℝ) ^ (3 * F) := by linarith
      _ = (2 : ℝ) ^ (3 * F + 1) := htwo
      _ ≤ (2 : ℝ) ^ (3 * uniformSize E) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  calc Real.logb 2 ((((shiftedEvalPoly E i z).coeff n).natAbs : ℝ) + 1)
      ≤ Real.logb 2 ((2 : ℝ) ^ (3 * uniformSize E)) :=
        (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr htot
    _ = 3 * uniformSize E := Real.logb_rpow (by norm_num) (by norm_num)

theorem logb_natAbsMax_shiftedEvalPoly_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (z : Fin k → ℤ) :
    Real.logb 2 ((natAbsMax (shiftedEvalPoly E i z) : ℝ) + 1) ≤ 3 * uniformSize E := by
  rcases eq_or_ne (shiftedEvalPoly E i z) 0 with h0 | hne
  · rw [h0, natAbsMax_zero, Nat.cast_zero, zero_add, Real.logb_one]
    linarith [fixedBaseSize_add_two_le_uniformSize E i, zero_le_fixedBaseSize E]
  · obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hne)
      (fun m ↦ ((shiftedEvalPoly E i z).coeff m).natAbs)
    rw [natAbsMax_def, hn]; exact logb_coeff_shiftedEvalPoly_le E i z n

/-! ### Section 3: Unconditional Polynomial Weil-Height Lower Bound -/

private lemma vandermonde_hadamard_sq (N : ℕ) (u : Fin N → ℂ) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖u i - u j‖ ^ 2 ≤
      (N : ℝ) ^ N * ∏ i : Fin N, max 1 ‖u i‖ ^ (2 * N - 2) := by
  rcases le_or_gt N 1 with hN | hN
  · have hexp : 2 * N - 2 = 0 := by omega
    have hEmpty : ∀ i : Fin N, Finset.Ioi i = ∅ := fun i ↦ by
      ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]; omega
    simp only [hEmpty, Finset.prod_empty, Finset.prod_const_one, hexp, pow_zero, mul_one]
    rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> norm_num
  · set m : Fin N → ℝ := fun i ↦ max 1 ‖u i‖
    have hm_ge : ∀ i, 1 ≤ m i := fun i ↦ le_max_left 1 ‖u i‖
    have hm_pos : ∀ i, 0 < m i := fun i ↦ zero_lt_one.trans_le (hm_ge i)
    set s : Fin N → ℂ := fun i ↦ (((m i ^ (N - 1) : ℝ)⁻¹ : ℝ) : ℂ)
    set w : Fin N → EuclideanSpace ℂ (Fin N) := fun k ↦
      WithLp.toLp 2 (fun i ↦ s i * u i ^ (k : ℕ))
    have hw_norm : ∀ k : Fin N, ‖w k‖ ^ 2 ≤ (N : ℝ) := fun k ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin N, ‖(w k).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 : ‖(w k).ofLp i‖ ≤ 1 := by
              simp only [w, s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
                abs_of_pos (pow_pos (hm_pos i) _), norm_pow]
              rw [inv_mul_le_iff₀ (pow_pos (hm_pos i) _), mul_one]
              exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖u i‖) (k : ℕ)).trans
                (pow_le_pow_right₀ (hm_ge i) (by omega))
            nlinarith [norm_nonneg ((w k).ofLp i)]
        _ = (N : ℝ) := by simp
    have hgram := Matrix.re_det_gram_le_pow (𝕜 := ℂ) (D := (N : ℝ)) hw_norm
    rw [Fintype.card_fin] at hgram
    set b := EuclideanSpace.basisFun (Fin N) ℂ
    have hre : RCLike.re (Matrix.gram ℂ w).det = ‖b.toBasis.det w‖ ^ 2 := by
      rw [b.det_gram_eq_norm_det_sq w, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hmat : b.toBasis.toMatrix w = Matrix.diagonal s * Matrix.vandermonde u := by
      ext i k
      simp [b, w, Module.Basis.toMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.vandermonde_apply]
    have hdet_w : ‖b.toBasis.det w‖ ^ 2 =
        (∏ i : Fin N, m i ^ (2 * N - 2))⁻¹ *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖u i - u j‖ ^ 2 := by
      rw [Module.Basis.det_apply, hmat, Matrix.det_mul, Matrix.det_diagonal,
        Matrix.det_vandermonde, norm_mul, mul_pow]
      congr 1
      · rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (pow_pos (hm_pos i) _), inv_pow, ← pow_mul]
        congr 2; omega
      · rw [norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    rw [hre, hdet_w] at hgram
    have hprod_pos : 0 < ∏ i : Fin N, m i ^ (2 * N - 2) :=
      Finset.prod_pos fun i _ ↦ pow_pos (hm_pos i) _
    rwa [inv_mul_le_iff₀ hprod_pos, mul_comm] at hgram

private lemma exists_freshman_quot (P : ℤ[X]) {q : ℕ} (hq : q.Prime) :
    ∃ H : ℤ[X], expand ℤ q P - P ^ q = C (q : ℤ) * H := by
  have hf : Fact q.Prime := ⟨hq⟩
  let _ := hf
  let φ := Int.castRingHom (ZMod q)
  have hfrob : frobenius (ZMod q) q = RingHom.id (ZMod q) := RingHom.ext ZMod.pow_card
  have hmod : (expand ℤ q P - P ^ q).map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_expand]
    have h1 := Polynomial.map_frobenius_expand (R := ZMod q) q (P.map φ)
    rw [hfrob, Polynomial.map_id] at h1; rw [h1, sub_self]
  set D := expand ℤ q P - P ^ q
  refine ⟨∑ k ∈ D.support, Polynomial.monomial k (D.coeff k / (q : ℤ)), ?_⟩
  ext k; rw [coeff_C_mul, finsetSum_coeff]
  have hdvd : (q : ℤ) ∣ D.coeff k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [φ] using congrArg (fun f ↦ f.coeff k) hmod
  by_cases hk : k ∈ D.support
  · rw [Finset.sum_eq_single k
      (fun m _ hne ↦ by rw [coeff_monomial_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hne)
      (fun habs ↦ absurd hk habs)]
    simp only [coeff_monomial_apply, ↓reduceIte]
    exact (Int.mul_ediv_cancel' hdvd).symm
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      rw [coeff_monomial_apply, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ hm) hk, mul_zero]
    exact notMem_support_iff.mp hk

private lemma prod_Ioi_addCases (d : ℕ) (z w : Fin d → ℂ) :
    ∏ a : Fin (d + d), ∏ b ∈ Finset.Ioi a,
        ‖Fin.addCases (motive := fun _ ↦ ℂ) z w a -
          Fin.addCases (motive := fun _ ↦ ℂ) z w b‖ ^ 2 =
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) *
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2) *
      (∏ j : Fin d, ∏ i : Fin d, ‖w j - z i‖ ^ 2) := by
  let u : Fin (d + d) → ℂ := Fin.addCases z w
  change (∏ a : Fin (d + d), ∏ b ∈ Finset.Ioi a, ‖u a - u b‖ ^ 2) = _
  rw [Fin.prod_univ_add]
  let fL : Fin d ↪ Fin (d + d) := ⟨Fin.castAdd d, Fin.castAdd_injective d d⟩
  let fR : Fin d ↪ Fin (d + d) := ⟨Fin.natAdd d, Fin.natAdd_injective d d⟩
  have hleft : ∀ i : Fin d,
      (∏ b ∈ Finset.Ioi (Fin.castAdd d i), ‖u (Fin.castAdd d i) - u b‖ ^ 2) =
        (∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) * (∏ j : Fin d, ‖w j - z i‖ ^ 2) := fun i ↦ by
    have hbij : Finset.Ioi (Fin.castAdd d i) = (Finset.Ioi i).map fL ∪ Finset.univ.map fR := by
      ext b
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
      · simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
          ← Fin.val_fin_lt, fL, fR, Function.Embedding.coeFn_mk]
        constructor
        · intro h; exact Or.inl ⟨j, h, rfl⟩
        · rintro (⟨k, hk, heq⟩ | ⟨k, heq⟩)
          · have hk' := congrArg (Fin.val (n := d + d)) heq
            simp only [Fin.val_castAdd] at hk'
            change (i : ℕ) < (j : ℕ); exact hk' ▸ hk
          · have hk' := congrArg (Fin.val (n := d + d)) heq
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hk'; omega
      · simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
          ← Fin.val_fin_lt, fL, fR, Function.Embedding.coeFn_mk]
        exact ⟨fun _ ↦ Or.inr ⟨j, rfl⟩, fun _ ↦ by
          simp only [Fin.val_castAdd, Fin.val_natAdd]; omega⟩
    have hdisj : Disjoint ((Finset.Ioi i).map fL) (Finset.univ.map fR) := by
      rw [Finset.disjoint_left]; rintro _ hx hy
      rcases Finset.mem_map.mp hx with ⟨j₁, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j₂, _, heq'⟩
      have hv := congrArg (Fin.val (n := d + d)) heq'
      simp only [fL, fR, Function.Embedding.coeFn_mk, Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    rw [hbij, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        change ‖u (Fin.castAdd d i) - u (Fin.castAdd d j)‖ ^ 2 = ‖z i - z j‖ ^ 2
        dsimp only [u]; rw [Fin.addCases_left, Fin.addCases_left]
    · exact Finset.prod_congr rfl fun j _ ↦ by
        change ‖u (Fin.castAdd d i) - u (Fin.natAdd d j)‖ ^ 2 = ‖w j - z i‖ ^ 2
        dsimp only [u]; rw [Fin.addCases_left, Fin.addCases_right, norm_sub_rev]
  have hright : ∀ i : Fin d,
      (∏ b ∈ Finset.Ioi (Fin.natAdd d i), ‖u (Fin.natAdd d i) - u b‖ ^ 2) =
        ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 := fun i ↦ by
    have hbij : Finset.Ioi (Fin.natAdd d i) = (Finset.Ioi i).map fR := by
      ext b
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
      · simp only [Finset.mem_Ioi, Finset.mem_map, ← Fin.val_fin_lt, fR,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h; simp only [Fin.val_natAdd, Fin.val_castAdd] at h; omega
        · rintro ⟨k, _, heq⟩
          have hv := congrArg (Fin.val (n := d + d)) heq
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
      · simp only [Finset.mem_Ioi, Finset.mem_map, ← Fin.val_fin_lt, fR,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h
          simp only [Fin.val_natAdd] at h
          exact ⟨j, by simpa [← Fin.val_fin_lt] using h, rfl⟩
        · rintro ⟨k, hk, heq⟩
          have hv := congrArg (Fin.val (n := d + d)) heq
          simp only [Fin.val_natAdd] at hv hk ⊢; omega
    rw [hbij, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change ‖u (Fin.natAdd d i) - u (Fin.natAdd d j)‖ ^ 2 = ‖w i - w j‖ ^ 2
    dsimp only [u]; rw [Fin.addCases_right, Fin.addCases_right]
  simp only [hleft, hright, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ ‖w j - z i‖ ^ 2)]
  ring

private lemma monic_prod_roots_eq {P : ℤ[X]} (hP_mon : P.Monic)
    (e : Fin P.natDegree ≃ P.rootSet ℂ) :
    P.map (Int.castRingHom ℂ) = ∏ i : Fin P.natDegree, (X - C ((e i : P.rootSet ℂ) : ℂ)) := by
  set PC := P.map (Int.castRingHom ℂ)
  set Q : ℂ[X] := ∏ i : Fin P.natDegree, (X - C ((e i : P.rootSet ℂ) : ℂ))
  have hPC_mon : PC.Monic := hP_mon.map _
  have hQ_mon : Q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hPC_deg : PC.natDegree = P.natDegree := hP_mon.natDegree_map _
  have hQ_deg : Q.natDegree = P.natDegree := by
    have hm : ∀ i ∈ (Finset.univ : Finset (Fin P.natDegree)),
        (X - C ((e i : P.rootSet ℂ) : ℂ)).Monic := fun _ _ ↦ monic_X_sub_C _
    rw [show Q = ∏ i ∈ Finset.univ, (X - C ((e i : P.rootSet ℂ) : ℂ)) from rfl,
      natDegree_prod_of_monic Finset.univ (fun i ↦ X - C ((e i : P.rootSet ℂ) : ℂ)) hm]
    simp
  have hpair : ((Finset.univ : Finset (Fin P.natDegree)) : Set (Fin P.natDegree)).Pairwise
      (Function.onFun IsCoprime fun i : Fin P.natDegree ↦ X - C ((e i : P.rootSet ℂ) : ℂ)) :=
    (pairwise_coprime_X_sub_C (fun i j h ↦ e.injective (Subtype.ext h))).set_pairwise _
  have hdvd : Q ∣ PC := Finset.prod_dvd_of_coprime hpair fun i _ ↦ by
    rw [dvd_iff_isRoot, IsRoot.def]
    have hmem := (mem_rootSet.mp (e i).2).2
    rwa [aeval_def, ← eval_map, algebraMap_int_eq] at hmem
  rcases hdvd with ⟨R, hR⟩
  have hR0 : R ≠ 0 := fun h ↦ hPC_mon.ne_zero (by rw [hR, h, mul_zero])
  have hdeg_R : R.natDegree = 0 := by
    have := natDegree_mul hQ_mon.ne_zero hR0; rw [← hR, hPC_deg, hQ_deg] at this; omega
  have hR_mon : R.Monic := by
    have hlc : (Q * R).leadingCoeff = 1 := hR ▸ hPC_mon.leadingCoeff
    rwa [leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul] at hlc
  rw [hR, eq_one_of_monic_natDegree_zero hR_mon hdeg_R, mul_one]

private lemma card_rootSet_int_le {M : ℤ[X]} (hM : M.Monic) :
    Fintype.card (M.rootSet ℂ) ≤ M.natDegree := by
  classical
  have hsub : (M.rootSet ℂ).toFinset.val ≤ (M.map (Int.castRingHom ℂ)).roots := by
    rw [Multiset.le_iff_subset (M.rootSet ℂ).toFinset.nodup]
    intro w hw
    rw [Finset.mem_val, Set.mem_toFinset, mem_rootSet_of_ne hM.ne_zero, aeval_def] at hw
    rw [mem_roots (hM.map _).ne_zero, IsRoot.def, eval_map]
    exact hw
  exact ((Set.toFinset_card _).symm.trans_le (Multiset.card_le_card hsub)).trans
    ((card_roots' _).trans (hM.natDegree_map _).le)

private lemma one_le_discr_prod {M : ℤ[X]} (hM : M.Monic) (e : Fin M.natDegree ≃ M.rootSet ℂ) :
    (1 : ℝ) ≤ ∏ i : Fin M.natDegree, ∏ j ∈ Finset.Ioi i,
      ‖((e i : M.rootSet ℂ) : ℂ) - ((e j : M.rootSet ℂ) : ℂ)‖ ^ 2 := by
  have hsq := hM.discrSqrt_sq e
  have hne0 : M.discr ≠ 0 := fun h0 ↦ TauCeti.discrSqrt_ne_zero e (by
    rw [h0, map_zero] at hsq; exact sq_eq_zero_iff.mp hsq)
  have hnorm : (1 : ℝ) ≤ ‖TauCeti.discrSqrt e‖ ^ 2 := by
    rw [← norm_pow, hsq, algebraMap_int_eq, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne0
  refine hnorm.trans_eq ?_
  rw [TauCeti.discrSqrt_def, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [norm_prod, ← Finset.prod_pow]

private lemma finrank_div_mem_adjoin_le {d : ℕ} {z₁ z₂ ζ : ℂ}
    (h1 : IsIntegral ℚ z₁) (h2 : IsIntegral ℚ z₂)
    (h1d : (minpoly ℚ z₁).natDegree = d) (h2d : (minpoly ℚ z₂).natDegree = d)
    (hζ : IsIntegral ℚ ζ) (hζ_eq : ζ = z₁ / z₂) :
    (minpoly ℚ ζ).natDegree ≤ d ^ 2 := by
  let _ : FiniteDimensional ℚ ℚ⟮z₁⟯ := IntermediateField.adjoin.finiteDimensional h1
  let h2K1 : IsIntegral ℚ⟮z₁⟯ z₂ := h2.tower_top
  let _ : FiniteDimensional ℚ⟮z₁⟯ (ℚ⟮z₁⟯)⟮z₂⟯ := IntermediateField.adjoin.finiteDimensional h2K1
  let _ : FiniteDimensional ℚ ((ℚ⟮z₁⟯)⟮z₂⟯) := Module.Finite.trans ℚ⟮z₁⟯ ((ℚ⟮z₁⟯)⟮z₂⟯)
  let K2Q : IntermediateField ℚ ℂ := ((ℚ⟮z₁⟯)⟮z₂⟯).restrictScalars ℚ
  let _ : FiniteDimensional ℚ K2Q := ‹FiniteDimensional ℚ ((ℚ⟮z₁⟯)⟮z₂⟯)›
  have hz1 : z₁ ∈ K2Q := by
    change z₁ ∈ (ℚ⟮z₁⟯)⟮z₂⟯
    exact algebraMap_mem (ℚ⟮z₁⟯)⟮z₂⟯ ⟨z₁, IntermediateField.mem_adjoin_simple_self ℚ z₁⟩
  have hz2 : z₂ ∈ K2Q := IntermediateField.mem_adjoin_simple_self ℚ⟮z₁⟯ z₂
  have hsub : ℚ⟮ζ⟯ ≤ K2Q :=
    IntermediateField.adjoin_simple_le_iff.mpr (hζ_eq ▸ K2Q.div_mem hz1 hz2)
  have hsub_mod : (ℚ⟮ζ⟯).toSubalgebra.toSubmodule ≤ K2Q.toSubalgebra.toSubmodule := hsub
  have hfr1 : Module.finrank ℚ ℚ⟮z₁⟯ = d := by
    rw [IntermediateField.adjoin.finrank h1, h1d]
  have hfr2 : Module.finrank ℚ⟮z₁⟯ (ℚ⟮z₁⟯)⟮z₂⟯ ≤ d := by
    rw [IntermediateField.adjoin.finrank h2K1]
    have hdvd : minpoly ℚ⟮z₁⟯ z₂ ∣ (minpoly ℚ z₂).map (algebraMap ℚ ℚ⟮z₁⟯) :=
      minpoly.dvd ℚ⟮z₁⟯ z₂ (by simp [aeval_map_algebraMap, minpoly.aeval])
    have hdeg_map : ((minpoly ℚ z₂).map (algebraMap ℚ ℚ⟮z₁⟯)).natDegree = d :=
      ((minpoly.monic h2).natDegree_map _).trans h2d
    exact (natDegree_le_of_dvd hdvd ((minpoly.monic h2).map _).ne_zero).trans_eq hdeg_map
  rw [← IntermediateField.adjoin.finrank hζ]
  calc Module.finrank ℚ ℚ⟮ζ⟯
      ≤ Module.finrank ℚ K2Q := Submodule.finrank_mono hsub_mod
    _ = Module.finrank ℚ ℚ⟮z₁⟯ * Module.finrank ℚ⟮z₁⟯ (ℚ⟮z₁⟯)⟮z₂⟯ :=
        (Module.finrank_mul_finrank ℚ ℚ⟮z₁⟯ (ℚ⟮z₁⟯)⟮z₂⟯).symm
    _ ≤ d * d := by rw [hfr1]; exact Nat.mul_le_mul_left d hfr2
    _ = d ^ 2 := (sq d).symm

private lemma finrank_pow_adjoin_le {z₀ : ℂ} {q d : ℕ}
    (hz₀ : IsIntegral ℚ z₀) (hd : (minpoly ℚ z₀).natDegree = d) :
    (minpoly ℚ (z₀ ^ q)).natDegree ≤ d := by
  let _ : FiniteDimensional ℚ ℚ⟮z₀⟯ := IntermediateField.adjoin.finiteDimensional hz₀
  have hsub : ℚ⟮z₀ ^ q⟯ ≤ ℚ⟮z₀⟯ :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (ℚ⟮z₀⟯.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z₀) q)
  have hsub_mod : (ℚ⟮z₀ ^ q⟯).toSubalgebra.toSubmodule ≤ ℚ⟮z₀⟯.toSubalgebra.toSubmodule := hsub
  rw [← IntermediateField.adjoin.finrank (hz₀.pow q)]
  exact (Submodule.finrank_mono hsub_mod).trans_eq
    ((IntermediateField.adjoin.finrank hz₀).trans hd)

/-- **Polynomial Weil-height lower bound under standard Lean axioms**: every nonzero algebraic
element `α` of infinite multiplicative order over `ℚ` satisfies
`Real.log 2 / (16 * (minpoly ℚ α).natDegree ^ 3) ≤ absLogHeight₁ α` under standard Lean axioms
alone (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem absLogHeight₁_ge_div_natDegree_cube {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α) :
    Real.log 2 / (16 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ absLogHeight₁ α := by
  have hd_pos : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.isIntegral
  rcases le_or_gt (minpoly ℚ α).natDegree 1 with hd1 | hd2
  · have hv := voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_one hα hα0 hord hd1
    rw [voutierHeightLowerBound_one] at hv
    have hd_eq : (minpoly ℚ α).natDegree = 1 := le_antisymm hd1 hd_pos
    rw [hd_eq, Nat.cast_one, one_pow, mul_one]
    linarith [Real.log_pos one_lt_two]
  · have hm_ne : minpoly ℚ α ≠ 0 := minpoly.ne_zero hα.isIntegral
    have hcard_m : Fintype.card ((minpoly ℚ α).rootSet ℂ) = (minpoly ℚ α).natDegree :=
      card_rootSet_eq_natDegree (minpoly.irreducible hα.isIntegral).separable
        (IsAlgClosed.splits _)
    have hnonempty : Nonempty ((minpoly ℚ α).rootSet ℂ) := Fintype.card_pos_iff.mp (by omega)
    let w₀ : (minpoly ℚ α).rootSet ℂ := Classical.arbitrary ((minpoly ℚ α).rootSet ℂ)
    let z₀ : ℂ := w₀.1
    have hz₀_mem : z₀ ∈ (minpoly ℚ α).rootSet ℂ := w₀.2
    have hz₀_alg : IsAlgebraic ℚ z₀ := ⟨minpoly ℚ α, hm_ne, (mem_rootSet.mp hz₀_mem).2⟩
    have hmin_eq : minpoly ℚ z₀ = minpoly ℚ α :=
      eq_of_monic_of_associated (minpoly.monic hz₀_alg.isIntegral) (minpoly.monic hα.isIntegral)
        ((minpoly.irreducible hz₀_alg.isIntegral).associated_of_dvd
          (minpoly.irreducible hα.isIntegral) (minpoly.dvd ℚ z₀ (mem_rootSet.mp hz₀_mem).2))
    have hht_eq : absLogHeight₁ z₀ = absLogHeight₁ α := absLogHeight₁_eq_of_minpoly_eq hmin_eq
    have hht_pos : 0 < absLogHeight₁ z₀ := hht_eq ▸ absLogHeight₁_pos hα.isIntegral hα0 hord
    set P : ℤ[X] := TauCeti.primitiveMinpoly z₀
    set d : ℕ := P.natDegree
    have hd_eq_α : d = (minpoly ℚ α).natDegree := by
      change (TauCeti.primitiveMinpoly z₀).natDegree = _
      rw [TauCeti.natDegree_primitiveMinpoly, hmin_eq]
    have hd_ge2 : 2 ≤ d := by omega
    have hPlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos z₀
    by_cases hlc : 2 ≤ P.leadingCoeff
    · have hM2 : (2 : ℝ) ≤ TauCeti.mahlerMeasure z₀ :=
        (by exact_mod_cast hlc : (2 : ℝ) ≤ P.leadingCoeff).trans
          (TauCeti.leadingCoeff_le_mahlerMeasure z₀)
      have hlogM := Real.log_le_log two_pos hM2
      rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ z₀, hmin_eq, hht_eq, ← hd_eq_α] at hlogM
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have hd2R : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [← hd_eq_α, div_le_iff₀ (by positivity)]
      calc Real.log 2
          ≤ (d : ℝ) * absLogHeight₁ α := hlogM
        _ ≤ (d : ℝ) * absLogHeight₁ α * (16 * (d : ℝ) ^ 2) :=
            le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_absLogHeight₁ α))
              (by nlinarith)
        _ = absLogHeight₁ α * (16 * (d : ℝ) ^ 3) := by ring
    · have hP_mon : P.Monic := Monic.def.mpr (by omega)
      have hz₀_intZ : IsIntegral ℤ z₀ := ⟨P, hP_mon, TauCeti.aeval_primitiveMinpoly hz₀_alg⟩
      obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (4 * d ^ 2) (by positivity)
      have hq_pos : 0 < q := hq_prime.pos
      have hrset_eq : P.rootSet ℂ = (minpoly ℚ z₀).rootSet ℂ :=
        TauCeti.rootSet_primitiveMinpoly z₀ ℂ
      have hcard_P : Fintype.card (P.rootSet ℂ) = d := by
        rw [hd_eq_α, ← hcard_m, ← hmin_eq]
        exact Fintype.card_congr (Set.equivOfEq hrset_eq)
      let e : Fin d ≃ P.rootSet ℂ := (Fintype.equivFinOfCardEq hcard_P).symm
      let z : Fin d → ℂ := fun i ↦ (e i : ℂ)
      have hz_mem : ∀ i : Fin d, z i ∈ P.rootSet ℂ := fun i ↦ (e i).2
      have hz_min : ∀ i : Fin d, minpoly ℚ (z i) = minpoly ℚ z₀ := fun i ↦
        (TauCeti.minpoly_eq_of_aeval_primitiveMinpoly_eq_zero (mem_rootSet.mp (hz_mem i)).2).symm
      have hz_ne : ∀ i : Fin d, z i ≠ 0 := fun i h0 ↦ by
        have hht_i : absLogHeight₁ (z i) = absLogHeight₁ z₀ :=
          absLogHeight₁_eq_of_minpoly_eq (hz_min i)
        rw [h0, absLogHeight₁_zero] at hht_i; linarith
      have hz_intQ : ∀ r : Fin d, IsIntegral ℚ (z r) := fun r ↦
        ⟨P.map (algebraMap ℤ ℚ), hP_mon.map _, by
          rw [← aeval_def, aeval_map_algebraMap]; exact (mem_rootSet.mp (hz_mem r)).2⟩
      have hz_deg : ∀ r : Fin d, (minpoly ℚ (z r)).natDegree = d := fun r ↦ by
        rw [hz_min r, hmin_eq, hd_eq_α]
      have hzq_inj : Function.Injective (fun i : Fin d ↦ z i ^ q) := by
        intro i j hij
        by_contra hne
        have hzi_ne_zj : z i ≠ z j := fun h ↦ hne (e.injective (Subtype.ext h))
        set ζ : ℂ := z i / z j
        have hζ1 : ζ ≠ 1 := div_ne_one_of_ne hzi_ne_zj
        have hζq : ζ ^ q = 1 := by
          dsimp only at hij; rw [div_pow, hij, div_self (pow_ne_zero q (hz_ne j))]
        have hord_ζ : orderOf ζ = q := by
          rcases hq_prime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζq) with h1 | hq'
          · exact absurd (orderOf_eq_one_iff.mp h1) hζ1
          · exact hq'
        have hprim : IsPrimitiveRoot ζ q := hord_ζ ▸ IsPrimitiveRoot.orderOf ζ
        have hζ_intZ : IsIntegral ℤ ζ := IsPrimitiveRoot.isIntegral hprim hq_pos
        have hζ_intQ : IsIntegral ℚ ζ := hζ_intZ.tower_top (A := ℚ)
        have hdeg_ζ : q - 1 ≤ (minpoly ℚ ζ).natDegree := by
          have h1 := hprim.totient_le_degree_minpoly
          rw [Nat.totient_prime hq_prime] at h1
          have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ_intZ
          rw [hmap, (minpoly.monic hζ_intZ).natDegree_map]; exact h1
        have hfr_tot : (minpoly ℚ ζ).natDegree ≤ d ^ 2 :=
          finrank_div_mem_adjoin_le (hz_intQ i) (hz_intQ j) (hz_deg i) (hz_deg j) hζ_intQ rfl
        omega
      set Mq : ℤ[X] := minpoly ℤ (z₀ ^ q)
      have hzq_intZ : IsIntegral ℤ (z₀ ^ q) := hz₀_intZ.pow q
      have hMq_mon : Mq.Monic := minpoly.monic hzq_intZ
      have hMq_root : ∀ i : Fin d, z i ^ q ∈ Mq.rootSet ℂ := fun i ↦ by
        rw [mem_rootSet_of_ne hMq_mon.ne_zero]
        have hdvdP : P ∣ expand ℤ q Mq :=
          (TauCeti.primitiveMinpoly_dvd_iff hz₀_alg).mpr
            (by rw [expand_aeval]; exact minpoly.aeval ℤ (z₀ ^ q))
        rcases hdvdP with ⟨R, hR⟩
        have hexp0 : aeval (z i) (expand ℤ q Mq) = 0 := by
          rw [hR, map_mul, (mem_rootSet.mp (hz_mem i)).2, zero_mul]
        rwa [expand_aeval] at hexp0
      have hMq_deg : Mq.natDegree = d := by
        have hle1 : d ≤ Fintype.card (Mq.rootSet ℂ) :=
          Fintype.card_fin d ▸ Fintype.card_le_of_injective
            (fun i : Fin d ↦ (⟨z i ^ q, hMq_root i⟩ : Mq.rootSet ℂ))
            (fun i j h ↦ hzq_inj (congrArg Subtype.val h))
        have hle2 : Fintype.card (Mq.rootSet ℂ) ≤ Mq.natDegree := card_rootSet_int_le hMq_mon
        have hle3 : Mq.natDegree ≤ d := by
          have hdeg_eq : (minpoly ℚ (z₀ ^ q)).natDegree = Mq.natDegree := by
            rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hzq_intZ, hMq_mon.natDegree_map]
          rw [← hdeg_eq]
          exact finrank_pow_adjoin_le hz₀_alg.isIntegral (by rw [hmin_eq, hd_eq_α])
        omega
      let f_q : Fin Mq.natDegree → Mq.rootSet ℂ := fun i ↦ ⟨z (i.cast hMq_deg) ^ q, hMq_root _⟩
      have hf_q_inj : Function.Injective f_q := fun i j h ↦
        Fin.ext (by simpa using congrArg Fin.val (hzq_inj (congrArg Subtype.val h)))
      have hcard_Mq : Fintype.card (Mq.rootSet ℂ) = Fintype.card (Fin Mq.natDegree) := by
        rw [Fintype.card_fin]
        exact le_antisymm (card_rootSet_int_le hMq_mon)
          (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f_q hf_q_inj)
      let e_q : Fin Mq.natDegree ≃ Mq.rootSet ℂ :=
        Equiv.ofBijective f_q ((Fintype.bijective_iff_injective_and_card f_q).mpr
          ⟨hf_q_inj, hcard_Mq.symm⟩)
      have hdiscr_A : (1 : ℝ) ≤ ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 :=
        one_le_discr_prod hP_mon e
      have hdiscr_B : (1 : ℝ) ≤ ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖z i ^ q - z j ^ q‖ ^ 2 := by
        refine (one_le_discr_prod hMq_mon e_q).trans_eq ?_
        refine Fintype.prod_equiv (finCongr hMq_deg) _ _ fun i ↦ ?_
        refine Finset.prod_nbij (fun j ↦ j.cast hMq_deg) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ioi] at hj ⊢; exact hj
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj; exact ⟨j.cast hMq_deg.symm, by
            rw [Finset.mem_coe, Finset.mem_Ioi, Fin.lt_def] at hj ⊢; simpa using hj, Fin.ext rfl⟩
        · intro j _; rfl
      obtain ⟨H, hH⟩ := exists_freshman_quot P hq_prime
      have hPC_split := monic_prod_roots_eq hP_mon e
      have hcross : ((q : ℝ) ^ (2 * d)) ≤ ∏ j : Fin d, ∏ i : Fin d, ‖z j ^ q - z i‖ ^ 2 := by
        have heval_prod : ∀ j : Fin d, ∏ i : Fin d, (z j ^ q - z i) =
            (q : ℂ) * (H.map (Int.castRingHom ℂ)).eval (z j) := fun j ↦ by
          have h1 : (P.map (Int.castRingHom ℂ)).eval (z j ^ q) =
              ∏ i : Fin d, (z j ^ q - z i) := by
            rw [hPC_split, eval_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp [z]
          have hPj : (P.map (Int.castRingHom ℂ)).eval (z j) = 0 := by
            have := (mem_rootSet.mp (hz_mem j)).2
            rwa [aeval_def, ← eval_map, algebraMap_int_eq] at this
          have h2 : (P.map (Int.castRingHom ℂ)).eval (z j ^ q) =
              (q : ℂ) * (H.map (Int.castRingHom ℂ)).eval (z j) := by
            have hh := congrArg (fun f ↦ (f.map (Int.castRingHom ℂ)).eval (z j)) hH
            simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_expand,
              Polynomial.map_mul, expand_eval, hPj, zero_pow hq_pos.ne'] using hh
          exact h1.symm.trans h2
        set nH := H.natDegree
        have hres_int : ∏ j : Fin d, (H.map (Int.castRingHom ℂ)).eval (z j) =
            (P.resultant H d nH : ℂ) := by
          have hdegH : (H.map (Int.castRingHom ℂ)).natDegree ≤ nH := natDegree_map_le
          have hlc1 : ∏ i ∈ (Finset.univ : Finset (Fin d)),
              (X - C (z i)).leadingCoeff ≠ 0 := by simp [(monic_X_sub_C _).leadingCoeff]
          have hprod := resultant_prod_left Finset.univ (fun i : Fin d ↦ X - C (z i))
            (H.map (Int.castRingHom ℂ)) nH hlc1 hdegH
          have hdeg_prod : (∏ i : Fin d, (X - C (z i))).natDegree = d := by
            rw [natDegree_prod_of_monic Finset.univ (fun i ↦ X - C (z i))
              (fun _ _ ↦ monic_X_sub_C _)]
            simp
          have hterm_eq : ∀ x : Fin d,
              (X - C (z x)).resultant (H.map (Int.castRingHom ℂ)) (X - C (z x)).natDegree nH =
              (H.map (Int.castRingHom ℂ)).eval (z x) := fun x ↦ by
            rw [natDegree_X_sub_C]
            exact resultant_X_sub_C_left (H.map (Int.castRingHom ℂ)) nH (z x) hdegH
          have hmap_res := resultant_map_map P H d nH (Int.castRingHom ℂ)
          rw [Int.coe_castRingHom] at hmap_res
          rw [hdeg_prod, Finset.prod_congr rfl fun x _ ↦ hterm_eq x] at hprod
          rw [← hprod, ← hPC_split, hmap_res]
        have hres_ne : P.resultant H d nH ≠ 0 := by
          intro h0
          have hprod0 : ∏ j : Fin d, ((q : ℂ) * (H.map (Int.castRingHom ℂ)).eval (z j)) = 0 := by
            rw [Finset.prod_mul_distrib, hres_int, h0, Int.cast_zero, mul_zero]
          rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, _, hj0⟩
          have hj1 : ∏ i : Fin d, (z j ^ q - z i) = 0 := by rw [heval_prod j]; exact hj0
          have hev0 : aeval (z j ^ q) P = 0 := by
            rw [aeval_def, ← eval_map, algebraMap_int_eq, hPC_split, eval_prod]
            simp only [eval_sub, eval_X, eval_C]
            exact hj1
          have hmin_jq := TauCeti.minpoly_eq_of_aeval_primitiveMinpoly_eq_zero hev0
          have hht_jq : absLogHeight₁ (z j ^ q) = absLogHeight₁ z₀ :=
            absLogHeight₁_eq_of_minpoly_eq hmin_jq.symm
          have hht_j : absLogHeight₁ (z j) = absLogHeight₁ z₀ :=
            absLogHeight₁_eq_of_minpoly_eq (hz_min j)
          rw [absLogHeight₁_pow, hht_j] at hht_jq
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
          nlinarith
        have hnorm_prod : ((q : ℝ) ^ d) ≤ ∏ j : Fin d, ∏ i : Fin d, ‖z j ^ q - z i‖ := by
          have h1 : (1 : ℝ) ≤ ‖(P.resultant H d nH : ℂ)‖ := by
            rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hres_ne
          calc ((q : ℝ) ^ d) = (q : ℝ) ^ d * 1 := (mul_one _).symm
            _ ≤ (q : ℝ) ^ d * ‖(P.resultant H d nH : ℂ)‖ := by gcongr
            _ = ‖∏ j : Fin d, ((q : ℂ) * (H.map (Int.castRingHom ℂ)).eval (z j))‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  norm_mul, norm_pow, Complex.norm_natCast, hres_int]
            _ = ∏ j : Fin d, ∏ i : Fin d, ‖z j ^ q - z i‖ := by
                rw [norm_prod]
                exact Finset.prod_congr rfl fun j _ ↦ by rw [← heval_prod j, norm_prod]
        calc ((q : ℝ) ^ (2 * d)) = ((q : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ (∏ j : Fin d, ∏ i : Fin d, ‖z j ^ q - z i‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hnorm_prod 2
          _ = ∏ j : Fin d, ∏ i : Fin d, ‖z j ^ q - z i‖ ^ 2 := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_pow _ 2 _).symm
      have hM_prod : (∏ i : Fin d, max 1 ‖z i‖) = TauCeti.mahlerMeasure z₀ := by
        rw [TauCeti.mahlerMeasure_def, show TauCeti.primitiveMinpoly z₀ = P from rfl, hPC_split]
        have hmah : ∀ s : Finset (Fin d),
            (∏ i ∈ s, (X - C (z i))).mahlerMeasure = ∏ i ∈ s, max 1 ‖z i‖ := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul,
              mahlerMeasure_X_sub_C, ih]
        exact (hmah Finset.univ).symm
      have hM_ge1 : 1 ≤ TauCeti.mahlerMeasure z₀ := TauCeti.one_le_mahlerMeasure z₀
      have hmax_pow : ∀ i : Fin d, max 1 ‖z i ^ q‖ = max 1 ‖z i‖ ^ q := fun i ↦ by
        rw [norm_pow]
        rcases le_total 1 ‖z i‖ with h1 | h1
        · rw [max_eq_right h1, max_eq_right (one_le_pow₀ h1)]
        · rw [max_eq_left h1, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h1)]
      let u2 : Fin (d + d) → ℂ := Fin.addCases z (fun i ↦ z i ^ q)
      have hu2_prod : (∏ a : Fin (d + d), max 1 ‖u2 a‖ ^ (2 * (d + d) - 2)) =
          TauCeti.mahlerMeasure z₀ ^ ((q + 1) * (4 * d - 2)) := by
        rw [show 2 * (d + d) - 2 = 4 * d - 2 by omega, Fin.prod_univ_add]
        have hl : (∏ i : Fin d, max 1 ‖u2 (Fin.castAdd d i)‖ ^ (4 * d - 2)) =
            TauCeti.mahlerMeasure z₀ ^ (4 * d - 2) := by
          rw [Finset.prod_congr rfl (fun i _ ↦
              show max 1 ‖u2 (Fin.castAdd d i)‖ ^ (4 * d - 2) = max 1 ‖z i‖ ^ (4 * d - 2) by
                dsimp only [u2]; rw [Fin.addCases_left]),
            Finset.prod_pow, hM_prod]
        have hr : (∏ i : Fin d, max 1 ‖u2 (Fin.natAdd d i)‖ ^ (4 * d - 2)) =
            TauCeti.mahlerMeasure z₀ ^ (q * (4 * d - 2)) := by
          rw [Finset.prod_congr rfl (fun i _ ↦
              show max 1 ‖u2 (Fin.natAdd d i)‖ ^ (4 * d - 2) = (max 1 ‖z i‖ ^ (4 * d - 2)) ^ q by
                dsimp only [u2]
                rw [Fin.addCases_right, hmax_pow i, ← pow_mul, mul_comm q, pow_mul]),
            Finset.prod_pow, Finset.prod_pow, hM_prod, ← pow_mul, mul_comm (4 * d - 2) q]
        rw [hl, hr, ← pow_add, show 4 * d - 2 + q * (4 * d - 2) = (q + 1) * (4 * d - 2) by ring]
      have hvand := vandermonde_hadamard_sq (d + d) u2
      rw [prod_Ioi_addCases, hu2_prod, show d + d = 2 * d by omega] at hvand
      have hlo : (q : ℝ) ^ (2 * d) ≤
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) *
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖z i ^ q - z j ^ q‖ ^ 2) *
          (∏ j : Fin d, ∏ i : Fin d, ‖z j ^ q - z i‖ ^ 2) := by
        calc (q : ℝ) ^ (2 * d) = 1 * (q : ℝ) ^ (2 * d) := (one_mul _).symm
          _ ≤ _ := mul_le_mul (one_le_mul_of_one_le_of_one_le hdiscr_A hdiscr_B) hcross
              (by positivity) (by positivity)
      have hq_pow : (2 : ℝ) ^ (2 * d) * ((2 * d : ℕ) : ℝ) ^ (2 * d) ≤ (q : ℝ) ^ (2 * d) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 * (2 * d) ≤ q by nlinarith)) (2 * d)
      have hM_pow : (2 : ℝ) ^ (2 * d) ≤ TauCeti.mahlerMeasure z₀ ^ (32 * d ^ 3) := by
        have hcomb := hq_pow.trans (hlo.trans hvand)
        have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) ^ (2 * d) := by positivity
        have h1 : (2 : ℝ) ^ (2 * d) ≤ TauCeti.mahlerMeasure z₀ ^ ((q + 1) * (4 * d - 2)) :=
          le_of_mul_le_mul_left (by linarith) h2d_pos
        have hexp_le : (q + 1) * (4 * d - 2) ≤ 32 * d ^ 3 := by
          have hq8 : q + 1 ≤ 8 * d ^ 2 + 1 := by omega
          calc (q + 1) * (4 * d - 2) ≤ (8 * d ^ 2 + 1) * (4 * d - 2) := Nat.mul_le_mul_right _ hq8
            _ ≤ 32 * d ^ 3 := by
                have hsub : 4 * d - 2 < 4 * d := by omega
                nlinarith
        exact h1.trans (pow_le_pow_right₀ hM_ge1 hexp_le)
      have hlog := Real.log_le_log (by positivity) hM_pow
      rw [Real.log_pow, Real.log_pow, TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ z₀,
        hmin_eq, hht_eq, ← hd_eq_α] at hlog
      rw [← hd_eq_α, div_le_iff₀ (by positivity)]
      push_cast at hlog
      have hdiv : 2 * (d : ℝ) * (Real.log 2 - 16 * (d : ℝ) ^ 3 * absLogHeight₁ α) ≤ 0 := by
        linarith
      have hle0 := nonpos_of_mul_nonpos_right hdiv (by positivity : (0 : ℝ) < 2 * (d : ℝ))
      linarith

end Papers.arxiv_2210_00086
