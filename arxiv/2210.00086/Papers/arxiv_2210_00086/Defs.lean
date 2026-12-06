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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.FieldTheory.Minpoly.Primitive
public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.NumberTheory.Polynomial.LacunaryPolynomial

/-!
# Core Definitions and Encoding for Algebraic Equations with Exponents (`arXiv:2210.00086`, §1–6)

This module defines systems of algebraic equations with integer exponents over `AlgebraicClosure ℚ`,
their binary encodings and bit-sizes (`uniformSize`, `fixedBaseSize`), the primitive-element
reduction between a single equation over a finite extension `K / ℚ(α)` and a system over `ℚ(α)`,
and the block, cluster, gap, and maximum-span invariants used throughout the paper.
-/

public section

namespace Papers.arxiv_2210_00086

open Polynomial
open scoped IntermediateField

/-! ### Section 1: Systems of Algebraic Equations with Exponents -/

/-- A system of `s` algebraic equations with integer exponents in `k` unknowns over
`AlgebraicClosure ℚ`:
`∑_{j} q_{ij} α_i^{x_j} = q_{i0}` for `i = 1, …, s`,
where `α_i ∈ ℚ̄ \ {0, 1}` and `q_{ij} = ∑_{h=0}^{d_i - 1} r_{ij}^h α_i^h ∈ ℚ(α_i)` with
`d_i = deg(α_i)`. -/
structure ExpSystem (s k : ℕ) where
  /-- The `s` algebraic bases `α₁, …, αₛ ∈ ℚ̄ \ {0, 1}`. -/
  base : Fin s → AlgebraicClosure ℚ
  /-- Each base is nonzero. -/
  base_ne_zero : ∀ i, base i ≠ 0
  /-- Each base is not equal to `1`. -/
  base_ne_one : ∀ i, base i ≠ 1
  /-- Left-hand side rational coordinate vectors `(r_{ij}^0, …, r_{ij}^{d_i - 1}) ∈ ℚ^{d_i}`. -/
  lhsCoord : (i : Fin s) → Fin k → Fin (minpoly ℚ (base i)).natDegree → ℚ
  /-- Right-hand side rational coordinate vectors `(r_{i0}^0, …, r_{i0}^{d_i - 1}) ∈ ℚ^{d_i}`. -/
  rhsCoord : (i : Fin s) → Fin (minpoly ℚ (base i)).natDegree → ℚ

/-- A single algebraic equation with exponents (`s = 1`). -/
abbrev ExpEquation (k : ℕ) := ExpSystem 1 k

/-- The degree `deg(α_i) = (minpoly ℚ α_i).natDegree` of the `i`-th base. -/
@[expose] noncomputable def ExpSystem.baseDeg {s k : ℕ} (E : ExpSystem s k) (i : Fin s) : ℕ :=
  (minpoly ℚ (E.base i)).natDegree

@[simp]
theorem ExpSystem.baseDeg_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    E.baseDeg i = (minpoly ℚ (E.base i)).natDegree := rfl

theorem ExpSystem.one_le_baseDeg {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    1 ≤ E.baseDeg i :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (E.base i))

/-- Left-hand side algebraic coefficient `q_{ij} = ∑_{h=0}^{d_i - 1} r_{ij}^h α_i^h ∈ ℚ(α_i)`. -/
@[expose] noncomputable def ExpSystem.lhsCoeff {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (j : Fin k) : AlgebraicClosure ℚ :=
  ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
    (E.lhsCoord i j h : AlgebraicClosure ℚ) * (E.base i) ^ (h : ℕ)

theorem ExpSystem.lhsCoeff_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k) :
    E.lhsCoeff i j =
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        (E.lhsCoord i j h : AlgebraicClosure ℚ) * (E.base i) ^ (h : ℕ) := rfl

/-- Right-hand side algebraic coefficient `q_{i0} = ∑_{h=0}^{d_i - 1} r_{i0}^h α_i^h ∈ ℚ(α_i)`. -/
@[expose] noncomputable def ExpSystem.rhsCoeff {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    AlgebraicClosure ℚ :=
  ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
    (E.rhsCoord i h : AlgebraicClosure ℚ) * (E.base i) ^ (h : ℕ)

theorem ExpSystem.rhsCoeff_def {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    E.rhsCoeff i =
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        (E.rhsCoord i h : AlgebraicClosure ℚ) * (E.base i) ^ (h : ℕ) := rfl

/-- An integer tuple `x ∈ ℤ^k` is a solution of `E` iff `∑_j q_{ij} α_i^{x_j} = q_{i0}`
for every `i ∈ Fin s`. -/
@[expose] def ExpSystem.IsSolution {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ) : Prop :=
  ∀ i : Fin s, ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (x j) = E.rhsCoeff i

@[simp]
theorem ExpSystem.isSolution_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ) :
    E.IsSolution x ↔
      ∀ i : Fin s, ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (x j) = E.rhsCoeff i :=
  Iff.rfl

/-- `E` has at least one integer solution `x ∈ ℤ^k`. -/
@[expose] def ExpSystem.HasSolution {s k : ℕ} (E : ExpSystem s k) : Prop :=
  ∃ x : Fin k → ℤ, E.IsSolution x

theorem ExpSystem.hasSolution_iff {s k : ℕ} (E : ExpSystem s k) :
    E.HasSolution ↔ ∃ x : Fin k → ℤ, E.IsSolution x :=
  Iff.rfl

/-- `E` is homogeneous (`q_{i0} = 0` for every equation `i`). -/
@[expose] def ExpSystem.IsHomogeneous {s k : ℕ} (E : ExpSystem s k) : Prop :=
  ∀ i : Fin s, E.rhsCoord i = 0

theorem ExpSystem.isHomogeneous_iff {s k : ℕ} (E : ExpSystem s k) :
    E.IsHomogeneous ↔ ∀ i : Fin s, E.rhsCoord i = 0 :=
  Iff.rfl

@[simp]
theorem ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous {s k : ℕ} {E : ExpSystem s k}
    (hE : E.IsHomogeneous) (i : Fin s) : E.rhsCoeff i = 0 := by
  simp [ExpSystem.rhsCoeff_def, hE i]

/-- All rational coordinates `r_{ij}^h` and `r_{i0}^h` are integers (`q_{ij} ∈ ℤ[α_i]`). -/
@[expose] def ExpSystem.HasIntCoeffs {s k : ℕ} (E : ExpSystem s k) : Prop :=
  (∀ i j h, (E.lhsCoord i j h).den = 1) ∧ (∀ i h, (E.rhsCoord i h).den = 1)

theorem ExpSystem.hasIntCoeffs_iff {s k : ℕ} (E : ExpSystem s k) :
    E.HasIntCoeffs ↔
      (∀ i j h, (E.lhsCoord i j h).den = 1) ∧ (∀ i h, (E.rhsCoord i h).den = 1) :=
  Iff.rfl

/-- Every unknown `x_j` appears with at least one nonzero coefficient `q_{ij} ≠ 0`. -/
@[expose] def ExpSystem.IsNontrivialVar {s k : ℕ} (E : ExpSystem s k) : Prop :=
  ∀ j : Fin k, ∃ i : Fin s, E.lhsCoeff i j ≠ 0

theorem ExpSystem.isNontrivialVar_iff {s k : ℕ} (E : ExpSystem s k) :
    E.IsNontrivialVar ↔ ∀ j : Fin k, ∃ i : Fin s, E.lhsCoeff i j ≠ 0 :=
  Iff.rfl

/-- Every base `α_i` has infinite multiplicative order (`α_i ∉ 𝒰`). -/
@[expose] def ExpSystem.IsPureNonROU {s k : ℕ} (E : ExpSystem s k) : Prop :=
  ∀ i : Fin s, ¬IsOfFinOrder (E.base i)

theorem ExpSystem.isPureNonROU_iff {s k : ℕ} (E : ExpSystem s k) :
    E.IsPureNonROU ↔ ∀ i : Fin s, ¬IsOfFinOrder (E.base i) :=
  Iff.rfl

/-- The first `t` bases are non-roots of unity and the remaining `s - t` bases are roots
of unity. -/
@[expose] def ExpSystem.IsSplitROU {s k : ℕ} (E : ExpSystem s k) (t : ℕ) : Prop :=
  t ≤ s ∧
    (∀ i : Fin s, (i : ℕ) < t → ¬IsOfFinOrder (E.base i)) ∧
    (∀ i : Fin s, t ≤ (i : ℕ) → IsOfFinOrder (E.base i))

theorem ExpSystem.isSplitROU_iff {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    E.IsSplitROU t ↔
      t ≤ s ∧
        (∀ i : Fin s, (i : ℕ) < t → ¬IsOfFinOrder (E.base i)) ∧
        (∀ i : Fin s, t ≤ (i : ℕ) → IsOfFinOrder (E.base i)) :=
  Iff.rfl

/-- Homogenization of a system `E` by introducing an auxiliary variable `x_0` (`Fin.cons`) with
coefficient `-q_{i0}` (`eq:semenov5 ↔ eq:semenov6`). -/
@[expose] def ExpSystem.homogenize {s k : ℕ} (E : ExpSystem s k) : ExpSystem s (k + 1) where
  base := E.base
  base_ne_zero := E.base_ne_zero
  base_ne_one := E.base_ne_one
  lhsCoord i := Fin.cases (fun h ↦ -E.rhsCoord i h) (fun j h ↦ E.lhsCoord i j h)
  rhsCoord _ _ := 0

@[simp]
theorem ExpSystem.homogenize_isHomogeneous {s k : ℕ} (E : ExpSystem s k) :
    E.homogenize.IsHomogeneous := by
  intro _; rfl

@[simp]
theorem ExpSystem.homogenize_lhsCoeff_zero {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    E.homogenize.lhsCoeff i 0 = -E.rhsCoeff i := by
  simp [ExpSystem.homogenize, ExpSystem.lhsCoeff_def, ExpSystem.rhsCoeff_def,
    Finset.sum_neg_distrib]

@[simp]
theorem ExpSystem.homogenize_lhsCoeff_succ {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (j : Fin k) :
    E.homogenize.lhsCoeff i j.succ = E.lhsCoeff i j := by
  simp [ExpSystem.homogenize, ExpSystem.lhsCoeff_def]

/-- `E` has a solution if and only if `E.homogenize` has a solution
(`eq:semenov5 ↔ eq:semenov6`). -/
theorem ExpSystem.homogenize_hasSolution_iff {s k : ℕ} (E : ExpSystem s k) :
    E.HasSolution ↔ E.homogenize.HasSolution := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Fin.cons 0 x, fun i ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [ExpSystem.homogenize_lhsCoeff_zero, ExpSystem.homogenize_lhsCoeff_succ,
      ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous E.homogenize_isHomogeneous i,
      Fin.cons_zero, Fin.cons_succ, zpow_zero, mul_one]
    have hbase : E.homogenize.base i = E.base i := rfl
    simp only [hbase, hx i, neg_add_cancel]
  · rintro ⟨y, hy⟩
    refine ⟨fun j ↦ y j.succ - y 0, fun i ↦ ?_⟩
    have hyi := hy i
    rw [Fin.sum_univ_succ] at hyi
    simp only [ExpSystem.homogenize_lhsCoeff_zero, ExpSystem.homogenize_lhsCoeff_succ,
      ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous E.homogenize_isHomogeneous i] at hyi
    have hbase0 : E.base i ≠ 0 := E.base_ne_zero i
    have hyi' : -E.rhsCoeff i * (E.base i) ^ (y 0) +
        ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ) = 0 := hyi
    have hmul : (∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ - y 0)) *
        (E.base i) ^ (y 0) = E.rhsCoeff i * (E.base i) ^ (y 0) := by
      calc (∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ - y 0)) * (E.base i) ^ (y 0)
          = ∑ j : Fin k, E.lhsCoeff i j * ((E.base i) ^ (y j.succ - y 0) * (E.base i) ^ (y 0)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← zpow_add₀ hbase0, sub_add_cancel]
        _ = E.rhsCoeff i * (E.base i) ^ (y 0) := by
              linear_combination hyi'
    exact mul_right_cancel₀ (zpow_ne_zero (y 0) hbase0) hmul

/-! ### Section 1.1: Bit-Size Measures `uniformSize` and `fixedBaseSize` (`eq:size`) -/

/-- Bit-size `log₂(|a| + 1) + log₂(|b| + 1)` of a rational number `r = a / b` in lowest terms. -/
@[expose] noncomputable def ratBitSize (r : ℚ) : ℝ :=
  Real.logb 2 ((r.num.natAbs : ℝ) + 1) + Real.logb 2 ((r.den : ℝ) + 1)

theorem ratBitSize_def (r : ℚ) :
    ratBitSize r = Real.logb 2 ((r.num.natAbs : ℝ) + 1) + Real.logb 2 ((r.den : ℝ) + 1) := rfl

theorem one_le_ratBitSize (r : ℚ) : 1 ≤ ratBitSize r := by
  have h1 : (1 : ℝ) ≤ (r.num.natAbs : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 _
  have h2 : (2 : ℝ) ≤ (r.den : ℝ) + 1 := by
    have hd : 1 ≤ r.den := r.pos
    exact_mod_cast Nat.succ_le_succ hd
  have hl1 : 0 ≤ Real.logb 2 ((r.num.natAbs : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) h1
  have hl2 : 1 ≤ Real.logb 2 ((r.den : ℝ) + 1) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((r.den : ℝ) + 1) :=
          (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h2
  linarith [ratBitSize_def r]

@[simp]
theorem ratBitSize_neg (r : ℚ) : ratBitSize (-r) = ratBitSize r := by
  simp [ratBitSize_def]

@[simp]
theorem ratBitSize_zero : ratBitSize 0 = 1 := by
  simp only [ratBitSize_def, Rat.num_zero, Int.natAbs_zero, Nat.cast_zero, zero_add,
    Real.logb_one, Rat.den_zero, Nat.cast_one]
  norm_num

/-- Fixed-base input bit-size `∑_i ∑_j ∑_h (log₂(|a_{ij}^h| + 1) + log₂(|b_{ij}^h| + 1))`. -/
@[expose] noncomputable def fixedBaseSize {s k : ℕ} (E : ExpSystem s k) : ℝ :=
  ∑ i : Fin s,
    ((∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h))

theorem fixedBaseSize_def {s k : ℕ} (E : ExpSystem s k) :
    fixedBaseSize E =
      ∑ i : Fin s,
        ((∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
          ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) := rfl

theorem zero_le_fixedBaseSize {s k : ℕ} (E : ExpSystem s k) : 0 ≤ fixedBaseSize E := by
  rw [fixedBaseSize_def]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun h _ ↦
      le_trans zero_le_one (one_le_ratBitSize _)
  · exact Finset.sum_nonneg fun h _ ↦ le_trans zero_le_one (one_le_ratBitSize _)

/-- Bit-size `∑_{j=0}^{d} log₂(|c_j| + 2)` of the primitive integer minimal polynomial
`p_α(x) = ∑_{j=0}^d c_j x^j ∈ ℤ[x]`. -/
@[expose] noncomputable def basePolyBitSize (α : AlgebraicClosure ℚ) : ℝ :=
  ∑ j ∈ Finset.range ((TauCeti.primitiveMinpoly α).natDegree + 1),
    Real.logb 2 ((((TauCeti.primitiveMinpoly α).coeff j).natAbs : ℝ) + 2)

theorem basePolyBitSize_def (α : AlgebraicClosure ℚ) :
    basePolyBitSize α =
      ∑ j ∈ Finset.range ((TauCeti.primitiveMinpoly α).natDegree + 1),
        Real.logb 2 ((((TauCeti.primitiveMinpoly α).coeff j).natAbs : ℝ) + 2) := rfl

theorem natDegree_lt_basePolyBitSize (α : AlgebraicClosure ℚ) :
    ((minpoly ℚ α).natDegree : ℝ) < basePolyBitSize α := by
  have hdeg : (TauCeti.primitiveMinpoly α).natDegree = (minpoly ℚ α).natDegree :=
    TauCeti.natDegree_primitiveMinpoly α
  have hterm : ∀ j ∈ Finset.range ((TauCeti.primitiveMinpoly α).natDegree + 1),
      (1 : ℝ) ≤ Real.logb 2 ((((TauCeti.primitiveMinpoly α).coeff j).natAbs : ℝ) + 2) := by
    intro j _
    have hnn : (0 : ℝ) ≤ ((TauCeti.primitiveMinpoly α).coeff j).natAbs := Nat.cast_nonneg _
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((((TauCeti.primitiveMinpoly α).coeff j).natAbs : ℝ) + 2) :=
          (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr (by linarith)
  have hsum : (((TauCeti.primitiveMinpoly α).natDegree + 1 : ℕ) : ℝ) ≤ basePolyBitSize α := by
    rw [basePolyBitSize_def]
    calc (((TauCeti.primitiveMinpoly α).natDegree + 1 : ℕ) : ℝ)
        = ∑ _ ∈ Finset.range ((TauCeti.primitiveMinpoly α).natDegree + 1), (1 : ℝ) := by
            simp
      _ ≤ _ := Finset.sum_le_sum hterm
  rw [hdeg, Nat.cast_add, Nat.cast_one] at hsum
  linarith

/-- Uniform input bit-size `size(E)` (`eq:size`), including both coefficient and base minimal
polynomial bit-lengths. -/
@[expose] noncomputable def uniformSize {s k : ℕ} (E : ExpSystem s k) : ℝ :=
  fixedBaseSize E + ∑ i : Fin s, basePolyBitSize (E.base i)

theorem uniformSize_def {s k : ℕ} (E : ExpSystem s k) :
    uniformSize E = fixedBaseSize E + ∑ i : Fin s, basePolyBitSize (E.base i) := rfl

theorem natDegree_lt_uniformSize {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    ((minpoly ℚ (E.base i)).natDegree : ℝ) < uniformSize E := by
  have h1 := natDegree_lt_basePolyBitSize (E.base i)
  have h2 : basePolyBitSize (E.base i) ≤ ∑ j : Fin s, basePolyBitSize (E.base j) :=
    Finset.single_le_sum (fun j _ ↦ le_trans (Nat.cast_nonneg _)
      (le_of_lt (natDegree_lt_basePolyBitSize (E.base j)))) (Finset.mem_univ i)
  linarith [uniformSize_def E, zero_le_fixedBaseSize E]

theorem fixedBaseSize_homogenize {s k : ℕ} (E : ExpSystem s k) :
    fixedBaseSize E.homogenize = fixedBaseSize E + ∑ i : Fin s, (E.baseDeg i : ℝ) := by
  simp only [fixedBaseSize_def, ExpSystem.homogenize, ExpSystem.baseDeg_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, ratBitSize_neg, ratBitSize_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

theorem uniformSize_homogenize {s k : ℕ} (E : ExpSystem s k) :
    uniformSize E.homogenize = uniformSize E + ∑ i : Fin s, (E.baseDeg i : ℝ) := by
  rw [uniformSize_def, fixedBaseSize_homogenize, uniformSize_def]
  have hbase : ∀ i : Fin s, basePolyBitSize (E.homogenize.base i) = basePolyBitSize (E.base i) :=
    fun _ ↦ rfl
  simp only [hbase]
  ring

/-! ### Section 1.2: Binary Encoding for Decision Problems -/

open Computability

/-- Raw binary-encodable record for an instance of `DP_ℰ` (`se:encoding`):
each base is encoded by its integer minimal polynomial coefficients, and each algebraic
coefficient in `ℚ(α_i)` is encoded by its list of rational coordinates `(num, den)`. -/
structure RawExpSystemInput where
  /-- Number of equations `s`. -/
  numEqs : ℕ
  /-- Number of variables `k`. -/
  numVars : ℕ
  /-- Integer minimal polynomial coefficients `[c_{i0}, …, c_{id_i}]` for each base. -/
  basePolyCoeffs : List (List ℤ)
  /-- Left-hand side rational coordinate pairs `(num, den)` indexed by `(i, j, h)`. -/
  lhsCoords : List (List (List (ℤ × ℤ)))
  /-- Right-hand side rational coordinate pairs `(num, den)` indexed by `(i, h)`. -/
  rhsCoords : List (List (ℤ × ℤ))
  deriving DecidableEq

/-- Flatten a `RawExpSystemInput` into a canonical length-framed integer list for binary
encoding via `encodeBinaryIntList`. -/
@[expose] def RawExpSystemInput.toIntList (inp : RawExpSystemInput) : List ℤ :=
  [(inp.numEqs : ℤ), (inp.numVars : ℤ), (inp.basePolyCoeffs.length : ℤ)] ++
    inp.basePolyCoeffs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
    [(inp.lhsCoords.length : ℤ)] ++
    inp.lhsCoords.flatMap (fun row ↦
      (row.length : ℤ) :: row.flatMap (fun vec ↦
        (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++
    [(inp.rhsCoords.length : ℤ)] ++
    inp.rhsCoords.flatMap (fun vec ↦
      (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))

/-- Binary encoding `encodeRawExpSystem : RawExpSystemInput → List Bool` built on
`Computability.encodeBinaryIntList`. -/
@[expose] def encodeRawExpSystem (inp : RawExpSystemInput) : List Bool :=
  encodeBinaryIntList inp.toIntList

theorem encodeRawExpSystem_def (inp : RawExpSystemInput) :
    encodeRawExpSystem inp = encodeBinaryIntList inp.toIntList := rfl

private lemma parseNatPrefix_inj {a b : ℕ} {l₁ l₂ : List ℤ}
    (h : ((a : ℤ) :: l₁) = ((b : ℤ) :: l₂)) : a = b ∧ l₁ = l₂ := by
  injection h with h1 h2
  exact ⟨Int.ofNat.inj h1, h2⟩

private lemma framedIntLists_inj :
    ∀ {xs ys : List (List ℤ)} {r₁ r₂ : List ℤ},
      xs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++ r₁ =
        ys.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++ r₂ →
      xs.length = ys.length →
      xs = ys ∧ r₁ = r₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | x :: xs, y :: ys, r₁, r₂, h, hlen => by
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at h
      obtain ⟨hxlen, hrest⟩ := parseNatPrefix_inj h
      have hxy : x = y ∧ xs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++ r₁ =
          ys.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++ r₂ :=
        List.append_inj hrest hxlen
      obtain ⟨hxs, hr⟩ := framedIntLists_inj hxy.2 (Nat.succ.inj hlen)
      exact ⟨congrArg₂ List.cons hxy.1 hxs, hr⟩

private lemma framedPairList_inj :
    ∀ {xs ys : List (ℤ × ℤ)} {r₁ r₂ : List ℤ},
      xs.flatMap (fun p ↦ [p.1, p.2]) ++ r₁ =
        ys.flatMap (fun p ↦ [p.1, p.2]) ++ r₂ →
      xs.length = ys.length →
      xs = ys ∧ r₁ = r₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | (a₁, b₁) :: xs, (a₂, b₂) :: ys, r₁, r₂, h, hlen => by
      simp only [List.flatMap_cons, List.cons_append] at h
      injection h with ha h1
      injection h1 with hb h2
      obtain ⟨hxs, hr⟩ := framedPairList_inj h2 (Nat.succ.inj hlen)
      exact ⟨congrArg₂ List.cons (Prod.ext ha hb) hxs, hr⟩

private lemma framedPairVecLists_inj :
    ∀ {xs ys : List (List (ℤ × ℤ))} {r₁ r₂ : List ℤ},
      xs.flatMap (fun vec ↦ (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) ++ r₁ =
        ys.flatMap (fun vec ↦ (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) ++ r₂ →
      xs.length = ys.length →
      xs = ys ∧ r₁ = r₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | x :: xs, y :: ys, r₁, r₂, h, hlen => by
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at h
      obtain ⟨hxlen, hrest⟩ := parseNatPrefix_inj h
      obtain ⟨hxy, htail⟩ := framedPairList_inj hrest hxlen
      obtain ⟨hxs, hr⟩ := framedPairVecLists_inj htail (Nat.succ.inj hlen)
      exact ⟨congrArg₂ List.cons hxy hxs, hr⟩

private lemma framedPairMatLists_inj :
    ∀ {xs ys : List (List (List (ℤ × ℤ)))} {r₁ r₂ : List ℤ},
      xs.flatMap (fun row ↦ (row.length : ℤ) :: row.flatMap (fun vec ↦
        (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++ r₁ =
        ys.flatMap (fun row ↦ (row.length : ℤ) :: row.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++ r₂ →
      xs.length = ys.length →
      xs = ys ∧ r₁ = r₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | x :: xs, y :: ys, r₁, r₂, h, hlen => by
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at h
      obtain ⟨hxlen, hrest⟩ := parseNatPrefix_inj h
      obtain ⟨hxy, htail⟩ := framedPairVecLists_inj hrest hxlen
      obtain ⟨hxs, hr⟩ := framedPairMatLists_inj htail (Nat.succ.inj hlen)
      exact ⟨congrArg₂ List.cons hxy hxs, hr⟩

/-- `encodeRawExpSystem` is injective on `RawExpSystemInput`. -/
theorem encodeRawExpSystem_injective : Function.Injective encodeRawExpSystem := by
  intro a b hab
  have hint : a.toIntList = b.toIntList := encodeBinaryIntList_injective hab
  simp only [RawExpSystemInput.toIntList, List.cons_append, List.nil_append,
    List.append_assoc] at hint
  obtain ⟨hs, h1⟩ := parseNatPrefix_inj hint
  obtain ⟨hk, h2⟩ := parseNatPrefix_inj h1
  obtain ⟨hb_len, h3⟩ := parseNatPrefix_inj h2
  obtain ⟨hb, h4⟩ := framedIntLists_inj h3 hb_len
  obtain ⟨hl_len, h5⟩ := parseNatPrefix_inj h4
  obtain ⟨hl, h6⟩ := framedPairMatLists_inj h5 hl_len
  obtain ⟨hr_len, h7⟩ := parseNatPrefix_inj h6
  have hr7 : a.rhsCoords.flatMap (fun vec ↦
      (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) ++ [] =
      b.rhsCoords.flatMap (fun vec ↦
        (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) ++ [] := by
    simpa using h7
  obtain ⟨hr, _⟩ := framedPairVecLists_inj hr7 hr_len
  cases a; cases b
  simp only [RawExpSystemInput.mk.injEq] at *
  exact ⟨hs, hk, hb, hl, hr⟩

/-- Realization relation: `inp` validly encodes the system `E` when the `i`-th base polynomial
equals `TauCeti.primitiveMinpoly ℚ (E.base i)` and the rational pairs match `E.lhsCoord` and
`E.rhsCoord` in lowest terms. -/
@[expose] def RawExpSystemInput.Encodes {s k : ℕ} (inp : RawExpSystemInput)
    (E : ExpSystem s k) : Prop :=
  inp.numEqs = s ∧ inp.numVars = k ∧
    inp.basePolyCoeffs = (List.finRange s).map (fun i ↦
      (List.range ((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1)).map
        (TauCeti.primitiveMinpoly (E.base i)).coeff) ∧
    inp.lhsCoords = (List.finRange s).map (fun i ↦
      (List.finRange k).map (fun j ↦
        (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
          ((E.lhsCoord i j h).num, ((E.lhsCoord i j h).den : ℤ)))) ∧
    inp.rhsCoords = (List.finRange s).map (fun i ↦
      (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
        ((E.rhsCoord i h).num, ((E.rhsCoord i h).den : ℤ)))

theorem RawExpSystemInput.encodes_iff {s k : ℕ} (inp : RawExpSystemInput) (E : ExpSystem s k) :
    inp.Encodes E ↔
      inp.numEqs = s ∧ inp.numVars = k ∧
        inp.basePolyCoeffs = (List.finRange s).map (fun i ↦
          (List.range ((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1)).map
            (TauCeti.primitiveMinpoly (E.base i)).coeff) ∧
        inp.lhsCoords = (List.finRange s).map (fun i ↦
          (List.finRange k).map (fun j ↦
            (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
              ((E.lhsCoord i j h).num, ((E.lhsCoord i j h).den : ℤ)))) ∧
        inp.rhsCoords = (List.finRange s).map (fun i ↦
          (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
            ((E.rhsCoord i h).num, ((E.rhsCoord i h).den : ℤ))) :=
  Iff.rfl

/-- Canonical valid input encoding of any `E : ExpSystem s k`. -/
@[expose] noncomputable def ExpSystem.toRawInput {s k : ℕ} (E : ExpSystem s k) :
    RawExpSystemInput where
  numEqs := s
  numVars := k
  basePolyCoeffs := (List.finRange s).map (fun i ↦
    (List.range ((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1)).map
      (TauCeti.primitiveMinpoly (E.base i)).coeff)
  lhsCoords := (List.finRange s).map (fun i ↦
    (List.finRange k).map (fun j ↦
      (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
        ((E.lhsCoord i j h).num, ((E.lhsCoord i j h).den : ℤ))))
  rhsCoords := (List.finRange s).map (fun i ↦
    (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
      ((E.rhsCoord i h).num, ((E.rhsCoord i h).den : ℤ)))

theorem ExpSystem.toRawInput_encodes {s k : ℕ} (E : ExpSystem s k) :
    E.toRawInput.Encodes E :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The uniform Diophantine language `DP_ℰ` over binary strings (`List Bool`). -/
@[expose] def uniformExpSystemLanguage : Set (List Bool) :=
  {bs | ∃ (s k : ℕ) (E : ExpSystem s k) (inp : RawExpSystemInput),
    inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution}

theorem mem_uniformExpSystemLanguage_iff (bs : List Bool) :
    bs ∈ uniformExpSystemLanguage ↔
      ∃ (s k : ℕ) (E : ExpSystem s k) (inp : RawExpSystemInput),
        inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution :=
  Iff.rfl

/-- The fixed-base Diophantine language for a single fixed base `α ∈ ℚ̄ \ {0, 1}`. -/
@[expose] def fixedBaseSingleEqLanguage (α : AlgebraicClosure ℚ) : Set (List Bool) :=
  {bs | ∃ (k : ℕ) (E : ExpEquation k) (inp : RawExpSystemInput),
    E.base 0 = α ∧ inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution}

theorem mem_fixedBaseSingleEqLanguage_iff (α : AlgebraicClosure ℚ) (bs : List Bool) :
    bs ∈ fixedBaseSingleEqLanguage α ↔
      ∃ (k : ℕ) (E : ExpEquation k) (inp : RawExpSystemInput),
        E.base 0 = α ∧ inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution :=
  Iff.rfl

/-! ### Section 1.3: Primitive-Element Reduction (`eq:single-eq ↔ eq:system-eq`) -/

/-- Equivalence (`eq:single-eq ↔ eq:system-eq`) between a single exponential equation
`∑_{j=1}^k q_j α^{x_j} = q_0` with coefficients `q_j = ∑_{r=1}^m f_{jr} e_r` over an extension
field `K / ℚ(α)` with `ℚ(α)`-linearly independent basis `e_1, …, e_m` (such as `1, β, …, β^{m-1}`
for a primitive element `β`) and the `m`-equation system `∑_{j=1}^k f_{jr} α^{x_j} = f_{0r}`
over `ℚ(α)`. -/
theorem single_eq_over_ext_iff_system {k m : ℕ} (α : AlgebraicClosure ℚ)
    (e : Fin m → AlgebraicClosure ℚ)
    (he : LinearIndependent ℚ⟮α⟯ e)
    (f : Fin k → Fin m → ℚ⟮α⟯)
    (f₀ : Fin m → ℚ⟮α⟯)
    (x : Fin k → ℤ) :
    (∑ j : Fin k, (∑ r : Fin m, (f j r : AlgebraicClosure ℚ) * e r) * α ^ (x j)) =
      (∑ r : Fin m, (f₀ r : AlgebraicClosure ℚ) * e r) ↔
    ∀ r : Fin m, ∑ j : Fin k, f j r * (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ :
      ℚ⟮α⟯) ^ (x j) = f₀ r := by
  let K := ℚ⟮α⟯
  let αK : K := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hrew : (∑ j : Fin k, (∑ r : Fin m, (f j r : AlgebraicClosure ℚ) * e r) * α ^ (x j)) =
      ∑ r : Fin m, ((∑ j : Fin k, f j r * αK ^ (x j)) : K) • e r := by
    calc (∑ j : Fin k, (∑ r : Fin m, (f j r : AlgebraicClosure ℚ) * e r) * α ^ (x j))
        = ∑ j : Fin k, ∑ r : Fin m, ((f j r : AlgebraicClosure ℚ) * α ^ (x j)) * e r := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin m, ∑ j : Fin k, ((f j r : AlgebraicClosure ℚ) * α ^ (x j)) * e r :=
            Finset.sum_comm
      _ = ∑ r : Fin m, ((∑ j : Fin k, f j r * αK ^ (x j)) : K) • e r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_mul]
            simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_sum, map_mul]
            rfl
  have hrhs : (∑ r : Fin m, (f₀ r : AlgebraicClosure ℚ) * e r) =
      ∑ r : Fin m, f₀ r • e r := by
    refine Finset.sum_congr rfl fun r _ ↦ by simp [Algebra.smul_def]
  rw [hrew, hrhs]
  constructor
  · intro h
    have hinj := Fintype.linearIndependent_iff.mp he
    have hdiff : ∑ r : Fin m, ((∑ j : Fin k, f j r * αK ^ (x j)) - f₀ r) • e r = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    intro r
    exact sub_eq_zero.mp (hinj _ hdiff r)
  · intro h
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [h r]

/-! ### Section 3 & 4: Block Structure, Gap, Cluster Structure, and Maximum Span -/

/-- Extract the `i`-th equation of a system `E : ExpSystem s k` as a single equation
`ExpEquation k`. -/
@[expose] def ExpSystem.eqAt {s k : ℕ} (E : ExpSystem s k) (i : Fin s) : ExpEquation k where
  base _ := E.base i
  base_ne_zero _ := E.base_ne_zero i
  base_ne_one _ := E.base_ne_one i
  lhsCoord _ := E.lhsCoord i
  rhsCoord _ := E.rhsCoord i

/-- Restrict a system `E : ExpSystem s k` to its first `min t s` equations (`E_{\leq t}`). -/
@[expose] def ExpSystem.nonROUSubsystem {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    ExpSystem (min t s) k where
  base i := E.base ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right t s)⟩
  base_ne_zero i := E.base_ne_zero ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right t s)⟩
  base_ne_one i := E.base_ne_one ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right t s)⟩
  lhsCoord i := E.lhsCoord ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right t s)⟩
  rhsCoord i := E.rhsCoord ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right t s)⟩

/-- Condition `(B1)` for a homogeneous single equation `E : ExpEquation k`:
`∑_{i ∈ I} q_i α^{x_i} = 0`. -/
@[expose] def ExpEquation.IsZeroSubsum {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (I : Finset (Fin k)) : Prop :=
  ∑ i ∈ I, E.lhsCoeff 0 i * (E.base 0) ^ (x i) = 0

theorem ExpEquation.isZeroSubsum_iff {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (I : Finset (Fin k)) :
    E.IsZeroSubsum x I ↔ ∑ i ∈ I, E.lhsCoeff 0 i * (E.base 0) ^ (x i) = 0 :=
  Iff.rfl

/-- A subset `I ⊆ Fin k` is a *block* for solution `x` of `E` (`(B1)` and `(B2)`) iff `I` is
nonempty, satisfies `(B1)`, and has no nonempty proper subset satisfying `(B1)`. -/
@[expose] def ExpEquation.IsBlock {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (I : Finset (Fin k)) : Prop :=
  I.Nonempty ∧ E.IsZeroSubsum x I ∧
    ∀ J : Finset (Fin k), J.Nonempty → J ⊂ I → ¬E.IsZeroSubsum x J

theorem ExpEquation.isBlock_iff {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (I : Finset (Fin k)) :
    E.IsBlock x I ↔
      I.Nonempty ∧ E.IsZeroSubsum x I ∧
        ∀ J : Finset (Fin k), J.Nonempty → J ⊂ I → ¬E.IsZeroSubsum x J :=
  Iff.rfl

/-- A finite collection of blocks covering `Fin k` pairwise disjointly (`block structure`). -/
@[expose] def ExpEquation.IsBlockStructure {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (ℬ : Finset (Finset (Fin k))) : Prop :=
  (∀ I ∈ ℬ, E.IsBlock x I) ∧
    (ℬ : Set (Finset (Fin k))).PairwiseDisjoint id ∧
    ℬ.biUnion id = Finset.univ

theorem ExpEquation.isBlockStructure_iff {k : ℕ} (E : ExpEquation k) (x : Fin k → ℤ)
    (ℬ : Finset (Finset (Fin k))) :
    E.IsBlockStructure x ℬ ↔
      (∀ I ∈ ℬ, E.IsBlock x I) ∧
        (ℬ : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        ℬ.biUnion id = Finset.univ :=
  Iff.rfl

/-- Characteristic shift vector `Δ_I ∈ ℤ^k` (`1` on `I`, `0` outside `I`). -/
@[expose] def blockDelta {k : ℕ} (I : Finset (Fin k)) : Fin k → ℤ :=
  fun i ↦ if i ∈ I then 1 else 0

theorem blockDelta_def {k : ℕ} (I : Finset (Fin k)) (i : Fin k) :
    blockDelta I i = if i ∈ I then 1 else 0 := rfl

/-- The image `{x_i | i ∈ I} ⊆ ℤ` of a nonempty index set `I`. -/
@[expose] def blockSet {k : ℕ} (x : Fin k → ℤ) (I : Finset (Fin k)) : Finset ℤ :=
  I.image x

theorem blockSet_def {k : ℕ} (x : Fin k → ℤ) (I : Finset (Fin k)) :
    blockSet x I = I.image x := rfl

/-- The span `max(x_I) - min(x_I) ≥ 0` of a nonempty index set `I` under `x : Fin k → ℤ`. -/
@[expose] def blockSpan {k : ℕ} (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty) : ℕ :=
  ((blockSet x I).max' (hI.image x) - (blockSet x I).min' (hI.image x)).toNat

theorem blockSpan_def {k : ℕ} (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty) :
    blockSpan x I hI =
      ((blockSet x I).max' (hI.image x) - (blockSet x I).min' (hI.image x)).toNat := rfl

/-- Maximum span `max_span(E)` of a homogeneous equation `E` (`0` if `E` has no solutions). -/
@[expose] noncomputable def maxSpanEq {k : ℕ} (E : ExpEquation k) : ℕ :=
  sSup {n : ℕ | ∃ (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty),
    E.IsSolution x ∧ E.IsBlock x I ∧ blockSpan x I hI = n}

theorem maxSpanEq_def {k : ℕ} (E : ExpEquation k) :
    maxSpanEq E =
      sSup {n : ℕ | ∃ (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty),
        E.IsSolution x ∧ E.IsBlock x I ∧ blockSpan x I hI = n} := rfl

/-- Predicate stating that `n : ℕ` satisfies the gap property `eq:gap-def` for `E`. -/
@[expose] def ExpEquation.IsGapBound {k : ℕ} (E : ExpEquation k) (n : ℕ) : Prop :=
  ∀ (x : Fin k → ℤ) (S₁ S₂ : Finset (Fin k)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
    E.IsSolution x →
    Disjoint S₁ S₂ →
    S₁ ∪ S₂ = Finset.univ →
    ((n : ℤ) < (blockSet x S₂).min' (h₂.image x) - (blockSet x S₁).max' (h₁.image x)) →
    ∃ ℬ : Finset (Finset (Fin k)),
      E.IsBlockStructure x ℬ ∧
      (∃ ℬ₁ ⊆ ℬ, ℬ₁.biUnion id = S₁) ∧
      (∃ ℬ₂ ⊆ ℬ, ℬ₂.biUnion id = S₂)

theorem ExpEquation.isGapBound_iff {k : ℕ} (E : ExpEquation k) (n : ℕ) :
    E.IsGapBound n ↔
      ∀ (x : Fin k → ℤ) (S₁ S₂ : Finset (Fin k)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
        E.IsSolution x →
        Disjoint S₁ S₂ →
        S₁ ∪ S₂ = Finset.univ →
        ((n : ℤ) < (blockSet x S₂).min' (h₂.image x) - (blockSet x S₁).max' (h₁.image x)) →
        ∃ ℬ : Finset (Finset (Fin k)),
          E.IsBlockStructure x ℬ ∧
          (∃ ℬ₁ ⊆ ℬ, ℬ₁.biUnion id = S₁) ∧
          (∃ ℬ₂ ⊆ ℬ, ℬ₂.biUnion id = S₂) :=
  Iff.rfl

/-- `gap(E)` (`eq:gap-def`): the least `n : ℕ` satisfying `E.IsGapBound n` (`0` if `E` has no
solutions). -/
@[expose] noncomputable def gapEq {k : ℕ} (E : ExpEquation k) : ℕ :=
  sInf {n : ℕ | E.IsGapBound n}

theorem gapEq_def {k : ℕ} (E : ExpEquation k) :
    gapEq E = sInf {n : ℕ | E.IsGapBound n} := rfl

theorem gapEq_eq_zero_of_not_hasSolution {k : ℕ} {E : ExpEquation k} (hE : ¬E.HasSolution) :
    gapEq E = 0 := by
  have h0 : E.IsGapBound 0 := fun x _ _ _ _ hx ↦ absurd ⟨x, hx⟩ hE
  rw [gapEq_def, Nat.sInf_eq_zero]
  exact Or.inl h0

/-- Condition `(C1)` for a homogeneous system `E : ExpSystem s k`:
`∑_{j ∈ J} q_{ij} α_i^{x_j} = 0` for every equation `i ∈ Fin s`. -/
@[expose] def ExpSystem.IsZeroSubsum {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) : Prop :=
  ∀ i : Fin s, ∑ j ∈ J, E.lhsCoeff i j * (E.base i) ^ (x j) = 0

theorem ExpSystem.isZeroSubsum_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) :
    E.IsZeroSubsum x J ↔ ∀ i : Fin s, ∑ j ∈ J, E.lhsCoeff i j * (E.base i) ^ (x j) = 0 :=
  Iff.rfl

/-- A subset `J ⊆ Fin k` is a *cluster* for solution `x` of `E` (`(C1)` and `(C2)`). -/
@[expose] def ExpSystem.IsCluster {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) : Prop :=
  J.Nonempty ∧ E.IsZeroSubsum x J ∧
    ∀ J' : Finset (Fin k), J'.Nonempty → J' ⊂ J → ¬E.IsZeroSubsum x J'

theorem ExpSystem.isCluster_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) :
    E.IsCluster x J ↔
      J.Nonempty ∧ E.IsZeroSubsum x J ∧
        ∀ J' : Finset (Fin k), J'.Nonempty → J' ⊂ J → ¬E.IsZeroSubsum x J' :=
  Iff.rfl

/-- A pairwise-disjoint cover of `Fin k` by clusters (`cluster structure`). -/
@[expose] def ExpSystem.IsClusterStructure {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (𝒥 : Finset (Finset (Fin k))) : Prop :=
  (∀ J ∈ 𝒥, E.IsCluster x J) ∧
    (𝒥 : Set (Finset (Fin k))).PairwiseDisjoint id ∧
    𝒥.biUnion id = Finset.univ

theorem ExpSystem.isClusterStructure_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (𝒥 : Finset (Finset (Fin k))) :
    E.IsClusterStructure x 𝒥 ↔
      (∀ J ∈ 𝒥, E.IsCluster x J) ∧
        (𝒥 : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        𝒥.biUnion id = Finset.univ :=
  Iff.rfl

/-- Maximum span `max_span(E)` of a homogeneous system `E : ExpSystem s k`. -/
@[expose] noncomputable def maxSpanSys {s k : ℕ} (E : ExpSystem s k) : ℕ :=
  sSup {n : ℕ | ∃ (x : Fin k → ℤ) (J : Finset (Fin k)) (hJ : J.Nonempty),
    E.IsSolution x ∧ E.IsCluster x J ∧ blockSpan x J hJ = n}

theorem maxSpanSys_def {s k : ℕ} (E : ExpSystem s k) :
    maxSpanSys E =
      sSup {n : ℕ | ∃ (x : Fin k → ℤ) (J : Finset (Fin k)) (hJ : J.Nonempty),
        E.IsSolution x ∧ E.IsCluster x J ∧ blockSpan x J hJ = n} := rfl

end Papers.arxiv_2210_00086
