module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Carvalho, "QUBO formulations for
   NP-Hard spanning tree problems", arXiv:2209.05024 (v1), https://arxiv.org/abs/2209.05024.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO–Ising Correspondence and Bounded-Integer Binary Encodings

Formalizes the Section 2 Quadratic Unconstrained Binary Optimization (QUBO) and Ising spin
objectives, their exact affine bijection `\sigma_i = 2 x_i - 1`, and the bounded-integer
binary-remainder encoding used for degree and leaf-detection slack counters in Sections 5.2–5.3
of Ivan Carvalho, *"QUBO formulations for NP-Hard spanning tree problems"* (`arXiv:2209.05024v1`).

## Main declarations

- `upperTriQuboObj`, `upperTriQuboMatrix`, `upperTriQuboObj_eq_quboObj`: upper-triangular QUBO
  quadratic objective and reduction to `Optimization.Qubo.quboObj`.
- `isingObj`, `quboToIsingSpin`, `isingSpinToQubo`, `quboIsingSpinEquiv`: Ising spin objective and
  the bijection `\sigma_i = 2 x_i - 1` between `{0, 1}^\iota` and `{-1, +1}^\iota`.
- `quboObj_isingSpinToQubo_eq_isingObj_add_const`, `isQUBOMinSol_iff_isingMin`: objective and
  ground-state equivalence between QUBO and Ising formulations.
- `boundedBinaryWeight`, `boundedBinaryVal`, `boundedBinaryVal_nonneg`, `boundedBinaryVal_le`,
  `boundedBinaryVal_eq_zero_iff`, `exists_isBinaryVec_boundedBinaryVal_eq`: exact binary-remainder
  representation of integers in `[0, B]` using `\lfloor \log_2 B \rfloor + 1` binary variables.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`):

- Section 2 (`paper.tex:83-110`): QUBO objective, Ising Hamiltonian, and `\sigma_i = 2 x_i - 1`.
- Section 5.2 (`paper.tex:246-253`) and Section 5.3 (`paper.tex:309-318`): bounded-integer
  counter `\mathcal{Z}` with remainder term `B + 1 - 2^{\lfloor \log_2 B \rfloor}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators
open PaperLib

section QuboIsing

variable {ι : Type*}

/-- Upper-triangular QUBO objective
`c + \sum_{i < j} b_{i, j} x_i x_j + \sum_i a_i x_i`. -/
@[expose]
def upperTriQuboObj [Fintype ι] [LinearOrder ι]
    (b : ι → ι → ℝ) (a : ι → ℝ) (c : ℝ) (x : ι → ℝ) : ℝ :=
  c + (∑ i : ι, ∑ j : ι, if i < j then b i j * x i * x j else 0) + ∑ i : ι, a i * x i

lemma upperTriQuboObj_def [Fintype ι] [LinearOrder ι]
    (b : ι → ι → ℝ) (a : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    upperTriQuboObj b a c x =
      c + (∑ i : ι, ∑ j : ι, if i < j then b i j * x i * x j else 0) + ∑ i : ι, a i * x i :=
  rfl

/-- Strictly upper-triangular matrix associated with quadratic coefficients `b`. -/
@[expose]
def upperTriQuboMatrix [LinearOrder ι] (b : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i < j then b i j else 0

lemma upperTriQuboMatrix_def [LinearOrder ι] (b : ι → ι → ℝ) :
    upperTriQuboMatrix b = Matrix.of fun i j ↦ if i < j then b i j else 0 :=
  rfl

@[simp]
lemma upperTriQuboMatrix_apply [LinearOrder ι] (b : ι → ι → ℝ) (i j : ι) :
    upperTriQuboMatrix b i j = if i < j then b i j else 0 :=
  rfl

/-- The upper-triangular QUBO objective coincides with `Optimization.Qubo.quboObj`. -/
theorem upperTriQuboObj_eq_quboObj [Fintype ι] [LinearOrder ι]
    (b : ι → ι → ℝ) (a : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    upperTriQuboObj b a c x = Optimization.Qubo.quboObj (upperTriQuboMatrix b) a c x := by
  rw [upperTriQuboObj_def, Optimization.Qubo.quboObj_eq_sum]
  have hquad :
      (∑ i : ι, ∑ j : ι, if i < j then b i j * x i * x j else 0) =
        ∑ i : ι, ∑ j : ι, upperTriQuboMatrix b i j * x i * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [upperTriQuboMatrix_apply]
    split_ifs <;> ring
  rw [hquad]
  ring

/-- Ising model Hamiltonian
`-\sum_{i < j} J_{i, j} \sigma_i \sigma_j - \mu \sum_i h_i \sigma_i`. -/
@[expose]
def isingObj [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) (μ : ℝ) (h : ι → ℝ) (σ : ι → ℝ) : ℝ :=
  -(∑ i : ι, ∑ j : ι, if i < j then J i j * σ i * σ j else 0) - μ * ∑ i : ι, h i * σ i

lemma isingObj_def [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) (μ : ℝ) (h : ι → ℝ) (σ : ι → ℝ) :
    isingObj J μ h σ =
      -(∑ i : ι, ∑ j : ι, if i < j then J i j * σ i * σ j else 0) - μ * ∑ i : ι, h i * σ i :=
  rfl

/-- Affine map `\sigma_i = 2 x_i - 1` sending binary vectors to Ising spin vectors. -/
@[expose]
def quboToIsingSpin (x : ι → ℝ) : ι → ℝ := fun i ↦ 2 * x i - 1

lemma quboToIsingSpin_def (x : ι → ℝ) : quboToIsingSpin x = fun i ↦ 2 * x i - 1 := rfl

@[simp]
lemma quboToIsingSpin_apply (x : ι → ℝ) (i : ι) : quboToIsingSpin x i = 2 * x i - 1 := rfl

/-- Inverse affine map `x_i = (\sigma_i + 1) / 2` sending Ising spins to binary vectors. -/
@[expose]
noncomputable def isingSpinToQubo (σ : ι → ℝ) : ι → ℝ := fun i ↦ (σ i + 1) / 2

lemma isingSpinToQubo_def (σ : ι → ℝ) : isingSpinToQubo σ = fun i ↦ (σ i + 1) / 2 := rfl

@[simp]
lemma isingSpinToQubo_apply (σ : ι → ℝ) (i : ι) : isingSpinToQubo σ i = (σ i + 1) / 2 := rfl

@[simp]
lemma isingSpinToQubo_quboToIsingSpin (x : ι → ℝ) :
    isingSpinToQubo (quboToIsingSpin x) = x := by
  ext i
  simp only [isingSpinToQubo_apply, quboToIsingSpin_apply]
  ring

@[simp]
lemma quboToIsingSpin_isingSpinToQubo (σ : ι → ℝ) :
    quboToIsingSpin (isingSpinToQubo σ) = σ := by
  ext i
  simp only [quboToIsingSpin_apply, isingSpinToQubo_apply]
  ring

/-- Equivalence `(ι → ℝ) ≃ (ι → ℝ)` induced by `\sigma_i = 2 x_i - 1`. -/
@[expose]
noncomputable def quboIsingSpinEquiv (ι : Type*) : (ι → ℝ) ≃ (ι → ℝ) where
  toFun := quboToIsingSpin
  invFun := isingSpinToQubo
  left_inv := isingSpinToQubo_quboToIsingSpin
  right_inv := quboToIsingSpin_isingSpinToQubo

@[simp]
lemma quboIsingSpinEquiv_apply (x : ι → ℝ) : quboIsingSpinEquiv ι x = quboToIsingSpin x := rfl

@[simp]
lemma quboIsingSpinEquiv_symm_apply (σ : ι → ℝ) :
    (quboIsingSpinEquiv ι).symm σ = isingSpinToQubo σ := rfl

/-- Relation to `Optimization.Qubo.binaryToIsing`. -/
theorem quboToIsingSpin_eq_neg_binaryToIsing (x : ι → ℝ) :
    quboToIsingSpin x = -Optimization.Qubo.binaryToIsing x := by
  ext i
  simp only [quboToIsingSpin_apply, Pi.neg_apply, Optimization.Qubo.binaryToIsing_apply]
  ring

/-- `quboToIsingSpin x` lies in `{-1, +1}^ι` iff `x` lies in `{0, 1}^ι`. -/
theorem isIsingSpinVec_quboToIsingSpin_iff (x : ι → ℝ) :
    Optimization.Qubo.IsIsingSpinVec (quboToIsingSpin x) ↔ UnitCommitment.IsBinaryVec x := by
  rw [UnitCommitment.isBinaryVec_iff, Optimization.Qubo.isIsingSpinVec_def]
  refine forall_congr' fun i ↦ ?_
  simp only [quboToIsingSpin_apply]
  constructor
  · rintro (h1 | hm1) <;> [right; left] <;> linarith
  · rintro (h0 | h1)
    · right; linarith
    · left; linarith

/-- `isingSpinToQubo σ` lies in `{0, 1}^ι` iff `σ` lies in `{-1, +1}^ι`. -/
theorem isBinaryVec_isingSpinToQubo_iff (σ : ι → ℝ) :
    UnitCommitment.IsBinaryVec (isingSpinToQubo σ) ↔ Optimization.Qubo.IsIsingSpinVec σ := by
  rw [← isIsingSpinVec_quboToIsingSpin_iff, quboToIsingSpin_isingSpinToQubo]

/-- Ising coupling matrix `J_{i, j} = -(A_{i, j} + A_{j, i}) / 4` associated with `A`. -/
@[expose]
noncomputable def quboToIsingCoupling (A : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  -(A i j + A j i) / 4

lemma quboToIsingCoupling_def (A : Matrix ι ι ℝ) (i j : ι) :
    quboToIsingCoupling A i j = -(A i j + A j i) / 4 :=
  rfl

/-- Ising local field `h_i` associated with `(A, b)`. -/
@[expose]
noncomputable def quboToIsingField [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  -(b i / 2 + (∑ j : ι, (A i j + A j i)) / 4)

lemma quboToIsingField_def [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) :
    quboToIsingField A b i = -(b i / 2 + (∑ j : ι, (A i j + A j i)) / 4) :=
  rfl

/-- Additive constant offset in the QUBO-to-Ising transformation. -/
@[expose]
noncomputable def quboToIsingConst [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) : ℝ :=
  c + (∑ i : ι, b i) / 2 + (∑ i : ι, ∑ j : ι, A i j) / 4 + (∑ i : ι, A i i) / 4

lemma quboToIsingConst_def [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) :
    quboToIsingConst A b c =
      c + (∑ i : ι, b i) / 2 + (∑ i : ι, ∑ j : ι, A i j) / 4 + (∑ i : ι, A i i) / 4 :=
  rfl

/-- On Ising spin vectors `\sigma \in \{-1, +1\}^\iota`, any QUBO objective evaluated at
`x = (\sigma + 1) / 2` equals an Ising Hamiltonian plus a constant independent of `\sigma`. -/
theorem quboObj_isingSpinToQubo_eq_isingObj_add_const [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) {σ : ι → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    Optimization.Qubo.quboObj A b c (isingSpinToQubo σ) =
      isingObj (quboToIsingCoupling A) 1 (quboToIsingField A b) σ + quboToIsingConst A b c := by
  rw [Optimization.Qubo.quboObj_eq_sum, isingObj_def, quboToIsingConst]
  simp only [isingSpinToQubo_apply, quboToIsingCoupling, quboToIsingField, one_mul]
  have hsq : ∀ i : ι, σ i * σ i = 1 := fun i ↦ by
    have := hσ.sq_eq_one i
    linarith [sq (σ i)]
  have hquad_expand :
      (∑ i : ι, ∑ j : ι, A i j * ((σ i + 1) / 2) * ((σ j + 1) / 2)) =
        (∑ i : ι, ∑ j : ι, A i j * σ i * σ j) / 4 +
          (∑ i : ι, ∑ j : ι, (A i j + A j i) * σ i) / 4 +
          (∑ i : ι, ∑ j : ι, A i j) / 4 := by
    have hsplit :
        (∑ i : ι, ∑ j : ι, A i j * ((σ i + 1) / 2) * ((σ j + 1) / 2)) =
          ((∑ i : ι, ∑ j : ι, A i j * σ i * σ j) +
            (∑ i : ι, ∑ j : ι, A i j * σ i) +
            (∑ i : ι, ∑ j : ι, A i j * σ j) +
            (∑ i : ι, ∑ j : ι, A i j)) / 4 := by
      rw [div_eq_mul_inv, add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Finset.sum_comm (f := fun i j ↦ A i j * σ j)]
    have hswap :
        (∑ i : ι, ∑ j : ι, A i j * σ i) + (∑ i : ι, ∑ j : ι, A j i * σ i) =
          ∑ i : ι, ∑ j : ι, (A i j + A j i) * σ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have htri :
      (∑ i : ι, ∑ j : ι, A i j * σ i * σ j) =
        (∑ i : ι, A i i) +
          ∑ i : ι, ∑ j : ι, if i < j then (A i j + A j i) * σ i * σ j else 0 := by
    have hsplit_pair :
        ∀ i j : ι, A i j * σ i * σ j =
          (if j < i then A i j * σ i * σ j else 0) +
            (if i = j then A i j * σ i * σ j else 0) +
            (if i < j then A i j * σ i * σ j else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
      · simp
      · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
    have hdecomp :
        (∑ i : ι, ∑ j : ι, A i j * σ i * σ j) =
          (∑ i : ι, ∑ j : ι, if j < i then A i j * σ i * σ j else 0) +
            (∑ i : ι, ∑ j : ι, if i = j then A i j * σ i * σ j else 0) +
            (∑ i : ι, ∑ j : ι, if i < j then A i j * σ i * σ j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ hsplit_pair i j
    have hlt_eq_gt :
        (∑ i : ι, ∑ j : ι, if j < i then A i j * σ i * σ j else 0) =
          ∑ i : ι, ∑ j : ι, if i < j then A j i * σ i * σ j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hdiag :
        (∑ i : ι, ∑ j : ι, if i = j then A i j * σ i * σ j else 0) = ∑ i : ι, A i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hsq i, mul_assoc]
    rw [hdecomp, hlt_eq_gt, hdiag]
    have hcombine :
        (∑ i : ι, ∑ j : ι, if i < j then A j i * σ i * σ j else 0) +
            (∑ i : ι, ∑ j : ι, if i < j then A i j * σ i * σ j else 0) =
          ∑ i : ι, ∑ j : ι, if i < j then (A i j + A j i) * σ i * σ j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    linarith
  have hlin_expand :
      (∑ i : ι, b i * ((σ i + 1) / 2)) = (∑ i : ι, b i * σ i) / 2 + (∑ i : ι, b i) / 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfield_sum :
      (∑ i : ι, -(b i / 2 + (∑ j : ι, (A i j + A j i)) / 4) * σ i) =
        -((∑ i : ι, b i * σ i) / 2 + (∑ i : ι, ∑ j : ι, (A i j + A j i) * σ i) / 4) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul]
    congr 1
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hJ_sum :
      (∑ i : ι, ∑ j : ι, if i < j then -(A i j + A j i) / 4 * σ i * σ j else 0) =
        -(∑ i : ι, ∑ j : ι, if i < j then (A i j + A j i) * σ i * σ j else 0) / 4 := by
    rw [div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  linarith

/-- Global optimality equivalence between a QUBO instance and its Ising formulation under
`\sigma_i = 2 x_i - 1`. -/
theorem isQUBOMinSol_iff_isingMin [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    Optimization.Qubo.IsQUBOMinSol A b c x ↔
      UnitCommitment.IsBinaryVec x ∧
        ∀ σ : ι → ℝ, Optimization.Qubo.IsIsingSpinVec σ →
          isingObj (quboToIsingCoupling A) 1 (quboToIsingField A b) (quboToIsingSpin x) ≤
            isingObj (quboToIsingCoupling A) 1 (quboToIsingField A b) σ := by
  rw [Optimization.Qubo.isQUBOMinSol_def]
  refine and_congr_right fun hx ↦ ?_
  have hσx : Optimization.Qubo.IsIsingSpinVec (quboToIsingSpin x) :=
    (isIsingSpinVec_quboToIsingSpin_iff x).mpr hx
  have hval_x :
      Optimization.Qubo.quboObj A b c x =
        isingObj (quboToIsingCoupling A) 1 (quboToIsingField A b) (quboToIsingSpin x) +
          quboToIsingConst A b c := by
    calc
      Optimization.Qubo.quboObj A b c x =
          Optimization.Qubo.quboObj A b c (isingSpinToQubo (quboToIsingSpin x)) := by
        rw [isingSpinToQubo_quboToIsingSpin]
      _ = _ := quboObj_isingSpinToQubo_eq_isingObj_add_const A b c hσx
  constructor
  · intro hmin σ hσ
    have hle := hmin (isingSpinToQubo σ) ((isBinaryVec_isingSpinToQubo_iff σ).mpr hσ)
    rw [hval_x, quboObj_isingSpinToQubo_eq_isingObj_add_const A b c hσ] at hle
    linarith
  · intro hmin x' hx'
    have hσ' : Optimization.Qubo.IsIsingSpinVec (quboToIsingSpin x') :=
      (isIsingSpinVec_quboToIsingSpin_iff x').mpr hx'
    have hle := hmin (quboToIsingSpin x') hσ'
    have hval_x' :
        Optimization.Qubo.quboObj A b c x' =
          isingObj (quboToIsingCoupling A) 1 (quboToIsingField A b) (quboToIsingSpin x') +
            quboToIsingConst A b c := by
      calc
        Optimization.Qubo.quboObj A b c x' =
            Optimization.Qubo.quboObj A b c (isingSpinToQubo (quboToIsingSpin x')) := by
          rw [isingSpinToQubo_quboToIsingSpin]
        _ = _ := quboObj_isingSpinToQubo_eq_isingObj_add_const A b c hσ'
    linarith

end QuboIsing

section BoundedBinary

private lemma sum_two_pow_range (m : ℕ) : (∑ k ∈ Finset.range m, 2 ^ k) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Bit weight at index `j \in \{0, \dots, \lfloor \log_2 B \rfloor\}` in the binary-remainder
encoding `\sum_{j=0}^{M-1} 2^j z_j + (B + 1 - 2^M) z_M` (`M = \lfloor \log_2 B \rfloor`). -/
@[expose]
def boundedBinaryWeight (B : ℕ) (j : Fin (Nat.log2 B + 1)) : ℕ :=
  if j.1 < Nat.log2 B then 2 ^ j.1 else B + 1 - 2 ^ Nat.log2 B

lemma boundedBinaryWeight_def (B : ℕ) (j : Fin (Nat.log2 B + 1)) :
    boundedBinaryWeight B j =
      if j.1 < Nat.log2 B then 2 ^ j.1 else B + 1 - 2 ^ Nat.log2 B :=
  rfl

/-- Real value of the bounded-integer binary-remainder counter `\mathcal{Z}`. -/
@[expose]
def boundedBinaryVal (B : ℕ) (z : Fin (Nat.log2 B + 1) → ℝ) : ℝ :=
  ∑ j : Fin (Nat.log2 B + 1), (boundedBinaryWeight B j : ℝ) * z j

lemma boundedBinaryVal_def (B : ℕ) (z : Fin (Nat.log2 B + 1) → ℝ) :
    boundedBinaryVal B z =
      ∑ j : Fin (Nat.log2 B + 1), (boundedBinaryWeight B j : ℝ) * z j :=
  rfl

/-- For `1 ≤ B`, every bit weight in `boundedBinaryWeight B` is positive. -/
theorem boundedBinaryWeight_pos {B : ℕ} (hB : 1 ≤ B) (j : Fin (Nat.log2 B + 1)) :
    1 ≤ boundedBinaryWeight B j := by
  rw [boundedBinaryWeight_def]
  split_ifs with hj
  · exact Nat.one_le_two_pow
  · have hle : 2 ^ Nat.log2 B ≤ B := Nat.log2_self_le (by omega)
    omega

/-- The sum of all weights in `boundedBinaryWeight B` equals `B` for `1 ≤ B`. -/
theorem sum_boundedBinaryWeight {B : ℕ} (hB : 1 ≤ B) :
    (∑ j : Fin (Nat.log2 B + 1), boundedBinaryWeight B j) = B := by
  rw [Fin.sum_univ_castSucc]
  have hhead :
      (∑ i : Fin (Nat.log2 B), boundedBinaryWeight B i.castSucc) = 2 ^ Nat.log2 B - 1 := by
    have h1 : ∀ i : Fin (Nat.log2 B), boundedBinaryWeight B i.castSucc = 2 ^ i.1 := fun i ↦ by
      simp [boundedBinaryWeight_def, i.2]
    simp_rw [h1]
    calc
      (∑ i : Fin (Nat.log2 B), 2 ^ i.1) = ∑ k ∈ Finset.range (Nat.log2 B), 2 ^ k :=
        Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k) (Nat.log2 B)
      _ = 2 ^ Nat.log2 B - 1 := sum_two_pow_range (Nat.log2 B)
  have hlast : boundedBinaryWeight B (Fin.last (Nat.log2 B)) = B + 1 - 2 ^ Nat.log2 B := by
    simp [boundedBinaryWeight_def]
  have hle : 2 ^ Nat.log2 B ≤ B := Nat.log2_self_le (by omega)
  have hpow : 1 ≤ 2 ^ Nat.log2 B := Nat.one_le_two_pow
  rw [hhead, hlast]
  omega

/-- Every binary assignment gives a nonnegative `boundedBinaryVal`. -/
theorem boundedBinaryVal_nonneg {B : ℕ} {z : Fin (Nat.log2 B + 1) → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) : 0 ≤ boundedBinaryVal B z := by
  rw [boundedBinaryVal_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (Nat.cast_nonneg _) (hz.nonneg j)

/-- Every binary assignment gives `boundedBinaryVal B z ≤ B` when `1 ≤ B`. -/
theorem boundedBinaryVal_le {B : ℕ} (hB : 1 ≤ B) {z : Fin (Nat.log2 B + 1) → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) : boundedBinaryVal B z ≤ (B : ℝ) := by
  rw [boundedBinaryVal_def]
  calc
    (∑ j : Fin (Nat.log2 B + 1), (boundedBinaryWeight B j : ℝ) * z j) ≤
        ∑ j : Fin (Nat.log2 B + 1), (boundedBinaryWeight B j : ℝ) * 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hz.le_one j) (Nat.cast_nonneg _)
    _ = ((∑ j : Fin (Nat.log2 B + 1), boundedBinaryWeight B j : ℕ) : ℝ) := by
      simp [Nat.cast_sum]
    _ = (B : ℝ) := by rw [sum_boundedBinaryWeight hB]

/-- For binary `z` and `1 ≤ B`, `boundedBinaryVal B z = 0` iff every bit `z j` is `0`. -/
theorem boundedBinaryVal_eq_zero_iff {B : ℕ} (hB : 1 ≤ B) {z : Fin (Nat.log2 B + 1) → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    boundedBinaryVal B z = 0 ↔ ∀ j : Fin (Nat.log2 B + 1), z j = 0 := by
  rw [boundedBinaryVal_def]
  constructor
  · intro hsum j
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (Nat.log2 B + 1))),
        0 ≤ (boundedBinaryWeight B i : ℝ) * z i := fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hz.nonneg i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
    have hw : (boundedBinaryWeight B j : ℝ) ≠ 0 := by
      have := boundedBinaryWeight_pos hB j
      positivity
    exact (mul_eq_zero.mp hj).resolve_left hw
  · intro hall
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]

/-- Exact representability: for `1 ≤ B` and any natural number `d ≤ B`, there exists a binary
vector `z : Fin (Nat.log2 B + 1) → ℝ` with `boundedBinaryVal B z = d`. -/
theorem exists_isBinaryVec_boundedBinaryVal_eq {B d : ℕ} (hB : 1 ≤ B) (hd : d ≤ B) :
    ∃ z : Fin (Nat.log2 B + 1) → ℝ,
      UnitCommitment.IsBinaryVec z ∧ boundedBinaryVal B z = (d : ℝ) := by
  set M := Nat.log2 B
  by_cases hlt : d < 2 ^ M
  · let a : Fin M → ℝ := Optimization.Qubo.binaryAncillaOfNat M d
    let z : Fin (M + 1) → ℝ := Fin.snoc a 0
    refine ⟨z, ?_, ?_⟩
    · rw [UnitCommitment.isBinaryVec_iff]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · left; exact Fin.snoc_last (α := fun _ ↦ ℝ) 0 a
      · intro i
        simpa [z] using
          (UnitCommitment.isBinaryVec_iff a).mp
            (Optimization.Qubo.isBinaryVec_binaryAncillaOfNat M d) i
    · rw [boundedBinaryVal_def, Fin.sum_univ_castSucc]
      have hhead :
          (∑ i : Fin M, (boundedBinaryWeight B i.castSucc : ℝ) * z i.castSucc) =
            Optimization.Qubo.binaryAncillaVal a := by
        rw [Optimization.Qubo.binaryAncillaVal_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hw : boundedBinaryWeight B i.castSucc = 2 ^ i.1 := by
          simp [boundedBinaryWeight_def, M, i.2]
        simp [z, hw]
      have hlast : (boundedBinaryWeight B (Fin.last M) : ℝ) * z (Fin.last M) = 0 := by
        simp [z]
      rw [hhead, hlast, add_zero]
      exact Optimization.Qubo.binaryAncillaVal_binaryAncillaOfNat hlt
  · have hge : 2 ^ M ≤ d := Nat.not_lt.mp hlt
    have hlt2 : B < 2 ^ (M + 1) := Nat.lt_log2_self
    let rem := B + 1 - 2 ^ M
    let r := d - rem
    have hr_lt : r < 2 ^ M := by
      have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by ring
      omega
    let a : Fin M → ℝ := Optimization.Qubo.binaryAncillaOfNat M r
    let z : Fin (M + 1) → ℝ := Fin.snoc a 1
    refine ⟨z, ?_, ?_⟩
    · rw [UnitCommitment.isBinaryVec_iff]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · right; exact Fin.snoc_last (α := fun _ ↦ ℝ) 1 a
      · intro i
        simpa [z] using
          (UnitCommitment.isBinaryVec_iff a).mp
            (Optimization.Qubo.isBinaryVec_binaryAncillaOfNat M r) i
    · rw [boundedBinaryVal_def, Fin.sum_univ_castSucc]
      have hhead :
          (∑ i : Fin M, (boundedBinaryWeight B i.castSucc : ℝ) * z i.castSucc) =
            Optimization.Qubo.binaryAncillaVal a := by
        rw [Optimization.Qubo.binaryAncillaVal_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hw : boundedBinaryWeight B i.castSucc = 2 ^ i.1 := by
          simp [boundedBinaryWeight_def, M, i.2]
        simp [z, hw]
      have hlast : (boundedBinaryWeight B (Fin.last M) : ℝ) * z (Fin.last M) = (rem : ℝ) := by
        have hw : boundedBinaryWeight B (Fin.last M) = rem := by
          simp [boundedBinaryWeight_def, M, rem]
        simp [z, hw]
      rw [hhead, hlast, Optimization.Qubo.binaryAncillaVal_binaryAncillaOfNat hr_lt]
      have hsum_nat : r + rem = d := by
        have hleM : 2 ^ M ≤ B := Nat.log2_self_le (by omega)
        omega
      exact_mod_cast hsum_nat

end BoundedBinary

end Papers.arxiv_2209_05024
