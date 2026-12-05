module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gypsy Akhyar, Yifan Guo, Lihexuan Yuan,
   "From boxes to polynomials: a story of generalisation", arXiv:2203.00223,
   https://arxiv.org/abs/2203.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CoarmColeg
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_00223.IntegerVersion

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Hook-Content Identities and $t \to 1$ Collapse (Section 2)

This module formalizes Section 2 (*The first upgrade: polynomial version*) of Akhyar, Guo, and
Yuan (*From Boxes to Polynomials: A story of generalisation*, `arXiv:2203.00223`):

1. **Polynomial version I (, eq. (D))**: replacing each factor `k` in the
   row-by-row boundary-path identity of Section 1 by `QAnalogue.qInt t k` (over any `[CommSemiring
   R]`) or `1 - t ^ k` (over any `[CommRing R]`), yielding both cross-multiplied and `[Field K]`
   quotient formulations (`polynomialVersion_qInt`, `polynomialVersionI`), together with an
   explicit `ℤ`-content variant using `((n : ℤ) + YoungDiagram.cellContent b).toNat`.
2. **Collapse to the integer version as $t \to 1$**: algebraic evaluation at `t = 1` in the `qInt`
   form, factorwise cancellation `(1 - t ^ k) / (1 - t) = QAnalogue.qInt t k` for `t ≠ 1`, and
   analytic `Filter.Tendsto` convergence as `t → 1` within `𝓝[≠] (1 : ℝ)` to `integerVersion`.
3. **Coarm/coleg/arm/leg identities & Polynomial version II**: rewriting the
   content and hook length via `YoungDiagram.cellContent_eq_coarmLength_sub_colegLength` and
   `YoungDiagram.hookLength_eq_armLength_add_legLength_add_one` from
   `PaperLib.Combinatorics.Young.CoarmColeg` to obtain both cross-multiplied and quotient forms
   of Polynomial version II (`polynomialVersionII_cross_mul`, `polynomialVersionII`), plus
   non-vacuity witnesses over `ℚ`.

## Source correspondence

Source file: `AkhyarGuoYuan.tex` (`arXiv:2203.00223`):
- Section 2 (, eq. (D)): `polynomialVersion_qInt_cross_mul`,
  `polynomialVersion_qInt`, `polynomialVersion_cross_mul`, `polynomialVersion_cross_mul_content`,
  `polynomialVersionI`, `polynomialVersionI_content`.
- Collapse `t → 1` (L1236): `polynomialVersion_qInt_eval_one_nat`,
  `polynomialVersion_qInt_eval_one`, `one_sub_pow_div_one_sub_eq_qInt`,
  `tendsto_one_sub_pow_div_one_sub`, `tendsto_one_sub_pow_div_one_sub_pow`,
  `tendsto_polynomialVersionI_lhs`, `tendsto_polynomialVersionI_rhs`,
  `integerVersion_of_polynomialVersion_tendsto`.
- Figure  & `Polynomial version II` (L1238–1275):
  `nat_add_coarmLength_sub_colegLength_eq`, `lambda54432_armleg_witness`,
  `polynomialVersionII_cross_mul`, `polynomialVersionII`,
  `polynomialVersion_fiveFourFourThreeTwo_witness`.
-/

public section

namespace Papers.arxiv_2203_00223

open Finset

/-! ### Polynomial Version I: $q$-Integer and $(1 - t^k)$ Formulations -/

section PolynomialVersionI

/-- **Polynomial version I ($q$-integer cross-multiplied form)** over any commutative semiring `R`:
replacing each integer `k` in Section 1 by `QAnalogue.qInt t k` preserves both row products. -/
theorem polynomialVersion_qInt_cross_mul {R : Type*} [CommSemiring R] {μ : YoungDiagram}
    {n : ℕ} (hμ : μ.colLen 0 ≤ n) (t : R) :
    (∏ b ∈ μ.cells, QAnalogue.qInt t (n + b.2 - b.1)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (j - i)) =
      (∏ b ∈ μ.cells, QAnalogue.qInt t (μ.hookLength b)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (rowSteps μ i j)) := by
  rw [YoungDiagram.prod_cells_eq_prod_range μ hμ (fun b ↦ QAnalogue.qInt t (n + b.2 - b.1)),
    YoungDiagram.prod_cells_eq_prod_range μ hμ (fun b ↦ QAnalogue.qInt t (μ.hookLength b)),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  rw [prod_shiftedContent_row_mul_prod_rowDiff μ hi' (QAnalogue.qInt t),
    ← prod_hookLength_row_mul_prod_rowSteps hμ (QAnalogue.qInt t)]

/-- **Polynomial version I ($q$-integer quotient form)** over any field `K`. -/
theorem polynomialVersion_qInt {K : Type*} [Field K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {t : K}
    (hhook : ∀ b ∈ μ.cells, QAnalogue.qInt t (μ.hookLength b) ≠ 0)
    (hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (j - i) ≠ 0) :
    ∏ b ∈ μ.cells, (QAnalogue.qInt t (n + b.2 - b.1) / QAnalogue.qInt t (μ.hookLength b)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (QAnalogue.qInt t (rowSteps μ i j) / QAnalogue.qInt t (j - i)) := by
  have hhook_ne : (∏ b ∈ μ.cells, QAnalogue.qInt t (μ.hookLength b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hhook
  have hdiff_ne :
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (j - i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hdiff i hi j hj
  rw [Finset.prod_div_distrib]
  have hR : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (QAnalogue.qInt t (rowSteps μ i j) / QAnalogue.qInt t (j - i))) =
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (rowSteps μ i j)) /
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (j - i)) := by
    simp only [Finset.prod_div_distrib]
  rw [hR, div_eq_div_iff hhook_ne hdiff_ne,
    mul_comm (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt t (rowSteps μ i j))]
  exact polynomialVersion_qInt_cross_mul hμ t

/-- **Theorem (Polynomial version I, cross-multiplied `(1 - t ^ k)` form)** (,
eq. (D)) over any commutative ring `R`. -/
theorem polynomialVersion_cross_mul {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (t : R) :
    (∏ b ∈ μ.cells, (1 - t ^ (n + b.2 - b.1))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - t ^ (j - i))) =
      (∏ b ∈ μ.cells, (1 - t ^ μ.hookLength b)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i)))) := by
  rw [YoungDiagram.prod_cells_eq_prod_range μ hμ (fun b ↦ (1 : R) - t ^ (n + b.2 - b.1)),
    YoungDiagram.prod_cells_eq_prod_range μ hμ (fun b ↦ (1 : R) - t ^ μ.hookLength b),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  rw [prod_shiftedContent_row_mul_prod_rowDiff μ hi' (fun k ↦ (1 : R) - t ^ k),
    ← prod_hookLength_row_mul_prod_rowSteps hμ (fun k ↦ (1 : R) - t ^ k)]
  simp only [rowSteps_def]

/-- Explicit `YoungDiagram.cellContent` form of `polynomialVersion_cross_mul` using
`((n : ℤ) + YoungDiagram.cellContent b).toNat`. -/
theorem polynomialVersion_cross_mul_content {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (t : R) :
    (∏ b ∈ μ.cells, (1 - t ^ ((n : ℤ) + YoungDiagram.cellContent b).toNat)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - t ^ (j - i))) =
      (∏ b ∈ μ.cells, (1 - t ^ μ.hookLength b)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i)))) := by
  have hL : ∏ b ∈ μ.cells, ((1 : R) - t ^ ((n : ℤ) + YoungDiagram.cellContent b).toNat) =
      ∏ b ∈ μ.cells, ((1 : R) - t ^ (n + b.2 - b.1)) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [(int_add_cellContent_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1, Int.toNat_natCast]
  rw [hL]
  exact polynomialVersion_cross_mul hμ t

/-- **Theorem (Polynomial version I)** (, eq. (D)) over any field `K`:
$\prod_{b \in \mu} \frac{1 - t^{n + c(b)}}{1 - t^{h_\mu(b)}} =
\prod_{0 \le i < j < n} \frac{1 - t^{\mu_i - \mu_j + j - i}}{1 - t^{j - i}}$. -/
theorem polynomialVersionI {K : Type*} [Field K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {t : K}
    (hhook : ∀ b ∈ μ.cells, 1 - t ^ μ.hookLength b ≠ 0)
    (hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n, 1 - t ^ (j - i) ≠ 0) :
    ∏ b ∈ μ.cells, ((1 - t ^ (n + b.2 - b.1)) / (1 - t ^ μ.hookLength b)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i))) := by
  have hhook_ne : (∏ b ∈ μ.cells, (1 - t ^ μ.hookLength b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hhook
  have hdiff_ne : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - t ^ (j - i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hdiff i hi j hj
  rw [Finset.prod_div_distrib]
  have hR : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i)))) =
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i)))) /
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - t ^ (j - i))) := by
    simp only [Finset.prod_div_distrib]
  rw [hR, div_eq_div_iff hhook_ne hdiff_ne, mul_comm (∏ i ∈ Finset.range n, _)]
  exact polynomialVersion_cross_mul hμ t

/-- Explicit `YoungDiagram.cellContent` form of `polynomialVersionI`. -/
theorem polynomialVersionI_content {K : Type*} [Field K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {t : K}
    (hhook : ∀ b ∈ μ.cells, 1 - t ^ μ.hookLength b ≠ 0)
    (hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n, 1 - t ^ (j - i) ≠ 0) :
    ∏ b ∈ μ.cells,
        ((1 - t ^ ((n : ℤ) + YoungDiagram.cellContent b).toNat) / (1 - t ^ μ.hookLength b)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i))) := by
  have hL : ∏ b ∈ μ.cells,
        ((1 - t ^ ((n : ℤ) + YoungDiagram.cellContent b).toNat) / (1 - t ^ μ.hookLength b)) =
      ∏ b ∈ μ.cells, ((1 - t ^ (n + b.2 - b.1)) / (1 - t ^ μ.hookLength b)) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [(int_add_cellContent_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1, Int.toNat_natCast]
  rw [hL]
  exact polynomialVersionI hμ hhook hdiff

end PolynomialVersionI

/-! ### Collapse to the Integer Version as $t \to 1$ -/

section CollapseToInteger

/-- Algebraic evaluation at `t = 1` of `polynomialVersion_qInt_cross_mul` over `ℕ` recovers
`integerVersion_cross_mul`. -/
theorem polynomialVersion_qInt_eval_one_nat {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    (∏ b ∈ μ.cells, QAnalogue.qInt (1 : ℕ) (n + b.2 - b.1)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, QAnalogue.qInt (1 : ℕ) (j - i)) =
      (∏ b ∈ μ.cells, QAnalogue.qInt (1 : ℕ) (μ.hookLength b)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          QAnalogue.qInt (1 : ℕ) (rowSteps μ i j)) ∧
      (∏ b ∈ μ.cells, QAnalogue.qInt (1 : ℕ) (n + b.2 - b.1)) =
        ∏ b ∈ μ.cells, (n + b.2 - b.1) ∧
      (∏ b ∈ μ.cells, QAnalogue.qInt (1 : ℕ) (μ.hookLength b)) =
        ∏ b ∈ μ.cells, μ.hookLength b := by
  refine ⟨polynomialVersion_qInt_cross_mul (R := ℕ) hμ 1, ?_, ?_⟩ <;>
    simp only [QAnalogue.qInt_one_left, Nat.cast_id]

/-- Evaluating `polynomialVersion_qInt` at `t = 1` over any characteristic-zero field `K` recovers
`integerVersion` directly. -/
theorem polynomialVersion_qInt_eval_one {K : Type*} [Field K] [CharZero K]
    {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    ∏ b ∈ μ.cells, (QAnalogue.qInt (1 : K) (n + b.2 - b.1) /
        QAnalogue.qInt (1 : K) (μ.hookLength b)) =
      ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) ∧
    ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (QAnalogue.qInt (1 : K) (rowSteps μ i j) / QAnalogue.qInt (1 : K) (j - i)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : K) - μ.rowLen j + j - i) / ((j : K) - i)) ∧
    ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : K) - μ.rowLen j + j - i) / ((j : K) - i)) := by
  have hL : ∏ b ∈ μ.cells, (QAnalogue.qInt (1 : K) (n + b.2 - b.1) /
      QAnalogue.qInt (1 : K) (μ.hookLength b)) =
      ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [QAnalogue.qInt_one_left, QAnalogue.qInt_one_left]
    have hcont := (int_add_cellContent_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1
    have hcast := congrArg (Int.cast : ℤ → K) hcont
    push_cast at hcast
    rw [hcast]
  have hR : ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
      (QAnalogue.qInt (1 : K) (rowSteps μ i j) / QAnalogue.qInt (1 : K) (j - i)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : K) - μ.rowLen j + j - i) / ((j : K) - i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hij, _⟩ := Finset.mem_Ico.mp hj
    have hanti : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (by omega)
    rw [QAnalogue.qInt_one_left, QAnalogue.qInt_one_left, rowSteps_def,
      Nat.cast_add, Nat.cast_sub hanti, Nat.cast_sub (by omega : i ≤ j)]
    congr 1; ring
  have hhook : ∀ b ∈ μ.cells, QAnalogue.qInt (1 : K) (μ.hookLength b) ≠ 0 := by
    intro b _
    rw [QAnalogue.qInt_one_left]
    exact Nat.cast_ne_zero.mpr (μ.hookLength_pos b).ne'
  have hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n,
      QAnalogue.qInt (1 : K) (j - i) ≠ 0 := by
    intro i _ j hj
    obtain ⟨hij, _⟩ := Finset.mem_Ico.mp hj
    rw [QAnalogue.qInt_one_left]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hij)
  have hpoly := polynomialVersion_qInt hμ hhook hdiff
  rw [hL, hR] at hpoly
  exact ⟨hL, hR, hpoly⟩

/-- For `t ≠ 1` in any field `K`, `(1 - t ^ k) / (1 - t) = QAnalogue.qInt t k`. -/
theorem one_sub_pow_div_one_sub_eq_qInt {K : Type*} [Field K] {t : K} (ht : t ≠ 1) (k : ℕ) :
    (1 - t ^ k) / (1 - t) = QAnalogue.qInt t k := by
  have hne : (1 : K) - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [div_eq_iff hne, mul_comm, QAnalogue.one_sub_mul_qInt]

/-- For `t ≠ 1` and `b ≠ 0`, `(1 - t ^ a) / (1 - t ^ b) = QAnalogue.qInt t a / QAnalogue.qInt t b`
in any field `K`. -/
theorem one_sub_pow_div_one_sub_pow_eq_qInt_div {K : Type*} [Field K] {t : K} (ht : t ≠ 1)
    (a b : ℕ) :
    (1 - t ^ a) / (1 - t ^ b) = QAnalogue.qInt t a / QAnalogue.qInt t b := by
  have hne : (1 : K) - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [← QAnalogue.one_sub_mul_qInt t a, ← QAnalogue.one_sub_mul_qInt t b,
    mul_div_mul_left _ _ hne]

private theorem tendsto_qInt_one (k : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ QAnalogue.qInt t k) (nhds (1 : ℝ)) (nhds (k : ℝ)) := by
  induction k with
  | zero => simp [QAnalogue.qInt_zero]
  | succ k ih =>
    simp only [QAnalogue.qInt_succ, Nat.cast_add, Nat.cast_one]
    exact ih.add (by simpa using (continuous_pow k).tendsto (1 : ℝ))

/-- **Analytic factor limit**: as `t → 1` in `𝓝[≠] (1 : ℝ)`, `(1 - t ^ k) / (1 - t) → k`. -/
theorem tendsto_one_sub_pow_div_one_sub (k : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - t ^ k) / (1 - t))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (k : ℝ)) := by
  refine ((tendsto_qInt_one k).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (one_sub_pow_div_one_sub_eq_qInt ht k).symm

/-- **Analytic ratio limit**: for `b ≠ 0`, as `t → 1` in `𝓝[≠] (1 : ℝ)`,
`(1 - t ^ a) / (1 - t ^ b) → a / b`. -/
theorem tendsto_one_sub_pow_div_one_sub_pow (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - t ^ a) / (1 - t ^ b)) (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds ((a : ℝ) / (b : ℝ))) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ QAnalogue.qInt t a / QAnalogue.qInt t b)
      (nhds (1 : ℝ)) (nhds ((a : ℝ) / (b : ℝ))) :=
    (tendsto_qInt_one a).div (tendsto_qInt_one b) (Nat.cast_ne_zero.mpr hb)
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (one_sub_pow_div_one_sub_pow_eq_qInt_div ht a b).symm

/-- The left-hand side of `polynomialVersionI` over `ℝ` converges as `t → 1` in `𝓝[≠] 1` to the
left-hand side of `integerVersion`. -/
theorem tendsto_polynomialVersionI_lhs {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∏ b ∈ μ.cells, ((1 - t ^ (n + b.2 - b.1)) / (1 - t ^ μ.hookLength b)))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (∏ b ∈ μ.cells, (((n : ℝ) + YoungDiagram.cellContent b) / (μ.hookLength b : ℝ)))) := by
  have hlim : ∏ b ∈ μ.cells, (((n : ℝ) + YoungDiagram.cellContent b) / (μ.hookLength b : ℝ)) =
      ∏ b ∈ μ.cells, (((n + b.2 - b.1 : ℕ) : ℝ) / (μ.hookLength b : ℝ)) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hcont := (int_add_cellContent_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1
    have hcast := congrArg (Int.cast : ℤ → ℝ) hcont
    push_cast at hcast
    rw [hcast]
  rw [hlim]
  exact tendsto_finsetProd μ.cells fun b _ ↦
    tendsto_one_sub_pow_div_one_sub_pow (n + b.2 - b.1) (μ.hookLength_pos b).ne'

/-- The right-hand side of `polynomialVersionI` over `ℝ` converges as `t → 1` in `𝓝[≠] 1` to the
right-hand side of `integerVersion`. -/
theorem tendsto_polynomialVersionI_rhs (μ : YoungDiagram) (n : ℕ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i))))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : ℝ) - μ.rowLen j + j - i) / ((j : ℝ) - i)))) := by
  have hlim : ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : ℝ) - μ.rowLen j + j - i) / ((j : ℝ) - i)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i - μ.rowLen j + (j - i) : ℕ) : ℝ) / ((j - i : ℕ) : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hij, _⟩ := Finset.mem_Ico.mp hj
    have hanti : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (by omega)
    rw [Nat.cast_add, Nat.cast_sub hanti, Nat.cast_sub (by omega : i ≤ j)]
    ring
  rw [hlim]
  exact tendsto_finsetProd (Finset.range n) fun i _ ↦
    tendsto_finsetProd (Finset.Ico (i + 1) n) fun j hj ↦
      tendsto_one_sub_pow_div_one_sub_pow (μ.rowLen i - μ.rowLen j + (j - i))
        (Nat.sub_ne_zero_of_lt (Finset.mem_Ico.mp hj).1)

private theorem one_sub_pow_ne_zero_of_pos_of_ne_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1)
    {k : ℕ} (hk : 0 < k) : 1 - t ^ k ≠ 0 := by
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · exact sub_ne_zero.mpr (pow_lt_one₀ ht0.le hlt hk.ne').ne'
  · exact sub_ne_zero.mpr (one_lt_pow₀ hgt hk.ne').ne

/-- Taking `t → 1` within `𝓝[≠] (1 : ℝ)` in `polynomialVersionI` yields the `ℝ`-valued integer
version (, eq. (A)). -/
theorem integerVersion_of_polynomialVersion_tendsto {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) :
    ∏ b ∈ μ.cells, (((n : ℝ) + YoungDiagram.cellContent b) / (μ.hookLength b : ℝ)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : ℝ) - μ.rowLen j + j - i) / ((j : ℝ) - i)) := by
  have hIoi : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
  have heq :
      (fun t : ℝ ↦ ∏ b ∈ μ.cells, ((1 - t ^ (n + b.2 - b.1)) / (1 - t ^ μ.hookLength b)))
      =ᶠ[nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ]
      (fun t : ℝ ↦ ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i)))) := by
    filter_upwards [hIoi, self_mem_nhdsWithin] with t ht0 ht1
    exact polynomialVersionI hμ
      (fun b _ ↦ one_sub_pow_ne_zero_of_pos_of_ne_one ht0 ht1 (μ.hookLength_pos b))
      (fun i _ j hj ↦ one_sub_pow_ne_zero_of_pos_of_ne_one ht0 ht1
        (by have := Finset.mem_Ico.mp hj; omega))
  exact tendsto_nhds_unique ((tendsto_polynomialVersionI_lhs hμ).congr' heq)
    (tendsto_polynomialVersionI_rhs μ n)

end CollapseToInteger

/-! ### Coarm, Coleg, Arm, Leg, and Polynomial Version II -/

section PolynomialVersionII

/-- For any cell `b ∈ μ` and `μ.colLen 0 ≤ n`,
`n + b.2 - b.1 = n + μ.coarmLength b - μ.colegLength b` and
`(n : ℤ) + YoungDiagram.cellContent b = ((n + μ.coarmLength b - μ.colegLength b : ℕ) : ℤ)`. -/
theorem nat_add_coarmLength_sub_colegLength_eq {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n)
    {b : ℕ × ℕ} (hb : b ∈ μ) :
    n + b.2 - b.1 = n + μ.coarmLength b - μ.colegLength b ∧
      (n : ℤ) + YoungDiagram.cellContent b =
        ((n + μ.coarmLength b - μ.colegLength b : ℕ) : ℤ) := by
  rw [YoungDiagram.coarmLength_eq_snd hb, YoungDiagram.colegLength_eq_fst hb]
  exact ⟨rfl, (int_add_cellContent_eq hμ hb).1⟩

/-- Witness for Figure  on `lambda54432` at cell `(1, 2)` (1-indexed `(2, 3)`):
verifies `coarmLength = 2`, `colegLength = 1`, `armLength = 1`, `legLength = 2`,
`cellContent = coarmLength - colegLength = 1`, and `hookLength = armLength + legLength + 1 = 4`. -/
theorem lambda54432_armleg_witness :
    (1, 2) ∈ lambda54432 ∧
      lambda54432.coarmLength (1, 2) = 2 ∧
      lambda54432.colegLength (1, 2) = 1 ∧
      lambda54432.armLength (1, 2) = 1 ∧
      lambda54432.legLength (1, 2) = 2 ∧
      (lambda54432.coarmLength (1, 2) : ℤ) - (lambda54432.colegLength (1, 2) : ℤ) =
        YoungDiagram.cellContent (1, 2) ∧
      lambda54432.armLength (1, 2) + lambda54432.legLength (1, 2) + 1 =
        lambda54432.hookLength (1, 2) := by
  obtain ⟨_, _, hmem, harm, hleg, hhook, _, _⟩ := lambda54432_witness
  exact ⟨hmem, YoungDiagram.coarmLength_eq_snd hmem, YoungDiagram.colegLength_eq_fst hmem,
    harm, hleg, (YoungDiagram.cellContent_eq_coarmLength_sub_colegLength hmem).symm,
    (YoungDiagram.hookLength_eq_armLength_add_legLength_add_one lambda54432 (1, 2)).symm⟩

/-- **Theorem (Polynomial version II, cross-multiplied form)** over any commutative ring `R`:
rewrites content and hook length in terms of `coarmLength`, `colegLength`, `armLength`, and
`legLength`. -/
theorem polynomialVersionII_cross_mul {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (t : R) :
    (∏ b ∈ μ.cells, (1 - t ^ (n + μ.coarmLength b - μ.colegLength b))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - t ^ (j - i))) =
      (∏ b ∈ μ.cells, (1 - t ^ (μ.armLength b + μ.legLength b + 1))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i)))) := by
  have hL : ∏ b ∈ μ.cells, ((1 : R) - t ^ (n + μ.coarmLength b - μ.colegLength b)) =
      ∏ b ∈ μ.cells, ((1 : R) - t ^ (n + b.2 - b.1)) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [(nat_add_coarmLength_sub_colegLength_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1]
  have hR : ∏ b ∈ μ.cells, ((1 : R) - t ^ (μ.armLength b + μ.legLength b + 1)) =
      ∏ b ∈ μ.cells, ((1 : R) - t ^ μ.hookLength b) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [YoungDiagram.hookLength_eq_armLength_add_legLength_add_one]
  rw [hL, hR]
  exact polynomialVersion_cross_mul hμ t

/-- **Theorem (Polynomial version II)** over any field `K`:
$\prod_{b \in \mu} \frac{1 - t^{n + \mathrm{coarm}_\mu(b) - \mathrm{coleg}_\mu(b)}}
{1 - t^{\mathrm{arm}_\mu(b) + \mathrm{leg}_\mu(b) + 1}} =
\prod_{0 \le i < j < n} \frac{1 - t^{\mu_i - \mu_j + j - i}}{1 - t^{j - i}}$. -/
theorem polynomialVersionII {K : Type*} [Field K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {t : K}
    (hhook : ∀ b ∈ μ.cells, 1 - t ^ (μ.armLength b + μ.legLength b + 1) ≠ 0)
    (hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n, 1 - t ^ (j - i) ≠ 0) :
    ∏ b ∈ μ.cells,
        ((1 - t ^ (n + μ.coarmLength b - μ.colegLength b)) /
          (1 - t ^ (μ.armLength b + μ.legLength b + 1))) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i))) := by
  have hL : ∏ b ∈ μ.cells,
        ((1 - t ^ (n + μ.coarmLength b - μ.colegLength b)) /
          (1 - t ^ (μ.armLength b + μ.legLength b + 1))) =
      ∏ b ∈ μ.cells, ((1 - t ^ (n + b.2 - b.1)) / (1 - t ^ μ.hookLength b)) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [(nat_add_coarmLength_sub_colegLength_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1,
      YoungDiagram.hookLength_eq_armLength_add_legLength_add_one]
  have hhook' : ∀ b ∈ μ.cells, 1 - t ^ μ.hookLength b ≠ 0 := by
    intro b hb
    rw [YoungDiagram.hookLength_eq_armLength_add_legLength_add_one]
    exact hhook b hb
  rw [hL]
  exact polynomialVersionI hμ hhook' hdiff

/-- Concrete non-vacuity witness over `ℚ` at `t = 2` for `lambda54432` and `n = 5`. -/
theorem polynomialVersion_fiveFourFourThreeTwo_witness :
    (∀ b ∈ lambda54432.cells, 1 - (2 : ℚ) ^ (lambda54432.armLength b + lambda54432.legLength b + 1)
        ≠ 0) ∧
      ∏ b ∈ lambda54432.cells,
          ((1 - (2 : ℚ) ^ (5 + lambda54432.coarmLength b - lambda54432.colegLength b)) /
            (1 - (2 : ℚ) ^ (lambda54432.armLength b + lambda54432.legLength b + 1))) =
        ∏ i ∈ Finset.range 5, ∏ j ∈ Finset.Ico (i + 1) 5,
          ((1 - (2 : ℚ) ^ (lambda54432.rowLen i - lambda54432.rowLen j + (j - i))) /
            (1 - (2 : ℚ) ^ (j - i))) := by
  have hcol0 : lambda54432.colLen 0 ≤ 5 := lambda54432_witness.2.2.2.2.2.2.1.le
  have hhook : ∀ b ∈ lambda54432.cells,
      1 - (2 : ℚ) ^ (lambda54432.armLength b + lambda54432.legLength b + 1) ≠ 0 := by
    intro b _
    have hlt : (1 : ℚ) < (2 : ℚ) ^ (lambda54432.armLength b + lambda54432.legLength b + 1) :=
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    exact sub_ne_zero.mpr hlt.ne
  have hdiff : ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.Ico (i + 1) 5,
      1 - (2 : ℚ) ^ (j - i) ≠ 0 := by
    intro i _ j hj
    have hlt : (1 : ℚ) < (2 : ℚ) ^ (j - i) :=
      one_lt_pow₀ (by norm_num) (by have := Finset.mem_Ico.mp hj; omega)
    exact sub_ne_zero.mpr hlt.ne
  exact ⟨hhook, polynomialVersionII hcol0 hhook hdiff⟩

end PolynomialVersionII

end Papers.arxiv_2203_00223
