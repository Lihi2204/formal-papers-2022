module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Notes on the complexity
   of coverings for Kronecker powers of symmetric matrices", arXiv:2212.01776,
   https://arxiv.org/abs/2212.01776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Rectifier.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Matrix Coverings and Kronecker Powers

This module formalizes Section 1 and the Section 2 setup of Igor S. Sergeev,
*Notes on the complexity of coverings for Kronecker powers of symmetric matrices*
(`arXiv:2212.01776`, original Russian text).

## Main definitions

* `Papers.arxiv_2212_01776.Rectangle`: a nonempty `a × b` combinatorial rectangle inside
  `α × β`, with complexity `w(R) = a + b`, narrowness `ρ(R) = max(a, b) / min(a, b)`,
  spectral weight `σ(R) = √(a b)`, transpose `Rᵀ`, reindexing, and Kronecker product.
* `Papers.arxiv_2212_01776.CoveringMode` and `Papers.arxiv_2212_01776.IsCovering`:
  `SUM`, `OR`, and `XOR` coverings of Boolean matrices (`main.tex` eq. `(\ref{cov})`).
* `Papers.arxiv_2212_01776.matrixComplexity` (`L_2(A)`) and
  `Papers.arxiv_2212_01776.matrixSpectralWeight` (`σ(A)`).
* `Papers.arxiv_2212_01776.WeightedRectangle`,
  `Papers.arxiv_2212_01776.IsSemiringCovering`, and
  `Papers.arxiv_2212_01776.semiringComplexity`: extension to matrices over an arbitrary
  commutative semiring (`main.tex` lines 82–91).
* `Papers.arxiv_2212_01776.kroneckerBool` and `Papers.arxiv_2212_01776.kroneckerPowBool`:
  Boolean Kronecker product and `n`-th Kronecker power, linked to upstream
  `Matrix.kroneckerPow` (`CslibFrontier`) and `Matrix.kroneckerPower` (`TauCeti`).

## Main results

* `Papers.arxiv_2212_01776.Rectangle.two_mul_spectralWeight_le_complexity` and
  `Papers.arxiv_2212_01776.two_mul_matrixSpectralWeight_le_matrixComplexity`:
  `2 σ(R) ≤ w(R)` and `2 σ(A) ≤ L_2(A)` (`main.tex` lines 94–98).
* `Papers.arxiv_2212_01776.Rectangle.complexity_eq_narrowness_mul_spectralWeight`:
  `w(R) = (√ρ(R) + √(1 / ρ(R))) σ(R)` (`main.tex` footnote 2, line 125).
* `Papers.arxiv_2212_01776.IsCovering.kroneckerChoice_covering`: adaptive Kronecker
  composition of coverings preserves all three covering modes (`main.tex` lines 107–110, 292–294).
* `Papers.arxiv_2212_01776.orDepthComplexity_two_le_matrixComplexity`: bridge to upstream
  `Cslib.Circuits.orDepthComplexity 2 A`.
* `Papers.arxiv_2212_01776.asymTwoMatrix_complexity_ge`: the asymmetric example
  `[[1, 1], [0, 0]]` has `σ(A) ≤ √2` while `L_2(A^{⊗n}) ≥ 2^n + 1` (`main.tex` line 120).
-/

public section

namespace Papers.arxiv_2212_01776

open Finset Matrix

/-! ### Combinatorial rectangles -/

/-- A nonempty combinatorial rectangle inside `α × β`, representing a rank-1 Boolean matrix
with `a = rows.card ≥ 1` rows and `b = cols.card ≥ 1` columns (`main.tex` lines 45–49). -/
@[ext]
structure Rectangle (α β : Type*) where
  /-- Nonempty set of active row indices. -/
  rows : Finset α
  /-- Nonempty set of active column indices. -/
  cols : Finset β
  /-- Every rectangle has at least one row. -/
  rows_nonempty : rows.Nonempty
  /-- Every rectangle has at least one column. -/
  cols_nonempty : cols.Nonempty

instance Rectangle.instDecidableEq {α β : Type*} [DecidableEq α] [DecidableEq β] :
    DecidableEq (Rectangle α β) := fun R₁ R₂ ↦
  decidable_of_iff (R₁.rows = R₂.rows ∧ R₁.cols = R₂.cols) (by simp [Rectangle.ext_iff])

namespace Rectangle

variable {α β α' β' α₁ β₁ α₂ β₂ : Type*}

/-- Number of rows `a` of a rectangle, always positive. -/
theorem rows_card_pos (R : Rectangle α β) : 0 < R.rows.card :=
  R.rows_nonempty.card_pos

/-- Number of columns `b` of a rectangle, always positive. -/
theorem cols_card_pos (R : Rectangle α β) : 0 < R.cols.card :=
  R.cols_nonempty.card_pos

/-- Complexity `w(R) = a + b` of an `a × b` rectangle (`main.tex` line 57). -/
@[expose] def complexity (R : Rectangle α β) : ℕ :=
  R.rows.card + R.cols.card

/-- Narrowness (aspect ratio) `ρ(R) = max(a, b) / min(a, b)` of a rectangle
(`main.tex` line 59). -/
@[expose] noncomputable def narrowness (R : Rectangle α β) : ℝ :=
  max (R.rows.card : ℝ) (R.cols.card : ℝ) / min (R.rows.card : ℝ) (R.cols.card : ℝ)

theorem narrowness_eq_div (R : Rectangle α β) :
    R.narrowness =
      max (R.rows.card : ℝ) (R.cols.card : ℝ) / min (R.rows.card : ℝ) (R.cols.card : ℝ) := rfl

/-- Spectral weight `σ(R) = √(a b)` of an `a × b` rectangle (`main.tex` line 61). -/
@[expose] noncomputable def spectralWeight (R : Rectangle α β) : ℝ :=
  Real.sqrt ((R.rows.card : ℝ) * (R.cols.card : ℝ))

theorem spectralWeight_eq_sqrt (R : Rectangle α β) :
    R.spectralWeight = Real.sqrt ((R.rows.card : ℝ) * (R.cols.card : ℝ)) := rfl

/-- Rank-1 Boolean matrix associated with a rectangle. -/
@[expose] def toBoolMatrix [DecidableEq α] [DecidableEq β] (R : Rectangle α β) : Matrix α β Bool :=
  Matrix.of fun i j ↦ decide (i ∈ R.rows ∧ j ∈ R.cols)

@[simp] theorem toBoolMatrix_apply [DecidableEq α] [DecidableEq β] (R : Rectangle α β)
    (i : α) (j : β) : R.toBoolMatrix i j = decide (i ∈ R.rows ∧ j ∈ R.cols) := rfl

/-- Singleton `1 × 1` rectangle at `(i, j)`. -/
def singleton (i : α) (j : β) : Rectangle α β where
  rows := {i}
  cols := {j}
  rows_nonempty := singleton_nonempty i
  cols_nonempty := singleton_nonempty j

@[simp] theorem singleton_rows (i : α) (j : β) : (singleton i j).rows = {i} := by
  rfl

@[simp] theorem singleton_cols (i : α) (j : β) : (singleton i j).cols = {j} := by
  rfl

@[simp] theorem complexity_singleton (i : α) (j : β) : (singleton i j).complexity = 2 := by
  simp [complexity]

@[simp] theorem spectralWeight_singleton (i : α) (j : β) :
    (singleton i j).spectralWeight = 1 := by
  simp [spectralWeight]

@[simp] theorem narrowness_singleton (i : α) (j : β) :
    (singleton i j).narrowness = 1 := by
  simp [narrowness]

/-- Transpose `Rᵀ` of a rectangle, swapping rows and columns. -/
def transpose (R : Rectangle α β) : Rectangle β α where
  rows := R.cols
  cols := R.rows
  rows_nonempty := R.cols_nonempty
  cols_nonempty := R.rows_nonempty

@[simp] theorem transpose_rows (R : Rectangle α β) : R.transpose.rows = R.cols := by
  rfl

@[simp] theorem transpose_cols (R : Rectangle α β) : R.transpose.cols = R.rows := by
  rfl

@[simp] theorem transpose_transpose (R : Rectangle α β) : R.transpose.transpose = R := by
  ext <;> rfl

theorem transpose_injective : Function.Injective (transpose (α := α) (β := β)) := by
  intro R₁ R₂ h
  have := congrArg transpose h
  simpa using this

@[simp] theorem complexity_transpose (R : Rectangle α β) :
    R.transpose.complexity = R.complexity := by
  simp [complexity, Nat.add_comm]

@[simp] theorem spectralWeight_transpose (R : Rectangle α β) :
    R.transpose.spectralWeight = R.spectralWeight := by
  simp [spectralWeight, mul_comm]

@[simp] theorem narrowness_transpose (R : Rectangle α β) :
    R.transpose.narrowness = R.narrowness := by
  simp [narrowness, max_comm, min_comm]

/-- Reindex a rectangle along row and column equivalences. -/
def reindex (e₁ : α ≃ α') (e₂ : β ≃ β') (R : Rectangle α β) : Rectangle α' β' where
  rows := R.rows.map e₁.toEmbedding
  cols := R.cols.map e₂.toEmbedding
  rows_nonempty := R.rows_nonempty.map
  cols_nonempty := R.cols_nonempty.map

@[simp] theorem reindex_rows_card (e₁ : α ≃ α') (e₂ : β ≃ β') (R : Rectangle α β) :
    (R.reindex e₁ e₂).rows.card = R.rows.card := by
  simp [reindex]

@[simp] theorem reindex_cols_card (e₁ : α ≃ α') (e₂ : β ≃ β') (R : Rectangle α β) :
    (R.reindex e₁ e₂).cols.card = R.cols.card := by
  simp [reindex]

@[simp] theorem complexity_reindex (e₁ : α ≃ α') (e₂ : β ≃ β') (R : Rectangle α β) :
    (R.reindex e₁ e₂).complexity = R.complexity := by
  simp [complexity]

@[simp] theorem spectralWeight_reindex (e₁ : α ≃ α') (e₂ : β ≃ β') (R : Rectangle α β) :
    (R.reindex e₁ e₂).spectralWeight = R.spectralWeight := by
  simp [spectralWeight]

@[simp] theorem narrowness_reindex (e₁ : α ≃ α') (e₂ : β ≃ β') (R : Rectangle α β) :
    (R.reindex e₁ e₂).narrowness = R.narrowness := by
  simp [narrowness]

theorem reindex_injective (e₁ : α ≃ α') (e₂ : β ≃ β') :
    Function.Injective (reindex e₁ e₂) := by
  intro R₁ R₂ h
  ext x
  · have hr := congrArg (fun R ↦ e₁ x ∈ R.rows) h
    simpa [reindex] using hr
  · have hc := congrArg (fun R ↦ e₂ x ∈ R.cols) h
    simpa [reindex] using hc

/-- Kronecker product `R₁ ⊗ R₂` of two rectangles (`main.tex` lines 107–109). -/
def kronecker (R₁ : Rectangle α₁ β₁) (R₂ : Rectangle α₂ β₂) :
    Rectangle (α₁ × α₂) (β₁ × β₂) where
  rows := R₁.rows ×ˢ R₂.rows
  cols := R₁.cols ×ˢ R₂.cols
  rows_nonempty := R₁.rows_nonempty.product R₂.rows_nonempty
  cols_nonempty := R₁.cols_nonempty.product R₂.cols_nonempty

@[simp] theorem kronecker_rows (R₁ : Rectangle α₁ β₁) (R₂ : Rectangle α₂ β₂) :
    (R₁.kronecker R₂).rows = R₁.rows ×ˢ R₂.rows := by
  rfl

@[simp] theorem kronecker_cols (R₁ : Rectangle α₁ β₁) (R₂ : Rectangle α₂ β₂) :
    (R₁.kronecker R₂).cols = R₁.cols ×ˢ R₂.cols := by
  rfl

theorem kronecker_rows_card (R₁ : Rectangle α₁ β₁) (R₂ : Rectangle α₂ β₂) :
    (R₁.kronecker R₂).rows.card = R₁.rows.card * R₂.rows.card := by
  simp [kronecker]

theorem kronecker_cols_card (R₁ : Rectangle α₁ β₁) (R₂ : Rectangle α₂ β₂) :
    (R₁.kronecker R₂).cols.card = R₁.cols.card * R₂.cols.card := by
  simp [kronecker]

/-- The Kronecker product of nonempty rectangles is injective in both arguments. -/
theorem kronecker_injective :
    Function.Injective (fun p : Rectangle α₁ β₁ × Rectangle α₂ β₂ ↦ p.1.kronecker p.2) := by
  rintro ⟨R₁, R₂⟩ ⟨R₁', R₂'⟩ h
  have hrows : R₁.rows ×ˢ R₂.rows = R₁'.rows ×ˢ R₂'.rows := congrArg Rectangle.rows h
  have hcols : R₁.cols ×ˢ R₂.cols = R₁'.cols ×ˢ R₂'.cols := congrArg Rectangle.cols h
  obtain ⟨r₂, hr₂⟩ := R₂.rows_nonempty
  obtain ⟨r₂', hr₂'⟩ := R₂'.rows_nonempty
  obtain ⟨r₁, hr₁⟩ := R₁.rows_nonempty
  obtain ⟨r₁', hr₁'⟩ := R₁'.rows_nonempty
  obtain ⟨c₂, hc₂⟩ := R₂.cols_nonempty
  obtain ⟨c₂', hc₂'⟩ := R₂'.cols_nonempty
  obtain ⟨c₁, hc₁⟩ := R₁.cols_nonempty
  obtain ⟨c₁', hc₁'⟩ := R₁'.cols_nonempty
  have hR1r : R₁.rows = R₁'.rows := by
    ext x
    constructor
    · intro hx
      have : (x, r₂) ∈ R₁'.rows ×ˢ R₂'.rows := hrows ▸ mem_product.mpr ⟨hx, hr₂⟩
      exact (mem_product.mp this).1
    · intro hx
      have : (x, r₂') ∈ R₁.rows ×ˢ R₂.rows := hrows.symm ▸ mem_product.mpr ⟨hx, hr₂'⟩
      exact (mem_product.mp this).1
  have hR2r : R₂.rows = R₂'.rows := by
    ext y
    constructor
    · intro hy
      have : (r₁, y) ∈ R₁'.rows ×ˢ R₂'.rows := hrows ▸ mem_product.mpr ⟨hr₁, hy⟩
      exact (mem_product.mp this).2
    · intro hy
      have : (r₁', y) ∈ R₁.rows ×ˢ R₂.rows := hrows.symm ▸ mem_product.mpr ⟨hr₁', hy⟩
      exact (mem_product.mp this).2
  have hR1c : R₁.cols = R₁'.cols := by
    ext x
    constructor
    · intro hx
      have : (x, c₂) ∈ R₁'.cols ×ˢ R₂'.cols := hcols ▸ mem_product.mpr ⟨hx, hc₂⟩
      exact (mem_product.mp this).1
    · intro hx
      have : (x, c₂') ∈ R₁.cols ×ˢ R₂.cols := hcols.symm ▸ mem_product.mpr ⟨hx, hc₂'⟩
      exact (mem_product.mp this).1
  have hR2c : R₂.cols = R₂'.cols := by
    ext y
    constructor
    · intro hy
      have : (c₁, y) ∈ R₁'.cols ×ˢ R₂'.cols := hcols ▸ mem_product.mpr ⟨hc₁, hy⟩
      exact (mem_product.mp this).2
    · intro hy
      have : (c₁', y) ∈ R₁.cols ×ˢ R₂.cols := hcols.symm ▸ mem_product.mpr ⟨hc₁', hy⟩
      exact (mem_product.mp this).2
  exact Prod.ext (Rectangle.ext hR1r hR1c) (Rectangle.ext hR2r hR2c)

/-- Multiplicativity of spectral weight under Kronecker product (`main.tex` line 110). -/
@[simp] theorem spectralWeight_kronecker (R₁ : Rectangle α₁ β₁) (R₂ : Rectangle α₂ β₂) :
    (R₁.kronecker R₂).spectralWeight = R₁.spectralWeight * R₂.spectralWeight := by
  simp only [spectralWeight, kronecker_rows_card, kronecker_cols_card, Nat.cast_mul]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Kronecker product reindexed onto `Fin (t + 1) → α` by `Fin.consEquiv`. -/
@[expose] def consKronecker {t : ℕ} (R₁ : Rectangle α β)
    (R₂ : Rectangle (Fin t → α) (Fin t → β)) :
    Rectangle (Fin (t + 1) → α) (Fin (t + 1) → β) :=
  (R₁.kronecker R₂).reindex (Fin.consEquiv fun _ ↦ α) (Fin.consEquiv fun _ ↦ β)

theorem consKronecker_injective {t : ℕ} :
    Function.Injective
      (fun p : Rectangle α β × Rectangle (Fin t → α) (Fin t → β) ↦ p.1.consKronecker p.2) :=
  (reindex_injective _ _).comp kronecker_injective

@[simp] theorem consKronecker_rows_card {t : ℕ} (R₁ : Rectangle α β)
    (R₂ : Rectangle (Fin t → α) (Fin t → β)) :
    (R₁.consKronecker R₂).rows.card = R₁.rows.card * R₂.rows.card := by
  simp [consKronecker]

@[simp] theorem consKronecker_cols_card {t : ℕ} (R₁ : Rectangle α β)
    (R₂ : Rectangle (Fin t → α) (Fin t → β)) :
    (R₁.consKronecker R₂).cols.card = R₁.cols.card * R₂.cols.card := by
  simp [consKronecker]

@[simp] theorem spectralWeight_consKronecker {t : ℕ} (R₁ : Rectangle α β)
    (R₂ : Rectangle (Fin t → α) (Fin t → β)) :
    (R₁.consKronecker R₂).spectralWeight = R₁.spectralWeight * R₂.spectralWeight := by
  simp [consKronecker]

/-- Every rectangle has strictly positive spectral weight. -/
theorem spectralWeight_pos (R : Rectangle α β) : 0 < R.spectralWeight := by
  refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
  · exact Nat.cast_pos.mpr R.rows_card_pos
  · exact Nat.cast_pos.mpr R.cols_card_pos

/-- Every rectangle has narrowness at least `1`. -/
theorem one_le_narrowness (R : Rectangle α β) : 1 ≤ R.narrowness := by
  unfold narrowness
  have ha : (0 : ℝ) < R.rows.card := Nat.cast_pos.mpr R.rows_card_pos
  have hb : (0 : ℝ) < R.cols.card := Nat.cast_pos.mpr R.cols_card_pos
  rw [one_le_div (lt_min ha hb)]
  exact min_le_max

/-- Narrowness equals `max (a / b) (b / a)`. -/
theorem narrowness_eq_max_div (R : Rectangle α β) :
    R.narrowness = max ((R.rows.card : ℝ) / R.cols.card) ((R.cols.card : ℝ) / R.rows.card) := by
  unfold narrowness
  have ha : (0 : ℝ) < R.rows.card := Nat.cast_pos.mpr R.rows_card_pos
  have hb : (0 : ℝ) < R.cols.card := Nat.cast_pos.mpr R.cols_card_pos
  rcases le_total (R.rows.card : ℝ) (R.cols.card : ℝ) with hR | hR
  · rw [max_eq_right hR, min_eq_left hR, max_eq_right]
    have h1 : (R.rows.card : ℝ) / R.cols.card ≤ 1 := (div_le_one hb).mpr hR
    have h2 : 1 ≤ (R.cols.card : ℝ) / R.rows.card := (one_le_div ha).mpr hR
    exact h1.trans h2
  · rw [max_eq_left hR, min_eq_right hR, max_eq_left]
    have h1 : (R.cols.card : ℝ) / R.rows.card ≤ 1 := (div_le_one ha).mpr hR
    have h2 : 1 ≤ (R.rows.card : ℝ) / R.cols.card := (one_le_div hb).mpr hR
    exact h1.trans h2

/-- AM-GM lower bound `2 σ(R) ≤ w(R)` (`main.tex` line 94). -/
theorem two_mul_spectralWeight_le_complexity (R : Rectangle α β) :
    2 * R.spectralWeight ≤ (R.complexity : ℝ) := by
  unfold spectralWeight complexity
  have ha : (0 : ℝ) ≤ R.rows.card := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ R.cols.card := Nat.cast_nonneg _
  have hsq : 0 ≤ (Real.sqrt (R.rows.card : ℝ) - Real.sqrt (R.cols.card : ℝ)) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul ha, Nat.cast_add]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Exact relation `w(R) = (√ρ(R) + √(1 / ρ(R))) σ(R)` (`main.tex` footnote 2, line 125). -/
theorem complexity_eq_narrowness_mul_spectralWeight (R : Rectangle α β) :
    (R.complexity : ℝ) =
      (Real.sqrt R.narrowness + Real.sqrt (1 / R.narrowness)) * R.spectralWeight := by
  unfold complexity narrowness spectralWeight
  have ha : (0 : ℝ) < R.rows.card := Nat.cast_pos.mpr R.rows_card_pos
  have hb : (0 : ℝ) < R.cols.card := Nat.cast_pos.mpr R.cols_card_pos
  rcases le_total (R.rows.card : ℝ) (R.cols.card : ℝ) with hR | hR
  · rw [max_eq_right hR, min_eq_left hR, one_div_div, add_mul,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have h1 : (R.cols.card : ℝ) / R.rows.card * (R.rows.card * R.cols.card) =
        (R.cols.card : ℝ) ^ 2 := by field_simp
    have h2 : (R.rows.card : ℝ) / R.cols.card * (R.rows.card * R.cols.card) =
        (R.rows.card : ℝ) ^ 2 := by field_simp
    rw [h1, h2, Real.sqrt_sq hb.le, Real.sqrt_sq ha.le, Nat.cast_add, add_comm]
  · rw [max_eq_left hR, min_eq_right hR, one_div_div, add_mul,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have h1 : (R.rows.card : ℝ) / R.cols.card * (R.rows.card * R.cols.card) =
        (R.rows.card : ℝ) ^ 2 := by field_simp
    have h2 : (R.cols.card : ℝ) / R.rows.card * (R.rows.card * R.cols.card) =
        (R.cols.card : ℝ) ^ 2 := by field_simp
    rw [h1, h2, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Nat.cast_add]

/-- Complexity upper bound `w(R) ≤ 2 √ρ(R) σ(R)` (`main.tex` lines 125–126, 700). -/
theorem complexity_le_two_mul_sqrt_narrowness_mul_spectralWeight (R : Rectangle α β) :
    (R.complexity : ℝ) ≤ 2 * Real.sqrt R.narrowness * R.spectralWeight := by
  rw [complexity_eq_narrowness_mul_spectralWeight]
  have h1 : 1 ≤ R.narrowness := R.one_le_narrowness
  have hinv : 1 / R.narrowness ≤ R.narrowness := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : Real.sqrt (1 / R.narrowness) ≤ Real.sqrt R.narrowness := Real.sqrt_le_sqrt hinv
  have hsw : 0 ≤ R.spectralWeight := R.spectralWeight_pos.le
  nlinarith

end Rectangle

/-! ### Covering modes, matrix complexity, and spectral weight -/

/-- The three Boolean matrix covering modes `L ∈ {SUM, OR, XOR}` (`main.tex` lines 68–77). -/
inductive CoveringMode : Type
  /-- Integer addition covering (`SUM`-covering, i.e., exact partition of 1-entries). -/
  | sum
  /-- Boolean disjunction covering (`OR`-covering). -/
  | or
  /-- Addition modulo 2 covering (`XOR`-covering). -/
  | xor
  deriving DecidableEq

/-- Number of rectangles in `F` covering position `(i, j)`. -/
noncomputable def countCover {α β : Type*} (F : Finset (Rectangle α β)) (i : α) (j : β) : ℕ :=
  Nat.card {R : Rectangle α β // R ∈ F ∧ i ∈ R.rows ∧ j ∈ R.cols}

/-- `countCover` expressed as a finite `0`/`1` sum. -/
theorem countCover_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Rectangle α β)) (i : α) (j : β) :
    countCover F i j = ∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then 1 else 0 := by
  unfold countCover
  have e : {R : Rectangle α β // R ∈ F ∧ i ∈ R.rows ∧ j ∈ R.cols} ≃
      ↥(F.filter fun R ↦ i ∈ R.rows ∧ j ∈ R.cols) :=
    { toFun := fun ⟨R, hR, hi, hj⟩ ↦ ⟨R, mem_filter.mpr ⟨hR, hi, hj⟩⟩
      invFun := fun ⟨R, h⟩ ↦ ⟨R, (mem_filter.mp h).1, (mem_filter.mp h).2.1, (mem_filter.mp h).2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter]

/-- `F` is a `mode`-covering of the Boolean matrix `A` (`main.tex` eq. `(\ref{cov})`,
lines 63–72). -/
@[expose] def IsCovering {α β : Type*} (mode : CoveringMode) (A : Matrix α β Bool)
    (F : Finset (Rectangle α β)) : Prop :=
  match mode with
  | .sum => ∀ i j, countCover F i j = (A i j).toNat
  | .or => ∀ i j, A i j = true ↔ ∃ R ∈ F, i ∈ R.rows ∧ j ∈ R.cols
  | .xor => ∀ i j, A i j = true ↔ Odd (countCover F i j)

private theorem odd_iff_zmod_two_eq_one (k : ℕ) : Odd k ↔ (k : ZMod 2) = 1 := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [Nat.odd_iff]
  constructor
  · intro h
    exact ZMod.val_injective 2 (by rw [ZMod.val_natCast, h, h1])
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, h1] at hv
    exact hv

private theorem not_odd_iff_zmod_two_eq_zero (k : ℕ) : ¬ Odd k ↔ (k : ZMod 2) = 0 := by
  rw [Nat.not_odd_iff_even, even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

/-- Characterization of `SUM`-coverings as integer sums `A = R_1 + ... + R_k` over `ℤ`. -/
theorem isCovering_sum_iff_int_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Matrix α β Bool) (F : Finset (Rectangle α β)) :
    IsCovering .sum A F ↔
      ∀ i j, (∑ R ∈ F, if R.toBoolMatrix i j = true then (1 : ℤ) else 0) =
        if A i j = true then 1 else 0 := by
  simp only [IsCovering, countCover_eq_sum, Rectangle.toBoolMatrix, Matrix.of_apply,
    decide_eq_true_eq]
  refine forall₂_congr fun i j ↦ ?_
  have hcast : (∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then (1 : ℤ) else 0) =
      ((∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs <;> rfl
  rw [hcast]
  cases A i j <;> simp

/-- Characterization of `XOR`-coverings as sums modulo 2 over `ZMod 2`. -/
theorem isCovering_xor_iff_zmod_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Matrix α β Bool) (F : Finset (Rectangle α β)) :
    IsCovering .xor A F ↔
      ∀ i j, (∑ R ∈ F, if R.toBoolMatrix i j = true then (1 : ZMod 2) else 0) =
        if A i j = true then 1 else 0 := by
  simp only [IsCovering, countCover_eq_sum, Rectangle.toBoolMatrix, Matrix.of_apply,
    decide_eq_true_eq]
  refine forall₂_congr fun i j ↦ ?_
  have hcast : (∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then (1 : ZMod 2) else 0) =
      ((∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then (1 : ℕ) else 0 : ℕ) : ZMod 2) := by
    push_cast
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs <;> rfl
  rw [hcast]
  cases A i j
  · simp only [Bool.false_eq_true, false_iff, ↓reduceIte, not_odd_iff_zmod_two_eq_zero]
  · simp [odd_iff_zmod_two_eq_one]

/-- Every `SUM`-covering is also an `OR`-covering and a `XOR`-covering. -/
theorem IsCovering.of_sum {α β : Type*} {A : Matrix α β Bool} {F : Finset (Rectangle α β)}
    (hF : IsCovering .sum A F) (mode : CoveringMode) : IsCovering mode A F := by
  classical
  cases mode with
  | sum => exact hF
  | or =>
    intro i j
    have h := hF i j
    rw [countCover_eq_sum] at h
    constructor
    · intro hA
      have hpos : 0 < ∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then 1 else 0 := by
        rw [h, hA]; decide
      obtain ⟨R, hRF, hRpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      split_ifs at hRpos with hij
      · exact ⟨R, hRF, hij⟩
      · exact absurd rfl hRpos
    · rintro ⟨R, hRF, hij⟩
      have hpos : 1 ≤ ∑ R' ∈ F, if i ∈ R'.rows ∧ j ∈ R'.cols then 1 else 0 :=
        le_trans (by simp [hij])
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hRF)
      rw [h] at hpos
      cases hA : A i j
      · simp [hA] at hpos
      · rfl
  | xor =>
    intro i j
    have h := hF i j
    rw [h]
    cases A i j <;> simp

/-- Complexity `w(F) = ∑_{R ∈ F} w(R)` of a covering (`main.tex` line 74). -/
@[expose] def coveringComplexity {α β : Type*} (F : Finset (Rectangle α β)) : ℕ :=
  ∑ R ∈ F, R.complexity

theorem coveringComplexity_eq_sum {α β : Type*} (F : Finset (Rectangle α β)) :
    coveringComplexity F = ∑ R ∈ F, R.complexity := rfl

/-- Spectral weight `σ(F) = ∑_{R ∈ F} σ(R)` of a covering (`main.tex` line 75). -/
@[expose] noncomputable def coveringSpectralWeight {α β : Type*} (F : Finset (Rectangle α β)) : ℝ :=
  ∑ R ∈ F, R.spectralWeight

theorem coveringSpectralWeight_eq_sum {α β : Type*} (F : Finset (Rectangle α β)) :
    coveringSpectralWeight F = ∑ R ∈ F, R.spectralWeight := rfl

/-- `2 σ(F) ≤ w(F)` for every covering `F`. -/
theorem two_mul_coveringSpectralWeight_le {α β : Type*} (F : Finset (Rectangle α β)) :
    2 * coveringSpectralWeight F ≤ (coveringComplexity F : ℝ) := by
  unfold coveringSpectralWeight coveringComplexity
  rw [Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_le_sum fun R _ ↦ R.two_mul_spectralWeight_le_complexity

/-- Every covering has nonnegative spectral weight. -/
theorem coveringSpectralWeight_nonneg {α β : Type*} (F : Finset (Rectangle α β)) :
    0 ≤ coveringSpectralWeight F :=
  Finset.sum_nonneg fun R _ ↦ R.spectralWeight_pos.le

/-- A nonempty covering has strictly positive spectral weight. -/
theorem coveringSpectralWeight_pos {α β : Type*} {F : Finset (Rectangle α β)}
    (hF : F.Nonempty) : 0 < coveringSpectralWeight F :=
  Finset.sum_pos (fun R _ ↦ R.spectralWeight_pos) hF

/-- Trivial `1 × 1` rectangle covering of a finite Boolean matrix. -/
noncomputable def trivialCovering {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β Bool) : Finset (Rectangle α β) := by
  classical
  exact ((univ : Finset (α × β)).filter fun p ↦ A p.1 p.2 = true).image
    fun p ↦ Rectangle.singleton p.1 p.2

/-- The trivial `1 × 1` covering is a `SUM`-covering (hence a `mode`-covering for every mode). -/
theorem isCovering_trivialCovering {α β : Type*} [Fintype α] [Fintype β]
    (mode : CoveringMode) (A : Matrix α β Bool) :
    IsCovering mode A (trivialCovering A) := by
  classical
  suffices h : IsCovering .sum A (trivialCovering A) from h.of_sum mode
  intro i j
  rw [countCover_eq_sum]
  unfold trivialCovering
  have hinj : Function.Injective (fun p : α × β ↦ Rectangle.singleton p.1 p.2) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hr := congrArg Rectangle.rows h
    have hc := congrArg Rectangle.cols h
    simp only [Rectangle.singleton_rows, Rectangle.singleton_cols, singleton_inj] at hr hc
    exact Prod.ext hr hc
  rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
  cases hA : A i j
  · simp only [Bool.toNat_false]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [mem_filter] at hp
    split_ifs with hij
    · simp only [Rectangle.singleton_rows, Rectangle.singleton_cols, mem_singleton] at hij
      rcases hij with ⟨rfl, rfl⟩
      simp [hA] at hp
    · rfl
  · simp only [Bool.toNat_true]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p hp hne
      split_ifs with hij
      · simp only [Rectangle.singleton_rows, Rectangle.singleton_cols, mem_singleton] at hij
        exact absurd (Prod.ext hij.1.symm hij.2.symm) hne
      · rfl
    · intro hnot
      exfalso
      exact hnot (mem_filter.mpr ⟨mem_univ _, hA⟩)

/-- `L`-complexity `L_2(A)` of a Boolean matrix `A`: the minimum complexity `w(F)` over all
`L`-coverings `F` of `A` (`main.tex` lines 76–80). -/
noncomputable def matrixComplexity {α β : Type*} (mode : CoveringMode)
    (A : Matrix α β Bool) : ℕ :=
  sInf {w : ℕ | ∃ F : Finset (Rectangle α β), IsCovering mode A F ∧ coveringComplexity F = w}

/-- Minimal spectral weight `σ(A)` of an `L`-covering of `A` (`main.tex` line 93). -/
noncomputable def matrixSpectralWeight {α β : Type*} (mode : CoveringMode)
    (A : Matrix α β Bool) : ℝ :=
  sInf {s : ℝ | ∃ F : Finset (Rectangle α β), IsCovering mode A F ∧ coveringSpectralWeight F = s}

/-- Any `mode`-covering `F` of `A` bounds `L_2(A)` from above by `w(F)`. -/
theorem IsCovering.matrixComplexity_le {α β : Type*} {mode : CoveringMode}
    {A : Matrix α β Bool} {F : Finset (Rectangle α β)} (hF : IsCovering mode A F) :
    matrixComplexity mode A ≤ coveringComplexity F :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- Every finite Boolean matrix admits an optimal `mode`-covering attaining `L_2(A)`. -/
theorem exists_optimal_covering {α β : Type*} [Finite α] [Finite β]
    (mode : CoveringMode) (A : Matrix α β Bool) :
    ∃ F : Finset (Rectangle α β), IsCovering mode A F ∧
      coveringComplexity F = matrixComplexity mode A := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  exact Nat.sInf_mem (s := {w : ℕ | ∃ F : Finset (Rectangle α β),
    IsCovering mode A F ∧ coveringComplexity F = w})
    ⟨_, trivialCovering A, isCovering_trivialCovering mode A, rfl⟩

/-- Any `mode`-covering `F` of `A` bounds `σ(A)` from above by `σ(F)`. -/
theorem IsCovering.matrixSpectralWeight_le {α β : Type*} {mode : CoveringMode}
    {A : Matrix α β Bool} {F : Finset (Rectangle α β)} (hF : IsCovering mode A F) :
    matrixSpectralWeight mode A ≤ coveringSpectralWeight F :=
  csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact coveringSpectralWeight_nonneg G⟩ ⟨F, hF, rfl⟩

/-- Spectral weight lower bound `2 σ(A) ≤ L_2(A)` (`main.tex` lines 94–98). -/
theorem two_mul_matrixSpectralWeight_le_matrixComplexity {α β : Type*} [Finite α] [Finite β]
    (mode : CoveringMode) (A : Matrix α β Bool) :
    2 * matrixSpectralWeight mode A ≤ (matrixComplexity mode A : ℝ) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hne : {w : ℕ | ∃ F, IsCovering mode A F ∧ coveringComplexity F = w}.Nonempty :=
    ⟨_, trivialCovering A, isCovering_trivialCovering mode A, rfl⟩
  obtain ⟨F, hF, hFw⟩ := Nat.sInf_mem hne
  calc 2 * matrixSpectralWeight mode A
      ≤ 2 * coveringSpectralWeight F := by linarith [hF.matrixSpectralWeight_le]
    _ ≤ (coveringComplexity F : ℝ) := two_mul_coveringSpectralWeight_le F
    _ = (matrixComplexity mode A : ℝ) := by unfold matrixComplexity; exact_mod_cast hFw

/-! ### Transpose, reindexing, and Kronecker products of coverings -/

/-- Transpose `Fᵀ` of a covering `F`. -/
noncomputable def transposeCovering {α β : Type*} (F : Finset (Rectangle α β)) :
    Finset (Rectangle β α) := by
  classical
  exact F.image Rectangle.transpose

theorem coveringComplexity_transpose {α β : Type*} (F : Finset (Rectangle α β)) :
    coveringComplexity (transposeCovering F) = coveringComplexity F := by
  classical
  unfold coveringComplexity transposeCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Rectangle.transpose_injective h)]
  exact Finset.sum_congr rfl fun R _ ↦ R.complexity_transpose

theorem coveringSpectralWeight_transpose {α β : Type*} (F : Finset (Rectangle α β)) :
    coveringSpectralWeight (transposeCovering F) = coveringSpectralWeight F := by
  classical
  unfold coveringSpectralWeight transposeCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Rectangle.transpose_injective h)]
  exact Finset.sum_congr rfl fun R _ ↦ R.spectralWeight_transpose

theorem mem_transposeCovering {α β : Type*} {F : Finset (Rectangle α β)} {R : Rectangle β α} :
    R ∈ transposeCovering F ↔ ∃ S ∈ F, S.transpose = R := by
  classical
  simp [transposeCovering]

/-- If `F` covers `A`, then `Fᵀ` covers `Aᵀ`. -/
theorem IsCovering.transpose {α β : Type*} {mode : CoveringMode} {A : Matrix α β Bool}
    {F : Finset (Rectangle α β)} (hF : IsCovering mode A F) :
    IsCovering mode Aᵀ (transposeCovering F) := by
  classical
  have hcnt : ∀ i j, countCover (transposeCovering F) i j = countCover F j i := by
    intro i j
    rw [countCover_eq_sum, countCover_eq_sum, transposeCovering,
      Finset.sum_image (fun _ _ _ _ h ↦ Rectangle.transpose_injective h)]
    exact Finset.sum_congr rfl fun R _ ↦ by
      simp [Rectangle.transpose_rows, Rectangle.transpose_cols, and_comm]
  cases mode with
  | sum =>
    intro i j
    simpa [hcnt i j] using hF j i
  | or =>
    intro i j
    simp only [Matrix.transpose_apply, hF j i, transposeCovering, mem_image]
    constructor
    · rintro ⟨R, hR, hj, hi⟩
      exact ⟨R.transpose, ⟨R, hR, rfl⟩, hi, hj⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, hi, hj⟩
      exact ⟨R, hR, hj, hi⟩
  | xor =>
    intro i j
    simpa [hcnt i j] using hF j i

/-- Reindexing a covering along row and column equivalences. -/
noncomputable def reindexCovering {α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (F : Finset (Rectangle α β)) : Finset (Rectangle α' β') := by
  classical
  exact F.image (Rectangle.reindex e₁ e₂)

theorem mem_reindexCovering {α β α' β' : Type*} {e₁ : α ≃ α'} {e₂ : β ≃ β'}
    {F : Finset (Rectangle α β)} {R : Rectangle α' β'} :
    R ∈ reindexCovering e₁ e₂ F ↔ ∃ S ∈ F, S.reindex e₁ e₂ = R := by
  classical
  simp [reindexCovering]

theorem coveringComplexity_reindex {α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (F : Finset (Rectangle α β)) :
    coveringComplexity (reindexCovering e₁ e₂ F) = coveringComplexity F := by
  classical
  unfold coveringComplexity reindexCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Rectangle.reindex_injective e₁ e₂ h)]
  exact Finset.sum_congr rfl fun R _ ↦ R.complexity_reindex e₁ e₂

theorem coveringSpectralWeight_reindex {α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (F : Finset (Rectangle α β)) :
    coveringSpectralWeight (reindexCovering e₁ e₂ F) = coveringSpectralWeight F := by
  classical
  unfold coveringSpectralWeight reindexCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Rectangle.reindex_injective e₁ e₂ h)]
  exact Finset.sum_congr rfl fun R _ ↦ R.spectralWeight_reindex e₁ e₂

/-- Reindexing preserves `IsCovering`. -/
theorem IsCovering.reindex {α β α' β' : Type*} {mode : CoveringMode} {A : Matrix α β Bool}
    {F : Finset (Rectangle α β)} (hF : IsCovering mode A F) (e₁ : α ≃ α') (e₂ : β ≃ β') :
    IsCovering mode (Matrix.reindex e₁ e₂ A) (reindexCovering e₁ e₂ F) := by
  classical
  have hcnt : ∀ i' j', countCover (reindexCovering e₁ e₂ F) i' j' =
      countCover F (e₁.symm i') (e₂.symm j') := by
    intro i' j'
    rw [countCover_eq_sum, countCover_eq_sum, reindexCovering,
      Finset.sum_image (fun _ _ _ _ h ↦ Rectangle.reindex_injective e₁ e₂ h)]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    have hi : i' ∈ (R.reindex e₁ e₂).rows ↔ e₁.symm i' ∈ R.rows := by
      simp only [Rectangle.reindex, mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, h⟩ ↦ by rw [← h, e₁.symm_apply_apply]; exact ha,
        fun h ↦ ⟨e₁.symm i', h, e₁.apply_symm_apply i'⟩⟩
    have hj : j' ∈ (R.reindex e₁ e₂).cols ↔ e₂.symm j' ∈ R.cols := by
      simp only [Rectangle.reindex, mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨b, hb, h⟩ ↦ by rw [← h, e₂.symm_apply_apply]; exact hb,
        fun h ↦ ⟨e₂.symm j', h, e₂.apply_symm_apply j'⟩⟩
    simp [hi, hj]
  cases mode with
  | sum =>
    intro i' j'
    simpa [hcnt i' j', Matrix.reindex_apply, Matrix.submatrix_apply] using
      hF (e₁.symm i') (e₂.symm j')
  | or =>
    intro i' j'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hF (e₁.symm i') (e₂.symm j'),
      reindexCovering, mem_image]
    constructor
    · rintro ⟨R, hR, hi, hj⟩
      refine ⟨R.reindex e₁ e₂, ⟨R, hR, rfl⟩, ?_, ?_⟩
      · exact mem_map.mpr ⟨e₁.symm i', hi, e₁.apply_symm_apply i'⟩
      · exact mem_map.mpr ⟨e₂.symm j', hj, e₂.apply_symm_apply j'⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, hi, hj⟩
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
      exact ⟨R, hR, by simpa using ha, by simpa using hb⟩
  | xor =>
    intro i' j'
    simpa [hcnt i' j', Matrix.reindex_apply, Matrix.submatrix_apply] using
      hF (e₁.symm i') (e₂.symm j')

/-- `L_2(A)` is invariant under row and column reindexing. -/
theorem matrixComplexity_reindex {α β α' β' : Type*} [Finite α] [Finite β]
    (mode : CoveringMode) (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β Bool) :
    matrixComplexity mode (Matrix.reindex e₁ e₂ A) = matrixComplexity mode A := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  have : Fintype α' := Fintype.ofEquiv α e₁
  have : Fintype β' := Fintype.ofEquiv β e₂
  refine le_antisymm ?_ ?_
  · have hne : {w : ℕ | ∃ F, IsCovering mode A F ∧ coveringComplexity F = w}.Nonempty :=
      ⟨_, trivialCovering A, isCovering_trivialCovering mode A, rfl⟩
    obtain ⟨F, hF, hFw⟩ := Nat.sInf_mem hne
    have hle : matrixComplexity mode (Matrix.reindex e₁ e₂ A) ≤ coveringComplexity F := by
      rw [← coveringComplexity_reindex e₁ e₂ F]
      exact (hF.reindex e₁ e₂).matrixComplexity_le
    exact hle.trans hFw.le
  · have hne : {w : ℕ | ∃ F, IsCovering mode (Matrix.reindex e₁ e₂ A) F ∧
        coveringComplexity F = w}.Nonempty :=
      ⟨_, trivialCovering _, isCovering_trivialCovering mode _, rfl⟩
    obtain ⟨F, hF, hFw⟩ := Nat.sInf_mem hne
    have hle : matrixComplexity mode A ≤ coveringComplexity F := by
      rw [← coveringComplexity_reindex e₁.symm e₂.symm F]
      have hback := hF.reindex e₁.symm e₂.symm
      have heq : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A) = A := by
        ext i j; simp
      rw [heq] at hback
      exact hback.matrixComplexity_le
    exact hle.trans hFw.le

/-- Kronecker product `A ⊗ B` of two Boolean matrices (`main.tex` lines 101–105),
implemented via `Matrix.kroneckerMap (· && ·)`. -/
@[expose] def kroneckerBool {α₁ β₁ α₂ β₂ : Type*}
    (A : Matrix α₁ β₁ Bool) (B : Matrix α₂ β₂ Bool) :
    Matrix (α₁ × α₂) (β₁ × β₂) Bool :=
  Matrix.kroneckerMap (· && ·) A B

@[simp] theorem kroneckerBool_apply {α₁ β₁ α₂ β₂ : Type*}
    (A : Matrix α₁ β₁ Bool) (B : Matrix α₂ β₂ Bool) (i₁ i₂ j₁ j₂) :
    kroneckerBool A B (i₁, i₂) (j₁, j₂) = (A i₁ j₁ && B i₂ j₂) :=
  rfl

/-- Flat `n`-th Kronecker power `A^{⊗n}` of a Boolean matrix (`main.tex` line 111). -/
@[expose] def kroneckerPowBool {α β : Type*} (A : Matrix α β Bool) (n : ℕ) :
    Matrix (Fin n → α) (Fin n → β) Bool :=
  Matrix.of fun x y ↦ decide (∀ i : Fin n, A (x i) (y i) = true)

@[simp] theorem kroneckerPowBool_apply {α β : Type*} (A : Matrix α β Bool) (n : ℕ)
    (x : Fin n → α) (y : Fin n → β) :
    kroneckerPowBool A n x y = true ↔ ∀ i : Fin n, A (x i) (y i) = true := by
  simp [kroneckerPowBool]

/-- `kroneckerPowBool` matches `CslibFrontier`'s `Matrix.kroneckerPow` on `{0, 1}` entries. -/
theorem kroneckerPowBool_toNat_eq_kroneckerPow {α β : Type*} (A : Matrix α β Bool) (n : ℕ)
    (x : Fin n → α) (y : Fin n → β) :
    (kroneckerPowBool A n x y).toNat = (A.map Bool.toNat).kroneckerPow n x y := by
  rw [Matrix.kroneckerPow_apply]
  by_cases h : ∀ i : Fin n, A (x i) (y i) = true
  · have ht : kroneckerPowBool A n x y = true := (kroneckerPowBool_apply A n x y).mpr h
    rw [ht, Bool.toNat_true]
    symm
    exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
  · have hf : kroneckerPowBool A n x y = false := by
      cases hval : kroneckerPowBool A n x y
      · rfl
      · exact absurd ((kroneckerPowBool_apply A n x y).mp hval) h
    rw [hf, Bool.toNat_false]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : A (x i) (y i) = false := Bool.eq_false_iff.mpr hi
    symm
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi'])

/-- `kroneckerPowBool` matches `TauCeti`'s `Matrix.kroneckerPower` on `{0, 1}` entries. -/
theorem kroneckerPowBool_toNat_eq_kroneckerPower {α β : Type*} (A : Matrix α β Bool) (n : ℕ)
    (x : Fin n → α) (y : Fin n → β) :
    (kroneckerPowBool A n x y).toNat = (A.map Bool.toNat).kroneckerPower (Fin n) x y := by
  simpa [Matrix.kroneckerPow_apply, Matrix.kroneckerPower_apply] using
    kroneckerPowBool_toNat_eq_kroneckerPow A n x y

/-- `A^{⊗(n+1)}` is `A ⊗ A^{⊗n}` reindexed along `Fin.consEquiv`. -/
theorem kroneckerPowBool_succ {α β : Type*} (A : Matrix α β Bool) (n : ℕ) :
    kroneckerPowBool A (n + 1) =
      Matrix.reindex (Fin.consEquiv fun _ ↦ α) (Fin.consEquiv fun _ ↦ β)
        (kroneckerBool A (kroneckerPowBool A n)) := by
  ext x y
  rw [Bool.eq_iff_iff]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Fin.consEquiv_symm_apply,
    kroneckerBool_apply, Bool.and_eq_true, kroneckerPowBool_apply]
  constructor
  · intro h
    exact ⟨h 0, fun i ↦ h i.succ⟩
  · rintro ⟨h0, hs⟩ i
    exact Fin.cases h0 hs i

/-- Adaptive Kronecker composition `{F_R ⊗ R | R ∈ H}` (`main.tex` lines 292–294). -/
noncomputable def kroneckerChoice {α₁ β₁ α₂ β₂ : Type*}
    (choose : Rectangle α₂ β₂ → Finset (Rectangle α₁ β₁))
    (H : Finset (Rectangle α₂ β₂)) : Finset (Rectangle (α₁ × α₂) (β₁ × β₂)) := by
  classical
  exact H.biUnion fun R₂ ↦ (choose R₂).image fun R₁ ↦ R₁.kronecker R₂

theorem mem_kroneckerChoice {α₁ β₁ α₂ β₂ : Type*}
    {choose : Rectangle α₂ β₂ → Finset (Rectangle α₁ β₁)}
    {H : Finset (Rectangle α₂ β₂)} {Q : Rectangle (α₁ × α₂) (β₁ × β₂)} :
    Q ∈ kroneckerChoice choose H ↔ ∃ R₂ ∈ H, ∃ R₁ ∈ choose R₂, R₁.kronecker R₂ = Q := by
  classical
  simp [kroneckerChoice]

/-- Kronecker product `F ⊗ H` of two coverings (`main.tex` footnote 1, line 108). -/
noncomputable def kroneckerCovering {α₁ β₁ α₂ β₂ : Type*}
    (F : Finset (Rectangle α₁ β₁)) (H : Finset (Rectangle α₂ β₂)) :
    Finset (Rectangle (α₁ × α₂) (β₁ × β₂)) :=
  kroneckerChoice (fun _ ↦ F) H

private theorem kronecker_inj_left {α₁ β₁ α₂ β₂ : Type*} (R₂ : Rectangle α₂ β₂) :
    Function.Injective (fun R₁ : Rectangle α₁ β₁ ↦ R₁.kronecker R₂) :=
  fun x y h ↦ congrArg Prod.fst (Rectangle.kronecker_injective (a₁ := (x, R₂)) (a₂ := (y, R₂)) h)

private theorem pairwiseDisjoint_kroneckerChoice {α₁ β₁ α₂ β₂ : Type*}
    (choose : Rectangle α₂ β₂ → Finset (Rectangle α₁ β₁))
    (H : Finset (Rectangle α₂ β₂)) [DecidableEq (Rectangle (α₁ × α₂) (β₁ × β₂))] :
    Set.PairwiseDisjoint (H : Set (Rectangle α₂ β₂))
      (fun R₂ ↦ (choose R₂).image fun R₁ ↦ R₁.kronecker R₂) := by
  intro R₂ _ R₂' _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro Q hQ hQ'
  obtain ⟨R₁, _, rfl⟩ := mem_image.mp hQ
  obtain ⟨R₁', _, hEq⟩ := mem_image.mp hQ'
  have hpair := Rectangle.kronecker_injective (a₁ := (R₁', R₂')) (a₂ := (R₁, R₂)) hEq
  exact hne (congrArg Prod.snd hpair).symm

/-- Adaptive Kronecker composition preserves all three covering modes (`main.tex`
lines 107–110, 292–294). -/
theorem IsCovering.kroneckerChoice_covering {α₁ β₁ α₂ β₂ : Type*} {mode : CoveringMode}
    {A : Matrix α₁ β₁ Bool} {B : Matrix α₂ β₂ Bool}
    {H : Finset (Rectangle α₂ β₂)}
    {choose : Rectangle α₂ β₂ → Finset (Rectangle α₁ β₁)}
    (hH : IsCovering mode B H)
    (hchoose : ∀ R₂ ∈ H, IsCovering mode A (choose R₂)) :
    IsCovering mode (kroneckerBool A B) (kroneckerChoice choose H) := by
  classical
  have hdisj := pairwiseDisjoint_kroneckerChoice choose H
  have hcnt : ∀ i₁ i₂ j₁ j₂,
      countCover (kroneckerChoice choose H) (i₁, i₂) (j₁, j₂) =
        ∑ R₂ ∈ H, if i₂ ∈ R₂.rows ∧ j₂ ∈ R₂.cols then
          countCover (choose R₂) i₁ j₁ else 0 := by
    intro i₁ i₂ j₁ j₂
    rw [countCover_eq_sum]
    unfold kroneckerChoice
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun R₂ _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ hxy ↦ kronecker_inj_left R₂ hxy)]
    by_cases h2 : i₂ ∈ R₂.rows ∧ j₂ ∈ R₂.cols
    · simp only [h2, countCover_eq_sum]
      refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
      simp [Rectangle.kronecker_rows, Rectangle.kronecker_cols, h2]
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun R₁ _ ↦ ?_
      simp only [Rectangle.kronecker_rows, Rectangle.kronecker_cols, mem_product,
        ite_eq_right_iff]
      rintro ⟨⟨_, hi₂⟩, ⟨_, hj₂⟩⟩
      exact absurd ⟨hi₂, hj₂⟩ h2
  cases mode with
  | sum =>
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [hcnt i₁ i₂ j₁ j₂, kroneckerBool_apply]
    have hsum : (∑ R₂ ∈ H, if i₂ ∈ R₂.rows ∧ j₂ ∈ R₂.cols then
        countCover (choose R₂) i₁ j₁ else 0) =
        (A i₁ j₁).toNat * countCover H i₂ j₂ := by
      rw [countCover_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R₂ hR₂ ↦ ?_
      split_ifs <;> simp [hchoose R₂ hR₂ i₁ j₁]
    rw [hsum, hH i₂ j₂]
    cases A i₁ j₁ <;> cases B i₂ j₂ <;> rfl
  | or =>
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [kroneckerBool_apply, Bool.and_eq_true]
    unfold kroneckerChoice
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨hA, hB⟩
      obtain ⟨R₂, hR₂, hi₂, hj₂⟩ := (hH i₂ j₂).mp hB
      obtain ⟨R₁, hR₁, hi₁, hj₁⟩ := (hchoose R₂ hR₂ i₁ j₁).mp hA
      exact ⟨R₁.kronecker R₂, ⟨R₂, hR₂, R₁, hR₁, rfl⟩,
        mem_product.mpr ⟨hi₁, hi₂⟩, mem_product.mpr ⟨hj₁, hj₂⟩⟩
    · rintro ⟨_, ⟨R₂, hR₂, R₁, hR₁, rfl⟩, hi, hj⟩
      rw [Rectangle.kronecker_rows, mem_product] at hi
      rw [Rectangle.kronecker_cols, mem_product] at hj
      exact ⟨(hchoose R₂ hR₂ i₁ j₁).mpr ⟨R₁, hR₁, hi.1, hj.1⟩,
        (hH i₂ j₂).mpr ⟨R₂, hR₂, hi.2, hj.2⟩⟩
  | xor =>
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [hcnt i₁ i₂ j₁ j₂, kroneckerBool_apply]
    have hz : ((∑ R₂ ∈ H, if i₂ ∈ R₂.rows ∧ j₂ ∈ R₂.cols then
        countCover (choose R₂) i₁ j₁ else 0 : ℕ) : ZMod 2) =
        (((A i₁ j₁).toNat * countCover H i₂ j₂ : ℕ) : ZMod 2) := by
      rw [countCover_eq_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun R₂ hR₂ ↦ ?_
      split_ifs with h2
      · have hc := hchoose R₂ hR₂ i₁ j₁
        cases hA : A i₁ j₁
        · simp only [hA, Bool.false_eq_true, false_iff] at hc
          simp [(not_odd_iff_zmod_two_eq_zero _).mp hc]
        · simp only [hA, true_iff] at hc
          simp [(odd_iff_zmod_two_eq_one _).mp hc]
      · simp
    have hval := congrArg ZMod.val hz
    simp only [ZMod.val_natCast] at hval
    rw [Nat.odd_iff, hval, Nat.mul_mod]
    have hB := hH i₂ j₂
    rw [Nat.odd_iff] at hB
    cases hA : A i₁ j₁ <;> cases hBv : B i₂ j₂ <;> simp_all

/-- Kronecker product `F ⊗ H` of coverings covers `A ⊗ B` (`main.tex` lines 107–110). -/
theorem IsCovering.kroneckerCovering {α₁ β₁ α₂ β₂ : Type*} {mode : CoveringMode}
    {A : Matrix α₁ β₁ Bool} {B : Matrix α₂ β₂ Bool}
    {F : Finset (Rectangle α₁ β₁)} {H : Finset (Rectangle α₂ β₂)}
    (hF : IsCovering mode A F) (hH : IsCovering mode B H) :
    IsCovering mode (kroneckerBool A B) (kroneckerCovering F H) :=
  hH.kroneckerChoice_covering fun _ _ ↦ hF

/-- Multiplicativity of spectral weight for Kronecker product of coverings
(`main.tex` line 110): `σ(F ⊗ H) = σ(F) σ(H)`. -/
theorem coveringSpectralWeight_kroneckerCovering {α₁ β₁ α₂ β₂ : Type*}
    (F : Finset (Rectangle α₁ β₁)) (H : Finset (Rectangle α₂ β₂)) :
    coveringSpectralWeight (kroneckerCovering F H) =
      coveringSpectralWeight F * coveringSpectralWeight H := by
  classical
  have hdisj := pairwiseDisjoint_kroneckerChoice (fun _ : Rectangle α₂ β₂ ↦ F) H
  unfold coveringSpectralWeight kroneckerCovering kroneckerChoice
  rw [Finset.sum_biUnion hdisj]
  have hterm : ∀ R₂ ∈ H,
      (∑ Q ∈ F.image (fun R₁ ↦ R₁.kronecker R₂), Q.spectralWeight) =
        (∑ R₁ ∈ F, R₁.spectralWeight) * R₂.spectralWeight := by
    intro R₂ _
    rw [Finset.sum_image (fun _ _ _ _ hxy ↦ kronecker_inj_left R₂ hxy), Finset.sum_mul]
    exact Finset.sum_congr rfl fun R₁ _ ↦ R₁.spectralWeight_kronecker R₂
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- Tensoring a covering `H` with a covering `E` of `1 × 1` rectangles multiplies complexity by
`E.card`. -/
theorem coveringComplexity_kroneckerCovering_of_singletons {α₁ β₁ α₂ β₂ : Type*}
    (H : Finset (Rectangle α₁ β₁)) (E : Finset (Rectangle α₂ β₂))
    (hE : ∀ R ∈ E, R.rows.card = 1 ∧ R.cols.card = 1) :
    coveringComplexity (kroneckerCovering H E) = E.card * coveringComplexity H := by
  classical
  have hdisj := pairwiseDisjoint_kroneckerChoice (fun _ : Rectangle α₂ β₂ ↦ H) E
  unfold coveringComplexity kroneckerCovering kroneckerChoice
  rw [Finset.sum_biUnion hdisj]
  have hterm : ∀ R₂ ∈ E,
      (∑ Q ∈ H.image (fun R₁ ↦ R₁.kronecker R₂), Q.complexity) = ∑ R₁ ∈ H, R₁.complexity := by
    intro R₂ hR₂
    rw [Finset.sum_image (fun _ _ _ _ hxy ↦ kronecker_inj_left R₂ hxy)]
    refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
    simp [Rectangle.complexity, (hE R₂ hR₂).1, (hE R₂ hR₂).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-! ### Bridge to upstream `Cslib.Circuits.orDepthComplexity` -/

/-- Any `OR`-covering `F` of `A` yields a depth-`2` rectifier circuit of size `w(F)` computing `A`,
linking `Papers.arxiv_2212_01776.matrixComplexity .or A` to upstream
`Cslib.Circuits.orDepthComplexity 2 A`. -/
theorem orDepthComplexity_two_le_coveringComplexity {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α β Bool} {F : Finset (Rectangle α β)} (hF : IsCovering .or A F) :
    Cslib.Circuits.orDepthComplexity 2 A ≤ (coveringComplexity F : ℕ∞) := by
  classical
  let V := β ⊕ ↥F ⊕ α
  let eIn : Finset (V × V) :=
    F.attach.biUnion fun R ↦ R.1.cols.image fun j ↦ (Sum.inl j, Sum.inr (Sum.inl R))
  let eOut : Finset (V × V) :=
    F.attach.biUnion fun R ↦ R.1.rows.image fun i ↦ (Sum.inr (Sum.inl R), Sum.inr (Sum.inr i))
  let C : Cslib.Circuits.RectifierCircuit α β V :=
    { edges := eIn ∪ eOut
      inp := ⟨Sum.inl, Sum.inl_injective⟩
      out := ⟨fun i ↦ Sum.inr (Sum.inr i), fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)⟩
      disjoint_poles := by
        refine Set.disjoint_iff_forall_ne.mpr ?_
        rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ h
        nomatch h }
  have hcomp : C.Computes A := by
    intro i j
    rw [hF i j]
    constructor
    · rintro ⟨R, hRF, hi, hj⟩
      have he1 : (C.inp j, Sum.inr (Sum.inl ⟨R, hRF⟩)) ∈ C.edges :=
        mem_union_left _ (mem_biUnion.mpr ⟨⟨R, hRF⟩, mem_attach _ _, mem_image.mpr ⟨j, hj, rfl⟩⟩)
      have he2 : (Sum.inr (Sum.inl ⟨R, hRF⟩), C.out i) ∈ C.edges :=
        mem_union_right _ (mem_biUnion.mpr ⟨⟨R, hRF⟩, mem_attach _ _, mem_image.mpr ⟨i, hi, rfl⟩⟩)
      exact ⟨.cons he1 (.cons he2 (.nil _))⟩
    · rintro ⟨p⟩
      cases p with
      | cons h1 q =>
        rcases mem_union.mp h1 with h1in | h1out
        · obtain ⟨R, _, h1im⟩ := mem_biUnion.mp h1in
          obtain ⟨j', hj', heq1⟩ := mem_image.mp h1im
          simp only [Prod.mk.injEq] at heq1
          rcases heq1 with ⟨hjEq, rfl⟩
          have hjEq' : j' = j := Sum.inl_injective hjEq
          subst hjEq'
          cases q with
          | cons h2 q' =>
            rcases mem_union.mp h2 with h2in | h2out
            · obtain ⟨_, _, h2im⟩ := mem_biUnion.mp h2in
              obtain ⟨_, _, heq2⟩ := mem_image.mp h2im
              simp only [Prod.mk.injEq] at heq2
              nomatch heq2.1
            · obtain ⟨R', _, h2im⟩ := mem_biUnion.mp h2out
              obtain ⟨i', hi', heq2⟩ := mem_image.mp h2im
              simp only [Prod.mk.injEq] at heq2
              rcases heq2 with ⟨hR, rfl⟩
              have hR' : R' = R := Sum.inl_injective (Sum.inr_injective hR)
              subst R'
              cases q' with
              | nil => exact ⟨R.1, R.2, hi', hj'⟩
              | cons h3 _ =>
                rcases mem_union.mp h3 with h3in | h3out
                · obtain ⟨_, _, h3im⟩ := mem_biUnion.mp h3in
                  obtain ⟨_, _, heq3⟩ := mem_image.mp h3im
                  simp only [Prod.mk.injEq] at heq3
                  nomatch heq3.1
                · obtain ⟨_, _, h3im⟩ := mem_biUnion.mp h3out
                  obtain ⟨_, _, heq3⟩ := mem_image.mp h3im
                  simp only [Prod.mk.injEq] at heq3
                  have hbad := Sum.inr_injective heq3.1
                  nomatch hbad
        · obtain ⟨_, _, h1im⟩ := mem_biUnion.mp h1out
          obtain ⟨_, _, heq1⟩ := mem_image.mp h1im
          simp only [Prod.mk.injEq] at heq1
          nomatch heq1.1
  have hdepth : C.HasDepthLE 2 := by
    refine Cslib.Circuits.RectifierCircuit.hasDepthLE_of_layer
      (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))) ?_ ?_
    · intro u v huv
      rcases mem_union.mp huv with hin | hout
      · obtain ⟨_, _, him⟩ := mem_biUnion.mp hin
        obtain ⟨_, _, heq⟩ := mem_image.mp him
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
      · obtain ⟨_, _, him⟩ := mem_biUnion.mp hout
        obtain ⟨_, _, heq⟩ := mem_image.mp him
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
    · rintro (j | R | i) <;> simp
  have hsize : C.size ≤ coveringComplexity F := by
    have h1 : eIn.card ≤ ∑ R ∈ F, R.cols.card := by
      calc eIn.card
          ≤ ∑ R ∈ F.attach, (R.1.cols.image fun j ↦ (Sum.inl j, Sum.inr (Sum.inl R))).card :=
            card_biUnion_le
        _ ≤ ∑ R ∈ F.attach, R.1.cols.card := Finset.sum_le_sum fun _ _ ↦ card_image_le
        _ = ∑ R ∈ F, R.cols.card := Finset.sum_attach F fun R ↦ R.cols.card
    have h2 : eOut.card ≤ ∑ R ∈ F, R.rows.card := by
      calc eOut.card
          ≤ ∑ R ∈ F.attach,
              (R.1.rows.image fun i ↦ (Sum.inr (Sum.inl R), Sum.inr (Sum.inr i))).card :=
            card_biUnion_le
        _ ≤ ∑ R ∈ F.attach, R.1.rows.card := Finset.sum_le_sum fun _ _ ↦ card_image_le
        _ = ∑ R ∈ F, R.rows.card := Finset.sum_attach F fun R ↦ R.rows.card
    calc C.size = (eIn ∪ eOut).card := rfl
      _ ≤ eIn.card + eOut.card := card_union_le _ _
      _ ≤ (∑ R ∈ F, R.cols.card) + (∑ R ∈ F, R.rows.card) := Nat.add_le_add h1 h2
      _ = coveringComplexity F := by
        unfold coveringComplexity Rectangle.complexity
        rw [Finset.sum_add_distrib, Nat.add_comm]
  exact (hcomp.orDepthComplexity_le hdepth).trans (Nat.cast_le.mpr hsize)

/-- Depth-`2` rectifier circuit complexity is at most `OR`-covering complexity `OR_2(A)`. -/
theorem orDepthComplexity_two_le_matrixComplexity {α β : Type*} [Finite α] [Finite β]
    (A : Matrix α β Bool) :
    Cslib.Circuits.orDepthComplexity 2 A ≤ (matrixComplexity .or A : ℕ∞) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hne : {w : ℕ | ∃ F, IsCovering .or A F ∧ coveringComplexity F = w}.Nonempty :=
    ⟨_, trivialCovering A, isCovering_trivialCovering .or A, rfl⟩
  obtain ⟨F, hF, hFw⟩ := Nat.sInf_mem hne
  have hle := orDepthComplexity_two_le_coveringComplexity hF
  have hEq : coveringComplexity F = matrixComplexity .or A := hFw
  rwa [hEq] at hle

/-! ### Asymmetric counterexample `[[1, 1], [0, 0]]` (`main.tex` line 120) -/

/-- The asymmetric `2 × 2` Boolean matrix `[[1, 1], [0, 0]]` from `main.tex` line 120. -/
def asymTwoMatrix : Matrix (Fin 2) (Fin 2) Bool :=
  Matrix.of fun i _ ↦ decide (i = 0)

/-- The spectral weight of `asymTwoMatrix` is at most `√2` (witnessed by the single `1 × 2`
rectangle covering its top row). -/
theorem asymTwoMatrix_spectralWeight_le (mode : CoveringMode) :
    matrixSpectralWeight mode asymTwoMatrix ≤ Real.sqrt 2 := by
  let R : Rectangle (Fin 2) (Fin 2) :=
    ⟨{0}, univ, singleton_nonempty 0, univ_nonempty⟩
  have hsum : IsCovering .sum asymTwoMatrix {R} := by
    intro i j
    rw [countCover_eq_sum, Finset.sum_singleton]
    fin_cases i <;> fin_cases j <;> simp [R, asymTwoMatrix]
  have hle := (hsum.of_sum mode).matrixSpectralWeight_le
  have hsw : coveringSpectralWeight {R} = Real.sqrt 2 := by
    simp [coveringSpectralWeight, Rectangle.spectralWeight, R]
  exact hsw ▸ hle

/-- Every `mode`-covering of `asymTwoMatrix^{⊗n}` has complexity at least `2 ^ n + 1`, showing
that `L_2(A^{⊗n}) ⪯ σ(A)^{n + o(n)}` fails in general (`main.tex` line 120). -/
theorem asymTwoMatrix_complexity_ge (mode : CoveringMode) (n : ℕ) :
    2 ^ n + 1 ≤ matrixComplexity mode (kroneckerPowBool asymTwoMatrix n) := by
  classical
  have hne : {w : ℕ | ∃ F, IsCovering mode (kroneckerPowBool asymTwoMatrix n) F ∧
      coveringComplexity F = w}.Nonempty :=
    ⟨_, trivialCovering _, isCovering_trivialCovering mode _, rfl⟩
  obtain ⟨F, hF, hFw⟩ := Nat.sInf_mem hne
  change 2 ^ n + 1 ≤ _
  rw [show matrixComplexity mode (kroneckerPowBool asymTwoMatrix n) = coveringComplexity F
    from hFw.symm]
  let r0 : Fin n → Fin 2 := fun _ ↦ 0
  have hr0 : ∀ y : Fin n → Fin 2, kroneckerPowBool asymTwoMatrix n r0 y = true := by
    intro y
    rw [kroneckerPowBool_apply]
    intro i
    simp [asymTwoMatrix, r0]
  have hcoverCols : (univ : Finset (Fin n → Fin 2)) ⊆ F.biUnion Rectangle.cols := by
    intro y _
    have hmem : ∃ R ∈ F, r0 ∈ R.rows ∧ y ∈ R.cols := by
      cases mode with
      | sum =>
        have h := hF r0 y
        rw [hr0 y, Bool.toNat_true, countCover_eq_sum] at h
        have hne0 : (∑ R ∈ F, if r0 ∈ R.rows ∧ y ∈ R.cols then 1 else 0) ≠ 0 := by omega
        obtain ⟨R, hRF, hRne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
        split_ifs at hRne with hmem
        · exact ⟨R, hRF, hmem⟩
        · exact absurd rfl hRne
      | or => exact (hF r0 y).mp (hr0 y)
      | xor =>
        have hodd := (hF r0 y).mp (hr0 y)
        have hpos : 0 < countCover F r0 y := by
          rcases hodd with ⟨k, hk⟩
          omega
        rw [countCover_eq_sum] at hpos
        obtain ⟨R, hRF, hRne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        split_ifs at hRne with hmem
        · exact ⟨R, hRF, hmem⟩
        · exact absurd rfl hRne
    obtain ⟨R, hRF, _, hy⟩ := hmem
    exact mem_biUnion.mpr ⟨R, hRF, hy⟩
  have hFne : F.Nonempty := by
    have h0 : (fun _ : Fin n ↦ (0 : Fin 2)) ∈ F.biUnion Rectangle.cols := hcoverCols (mem_univ _)
    obtain ⟨R, hRF, _⟩ := mem_biUnion.mp h0
    exact ⟨R, hRF⟩
  have hcols : 2 ^ n ≤ ∑ R ∈ F, R.cols.card := by
    calc 2 ^ n = (univ : Finset (Fin n → Fin 2)).card := by simp
      _ ≤ (F.biUnion Rectangle.cols).card := card_le_card hcoverCols
      _ ≤ ∑ R ∈ F, R.cols.card := card_biUnion_le
  have hrows : 1 ≤ ∑ R ∈ F, R.rows.card := by
    obtain ⟨R, hRF⟩ := hFne
    have hle : R.rows.card ≤ ∑ R' ∈ F, R'.rows.card :=
      Finset.single_le_sum (f := fun R' : Rectangle _ _ ↦ R'.rows.card)
        (fun _ _ ↦ Nat.zero_le _) hRF
    exact le_trans R.rows_card_pos hle
  unfold coveringComplexity Rectangle.complexity
  rw [Finset.sum_add_distrib]
  omega

/-! ### Semiring extension (`main.tex` lines 82–91) -/

/-- A rank-1 weighted rectangle `(c₁, ..., cₐ)ᵀ · (d₁, ..., d_b)` over a commutative semiring `S`
supported on nonempty row/column sets `rows` and `cols` (`main.tex` lines 82–87). -/
@[ext]
structure WeightedRectangle (α β S : Type*) [Zero S] where
  /-- Nonempty set of active row indices. -/
  rows : Finset α
  /-- Nonempty set of active column indices. -/
  cols : Finset β
  /-- Every rectangle has at least one row. -/
  rows_nonempty : rows.Nonempty
  /-- Every rectangle has at least one column. -/
  cols_nonempty : cols.Nonempty
  /-- Row weight vector, vanishing outside `rows`. -/
  rowVec : α → S
  /-- Column weight vector, vanishing outside `cols`. -/
  colVec : β → S
  /-- `rowVec` is supported on `rows`. -/
  rowVec_eq_zero : ∀ i, i ∉ rows → rowVec i = 0
  /-- `colVec` is supported on `cols`. -/
  colVec_eq_zero : ∀ j, j ∉ cols → colVec j = 0

namespace WeightedRectangle

variable {α β α' β' S : Type*} [CommSemiring S]

/-- Rank-1 matrix `(c_i d_j)` associated with a weighted rectangle. -/
@[expose] def toMatrix (R : WeightedRectangle α β S) : Matrix α β S :=
  Matrix.of fun i j ↦ R.rowVec i * R.colVec j

@[simp] theorem toMatrix_apply (R : WeightedRectangle α β S) (i : α) (j : β) :
    R.toMatrix i j = R.rowVec i * R.colVec j := rfl

/-- Complexity `w(R) = a + b` of a weighted rectangle. -/
@[expose] def complexity (R : WeightedRectangle α β S) : ℕ :=
  R.rows.card + R.cols.card

theorem complexity_eq_add (R : WeightedRectangle α β S) :
    R.complexity = R.rows.card + R.cols.card := rfl

/-- Narrowness `ρ(R) = max(a, b) / min(a, b)` of a weighted rectangle. -/
@[expose] noncomputable def narrowness (R : WeightedRectangle α β S) : ℝ :=
  max (R.rows.card : ℝ) (R.cols.card : ℝ) / min (R.rows.card : ℝ) (R.cols.card : ℝ)

/-- Spectral weight `σ(R) = √(a b)` of a weighted rectangle. -/
@[expose] noncomputable def spectralWeight (R : WeightedRectangle α β S) : ℝ :=
  Real.sqrt ((R.rows.card : ℝ) * (R.cols.card : ℝ))

/-- Forget weights to obtain the underlying combinatorial rectangle. -/
def toRectangle (R : WeightedRectangle α β S) : Rectangle α β :=
  ⟨R.rows, R.cols, R.rows_nonempty, R.cols_nonempty⟩

/-- Transpose of a weighted rectangle over a commutative semiring. -/
def transpose (R : WeightedRectangle α β S) : WeightedRectangle β α S where
  rows := R.cols
  cols := R.rows
  rows_nonempty := R.cols_nonempty
  cols_nonempty := R.rows_nonempty
  rowVec := R.colVec
  colVec := R.rowVec
  rowVec_eq_zero := R.colVec_eq_zero
  colVec_eq_zero := R.rowVec_eq_zero

@[simp] theorem transpose_rows (R : WeightedRectangle α β S) :
    R.transpose.rows = R.cols := by rfl

@[simp] theorem transpose_cols (R : WeightedRectangle α β S) :
    R.transpose.cols = R.rows := by rfl

@[simp] theorem toMatrix_transpose (R : WeightedRectangle α β S) :
    R.transpose.toMatrix = R.toMatrixᵀ := by
  ext i j
  simp [toMatrix, transpose, mul_comm]

/-- Kronecker product of weighted rectangles on `Fin (t + 1) → α`. -/
def consKronecker {t : ℕ} (R₁ : WeightedRectangle α β S)
    (R₂ : WeightedRectangle (Fin t → α) (Fin t → β) S) :
    WeightedRectangle (Fin (t + 1) → α) (Fin (t + 1) → β) S where
  rows := (R₁.rows ×ˢ R₂.rows).map (Fin.consEquiv fun _ ↦ α).toEmbedding
  cols := (R₁.cols ×ˢ R₂.cols).map (Fin.consEquiv fun _ ↦ β).toEmbedding
  rows_nonempty := (R₁.rows_nonempty.product R₂.rows_nonempty).map
  cols_nonempty := (R₁.cols_nonempty.product R₂.cols_nonempty).map
  rowVec x := R₁.rowVec (x 0) * R₂.rowVec (Fin.tail x)
  colVec y := R₁.colVec (y 0) * R₂.colVec (Fin.tail y)
  rowVec_eq_zero x hx := by
    have hnot : ¬ (x 0 ∈ R₁.rows ∧ Fin.tail x ∈ R₂.rows) := by
      intro hmem
      apply hx
      refine mem_map.mpr ⟨(x 0, Fin.tail x), mem_product.mpr hmem, ?_⟩
      simp
    by_cases h1 : x 0 ∈ R₁.rows
    · have h2 : Fin.tail x ∉ R₂.rows := fun h2 ↦ hnot ⟨h1, h2⟩
      simp [R₂.rowVec_eq_zero _ h2]
    · simp [R₁.rowVec_eq_zero _ h1]
  colVec_eq_zero y hy := by
    have hnot : ¬ (y 0 ∈ R₁.cols ∧ Fin.tail y ∈ R₂.cols) := by
      intro hmem
      apply hy
      refine mem_map.mpr ⟨(y 0, Fin.tail y), mem_product.mpr hmem, ?_⟩
      simp
    by_cases h1 : y 0 ∈ R₁.cols
    · have h2 : Fin.tail y ∉ R₂.cols := fun h2 ↦ hnot ⟨h1, h2⟩
      simp [R₂.colVec_eq_zero _ h2]
    · simp [R₁.colVec_eq_zero _ h1]

@[simp] theorem consKronecker_rows_card {t : ℕ} (R₁ : WeightedRectangle α β S)
    (R₂ : WeightedRectangle (Fin t → α) (Fin t → β) S) :
    (R₁.consKronecker R₂).rows.card = R₁.rows.card * R₂.rows.card := by
  simp [consKronecker]

@[simp] theorem consKronecker_cols_card {t : ℕ} (R₁ : WeightedRectangle α β S)
    (R₂ : WeightedRectangle (Fin t → α) (Fin t → β) S) :
    (R₁.consKronecker R₂).cols.card = R₁.cols.card * R₂.cols.card := by
  simp [consKronecker]

theorem consKronecker_toMatrix {t : ℕ} (R₁ : WeightedRectangle α β S)
    (R₂ : WeightedRectangle (Fin t → α) (Fin t → β) S)
    (x : Fin (t + 1) → α) (y : Fin (t + 1) → β) :
    (R₁.consKronecker R₂).toMatrix x y =
      R₁.toMatrix (x 0) (y 0) * R₂.toMatrix (Fin.tail x) (Fin.tail y) := by
  simp only [consKronecker, toMatrix, Matrix.of_apply]
  ring

end WeightedRectangle

/-- A list of weighted rectangles `F` is a semiring covering of `A : Matrix α β S` when
`A = ∑_{R ∈ F} R.toMatrix` (`main.tex` lines 82–90; scalar factors `e_i` are absorbed into
`rowVec`). -/
@[expose] def IsSemiringCovering {α β S : Type*} [CommSemiring S] (A : Matrix α β S)
    (F : List (WeightedRectangle α β S)) : Prop :=
  (F.map WeightedRectangle.toMatrix).sum = A

theorem isSemiringCovering_iff {α β S : Type*} [CommSemiring S] (A : Matrix α β S)
    (F : List (WeightedRectangle α β S)) :
    IsSemiringCovering A F ↔ (F.map WeightedRectangle.toMatrix).sum = A := Iff.rfl

/-- Complexity `w(F)` of a semiring covering. -/
@[expose] def semiringCoveringComplexity {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) : ℕ :=
  (F.map WeightedRectangle.complexity).sum

theorem semiringCoveringComplexity_eq_sum {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) :
    semiringCoveringComplexity F = (F.map WeightedRectangle.complexity).sum := rfl

/-- Spectral weight `σ(F)` of a semiring covering. -/
@[expose] noncomputable def semiringCoveringSpectralWeight {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) : ℝ :=
  (F.map WeightedRectangle.spectralWeight).sum

theorem semiringCoveringSpectralWeight_eq_sum {α β S : Type*} [CommSemiring S]
    (F : List (WeightedRectangle α β S)) :
    semiringCoveringSpectralWeight F = (F.map WeightedRectangle.spectralWeight).sum := rfl

/-- Minimal depth-2 algebraic linear circuit complexity of `A : Matrix α β S`
(`main.tex` lines 88–90). -/
noncomputable def semiringComplexity {α β S : Type*} [CommSemiring S]
    (A : Matrix α β S) : ℕ :=
  sInf {w : ℕ | ∃ F : List (WeightedRectangle α β S),
    IsSemiringCovering A F ∧ semiringCoveringComplexity F = w}

theorem IsSemiringCovering.semiringComplexity_le {α β S : Type*} [CommSemiring S]
    {A : Matrix α β S} {F : List (WeightedRectangle α β S)} (hF : IsSemiringCovering A F) :
    semiringComplexity A ≤ semiringCoveringComplexity F :=
  Nat.sInf_le ⟨F, hF, rfl⟩

end Papers.arxiv_2212_01776
