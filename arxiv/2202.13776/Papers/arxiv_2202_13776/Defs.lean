module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph P. Stover,
   "Bounds via spectral radius-preserving row sum expansions", arXiv:2202.13776,
   https://arxiv.org/abs/2202.13776. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Definitions for Spectral Radius-Preserving Row Sum Expansions and Contraction Bounds

Foundational definitions and structural APIs for Joseph P. Stover,
*Bounds via spectral radius-preserving row sum expansions* (`arXiv:2202.13776`):

1. **Spectral radius (`Matrix.perronRoot`) helper APIs**: reindexing invariance
   (`Papers.arxiv_2202_13776.perronRoot_reindex`), singleton formula
   (`Papers.arxiv_2202_13776.perronRoot_unique`), constant row/column sum formulas
   (`Papers.arxiv_2202_13776.perronRoot_eq_of_rowSum_const`,
   `Papers.arxiv_2202_13776.perronRoot_eq_of_colSum_const`), and the exact `2 × 2` nonnegative
   quadratic spectral radius formula (`Papers.arxiv_2202_13776.perronRoot_fin_two`).
2. **Row and column sum expansions**: explicit block expansions
   (`Papers.arxiv_2202_13776.IsRowSumExpansionBlocks`), single-diagonal row/column sum expansions
   (`Papers.arxiv_2202_13776.IsRowSumExpansionOn`, `Papers.arxiv_2202_13776.IsRowSumExpansion`,
   `Papers.arxiv_2202_13776.IsColSumExpansionOn`, `Papers.arxiv_2202_13776.IsColSumExpansion`),
   simultaneous expansions (`Papers.arxiv_2202_13776.IsSimultaneousRowSumExpansion`,
   `Papers.arxiv_2202_13776.IsSimultaneousColSumExpansion`), and equitable-partition bridges.
3. **Downward and upward contractions and adjustment matrices**: single-step row/column
   contractions (`Papers.arxiv_2202_13776.downwardRowContraction`,
   `Papers.arxiv_2202_13776.upwardRowContraction`,
   `Papers.arxiv_2202_13776.downwardColContraction`,
   `Papers.arxiv_2202_13776.upwardColContraction`), contiguous `Fin` block partitions
   (`Papers.arxiv_2202_13776.blockPartition`), and component-adjusted equitable lifts
   (`Papers.arxiv_2202_13776.downwardRowAdjust`, `Papers.arxiv_2202_13776.upwardRowAdjust`).
4. **Contraction sets and multi-step reachability**: inductive contraction steps
   (`Papers.arxiv_2202_13776.IsDownwardContractionStep`,
   `Papers.arxiv_2202_13776.IsUpwardContractionStep`), contraction sets
   `C_s^↓(M)`, `C_s^↑(M)`, `C^↓(M)`, `C^↑(M)` with finiteness proofs, and general
   expansion/contraction reachability relations (`Papers.arxiv_2202_13776.IsExpansionReachable`,
   `Papers.arxiv_2202_13776.IsUpwardReachable`, `Papers.arxiv_2202_13776.IsDownwardReachable`).

## Main declarations

* `Papers.arxiv_2202_13776.perronRoot_reindex`, `Papers.arxiv_2202_13776.perronRoot_fin_two`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_rowSum_const`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_colSum_const`.
* `Papers.arxiv_2202_13776.IsRowSumExpansionBlocks`,
  `Papers.arxiv_2202_13776.IsRowSumExpansionOn`, `Papers.arxiv_2202_13776.IsRowSumExpansion`,
  `Papers.arxiv_2202_13776.IsColSumExpansionOn`, `Papers.arxiv_2202_13776.IsColSumExpansion`,
  `Papers.arxiv_2202_13776.IsSimultaneousRowSumExpansion`,
  `Papers.arxiv_2202_13776.IsSimultaneousColSumExpansion`.
* `Papers.arxiv_2202_13776.downwardRowContraction`,
  `Papers.arxiv_2202_13776.upwardRowContraction`,
  `Papers.arxiv_2202_13776.downwardColContraction`,
  `Papers.arxiv_2202_13776.upwardColContraction`, `Papers.arxiv_2202_13776.blockPartition`,
  `Papers.arxiv_2202_13776.downwardRowAdjust`, `Papers.arxiv_2202_13776.upwardRowAdjust`.
* `Papers.arxiv_2202_13776.IsDownwardContractionStep`,
  `Papers.arxiv_2202_13776.IsUpwardContractionStep`,
  `Papers.arxiv_2202_13776.downwardContractionSetAt`,
  `Papers.arxiv_2202_13776.upwardContractionSetAt`,
  `Papers.arxiv_2202_13776.downwardContractionSet`,
  `Papers.arxiv_2202_13776.upwardContractionSet`,
  `Papers.arxiv_2202_13776.finite_downwardContractionSet`,
  `Papers.arxiv_2202_13776.finite_upwardContractionSet`.
* `Papers.arxiv_2202_13776.IsExpansionReachable`, `Papers.arxiv_2202_13776.IsUpwardReachable`,
  `Papers.arxiv_2202_13776.IsDownwardReachable`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 120–136): `Papers.arxiv_2202_13776.IsRowSumExpansionBlocks`,
  `Papers.arxiv_2202_13776.IsRowSumExpansionOn`, `Papers.arxiv_2202_13776.IsRowSumExpansion`,
  `Papers.arxiv_2202_13776.IsColSumExpansion`,
  `Papers.arxiv_2202_13776.IsSimultaneousRowSumExpansion`,
  `Papers.arxiv_2202_13776.IsExpansionReachable`.
- Section 3 (Definition 3.1, lines 325–412): `Papers.arxiv_2202_13776.downwardRowContraction`,
  `Papers.arxiv_2202_13776.upwardRowContraction`,
  `Papers.arxiv_2202_13776.downwardColContraction`,
  `Papers.arxiv_2202_13776.upwardColContraction`,
  `Papers.arxiv_2202_13776.downwardRowAdjust`, `Papers.arxiv_2202_13776.upwardRowAdjust`,
  `Papers.arxiv_2202_13776.downwardContractionSetAt`,
  `Papers.arxiv_2202_13776.upwardContractionSetAt`,
  `Papers.arxiv_2202_13776.downwardContractionSet`,
  `Papers.arxiv_2202_13776.upwardContractionSet`,
  `Papers.arxiv_2202_13776.finite_downwardContractionSet`,
  `Papers.arxiv_2202_13776.finite_upwardContractionSet`,
  `Papers.arxiv_2202_13776.IsUpwardReachable`, `Papers.arxiv_2202_13776.IsDownwardReachable`.
-/

@[expose] public section

open Matrix
open scoped Matrix NNReal ENNReal Polynomial

namespace Papers.arxiv_2202_13776

/-! ### 1. Perron Root Helper APIs -/

section PerronRootHelpers

private lemma map_ofReal_reindex {ι κ : Type*} (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (A.reindex e e).map Complex.ofReal = (A.map Complex.ofReal).reindex e e := rfl

/-- The real Perron root is invariant under permutation similarity `Matrix.reindex e e`. -/
theorem perronRoot_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    perronRoot (A.reindex e e) = perronRoot A := by
  classical
  have hspec : spectrum ℂ ((A.reindex e e).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    rw [map_ofReal_reindex, ← coe_reindexAlgEquiv ℂ ℂ e]
    exact AlgEquiv.spectrum_eq (reindexAlgEquiv ℂ ℂ e) (A.map Complex.ofReal)
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- For an entrywise nonnegative matrix on a `Unique` index type, `perronRoot A` equals its
unique entry. -/
theorem perronRoot_unique {ι : Type*} [Fintype ι] [Unique ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) : perronRoot A = A default default := by
  have hAv : A *ᵥ (fun _ : ι ↦ (1 : ℝ)) = A default default • fun _ : ι ↦ (1 : ℝ) := by
    ext i
    simp [mulVec, dotProduct, Unique.eq_default i]
  have hspec := spectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hAv
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal (hA default default)]

/-- If an entrywise nonnegative real matrix on a nonempty finite type has constant row sum `d`,
then `perronRoot A = d`. -/
theorem perronRoot_eq_of_rowSum_const {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {d : ℝ} (hrow : ∀ i : ι, ∑ j : ι, A i j = d) :
    perronRoot A = d := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hd : 0 ≤ d := by
    rw [← hrow i₀]
    exact Finset.sum_nonneg fun j _ ↦ hA i₀ j
  have hAv : A *ᵥ (fun _ : ι ↦ (1 : ℝ)) = d • fun _ : ι ↦ (1 : ℝ) := by
    ext i
    simp [mulVec, dotProduct, hrow i]
  have hspec := spectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hAv
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hd]

/-- If an entrywise nonnegative real matrix on a nonempty finite type has constant column sum `d`,
then `perronRoot A = d`. -/
theorem perronRoot_eq_of_colSum_const {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {d : ℝ} (hcol : ∀ j : ι, ∑ i : ι, A i j = d) :
    perronRoot A = d := by
  rw [← perronRoot_transpose]
  exact perronRoot_eq_of_rowSum_const hA.transpose fun j ↦ by simp [hcol j]

/-- Exact spectral radius formula for any `2 × 2` entrywise nonnegative real matrix:
`perronRoot A = A.trace / 2 + √((A.trace / 2) ^ 2 - A.det)`. -/
theorem perronRoot_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsEntrywiseNonneg) :
    perronRoot A = A.trace / 2 + Real.sqrt ((A.trace / 2) ^ 2 - A.det) := by
  set t2 : ℝ := A.trace / 2
  set Δ : ℝ := t2 ^ 2 - A.det
  have hΔ_eq : Δ = ((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 * A 1 0 := by
    dsimp [Δ, t2]
    rw [trace_fin_two, det_fin_two]
    ring
  have hΔ : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (hA 0 1) (hA 1 0))
  have ht2 : 0 ≤ t2 := by
    dsimp [t2]
    rw [trace_fin_two]
    linarith [hA 0 0, hA 1 1]
  set r₁ : ℝ := t2 + Real.sqrt Δ
  set r₂ : ℝ := t2 - Real.sqrt Δ
  have hr₁ : 0 ≤ r₁ := add_nonneg ht2 (Real.sqrt_nonneg _)
  have hsum : r₁ + r₂ = A.trace := by dsimp [r₁, r₂, t2]; ring
  have hprod : r₁ * r₂ = A.det := by
    dsimp [r₁, r₂]
    calc (t2 + Real.sqrt Δ) * (t2 - Real.sqrt Δ)
        = t2 ^ 2 - Real.sqrt Δ ^ 2 := by ring
      _ = t2 ^ 2 - Δ := by rw [Real.sq_sqrt hΔ]
      _ = A.det := by dsimp [Δ]; ring
  have hchar : (A.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (r₁ : ℂ)) * (Polynomial.X - Polynomial.C (r₂ : ℂ)) := by
    have htr : (A.map Complex.ofReal).trace = (A.trace : ℂ) := by simp [trace_fin_two]
    have hdt : (A.map Complex.ofReal).det = (A.det : ℂ) := by simp [det_fin_two]
    rw [charpoly_fin_two, htr, hdt, ← hsum, ← hprod]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
    ring
  have hmem_iff (μ : ℂ) :
      μ ∈ spectrum ℂ (A.map Complex.ofReal) ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
    rw [mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hr₂_le : |r₂| ≤ r₁ := by
    rw [abs_le]
    constructor <;> dsimp [r₁, r₂] <;> linarith [Real.sqrt_nonneg Δ]
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r₁ := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
    · rcases (hmem_iff μ).mp hμ with rfl | rfl
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr₁]
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal hr₂_le
    · refine le_iSup₂_of_le (r₁ : ℂ) ((hmem_iff _).mpr (Or.inl rfl)) ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr₁]
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr₁]

/-- An entrywise nonnegative matrix `A.reindex e e` preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.reindex {ι κ : Type*} {e : ι ≃ κ} {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) : (A.reindex e e).IsEntrywiseNonneg :=
  fun i j ↦ hA (e.symm i) (e.symm j)

end PerronRootHelpers

/-! ### 2. Row and Column Sum Expansions -/

section ExpansionDefs

/-- Block-matrix specification of a **row sum expansion** of the bottom-right diagonal entry `d`
of `M = fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ ↦ d)` into an
`s × s` block (with `Nonempty σ`) producing `Mtilde = fromBlocks A B C D`. -/
def IsRowSumExpansionBlocks {α σ : Type*} [Fintype σ]
    (A : Matrix α α ℝ) (b c : α → ℝ) (d : ℝ)
    (B : Matrix α σ ℝ) (C : Matrix σ α ℝ) (D : Matrix σ σ ℝ) : Prop :=
  Nonempty σ ∧
    (fromBlocks A B C D).IsEntrywiseNonneg ∧
    (∀ i : α, ∑ j : σ, B i j = b i) ∧
    (∀ k : σ, ∀ j : α, C k j = c j) ∧
    (∀ k : σ, ∑ l : σ, D k l = d)

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsRowSumExpansionBlocks`. -/
theorem isRowSumExpansionBlocks_def {α σ : Type*} [Fintype σ]
    (A : Matrix α α ℝ) (b c : α → ℝ) (d : ℝ)
    (B : Matrix α σ ℝ) (C : Matrix σ α ℝ) (D : Matrix σ σ ℝ) :
    IsRowSumExpansionBlocks A b c d B C D ↔
      Nonempty σ ∧
        (fromBlocks A B C D).IsEntrywiseNonneg ∧
        (∀ i : α, ∑ j : σ, B i j = b i) ∧
        (∀ k : σ, ∀ j : α, C k j = c j) ∧
        (∀ k : σ, ∑ l : σ, D k l = d) := Iff.rfl

/-- `Mtilde : Matrix κ κ ℝ` is a **row sum expansion of `M : Matrix ι ι ℝ` on diagonal entry `i₀`**
along fiber projection `π : κ → ι` if `Mtilde` is entrywise nonnegative, `π` is surjective, every
index `j ≠ i₀` has a unique preimage, and the four blocks (`j ≠ i₀` vs `i₀`) match `M` on `A`,
sum to `M · i₀` on `B`, replicate `M i₀ ·` on `C`, and have constant row sum `M i₀ i₀` on `D`. -/
def IsRowSumExpansionOn {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) (π : κ → ι) : Prop :=
  Mtilde.IsEntrywiseNonneg ∧
    Function.Surjective π ∧
    (∀ j : ι, j ≠ i₀ → ∃! k : κ, π k = j) ∧
    (∀ x y : κ, π x ≠ i₀ → π y ≠ i₀ → Mtilde x y = M (π x) (π y)) ∧
    (∀ x : κ, π x ≠ i₀ → ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i₀), Mtilde x y = M (π x) i₀) ∧
    (∀ x y : κ, π x = i₀ → π y ≠ i₀ → Mtilde x y = M i₀ (π y)) ∧
    (∀ x : κ, π x = i₀ → ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i₀), Mtilde x y = M i₀ i₀)

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsRowSumExpansionOn`. -/
theorem isRowSumExpansionOn_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) (π : κ → ι) :
    IsRowSumExpansionOn M i₀ Mtilde π ↔
      Mtilde.IsEntrywiseNonneg ∧
        Function.Surjective π ∧
        (∀ j : ι, j ≠ i₀ → ∃! k : κ, π k = j) ∧
        (∀ x y : κ, π x ≠ i₀ → π y ≠ i₀ → Mtilde x y = M (π x) (π y)) ∧
        (∀ x : κ, π x ≠ i₀ →
          ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i₀), Mtilde x y = M (π x) i₀) ∧
        (∀ x y : κ, π x = i₀ → π y ≠ i₀ → Mtilde x y = M i₀ (π y)) ∧
        (∀ x : κ, π x = i₀ →
          ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i₀), Mtilde x y = M i₀ i₀) := Iff.rfl

/-- `Mtilde` is a **row sum expansion of `M` on diagonal element `i₀`** if there exists a fiber
projection `π : κ → ι` witnessing `IsRowSumExpansionOn M i₀ Mtilde π`. -/
def IsRowSumExpansion {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) : Prop :=
  ∃ π : κ → ι, IsRowSumExpansionOn M i₀ Mtilde π

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsRowSumExpansion`. -/
theorem isRowSumExpansion_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) :
    IsRowSumExpansion M i₀ Mtilde ↔ ∃ π : κ → ι, IsRowSumExpansionOn M i₀ Mtilde π := Iff.rfl

/-- `Mtilde` is a **column sum expansion of `M` on diagonal element `i₀`** along `π` if `Mtildeᵀ`
is a row sum expansion of `Mᵀ` on `i₀` along `π`. -/
def IsColSumExpansionOn {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) (π : κ → ι) : Prop :=
  IsRowSumExpansionOn Mᵀ i₀ Mtildeᵀ π

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsColSumExpansionOn`. -/
theorem isColSumExpansionOn_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) (π : κ → ι) :
    IsColSumExpansionOn M i₀ Mtilde π ↔ IsRowSumExpansionOn Mᵀ i₀ Mtildeᵀ π := Iff.rfl

/-- `Mtilde` is a **column sum expansion of `M` on diagonal element `i₀`** if `Mtildeᵀ` is a row
sum expansion of `Mᵀ` on `i₀`. -/
def IsColSumExpansion {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) : Prop :=
  ∃ π : κ → ι, IsColSumExpansionOn M i₀ Mtilde π

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsColSumExpansion`. -/
theorem isColSumExpansion_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i₀ : ι) (Mtilde : Matrix κ κ ℝ) :
    IsColSumExpansion M i₀ Mtilde ↔ ∃ π : κ → ι, IsColSumExpansionOn M i₀ Mtilde π := Iff.rfl

/-- `Mtilde` is a **simultaneous row sum expansion** of `M` if `Mtilde` is entrywise nonnegative
and admits a surjective equitable partition `π : κ → ι` with quotient `M`. -/
def IsSimultaneousRowSumExpansion {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (Mtilde : Matrix κ κ ℝ) : Prop :=
  Mtilde.IsEntrywiseNonneg ∧ ∃ π : κ → ι, Function.Surjective π ∧ IsEquitablePartition π M Mtilde

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsSimultaneousRowSumExpansion`. -/
theorem isSimultaneousRowSumExpansion_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (Mtilde : Matrix κ κ ℝ) :
    IsSimultaneousRowSumExpansion M Mtilde ↔
      Mtilde.IsEntrywiseNonneg ∧ ∃ π : κ → ι, Function.Surjective π ∧
        IsEquitablePartition π M Mtilde := Iff.rfl

/-- `Mtilde` is a **simultaneous column sum expansion** of `M` if `Mtildeᵀ` is a simultaneous row
sum expansion of `Mᵀ`. -/
def IsSimultaneousColSumExpansion {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (Mtilde : Matrix κ κ ℝ) : Prop :=
  IsSimultaneousRowSumExpansion Mᵀ Mtildeᵀ

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsSimultaneousColSumExpansion`. -/
theorem isSimultaneousColSumExpansion_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (Mtilde : Matrix κ κ ℝ) :
    IsSimultaneousColSumExpansion M Mtilde ↔ IsSimultaneousRowSumExpansion Mᵀ Mtildeᵀ := Iff.rfl

/-- Every single-diagonal row sum expansion `IsRowSumExpansionOn M i₀ Mtilde π` makes `π` an
equitable partition of `Mtilde` with quotient `M`. -/
theorem IsRowSumExpansionOn.isEquitablePartition {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i₀ : ι} {Mtilde : Matrix κ κ ℝ} {π : κ → ι}
    (h : IsRowSumExpansionOn M i₀ Mtilde π) :
    IsEquitablePartition π M Mtilde := by
  rcases h with ⟨-, -, huniq, hAA, hAB, hCA, hCD⟩
  intro x b
  rcases eq_or_ne b i₀ with rfl | hb
  · by_cases hx : π x = b
    · rw [hx]; exact hCD x hx
    · exact hAB x hx
  · obtain ⟨k, hk, hk_uniq⟩ := huniq b hb
    have hfilt : Finset.univ.filter (fun y : κ ↦ π y = b) = {k} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hy ↦ hk_uniq y hy, fun hy ↦ hy ▸ hk⟩
    rw [hfilt, Finset.sum_singleton]
    have hkb : π k ≠ i₀ := hk ▸ hb
    by_cases hx : π x = i₀
    · rw [hx, hCA x k hx hkb, hk]
    · rw [hAA x k hx hkb, hk]

/-- Every single-diagonal row sum expansion is a simultaneous row sum expansion. -/
theorem IsRowSumExpansion.isSimultaneousRowSumExpansion {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i₀ : ι} {Mtilde : Matrix κ κ ℝ} (h : IsRowSumExpansion M i₀ Mtilde) :
    IsSimultaneousRowSumExpansion M Mtilde := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨hπ.1, π, hπ.2.1, hπ.isEquitablePartition⟩

/-- Any block row sum expansion `IsRowSumExpansionBlocks A b c d B C D` satisfies
`IsRowSumExpansionOn` on the bottom-right index `Sum.inr ()`. -/
theorem IsRowSumExpansionBlocks.isRowSumExpansionOn {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α]
    {A : Matrix α α ℝ} {b c : α → ℝ} {d : ℝ}
    {B : Matrix α σ ℝ} {C : Matrix σ α ℝ} {D : Matrix σ σ ℝ}
    (h : IsRowSumExpansionBlocks A b c d B C D) :
    IsRowSumExpansionOn
      (fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ ↦ d))
      (Sum.inr ()) (fromBlocks A B C D) (Sum.elim Sum.inl fun _ ↦ Sum.inr ()) := by
  rcases h with ⟨⟨s₀⟩, hnn, hB, hC, hD⟩
  let π : α ⊕ σ → α ⊕ Unit := Sum.elim Sum.inl fun _ ↦ Sum.inr ()
  have hfilt : Finset.univ.filter (fun y : α ⊕ σ ↦ π y = Sum.inr ()) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext y
    rcases y with a | s <;> simp [π]
  refine ⟨hnn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | u)
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr s₀, rfl⟩
  · rintro (a | u) hne
    · refine ⟨Sum.inl a, rfl, ?_⟩
      rintro (a' | s') ha'
      · simp only [Sum.elim_inl, Sum.inl.injEq] at ha'; subst ha'; rfl
      · simp at ha'
    · exact absurd (congrArg Sum.inr (Subsingleton.elim u ())) hne
  · rintro (a₁ | s₁) (a₂ | s₂) h₁ h₂
    · rfl
    · simp at h₂
    · simp at h₁
    · simp at h₁
  · rintro (a | s) hx
    · rw [hfilt, Finset.sum_map]
      simpa using hB a
    · simp at hx
  · rintro (a₁ | s₁) (a₂ | s₂) h₁ h₂
    · simp at h₁
    · simp at h₂
    · simp [hC s₁ a₂]
    · simp at h₂
  · rintro (a | s) hx
    · simp at hx
    · rw [hfilt, Finset.sum_map]
      simpa using hD s

/-- If a nonnegative matrix `Mtilde` has a surjective equitable partition `π` with quotient `M`,
then `M` is automatically entrywise nonnegative. -/
theorem IsEquitablePartition.isEntrywiseNonneg_quotient {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    {π : κ → ι} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} {Mtilde : Matrix κ κ ℝ}
    (hEq : IsEquitablePartition π M Mtilde) (hnn : Mtilde.IsEntrywiseNonneg) :
    M.IsEntrywiseNonneg := by
  intro a b
  obtain ⟨i, rfl⟩ := hπ a
  rw [← hEq i b]
  exact Finset.sum_nonneg fun j _ ↦ hnn i j

end ExpansionDefs

/-! ### 3. Row and Column Sum Contractions and Component Adjustments -/

section ContractionDefs

/-- **Downward row sum contraction** `M^↓` of `M : Matrix ι ι ℝ` along a surjective partition
`π : ι → κ`: entry `(a, b)` is the minimum over rows `i` with `π i = a` of the block row sum
`∑_{π j = b} M i j`. -/
def downwardRowContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (Finset.univ.filter (fun i : ι ↦ π i = a)).inf'
      ((hπ a).elim fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j

/-- Definitional unfolding of `Papers.arxiv_2202_13776.downwardRowContraction`. -/
theorem downwardRowContraction_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    downwardRowContraction π hπ M =
      Matrix.of fun a b ↦
        (Finset.univ.filter (fun i : ι ↦ π i = a)).inf'
          ((hπ a).elim fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
          fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j := rfl

@[simp, grind =]
theorem downwardRowContraction_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (a b : κ) :
    downwardRowContraction π hπ M a b =
      (Finset.univ.filter (fun i : ι ↦ π i = a)).inf'
        ((hπ a).elim fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j := rfl

/-- **Upward row sum contraction** `M^↑` of `M : Matrix ι ι ℝ` along a surjective partition
`π : ι → κ`: entry `(a, b)` is the maximum over rows `i` with `π i = a` of the block row sum
`∑_{π j = b} M i j`. -/
def upwardRowContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (Finset.univ.filter (fun i : ι ↦ π i = a)).sup'
      ((hπ a).elim fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j

/-- Definitional unfolding of `Papers.arxiv_2202_13776.upwardRowContraction`. -/
theorem upwardRowContraction_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    upwardRowContraction π hπ M =
      Matrix.of fun a b ↦
        (Finset.univ.filter (fun i : ι ↦ π i = a)).sup'
          ((hπ a).elim fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
          fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j := rfl

@[simp, grind =]
theorem upwardRowContraction_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (a b : κ) :
    upwardRowContraction π hπ M a b =
      (Finset.univ.filter (fun i : ι ↦ π i = a)).sup'
        ((hπ a).elim fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j := rfl

/-- **Downward column sum contraction** of `M` along `π`, defined symmetrically via `Mᵀ`
(`(downwardRowContraction π hπ Mᵀ)ᵀ`), taking minimum column sums in each block. -/
def downwardColContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  (downwardRowContraction π hπ Mᵀ)ᵀ

/-- Definitional unfolding of `Papers.arxiv_2202_13776.downwardColContraction`. -/
theorem downwardColContraction_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    downwardColContraction π hπ M = (downwardRowContraction π hπ Mᵀ)ᵀ := rfl

@[simp, grind =]
theorem downwardColContraction_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (a b : κ) :
    downwardColContraction π hπ M a b =
      (Finset.univ.filter (fun j : ι ↦ π j = b)).inf'
        ((hπ b).elim fun j hj ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = a), M i j := rfl

/-- **Upward column sum contraction** of `M` along `π`, defined symmetrically via `Mᵀ`
(`(upwardRowContraction π hπ Mᵀ)ᵀ`), taking maximum column sums in each block. -/
def upwardColContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  (upwardRowContraction π hπ Mᵀ)ᵀ

/-- Definitional unfolding of `Papers.arxiv_2202_13776.upwardColContraction`. -/
theorem upwardColContraction_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    upwardColContraction π hπ M = (upwardRowContraction π hπ Mᵀ)ᵀ := rfl

@[simp, grind =]
theorem upwardColContraction_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (a b : κ) :
    upwardColContraction π hπ M a b =
      (Finset.univ.filter (fun j : ι ↦ π j = b)).sup'
        ((hπ b).elim fun j hj ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = a), M i j := rfl

/-- Downward row contraction preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.downwardRowContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    (downwardRowContraction π hπ M).IsEntrywiseNonneg := fun a b ↦ by
  rw [downwardRowContraction_apply, Finset.le_inf'_iff]
  intro i _
  exact Finset.sum_nonneg fun j _ ↦ hM i j

/-- Upward row contraction preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.upwardRowContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    (upwardRowContraction π hπ M).IsEntrywiseNonneg := fun a b ↦ by
  obtain ⟨i, hi⟩ := hπ a
  rw [upwardRowContraction_apply]
  exact le_trans (Finset.sum_nonneg fun j _ ↦ hM i j)
    (Finset.le_sup' (f := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

/-- Downward column contraction preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.downwardColContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    (downwardColContraction π hπ M).IsEntrywiseNonneg :=
  (IsEntrywiseNonneg.downwardRowContraction hπ hM.transpose).transpose

/-- Upward column contraction preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.upwardColContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    (upwardColContraction π hπ M).IsEntrywiseNonneg :=
  (IsEntrywiseNonneg.upwardRowContraction hπ hM.transpose).transpose

/-- Every entry of `downwardRowContraction π hπ M` is bounded above by the corresponding block
row sum. -/
theorem downwardRowContraction_le_blockRowSum {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (i : ι) (b : κ) :
    downwardRowContraction π hπ M (π i) b ≤
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j := by
  rw [downwardRowContraction_apply]
  exact Finset.inf'_le (s := Finset.univ.filter (fun u : ι ↦ π u = π i))
    (fun u ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M u j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

/-- Every block row sum is bounded above by the corresponding entry of
`upwardRowContraction π hπ M`. -/
theorem blockRowSum_le_upwardRowContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (i : ι) (b : κ) :
    ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j ≤
      upwardRowContraction π hπ M (π i) b := by
  rw [upwardRowContraction_apply]
  exact Finset.le_sup' (s := Finset.univ.filter (fun u : ι ↦ π u = π i))
    (fun u ↦ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M u j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

/-- Entrywise inequality `downwardRowContraction π hπ M ≤ upwardRowContraction π hπ M`. -/
theorem downwardRowContraction_le_upwardRowContraction {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (a b : κ) :
    downwardRowContraction π hπ M a b ≤ upwardRowContraction π hπ M a b := by
  obtain ⟨i, rfl⟩ := hπ a
  exact (downwardRowContraction_le_blockRowSum hπ M i b).trans
    (blockRowSum_le_upwardRowContraction hπ M i b)

/-- Contiguous block partition map `Fin n → Fin k` induced by block sizes `sizes : Fin k → ℕ`
with `∑ a, sizes a = n`. -/
def blockPartition {n k : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ a, sizes a = n) : Fin n → Fin k :=
  fun i ↦ (finSigmaFinEquiv.symm (Fin.cast hsum.symm i)).1

/-- Definitional unfolding of `Papers.arxiv_2202_13776.blockPartition`. -/
theorem blockPartition_def {n k : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ a, sizes a = n) :
    blockPartition sizes hsum =
      fun i ↦ (finSigmaFinEquiv.symm (Fin.cast hsum.symm i)).1 := rfl

@[simp, grind =]
theorem blockPartition_apply {n k : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ a, sizes a = n)
    (i : Fin n) :
    blockPartition sizes hsum i =
      (finSigmaFinEquiv.symm (Fin.cast hsum.symm i)).1 := rfl

/-- If every block size is at least `1`, then `blockPartition sizes hsum` is surjective. -/
theorem surjective_blockPartition {n k : ℕ} (sizes : Fin k → ℕ)
    (hs : ∀ a, 1 ≤ sizes a) (hsum : ∑ a, sizes a = n) :
    Function.Surjective (blockPartition sizes hsum) := fun a ↦ by
  refine ⟨Fin.cast hsum (finSigmaFinEquiv ⟨a, ⟨0, hs a⟩⟩), ?_⟩
  simp

/-- Constructive downward adjustment `\tilde M^↓` of an entrywise nonnegative matrix `M` along
surjective `π : ι → κ`, scaling each `(i, b)`-row inside block `b` down so that its block sum
equals `downwardRowContraction π hπ M (π i) b`. -/
noncomputable def downwardRowAdjust {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    let r := ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l
    if r = 0 then 0 else (downwardRowContraction π hπ M (π i) (π j) / r) * M i j

/-- Definitional unfolding of `Papers.arxiv_2202_13776.downwardRowAdjust`. -/
theorem downwardRowAdjust_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    downwardRowAdjust π hπ M =
      Matrix.of fun i j ↦
        let r := ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l
        if r = 0 then 0 else (downwardRowContraction π hπ M (π i) (π j) / r) * M i j := rfl

@[simp, grind =]
theorem downwardRowAdjust_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (i j : ι) :
    downwardRowAdjust π hπ M i j =
      let r := ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l
      if r = 0 then 0 else (downwardRowContraction π hπ M (π i) (π j) / r) * M i j := rfl

/-- `downwardRowAdjust π hπ M` is entrywise nonnegative and satisfies
`downwardRowAdjust π hπ M ≤ M` entrywise. -/
theorem downwardRowAdjust_nonneg_and_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    (downwardRowAdjust π hπ M).IsEntrywiseNonneg ∧
      ∀ i j : ι, downwardRowAdjust π hπ M i j ≤ M i j := by
  have hm_nn := IsEntrywiseNonneg.downwardRowContraction hπ hM
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [downwardRowAdjust, of_apply]
    split_ifs with hr
    · exact le_rfl
    · have hr_pos : 0 < ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l :=
        lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hM i l) (Ne.symm hr)
      exact mul_nonneg (div_nonneg (hm_nn (π i) (π j)) hr_pos.le) (hM i j)
  · dsimp only [downwardRowAdjust, of_apply]
    split_ifs with hr
    · exact hM i j
    · have hr_pos : 0 < ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l :=
        lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hM i l) (Ne.symm hr)
      have hdiv : downwardRowContraction π hπ M (π i) (π j) /
          (∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l) ≤ 1 :=
        (div_le_one hr_pos).mpr (downwardRowContraction_le_blockRowSum hπ M i (π j))
      exact mul_le_of_le_one_left (hM i j) hdiv

/-- `π` is an equitable partition of `downwardRowAdjust π hπ M` with quotient
`downwardRowContraction π hπ M`. -/
theorem isEquitablePartition_downwardRowAdjust {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    IsEquitablePartition π (downwardRowContraction π hπ M) (downwardRowAdjust π hπ M) := by
  intro i b
  set r : ℝ := ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = b), M i l
  set m : ℝ := downwardRowContraction π hπ M (π i) b
  have hm_nn : 0 ≤ m := IsEntrywiseNonneg.downwardRowContraction hπ hM (π i) b
  have hm_le : m ≤ r := downwardRowContraction_le_blockRowSum hπ M i b
  have hterm :
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), downwardRowAdjust π hπ M i j =
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b),
          (if r = 0 then 0 else (m / r) * M i j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : π j = b := (Finset.mem_filter.mp hj).2
    simp [r, m, hjb]
  rw [hterm]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte, Finset.sum_const_zero]
    exact le_antisymm hm_nn (hm_le.trans_eq hr0)
  · simp only [hr0, ↓reduceIte, ← Finset.mul_sum]
    change (m / r) * r = m
    exact div_mul_cancel₀ m hr0

/-- Constructive upward adjustment `\tilde M^↑` of an entrywise nonnegative matrix `M` along
surjective `π : ι → κ`, adding the slack `upwardRowContraction π hπ M (π i) b - ∑_{π l = b} M i l`
to a chosen column representative of block `b`. -/
noncomputable def upwardRowAdjust {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    M i j + if j = Classical.choose (hπ (π j)) then
      upwardRowContraction π hπ M (π i) (π j) -
        ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l
    else 0

/-- Definitional unfolding of `Papers.arxiv_2202_13776.upwardRowAdjust`. -/
theorem upwardRowAdjust_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    upwardRowAdjust π hπ M =
      Matrix.of fun i j ↦
        M i j + if j = Classical.choose (hπ (π j)) then
          upwardRowContraction π hπ M (π i) (π j) -
            ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l
        else 0 := rfl

@[simp, grind =]
theorem upwardRowAdjust_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (π : ι → κ) (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) (i j : ι) :
    upwardRowAdjust π hπ M i j =
      M i j + if j = Classical.choose (hπ (π j)) then
        upwardRowContraction π hπ M (π i) (π j) -
          ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = π j), M i l
      else 0 := rfl

/-- `M ≤ upwardRowAdjust π hπ M` entrywise, and `upwardRowAdjust π hπ M` is entrywise
nonnegative whenever `M` is. -/
theorem le_upwardRowAdjust {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    (upwardRowAdjust π hπ M).IsEntrywiseNonneg ∧
      ∀ i j : ι, M i j ≤ upwardRowAdjust π hπ M i j := by
  have hle : ∀ i j : ι, M i j ≤ upwardRowAdjust π hπ M i j := fun i j ↦ by
    dsimp only [upwardRowAdjust, of_apply]
    refine le_add_of_nonneg_right ?_
    split_ifs
    · exact sub_nonneg.mpr (blockRowSum_le_upwardRowContraction hπ M i (π j))
    · exact le_rfl
  exact ⟨fun i j ↦ (hM i j).trans (hle i j), hle⟩

/-- `π` is an equitable partition of `upwardRowAdjust π hπ M` with quotient
`upwardRowContraction π hπ M`. -/
theorem isEquitablePartition_upwardRowAdjust {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) (M : Matrix ι ι ℝ) :
    IsEquitablePartition π (upwardRowContraction π hπ M) (upwardRowAdjust π hπ M) := by
  intro i b
  let j₀ : ι := Classical.choose (hπ b)
  have hj₀ : π j₀ = b := Classical.choose_spec (hπ b)
  have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : ι ↦ π j = b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  have hsum :
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), upwardRowAdjust π hπ M i j =
        (∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), M i j) +
          ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b),
            (if j = j₀ then upwardRowContraction π hπ M (π i) b -
              ∑ l ∈ Finset.univ.filter (fun l : ι ↦ π l = b), M i l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : π j = b := (Finset.mem_filter.mp hj).2
    simp [j₀, hjb]
  rw [hsum, Finset.sum_ite_eq']
  simp [hj₀_mem]

end ContractionDefs

/-! ### 4. Contraction Sets, Finiteness, and Reachability Relations -/

section ReachabilityAndContractionSets

/-- Single elementary downward contraction step on square `Fin`-indexed matrices: permutation
similarity, transpose, downward row sum contraction, or downward column sum contraction. -/
inductive IsDownwardContractionStep :
    (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → Prop
  | perm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (e : Equiv.Perm (Fin k)) :
      IsDownwardContractionStep ⟨k, A⟩ ⟨k, A.reindex e e⟩
  | transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
      IsDownwardContractionStep ⟨k, A⟩ ⟨k, Aᵀ⟩
  | row {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsDownwardContractionStep ⟨k, A⟩ ⟨s, downwardRowContraction π hπ A⟩
  | col {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsDownwardContractionStep ⟨k, A⟩ ⟨s, downwardColContraction π hπ A⟩

/-- Single elementary upward contraction step on square `Fin`-indexed matrices: permutation
similarity, transpose, upward row sum contraction, or upward column sum contraction. -/
inductive IsUpwardContractionStep :
    (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → Prop
  | perm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (e : Equiv.Perm (Fin k)) :
      IsUpwardContractionStep ⟨k, A⟩ ⟨k, A.reindex e e⟩
  | transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
      IsUpwardContractionStep ⟨k, A⟩ ⟨k, Aᵀ⟩
  | row {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsUpwardContractionStep ⟨k, A⟩ ⟨s, upwardRowContraction π hπ A⟩
  | col {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsUpwardContractionStep ⟨k, A⟩ ⟨s, upwardColContraction π hπ A⟩

/-- The set `C_s^↓(M)` of all `s × s` downward contractions of `M : Matrix (Fin n) (Fin n) ℝ`. -/
def downwardContractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    Set (Matrix (Fin s) (Fin s) ℝ) :=
  {N | Relation.ReflTransGen IsDownwardContractionStep ⟨n, M⟩ ⟨s, N⟩}

/-- Definitional unfolding of `Papers.arxiv_2202_13776.downwardContractionSetAt`. -/
theorem downwardContractionSetAt_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    downwardContractionSetAt M s =
      {N | Relation.ReflTransGen IsDownwardContractionStep ⟨n, M⟩ ⟨s, N⟩} := rfl

/-- The set `C_s^↑(M)` of all `s × s` upward contractions of `M : Matrix (Fin n) (Fin n) ℝ`. -/
def upwardContractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    Set (Matrix (Fin s) (Fin s) ℝ) :=
  {N | Relation.ReflTransGen IsUpwardContractionStep ⟨n, M⟩ ⟨s, N⟩}

/-- Definitional unfolding of `Papers.arxiv_2202_13776.upwardContractionSetAt`. -/
theorem upwardContractionSetAt_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    upwardContractionSetAt M s =
      {N | Relation.ReflTransGen IsUpwardContractionStep ⟨n, M⟩ ⟨s, N⟩} := rfl

/-- The set `C^↓(M) = ⋃_{j = 1}^{n - 1} C_j^↓(M)` of all downward contractions of `M` of
strictly smaller dimension `1 ≤ s < n`. -/
def downwardContractionSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Set (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 < n ∧ p.2 ∈ downwardContractionSetAt M p.1}

/-- Definitional unfolding of `Papers.arxiv_2202_13776.downwardContractionSet`. -/
theorem downwardContractionSet_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    downwardContractionSet M =
      {p | 1 ≤ p.1 ∧ p.1 < n ∧ p.2 ∈ downwardContractionSetAt M p.1} := rfl

/-- The set `C^↑(M) = ⋃_{j = 1}^{n - 1} C_j^↑(M)` of all upward contractions of `M` of
strictly smaller dimension `1 ≤ s < n`. -/
def upwardContractionSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Set (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 < n ∧ p.2 ∈ upwardContractionSetAt M p.1}

/-- Definitional unfolding of `Papers.arxiv_2202_13776.upwardContractionSet`. -/
theorem upwardContractionSet_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    upwardContractionSet M =
      {p | 1 ≤ p.1 ∧ p.1 < n ∧ p.2 ∈ upwardContractionSetAt M p.1} := rfl

private lemma isDownwardContractionStep_dim_le
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (h : IsDownwardContractionStep p q) :
    q.1 ≤ p.1 := by
  cases h with
  | perm _ _ => exact le_rfl
  | transpose _ => exact le_rfl
  | row _ π hπ => simpa using Fintype.card_le_of_surjective π hπ
  | col _ π hπ => simpa using Fintype.card_le_of_surjective π hπ

private lemma isUpwardContractionStep_dim_le
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (h : IsUpwardContractionStep p q) :
    q.1 ≤ p.1 := by
  cases h with
  | perm _ _ => exact le_rfl
  | transpose _ => exact le_rfl
  | row _ π hπ => simpa using Fintype.card_le_of_surjective π hπ
  | col _ π hπ => simpa using Fintype.card_le_of_surjective π hπ

private lemma downwardRowContraction_bijective {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {π : Fin k → Fin k} (hπ : Function.Surjective π) :
    ∃ e : Equiv.Perm (Fin k), downwardRowContraction π hπ A = A.reindex e e := by
  let e : Equiv.Perm (Fin k) :=
    Equiv.ofBijective π ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hπ, rfl⟩)
  refine ⟨e, ?_⟩
  ext a b
  have hfa : Finset.univ.filter (fun i : Fin k ↦ π i = a) = {e.symm a} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi ↦ ((Equiv.symm_apply_eq e).mpr hi.symm).symm, fun hi ↦ hi ▸ e.apply_symm_apply a⟩
  have hfb : Finset.univ.filter (fun j : Fin k ↦ π j = b) = {e.symm b} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ ((Equiv.symm_apply_eq e).mpr hj.symm).symm, fun hj ↦ hj ▸ e.apply_symm_apply b⟩
  simp [downwardRowContraction_apply, hfa, hfb, reindex_apply]

private lemma upwardRowContraction_bijective {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {π : Fin k → Fin k} (hπ : Function.Surjective π) :
    ∃ e : Equiv.Perm (Fin k), upwardRowContraction π hπ A = A.reindex e e := by
  let e : Equiv.Perm (Fin k) :=
    Equiv.ofBijective π ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hπ, rfl⟩)
  refine ⟨e, ?_⟩
  ext a b
  have hfa : Finset.univ.filter (fun i : Fin k ↦ π i = a) = {e.symm a} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi ↦ ((Equiv.symm_apply_eq e).mpr hi.symm).symm, fun hi ↦ hi ▸ e.apply_symm_apply a⟩
  have hfb : Finset.univ.filter (fun j : Fin k ↦ π j = b) = {e.symm b} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ ((Equiv.symm_apply_eq e).mpr hj.symm).symm, fun hj ↦ hj ▸ e.apply_symm_apply b⟩
  simp [upwardRowContraction_apply, hfa, hfb, reindex_apply]

private def permTransOrbit {k : ℕ} (S : Set (Matrix (Fin k) (Fin k) ℝ)) :
    Set (Matrix (Fin k) (Fin k) ℝ) :=
  {C | ∃ B ∈ S, ∃ e : Equiv.Perm (Fin k), C = B.reindex e e ∨ C = (B.reindex e e)ᵀ}

private lemma mem_permTransOrbit_self {k : ℕ} {S : Set (Matrix (Fin k) (Fin k) ℝ)}
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B ∈ S) : B ∈ permTransOrbit S :=
  ⟨B, hB, 1, Or.inl (by ext i j; rfl)⟩

private lemma permTransOrbit_reindex {k : ℕ} {S : Set (Matrix (Fin k) (Fin k) ℝ)}
    {C : Matrix (Fin k) (Fin k) ℝ} (hC : C ∈ permTransOrbit S) (e' : Equiv.Perm (Fin k)) :
    C.reindex e' e' ∈ permTransOrbit S := by
  rcases hC with ⟨B, hB, e, rfl | rfl⟩
  · refine ⟨B, hB, e.trans e', Or.inl ?_⟩
    ext i j; simp [reindex_apply]
  · refine ⟨B, hB, e.trans e', Or.inr ?_⟩
    ext i j; simp [reindex_apply, transpose_apply]

private lemma permTransOrbit_transpose {k : ℕ} {S : Set (Matrix (Fin k) (Fin k) ℝ)}
    {C : Matrix (Fin k) (Fin k) ℝ} (hC : C ∈ permTransOrbit S) :
    Cᵀ ∈ permTransOrbit S := by
  rcases hC with ⟨B, hB, e, rfl | rfl⟩
  · exact ⟨B, hB, e, Or.inr rfl⟩
  · exact ⟨B, hB, e, Or.inl (by rw [transpose_transpose])⟩

private lemma finite_permTransOrbit {k : ℕ} {S : Set (Matrix (Fin k) (Fin k) ℝ)}
    (hS : S.Finite) : (permTransOrbit S).Finite := by
  have hsub : permTransOrbit S ⊆
      ((fun p : Matrix (Fin k) (Fin k) ℝ × Equiv.Perm (Fin k) ↦ p.1.reindex p.2 p.2) ''
        (S ×ˢ Set.univ)) ∪
      ((fun p : Matrix (Fin k) (Fin k) ℝ × Equiv.Perm (Fin k) ↦ (p.1.reindex p.2 p.2)ᵀ) ''
        (S ×ˢ Set.univ)) := by
    intro C ⟨B, hB, e, hC⟩
    rcases hC with rfl | rfl
    · exact Or.inl ⟨(B, e), ⟨hB, trivial⟩, rfl⟩
    · exact Or.inr ⟨(B, e), ⟨hB, trivial⟩, rfl⟩
  exact (((hS.prod Set.finite_univ).image _).union
    ((hS.prod Set.finite_univ).image _)).subset hsub

private def contractionDecompositionProp {n : ℕ}
    (step : (Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ) → (Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ) → Prop)
    (M : Matrix (Fin n) (Fin n) ℝ) : (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) → Prop
  | ⟨s, N⟩ =>
    s ≤ n ∧
      (∀ h : s = n, (h ▸ N) ∈ permTransOrbit {M}) ∧
      (s < n → ∃ k : ℕ, s < k ∧ k ≤ n ∧
        ∃ B : Matrix (Fin k) (Fin k) ℝ,
          Relation.ReflTransGen step ⟨n, M⟩ ⟨k, B⟩ ∧
          ∃ A₀ : Matrix (Fin s) (Fin s) ℝ, step ⟨k, B⟩ ⟨s, A₀⟩ ∧ N ∈ permTransOrbit {A₀})

private lemma contractionSetAt_decomposition {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (step : (Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ) → (Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ) → Prop)
    (hdim : ∀ {p q}, step p q → q.1 ≤ p.1)
    (hsame : ∀ {k} {A B : Matrix (Fin k) (Fin k) ℝ},
      step ⟨k, A⟩ ⟨k, B⟩ → ∀ {S}, A ∈ permTransOrbit S → B ∈ permTransOrbit S)
    {p : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ}
    (hp : Relation.ReflTransGen step ⟨n, M⟩ p) :
    contractionDecompositionProp step M p := by
  induction hp with
  | refl =>
    exact ⟨le_rfl, fun h ↦ by cases h; exact mem_permTransOrbit_self rfl,
      fun hlt ↦ absurd hlt (lt_irrefl _)⟩
  | @tail q r hnq hstep ih =>
    rcases q with ⟨m, A⟩; rcases r with ⟨s, N⟩
    rcases ih with ⟨hm_le, hm_eq, hm_lt⟩
    have hsm : s ≤ m := hdim hstep
    refine ⟨hsm.trans hm_le, fun hs_eq ↦ ?_, fun hs_lt ↦ ?_⟩
    · have hms : m = s := le_antisymm (hm_le.trans_eq hs_eq.symm) hsm
      subst hms; subst hs_eq
      exact hsame hstep (hm_eq rfl)
    · by_cases hlt : s < m
      · exact ⟨m, hlt, hm_le, A, hnq, N, hstep, mem_permTransOrbit_self rfl⟩
      · have hms : m = s := le_antisymm (le_of_not_gt hlt) hsm
        subst hms
        obtain ⟨k, hsk, hkn, B, hBk, A₀, hBA₀, hA_orb⟩ := hm_lt hs_lt
        exact ⟨k, hsk, hkn, B, hBk, A₀, hBA₀, hsame hstep hA_orb⟩

private lemma finite_contractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (rowOp colOp : ∀ {k s : ℕ} (π : Fin k → Fin s), Function.Surjective π →
      Matrix (Fin k) (Fin k) ℝ → Matrix (Fin s) (Fin s) ℝ)
    (step : (Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ) → (Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ) → Prop)
    (hdim : ∀ {p q}, step p q → q.1 ≤ p.1)
    (hsame : ∀ {k} {A B : Matrix (Fin k) (Fin k) ℝ},
      step ⟨k, A⟩ ⟨k, B⟩ → ∀ {S}, A ∈ permTransOrbit S → B ∈ permTransOrbit S)
    (hstrict : ∀ {k s : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin s) (Fin s) ℝ},
      s < k → step ⟨k, A⟩ ⟨s, B⟩ →
        ∃ (π : Fin k → Fin s) (hπ : Function.Surjective π),
          B = rowOp π hπ A ∨ B = colOp π hπ A)
    (s : ℕ) :
    {N : Matrix (Fin s) (Fin s) ℝ | Relation.ReflTransGen step ⟨n, M⟩ ⟨s, N⟩}.Finite := by
  classical
  have hrec : ∀ d : ℕ, ∀ m ≤ n, n - m = d →
      {N : Matrix (Fin m) (Fin m) ℝ | Relation.ReflTransGen step ⟨n, M⟩ ⟨m, N⟩}.Finite := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro m hm _
      by_cases hmn : m = n
      · subst hmn
        refine (finite_permTransOrbit (Set.finite_singleton M)).subset fun N hN ↦ ?_
        exact (contractionSetAt_decomposition M step hdim hsame hN).2.1 rfl
      · have hlt : m < n := lt_of_le_of_ne hm hmn
        let reach (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
          {N | Relation.ReflTransGen step ⟨n, M⟩ ⟨k, N⟩}
        let stepImage (k : ℕ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
          ((fun p : Matrix (Fin k) (Fin k) ℝ × {π : Fin k → Fin m // Function.Surjective π} ↦
            rowOp p.2.1 p.2.2 p.1) '' (reach k ×ˢ Set.univ)) ∪
          ((fun p : Matrix (Fin k) (Fin k) ℝ × {π : Fin k → Fin m // Function.Surjective π} ↦
            colOp p.2.1 p.2.2 p.1) '' (reach k ×ˢ Set.univ))
        have hstep_fin : ∀ k ∈ Finset.Ioc m n, (stepImage k).Finite := by
          intro k hk
          have hmk : m < k := (Finset.mem_Ioc.mp hk).1
          have hkn : k ≤ n := (Finset.mem_Ioc.mp hk).2
          have hdk : n - k < d := by omega
          have hk_fin := ih (n - k) hdk k hkn rfl
          exact ((hk_fin.prod Set.finite_univ).image _).union
            ((hk_fin.prod Set.finite_univ).image _)
        have hunion_fin :
            (⋃ k ∈ (Finset.Ioc m n : Finset ℕ), permTransOrbit (stepImage k)).Finite :=
          Finset.finite_toSet _ |>.biUnion fun k hk ↦ finite_permTransOrbit (hstep_fin k hk)
        refine hunion_fin.subset fun N hN ↦ ?_
        obtain ⟨k, hmk, hkn, B, hBk, A₀, hBA₀, hN_orb⟩ :=
          (contractionSetAt_decomposition M step hdim hsame hN).2.2 hlt
        obtain ⟨π, hπ, hop⟩ := hstrict hmk hBA₀
        have hA₀ : A₀ ∈ stepImage k := by
          rcases hop with rfl | rfl
          · exact Or.inl ⟨(B, ⟨π, hπ⟩), ⟨hBk, trivial⟩, rfl⟩
          · exact Or.inr ⟨(B, ⟨π, hπ⟩), ⟨hBk, trivial⟩, rfl⟩
        rcases hN_orb with ⟨A₀', hA₀', e, hN_eq⟩
        rw [Set.mem_singleton_iff] at hA₀'
        subst hA₀'
        exact Set.mem_biUnion (Finset.mem_Ioc.mpr ⟨hmk, hkn⟩) ⟨A₀', hA₀, e, hN_eq⟩
  by_cases hsn : s ≤ n
  · exact hrec (n - s) s hsn rfl
  · have hemp : {N : Matrix (Fin s) (Fin s) ℝ | Relation.ReflTransGen step ⟨n, M⟩ ⟨s, N⟩} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun N hN ↦
        hsn (contractionSetAt_decomposition M step hdim hsame hN).1
    rw [hemp]; exact Set.finite_empty

/-- For every `s : ℕ`, the set `C_s^↓(M)` of `s × s` downward contractions is finite. -/
theorem finite_downwardContractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    (downwardContractionSetAt M s).Finite := by
  refine finite_contractionSetAt M downwardRowContraction downwardColContraction
    IsDownwardContractionStep isDownwardContractionStep_dim_le ?_ ?_ s
  · intro k A B hstep S hA
    cases hstep with
    | perm _ e => exact permTransOrbit_reindex hA e
    | transpose _ => exact permTransOrbit_transpose hA
    | row _ π hπ =>
      obtain ⟨e, he⟩ := downwardRowContraction_bijective A hπ
      rw [he]; exact permTransOrbit_reindex hA e
    | col _ π hπ =>
      obtain ⟨e, he⟩ := downwardRowContraction_bijective Aᵀ hπ
      rw [downwardColContraction_def, he]
      exact permTransOrbit_transpose (permTransOrbit_reindex (permTransOrbit_transpose hA) e)
  · intro k m A B hlt hstep
    cases hstep with
    | perm => exact absurd hlt (lt_irrefl _)
    | transpose => exact absurd hlt (lt_irrefl _)
    | row _ π hπ => exact ⟨π, hπ, Or.inl rfl⟩
    | col _ π hπ => exact ⟨π, hπ, Or.inr rfl⟩

/-- For every `s : ℕ`, the set `C_s^↑(M)` of `s × s` upward contractions is finite. -/
theorem finite_upwardContractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    (upwardContractionSetAt M s).Finite := by
  refine finite_contractionSetAt M upwardRowContraction upwardColContraction
    IsUpwardContractionStep isUpwardContractionStep_dim_le ?_ ?_ s
  · intro k A B hstep S hA
    cases hstep with
    | perm _ e => exact permTransOrbit_reindex hA e
    | transpose _ => exact permTransOrbit_transpose hA
    | row _ π hπ =>
      obtain ⟨e, he⟩ := upwardRowContraction_bijective A hπ
      rw [he]; exact permTransOrbit_reindex hA e
    | col _ π hπ =>
      obtain ⟨e, he⟩ := upwardRowContraction_bijective Aᵀ hπ
      rw [upwardColContraction_def, he]
      exact permTransOrbit_transpose (permTransOrbit_reindex (permTransOrbit_transpose hA) e)
  · intro k m A B hlt hstep
    cases hstep with
    | perm => exact absurd hlt (lt_irrefl _)
    | transpose => exact absurd hlt (lt_irrefl _)
    | row _ π hπ => exact ⟨π, hπ, Or.inl rfl⟩
    | col _ π hπ => exact ⟨π, hπ, Or.inr rfl⟩

/-- The set `C^↓(M)` of all downward contractions of `M` of dimension `1 ≤ s < n` is finite. -/
theorem finite_downwardContractionSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (downwardContractionSet M).Finite := by
  have hsub : downwardContractionSet M ⊆
      ⋃ s ∈ (Finset.Ico 1 n : Finset ℕ),
        (fun N : Matrix (Fin s) (Fin s) ℝ ↦ (⟨s, N⟩ : Σ k, Matrix (Fin k) (Fin k) ℝ)) ''
          downwardContractionSetAt M s := by
    rintro ⟨s, N⟩ ⟨hs1, hsn, hN⟩
    exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hs1, hsn⟩) ⟨N, hN, rfl⟩
  exact ((Finset.finite_toSet _).biUnion fun s _ ↦
    (finite_downwardContractionSetAt M s).image _).subset hsub

/-- The set `C^↑(M)` of all upward contractions of `M` of dimension `1 ≤ s < n` is finite. -/
theorem finite_upwardContractionSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (upwardContractionSet M).Finite := by
  have hsub : upwardContractionSet M ⊆
      ⋃ s ∈ (Finset.Ico 1 n : Finset ℕ),
        (fun N : Matrix (Fin s) (Fin s) ℝ ↦ (⟨s, N⟩ : Σ k, Matrix (Fin k) (Fin k) ℝ)) ''
          upwardContractionSetAt M s := by
    rintro ⟨s, N⟩ ⟨hs1, hsn, hN⟩
    exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hs1, hsn⟩) ⟨N, hN, rfl⟩
  exact ((Finset.finite_toSet _).biUnion fun s _ ↦
    (finite_upwardContractionSetAt M s).image _).subset hsub

/-- `M ∈ C_n^↓(M)` trivially. -/
theorem self_mem_downwardContractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ downwardContractionSetAt M n := Relation.ReflTransGen.refl

/-- `M ∈ C_n^↑(M)` trivially. -/
theorem self_mem_upwardContractionSetAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ upwardContractionSetAt M n := Relation.ReflTransGen.refl

/-- Any single-step downward row contraction along surjective `π : Fin n → Fin s` lies in
`C_s^↓(M)`. -/
theorem downwardRowContraction_mem_downwardContractionSetAt {n s : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → Fin s) (hπ : Function.Surjective π) :
    downwardRowContraction π hπ M ∈ downwardContractionSetAt M s :=
  Relation.ReflTransGen.single (.row M π hπ)

/-- Any single-step upward row contraction along surjective `π : Fin n → Fin s` lies in
`C_s^↑(M)`. -/
theorem upwardRowContraction_mem_upwardContractionSetAt {n s : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → Fin s) (hπ : Function.Surjective π) :
    upwardRowContraction π hπ M ∈ upwardContractionSetAt M s :=
  Relation.ReflTransGen.single (.row M π hπ)

/-- Any single-step downward column contraction along surjective `π : Fin n → Fin s` lies in
`C_s^↓(M)`. -/
theorem downwardColContraction_mem_downwardContractionSetAt {n s : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → Fin s) (hπ : Function.Surjective π) :
    downwardColContraction π hπ M ∈ downwardContractionSetAt M s :=
  Relation.ReflTransGen.single (.col M π hπ)

/-- Any single-step upward column contraction along surjective `π : Fin n → Fin s` lies in
`C_s^↑(M)`. -/
theorem upwardColContraction_mem_upwardContractionSetAt {n s : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → Fin s) (hπ : Function.Surjective π) :
    upwardColContraction π hπ M ∈ upwardContractionSetAt M s :=
  Relation.ReflTransGen.single (.col M π hπ)

/-- For `1 ≤ n`, the `1 × 1` matrix with entry `min_i ∑_j M i j` is a downward row contraction of
`M` and belongs to `C_1^↓(M)`. -/
theorem minRowSum_mem_downwardContractionSetAt_one {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (fun _ _ : Fin 1 ↦
      @Finset.inf' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ∑ j : Fin n, M i j)) ∈
      downwardContractionSetAt M 1 := by
  let π : Fin n → Fin 1 := fun _ ↦ 0
  have hπ : Function.Surjective π := fun a ↦ ⟨⟨0, hn⟩, (Fin.eq_zero a).symm⟩
  have heq : downwardRowContraction π hπ M =
      Matrix.of (fun _ _ : Fin 1 ↦
        @Finset.inf' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ∑ j : Fin n, M i j)) := by
    ext a b
    have hfa : Finset.univ.filter (fun i : Fin n ↦ π i = a) = Finset.univ := by
      ext i; simp [π, Fin.eq_zero a]
    have hfb : Finset.univ.filter (fun j : Fin n ↦ π j = b) = Finset.univ := by
      ext j; simp [π, Fin.eq_zero b]
    simp only [downwardRowContraction_apply, of_apply, hfa, hfb]
  rw [← heq]
  exact downwardRowContraction_mem_downwardContractionSetAt M π hπ

/-- For `1 ≤ n`, the `1 × 1` matrix with entry `max_i ∑_j M i j` is an upward row contraction of
`M` and belongs to `C_1^↑(M)`. -/
theorem maxRowSum_mem_upwardContractionSetAt_one {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (fun _ _ : Fin 1 ↦
      @Finset.sup' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ∑ j : Fin n, M i j)) ∈
      upwardContractionSetAt M 1 := by
  let π : Fin n → Fin 1 := fun _ ↦ 0
  have hπ : Function.Surjective π := fun a ↦ ⟨⟨0, hn⟩, (Fin.eq_zero a).symm⟩
  have heq : upwardRowContraction π hπ M =
      Matrix.of (fun _ _ : Fin 1 ↦
        @Finset.sup' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ∑ j : Fin n, M i j)) := by
    ext a b
    have hfa : Finset.univ.filter (fun i : Fin n ↦ π i = a) = Finset.univ := by
      ext i; simp [π, Fin.eq_zero a]
    have hfb : Finset.univ.filter (fun j : Fin n ↦ π j = b) = Finset.univ := by
      ext j; simp [π, Fin.eq_zero b]
    simp only [upwardRowContraction_apply, of_apply, hfa, hfb]
  rw [← heq]
  exact upwardRowContraction_mem_upwardContractionSetAt M π hπ

/-- Single spectral-radius-preserving step: permutation similarity, transpose, row sum expansion,
or column sum expansion. -/
inductive IsExpansionStep :
    (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → Prop
  | perm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (e : Equiv.Perm (Fin k)) :
      IsExpansionStep ⟨k, A⟩ ⟨k, A.reindex e e⟩
  | transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
      IsExpansionStep ⟨k, A⟩ ⟨k, Aᵀ⟩
  | rowExp {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i₀ : Fin k)
      (B : Matrix (Fin s) (Fin s) ℝ) (h : IsRowSumExpansion A i₀ B) :
      IsExpansionStep ⟨k, A⟩ ⟨s, B⟩
  | colExp {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i₀ : Fin k)
      (B : Matrix (Fin s) (Fin s) ℝ) (h : IsColSumExpansion A i₀ B) :
      IsExpansionStep ⟨k, A⟩ ⟨s, B⟩

/-- `IsExpansionReachable M N` means `N` is obtained from `M` by a finite sequence of
permutations, transposes, and row or column sum expansions. -/
def IsExpansionReachable {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Relation.ReflTransGen IsExpansionStep ⟨m, M⟩ ⟨n, N⟩

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsExpansionReachable`. -/
theorem isExpansionReachable_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    IsExpansionReachable M N ↔ Relation.ReflTransGen IsExpansionStep ⟨m, M⟩ ⟨n, N⟩ := Iff.rfl

/-- Single upward step: an expansion step or an upward row/column contraction. -/
inductive IsUpwardStep :
    (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → Prop
  | ofExpansion {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (h : IsExpansionStep p q) :
      IsUpwardStep p q
  | rowUp {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsUpwardStep ⟨k, A⟩ ⟨s, upwardRowContraction π hπ A⟩
  | colUp {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsUpwardStep ⟨k, A⟩ ⟨s, upwardColContraction π hπ A⟩

/-- `IsUpwardReachable M N` means `N` is obtained from `M` by a finite sequence of permutations,
transposes, row/column sum expansions, and upward row/column sum contractions. -/
def IsUpwardReachable {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Relation.ReflTransGen IsUpwardStep ⟨m, M⟩ ⟨n, N⟩

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsUpwardReachable`. -/
theorem isUpwardReachable_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    IsUpwardReachable M N ↔ Relation.ReflTransGen IsUpwardStep ⟨m, M⟩ ⟨n, N⟩ := Iff.rfl

/-- Single downward step: an expansion step or a downward row/column contraction. -/
inductive IsDownwardStep :
    (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) → Prop
  | ofExpansion {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (h : IsExpansionStep p q) :
      IsDownwardStep p q
  | rowDown {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsDownwardStep ⟨k, A⟩ ⟨s, downwardRowContraction π hπ A⟩
  | colDown {k s : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → Fin s)
      (hπ : Function.Surjective π) :
      IsDownwardStep ⟨k, A⟩ ⟨s, downwardColContraction π hπ A⟩

/-- `IsDownwardReachable M N` means `N` is obtained from `M` by a finite sequence of permutations,
transposes, row/column sum expansions, and downward row/column sum contractions. -/
def IsDownwardReachable {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Relation.ReflTransGen IsDownwardStep ⟨m, M⟩ ⟨n, N⟩

/-- Definitional unfolding of `Papers.arxiv_2202_13776.IsDownwardReachable`. -/
theorem isDownwardReachable_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    IsDownwardReachable M N ↔ Relation.ReflTransGen IsDownwardStep ⟨m, M⟩ ⟨n, N⟩ := Iff.rfl

/-- Every upward contraction step is an upward reachability step. -/
theorem IsUpwardContractionStep.isUpwardStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (h : IsUpwardContractionStep p q) :
    IsUpwardStep p q := by
  cases h with
  | perm A e => exact .ofExpansion (.perm A e)
  | transpose A => exact .ofExpansion (.transpose A)
  | row A π hπ => exact .rowUp A π hπ
  | col A π hπ => exact .colUp A π hπ

/-- Every downward contraction step is a downward reachability step. -/
theorem IsDownwardContractionStep.isDownwardStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (h : IsDownwardContractionStep p q) :
    IsDownwardStep p q := by
  cases h with
  | perm A e => exact .ofExpansion (.perm A e)
  | transpose A => exact .ofExpansion (.transpose A)
  | row A π hπ => exact .rowDown A π hπ
  | col A π hπ => exact .colDown A π hπ

private lemma reflTransGen_isUpwardStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (h : Relation.ReflTransGen IsUpwardContractionStep p q) :
    Relation.ReflTransGen IsUpwardStep p q := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.isUpwardStep

private lemma reflTransGen_isDownwardStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (h : Relation.ReflTransGen IsDownwardContractionStep p q) :
    Relation.ReflTransGen IsDownwardStep p q := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.isDownwardStep

/-- Any matrix in `C_s^↑(M)` is upward-reachable from `M`. -/
theorem isUpwardReachable_of_mem_upwardContractionSetAt {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin s) (Fin s) ℝ}
    (hN : N ∈ upwardContractionSetAt M s) : IsUpwardReachable M N :=
  reflTransGen_isUpwardStep hN

/-- Any matrix in `C_s^↓(M)` is downward-reachable from `M`. -/
theorem isDownwardReachable_of_mem_downwardContractionSetAt {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin s) (Fin s) ℝ}
    (hN : N ∈ downwardContractionSetAt M s) : IsDownwardReachable M N :=
  reflTransGen_isDownwardStep hN

end ReachabilityAndContractionSets

end Papers.arxiv_2202_13776
